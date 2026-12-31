module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Vertices
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Dyadic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Band preservation and abstract evolution criteria

* Sobolev weights (`CT`): telescope by powers of frequency.
* Tiny matrices: negligible entry criterion for keeping bands (`CT.AcrossBox`).
* Abstract energy method (`Energy`). We package a quadratic energy
  as a `Meter` and prove an energy inequality under a mild Lipschitz
  hypothesis for the time-dependent quadratic form. This allows
  a bounded perturbation on the RHS of the equation.
* For the nonlinear equation with LP control (Rf8.2), make one elliptic
  combination of pure spatial derivatives; `TopMeter.propagate` reduces
  our energy estimate to having a meter and bounds for the defect in
  commuting these derivatives through the equation.
* Miscellaneous definitions and facts for insertion cost estimates (Rf5):
  low scales, summing at low ports.

Next steps for propagation estimates: see `Weight`, `Insertion`
and `Propagation`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped FilterAll Ultra.Grow

section

open Micro Ultra Set Real
open scoped FastInstances

local notation "N" => Freq.N

namespace CT

/-! ## Sobolev weights -/

def sobLog (a z : ℝ) : ℝ := log z * a

theorem exp_sobLog (a : ℝ) {z : ℝ} (hz : 0 < z) : exp (sobLog a z) = z ^ a :=
  (rpow_def_of_pos hz _).symm

end CT

variable {I J : Type}

/-! ## Conjugation algebra -/

namespace CT

theorem sandwich_box {A : Op I J} {S : Set I} {T : Set J} (h : Box S T A)
    (a : Arr I) (b : Arr J) :
    Box S T (diagOp b ∘ₗ A ∘ₗ diagOp a) :=
  ⟨InSupp.of_read fun _ _ e =>
    congrArg (diagOp b) (h.inp.read fun _ hi => congrArg (_ * ·) (e hi)),
   OutSupp.of_write fun _ => (h.out.write _).diag _⟩

/-- The diagonal weight operator. -/
def scaleOp (g : ℝ → ℝ) : FOp 3 I I :=
  diagOp fun i => exp (g (brk (freq i.1)))

section

variable (g : ℝ → ℝ)

theorem scale_cancel_left (x : FSeq 3 I) : scaleOp (-g) (scaleOp g x) = x := by
  funext i
  rw [scaleOp, diagOp_apply, scaleOp, diagOp_apply, ← mul_assoc, ← Complex.ofReal_mul,
      ← exp_add, Pi.neg_apply, neg_add_cancel, exp_zero, Complex.ofReal_one, one_mul]

theorem scale_cancel_right (x : FSeq 3 I) : scaleOp g (scaleOp (-g) x) = x := by
  simpa only [neg_neg] using scale_cancel_left (-g) x

/-- Conjugate by the weight. -/
def cloak : FOp 3 I J →ₗ[ℂ] FOp 3 I J where
  toFun A := scaleOp g ∘ₗ A ∘ₗ scaleOp (-g)
  map_add' _ _ := by rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' _ _ := by rw [LinearMap.smul_comp, LinearMap.comp_smul]; rfl

variable (A : FOp 3 I J)

theorem cloak_eq :
    cloak g A = scaleOp g ∘ₗ A ∘ₗ scaleOp (-g) := rfl

theorem cloak_apply (x) :
    cloak g A x = scaleOp g (A (scaleOp (-g) x)) := rfl

theorem cloak_scale (x) :
    cloak g A (scaleOp g x) = scaleOp g (A x) := by
  rw [cloak_apply, scale_cancel_left]

theorem uncloak :
    scaleOp (-g) ∘ₗ cloak g A ∘ₗ scaleOp g = A :=
  LinearMap.ext fun _ => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cloak_scale, scale_cancel_left]

theorem mat_cloak (j i) :
    mat (cloak g A) j i =
      (exp (g (brk (freq j.1)) - g (brk (freq i.1))) : ℂ) * mat A j i := by
  rw [cloak_eq, scaleOp, scaleOp, mat_diagOp_comp, mat_comp_diagOp, sub_eq_add_neg,
      exp_add, Complex.ofReal_mul, Pi.neg_apply, mul_assoc, mul_comm (mat A j i)]

theorem cloak_box {A : FOp 3 I J} {S T} (h : Box S T A) : Box S T (cloak g A) :=
  sandwich_box h _ _

end

attribute [irreducible] cloak

section

variable {T : Set ℝ} {S : Set (Λ 3 × I)} {A : ℝ → FOp 3 I I} (g : ℝ → ℝ)

theorem cloak_fgen (h : FGenOn T S A) : FGenOn T S (fun t => cloak g (A t)) where
  interval := h.interval
  finite := h.finite
  box t := cloak_box g (h.box t)
  cont j i := by
    simp only [mat_cloak]
    exact continuousOn_const.mul (h.cont j i)

theorem cloak_prop (h : FGenOn T S A) {t τ} (ht : t ∈ T) (hs : τ ∈ T) :
    cloak g (prop A t τ) = prop (fun t => cloak g (A t)) t τ := by
  have e := h.prop_intertwine (cloak_fgen g h) (scaleOp g)
    (fun _ _ d i t ht => (d i t ht).const_mul _)
    (fun _ _ _ => (cloak_scale ..).symm) hs ht
  exact LinearMap.ext fun _ => by rw [cloak_apply, e, scale_cancel_right]

end

theorem sob_cost (a d : ℝ) :
    Bd (vsob (a+d)) (vsob d) (scaleOp (I := I) (sobLog a)) 1 := by
  apply bd_diagOp zero_le_one
  intro i
  change brk _ ^ d * _ ≤ 1 * brk _ ^ (a+d)
  rw [Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
      exp_sobLog a (brk_pos _), one_mul, Real.rpow_add (brk_pos _), mul_comm]

theorem sob_cost_inv (a : ℝ) :
    Bd 1 (vsob a) (scaleOp (I := I) (-sobLog a)) 1 := by
  have eq : -sobLog a = sobLog (-a) := funext fun _ => (mul_neg ..).symm
  simpa only [eq, neg_add_cancel, vsob_zero] using sob_cost (I := I) (-a) a

theorem sob_uncloak {a d : ℝ} {A : Hy (FOp 3 I J)} {c : Hy ℝ}
    (h : OBd sharp (vsob d) 1 (cloak (sobLog a) A) c) :
    OBd sharp (vsob (a+d)) (vsob a) A c := by
  simpa only [uncloak, one_mul, mul_one] using
    (RBd.of_ball (.of_forall (sob_cost_inv a))).comp
      (h.comp (.of_ball (.of_forall (sob_cost a d))))

theorem sob_uncloak_zero {a : ℝ} {A : Hy (FOp 3 I J)} {c : Hy ℝ}
    (h : OBd sharp 1 1 (cloak (sobLog a) A) c) :
    OBd sharp (vsob a) (vsob a) A c := by
  simpa only [add_zero] using
    sob_uncloak (a := a) (d := 0) (A := A) (c := c) (by simpa only [vsob_zero])

end CT

/-! ## Tiny matrices in polynomial boxes -/

theorem bd_of_mat_box {A : Op I J} {S : Set I} {T : Set J} {c : ℝ}
    (b : Box S T A) (fs : S.Finite) (ft : T.Finite)
    (h : ∀ j i, ‖mat A j i‖ ≤ c) :
    Bd 1 1 A (T.ncard * (S.ncard * c)) := by
  let _ := fs.fintype
  let _ := ft.fintype
  have total : (∑ _ : T, ∑ _ : S, c) = T.ncard * (S.ncard * c) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ncard_eq_toFinset_card',
      toFinset_card]
  apply Bd.of_unit_ball
  intro x hx
  rw [← (b.out.write x).sum_unit, ← total]
  apply Ball.sum
  intro j _
  apply ((ball_unit 1 _).smul _).mono
  rw [Wt.one_apply, mul_one, b.inp.apply_eq_sum]
  apply norm_sum_le_of_le
  intro i _
  rw [norm_mul]
  have lo := hx.coord i.1
  rw [Wt.one_apply, one_mul] at lo
  exact (mul_le_of_le_one_right (norm_nonneg _) lo).trans (h ..)

theorem rbd_of_mat_small_box
    {H K : Hy Type} [Testable H] [Testable K]
    {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
    {S : [UIdx] → Set H} {T : [UIdx] → Set K}
    {A : [UIdx] → Op H K} {c : Hy ℝ}
    (box : Ev (Box S T A))
    (fs : Ev S.Finite) (ft : Ev T.Finite)
    (cs : S.ncard ≲[b] 1) (ct : T.ncard ≲[b] 1)
    (m : ∀ (j : [UIdx] → K) (i : [UIdx] → H), R ‖mat A j i‖ c) :
    RBd R 1 1 A c := by
  obtain ⟨d, hd, _, unif⟩ := Testable.uniform_mul (R := R)
    (fun ij : H × K => ‖mat A ij.2 ij.1‖) (fun _ => 1) c
    (fun ij => by simpa only [mul_one] using m ij.2 ij.1)
    (.of_forall fun _ => zero_le_one)
  simp only [mul_one] at unif
  exact ⟨_, filter_all _i =>
    bd_of_mat_box ¡box ¡fs ¡ft (c := d) (fun j i => (¡unif) (i, j)),
    GRel.pre (ct.mul_left (cs.mul_left (.refl _))) hd⟩

section Boxes

variable [Freq]

theorem CT.card [Fintype I] : (cap (I := I) N).ncard ≲[poly] 1 := by
  refine Budget.Bound.trans (y := (Fintype.card I : ℝ) * (2 * (3*N^2))^3)
    (.of_le (.of_forall (Nat.cast_nonneg _)) ?_) ?_
  · exact Freq.huge.one_lt.mono fun h =>
      card_fball_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.le))
  · fgrow [Freq.tame]

theorem tinyBox [Fintype I] [Fintype J] {A : Hy (FOp 3 I J)}
    (box : Ev (Box (cap N) (cap N) A))
    (m : ∀ (j : Hy (Λ 3 × J)) (i : Hy (Λ 3 × I)), Tiny ‖mat A j i‖) :
    RBd poly.Little 1 1 A 1 :=
  rbd_of_mat_small_box box (.of_forall (finite_cap _)) (.of_forall (finite_cap _))
    CT.card CT.card (fun j i => (m j i).little)

/-! ## Boxed criterion for keeping bands -/

namespace CT

def AcrossBox (A : Hy (FOp 3 I J)) : Prop :=
  ∀ {S : Hy (Set (Λ 3 × I))} {T : Hy (Set (Λ 3 × J))}, BandsApart S T →
    Ev (Box (cap N) (cap N) (projOp T ∘ₗ A ∘ₗ projOp S))

theorem AcrossBox.box {A : Hy (FOp 3 I J)} (box : Ev (Box (cap N) (cap N) A)) :
    AcrossBox A :=
  fun _ => box.mono fun b => sandwich_box b _ _

theorem apart_disjoint {S T : Hy (Set (Λ 3 × I))} (h : BandsApart S T) :
    Ev (Disjoint S T) := by
  simp only [disjoint_left, ev_forall, ev_imp, ev_const]
  intro i hi gj
  exact (h i hi i gj).1 ⟨.refl _, .refl _⟩

omit [Freq] in
private theorem cut_eq (A : Op I I) {S T : Set I} (h : Disjoint S T) :
    projOp T ∘ₗ A ∘ₗ projOp S = projOp T ∘ₗ (A - 1) ∘ₗ projOp S := by
  classical
  apply LinearMap.ext
  intro x
  funext i
  change projOp T (A (projOp S x)) i = projOp T (A (projOp S x) - projOp S x) i
  rw [projOp_apply, projOp_apply]
  split
  next hi =>
    rw [Pi.sub_apply, supported_projOp S x i (disjoint_left.mp h.symm hi), sub_zero]
  next => rfl

theorem AcrossBox.box_sub {A : Hy (FOp 3 I I)}
    (box : Ev (Box (cap N) (cap N) (A - 1))) :
    AcrossBox A := by
  intro _ _ h
  have g := (AcrossBox.box box) h
  exact filter_all _i => by rw [cut_eq _ ¡(apart_disjoint h)]; exact ¡g

omit [Freq] in
private theorem mat_cut (A : Op I J) (S T j i) :
    let m := mat (projOp T ∘ₗ A ∘ₗ projOp S) j i
    ‖m‖ = 0 ∨ (i ∈ S ∧ j ∈ T ∧ ‖mat A j i‖ = ‖m‖) := by
  simp only [projOp, mat_diagOp_comp, mat_comp_diagOp]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ T
    · exact .inr ⟨hi, hj, by rw [indicator_of_mem hi, indicator_of_mem hj, one_mul, mul_one]⟩
    · exact .inl (by rw [indicator_of_notMem hj, zero_mul, norm_zero])
  · exact .inl (by rw [indicator_of_notMem hi, mul_zero, mul_zero, norm_zero])

variable [Fintype I] [Fintype J] {A : Hy (FOp 3 I J)}

theorem AcrossBox.keeps (box : AcrossBox A)
    (tiny : ∀ (i : Hy (Λ 3 × I)) (j : Hy (Λ 3 × J)),
      BandFar (brk (freq i.1)) (brk (freq j.1)) → Tiny ‖mat A j i‖) :
    KeepsBands A where
  across {S T} h := by
    apply tinyBox (box h)
    intro j i
    rcases ev_or.mp (Ev.of_forall (mat_cut A S T j i)) with z | g
    · exact .of_zero z
    · simp only [ev_and] at g
      exact (tiny i j (h i g.1 j g.2.1)).of_eq g.2.2

end CT

end Boxes

/-!
## Energy mechanism for propagator bounds

To obtain weighted estimates it remains to get an energy inequality at
rate at most κ. Here is an abstract criterion for this: assume given an
energy (`Meter`) for the model evolution at some rate. Then get a path
estimate even after a source perturbation and/or enlarging the rate.
This will be applied also to conjugated propagators and to log
windows, giving full target propagation bounds (including keeping bands).

This mechanism is common to the two main uses of energy, the propagation
estimate of Rf5 and the nonlinear high derivatives in Rf8.2. The energy
only has to vary Lipschitzly, allowing low regularity paths.
-/

namespace Energy

open Filter
open scoped Topology

/-! ### Gronwall on the diagonal

Freeze the index of the energy and differentiate with respect to the path
variable at the frozen time. Assume the derivative is bounded above by
rate times energy; moving the frozen index only costs rate times elapsed
time (relative to energy). Then log energy grows with fencing slope at most
twice the rate, giving a Gronwall bound for the actual diagonal energy.

In use, rate bounds are given at arbitrary hyper times with implicit sharp
constants; we apply the ordinary lemma after extracting uniform constants.
-/

private theorem diagonal {a b D L : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ}
    (der : ∀ t ∈ Icc a b, ∃ d ≤ D, HasDerivWithinAt (f t) d (Icc a b) t)
    (lip : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, |f u u - f t u| ≤ L * |u - t|) :
    f b b ≤ f a a + (D + L) * (b - a) := by
  have cont : ContinuousOn (fun t => f t t) (Icc a b) := by
    intro t ht
    obtain ⟨_, _, d⟩ := der _ ht
    apply d.continuousWithinAt.tendsto.congr_dist
    have h : Tendsto (fun u => L * |u - t|) (𝓝[Icc a b] t) (𝓝 0) := by
      have id' : Tendsto id (𝓝[Icc a b] t) (𝓝 t) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (id'.sub_const t).abs.const_mul L
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [dist_comm, Real.dist_eq]
    exact lip t ht u hu

  refine image_le_of_liminf_slope_right_le_deriv_boundary cont
    (B := fun t => f a a + (D + L) * (t - a)) (B' := fun _ => D + L)
    (by simp) (by fun_prop) ?_ ?_ (right_mem_Icc.mpr hab)
  · intro t _
    have d := (((hasDerivAt_id' t).sub_const a).const_mul (D + L)).const_add (f a a)
    simpa only [mul_one] using d.hasDerivWithinAt
  · intro t ht r hr
    obtain ⟨d, hd, h⟩ := der _ (Ico_subset_Icc_self ht)
    have right : Icc a b ∈ 𝓝[>] t :=
      mem_of_superset (Ioc_mem_nhdsGT ht.2) (fun _ hz => ⟨ht.1.trans hz.1.le, hz.2⟩)
    have tend := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).mp
      (h.mono_of_mem_nhdsWithin right)
    apply Eventually.frequently
    filter_upwards [right, self_mem_nhdsWithin,
      tend.eventually_lt_const (show d < r - L from hd.trans_lt (lt_sub_iff_add_lt.mpr hr))]
      with u hu htu hs
    have p := sub_pos.mpr (mem_Ioi.mp htu)
    rw [slope_def_field, div_lt_iff₀ p] at hs ⊢
    have e := (abs_le.mp (lip t (Ico_subset_Icc_self ht) u hu)).2
    rw [abs_of_pos p] at e
    linarith only [e, hs]

private theorem log_diag {a b D L : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ} {d : ℝ → ℝ}
    (pos : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, 0 < f t u)
    (der : ∀ t ∈ Icc a b, HasDerivWithinAt (f t) (d t) (Icc a b) t)
    (bound : ∀ t ∈ Icc a b, d t ≤ D * f t t)
    (lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
      |f t u - f s u| ≤ L * |t - s| * f s u) :
    f b b ≤ f a a * exp ((D + L) * (b-a)) := by
  have h {s t u} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
      log (f t u) - log (f s u) ≤ L * |t-s| := by
    have ps := pos _ hs _ hu
    have pt := pos _ ht _ hu
    rw [← log_div pt.ne' ps.ne']
    refine (log_le_sub_one_of_pos (div_pos pt ps)).trans ?_
    rw [div_sub_one ps.ne', div_le_iff₀ ps]
    exact (le_abs_self _).trans (lip s hs t ht u hu)
  rw [← exp_log (pos a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩),
      ← exp_log (pos b ⟨hab, le_rfl⟩ b ⟨hab, le_rfl⟩), ← exp_add, exp_le_exp]
  apply diagonal hab (f := fun t u => log (f t u))
  · intro t ht
    have p := pos _ ht _ ht
    exact ⟨_, (div_le_iff₀ p).mpr (bound _ ht), (der _ ht).log p.ne'⟩
  · intro t ht u hu
    refine abs_sub_le_iff.mpr ⟨h ht hu hu, ?_⟩
    rw [abs_sub_comm]
    exact h hu ht hu

/-- Growth at the prescribed rate is affordable in this budget. -/
structure Accepts (b : Budget) (k : Hy ℝ) : Prop where
  enlarge : sharp ≤ b
  growth {x : Hy ℝ} : x ≲[sharp] k → exp x ≲[b] 1

theorem accepts_one : Accepts sharp 1 := ⟨le_rfl, sharp_exp⟩

variable {k : Hy ℝ} {b : Budget}

theorem Accepts.bound (h : Accepts b k) : k ≲[b] 1 := by
  have a := h.growth (Budget.Bound.refl _).abs
  have g : |k| ≲[b] exp |k| :=
    .of_le (.of_forall (abs_nonneg _)) (.of_forall (by intro; exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  ugrow [g.trans a]

theorem accepts_sub [Freq] [Later] (slow : k ≺[sharp] log N) : Accepts subpow k where
  enlarge := sharp_le
  growth {x} h := by
    apply bound_subpow_iff.mpr
    intro n
    have hn : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hn' : Ev (x ≤ log N * ((n : ℝ) + 1)⁻¹) := by
      ugrow [h, slow, Freq.huge.log.pos, hn]
    exact filter_all _i => by
      rw [abs_one, mul_one, abs_of_pos (exp_pos _), rpow_def_of_pos ¡Freq.huge.pos,
        exp_le_exp]
      exact ¡hn'

private theorem grow {s t : Hy ℝ} (hst : Ev (s ≤ t)) (span : t-s ≲[sharp] 1)
    (h : Accepts b k) {f : Hy (ℝ → ℝ → ℝ)} {d : Hy (ℝ → ℝ)}
    (pos : Ev (∀ r ∈ Icc s t, ∀ u ∈ Icc s t, 0 < f r u))
    (der : Ev (∀ r ∈ Icc s t, HasDerivWithinAt (f r) (d r) (Icc s t) r))
    (bound : ∀ r : Hy ℝ, Ev (r ∈ Icc s t) → (d r)⁺ ≲[sharp] k * f r r)
    (lip : ∀ r v u : Hy ℝ, Ev (r ∈ Icc s t) → Ev (v ∈ Icc s t) → Ev (u ∈ Icc s t) →
      f v u - f r u ≲[sharp] k * (v-r) * f r u) :
    f t t ≲[b] f s s := by
  obtain ⟨D, hD, _, dD⟩ :=
    GRel.uniform _ (fun r => (d r)⁺) (fun r => k * f r r) bound
  obtain ⟨L, hL, _, dL⟩ := GRel.uniform
    (fun x : ℝ × ℝ × ℝ => x.1 ∈ Icc s t ∧ x.2.1 ∈ Icc s t ∧ x.2.2 ∈ Icc s t)
    (fun x => f x.2.1 x.2.2 - f x.1 x.2.2)
    (fun x => k * (x.2.1 - x.1) * f x.1 x.2.2)
    (fun x hx => lip _ _ _ (ev_and.mp hx).1 (ev_and.mp (ev_and.mp hx).2).1
      (ev_and.mp (ev_and.mp hx).2).2)
  have nonneg : Ev (0 ≤ f t t) :=
    filter_all _i => ((¡pos) _ ⟨¡hst, le_rfl⟩ _ ⟨¡hst, le_rfl⟩).le
  have rate : (D * |k| + L * |k|) * (t-s) ≲[sharp] k :=
    ((hD.mul_left (.abs (.refl _))).add (hL.mul_left (.abs (.refl _)))).mul_right span
  refine Budget.Bound.trans (.of_le nonneg ?_) ((Budget.Bound.refl _).mul_right (h.growth rate))
  exact filter_all _i => by
    apply log_diag ¡hst ¡pos ¡der
    · intro r hr
      have e := (¡dD) r hr
      rw [abs_mul, abs_of_pos ((¡pos) _ hr _ hr), ← mul_assoc] at e
      exact (le_posPart _).trans ((le_abs_self _).trans e)
    · intro r hr v hv u hu
      simpa only [abs_mul, abs_of_pos ((¡pos) _ hr _ hu), mul_assoc] using
        (¡dL) (r, v, u) ⟨hr, hv, hu⟩

/-! ### Quadratic energy -/

def SymOn (S : Set I) (E : Op I I) : Prop :=
  ∀ x y, Supported S x → Supported S y → (pair x (E y)).re = (pair y (E x)).re

private def F (E : Op I I) (x : Arr I) : ℝ :=
  1 + (pair x (E x)).re

private def D (E : Op I I) (x y : Arr I) : ℝ :=
  2 * (pair x (E y)).re

open scoped ComplexConjugate

section

variable {S : Set I} {T : Set ℝ} {x x' : Traj I}
variable (sf : S.Finite) (h : PathDerivOn T x x')
  (supp : ∀ r ∈ T, Supported S (x r) ∧ Supported S (x' r))
include sf h supp

theorem op_deriv (E : Op I I) :
    PathDerivOn T (fun r => E (x r)) (fun r => E (x' r)) := by
  let B := E ∘ₗ projOp S
  let _ := sf.fintype
  intro j t ht
  have eq {z} (hz : Supported S z) :
      E z j = ∑ i : S, mat B j i * z i := by
    have hb : InSupp S B := inSupp_projOp.comp _
    simpa only [B, LinearMap.comp_apply, hz.proj] using hb.apply_eq_sum z j
  change HasDerivWithinAt (fun r => E (x r) j) (E (x' t) j) _ _
  rw [eq (supp t ht).2]
  exact HasDerivWithinAt.congr
    (.fun_sum fun i _ => (h i t ht).const_mul _)
    (fun r hr => eq (supp r hr).1) (eq (supp t ht).1)

private theorem pair_deriv {t} (ht : t ∈ T) {y y' : Traj I}
    (g : PathDerivOn T y y') :
    HasDerivWithinAt (fun r => pair (x r) (y r))
      (pair (x' t) (y t) + pair (x t) (y' t)) T t := by
  have eq {z} (hz : Supported S z) (w : Arr I) :
      pair z w = ∑ i ∈ sf.toFinset, conj (z i) * w i := by
    rw [← pair_projOp_sum, ← pair_projOp, sf.coe_toFinset, hz.proj]
  rw [eq (supp t ht).2, eq (supp t ht).1, ← Finset.sum_add_distrib]
  refine (HasDerivWithinAt.fun_sum fun i _ =>
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t (h i t ht)).mul
      (g i t ht)).congr (fun r hr => eq (supp r hr).1 _) (eq (supp t ht).1 _)

private theorem F_deriv {t} (ht : t ∈ T) {E} (sym : SymOn S E) :
    HasDerivWithinAt (fun r => F E (x r)) (D E (x t) (x' t)) T t := by
  have m := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ (pair_deriv sf h supp ht
    (op_deriv sf h supp E))
  rw [Complex.reCLM_apply, Complex.add_re, sym _ _ (supp t ht).2 (supp t ht).1, ← two_mul] at m
  exact m.const_add 1

end

/-- Energy certificate for a model generator. On the relevant box, the
quadratic form of E is nonnegative, coercive and makes A dissipative
modulo an error of order the rate L. -/
structure Meter
    (S : Hy (Set I)) (T L : Hy ℝ)
    (A E : Hy (ℝ → Op I I)) : Prop where
  finite : Ev S.Finite
  sym : Ev (∀ t ∈ Icc 0 T, SymOn S (E t))
  nn : Ev (∀ t ∈ Icc 0 T, ∀ x, Supported S x → 0 ≤ (pair x (E t x)).re)
  bound {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → OBd sharp 1 1 (E t) 1
  lip {s t : Hy ℝ} : Ev (s ∈ Icc 0 T) → Ev (t ∈ Icc 0 T) →
    OBd sharp 1 1 (E t - E s) (L * (t - s))
  coercive {t : Hy ℝ} {x : Hy (Arr I)} : Ev (t ∈ Icc 0 T) → Ev (Supported S x) →
    wnorm 1 x ^ 2 ≲[sharp] (pair x (E t x)).re
  sign {t : Hy ℝ} {x : Hy (Arr I)} : Ev (t ∈ Icc 0 T) → Ev (Supported S x) →
    (pair x (E t (A t x))).re⁺ ≲[sharp] L * wnorm 1 x ^ 2

namespace Meter

variable {S : Hy (Set I)} {T L : Hy ℝ} {A E : Hy (ℝ → Op I I)}
variable {x y : Hy (Arr I)} {s t : Hy ℝ}

private theorem pair_re (hx : OBall sharp 1 x s) (hy : OBall sharp 1 y t) :
    (pair x y).re ≲[sharp] s * t := by
  obtain ⟨_, a, a'⟩ := hx
  obtain ⟨_, b', b''⟩ := hy
  refine Budget.Bound.trans (.of_abs_le ?_) (a'.mul b'')
  exact filter_all _i =>
    ((Complex.abs_re_le_norm _).trans ((¡a).pair_le_one ¡b')).trans (le_abs_self _)

variable (m : Meter S T L A E)
include m

private theorem self (hx : Ev (Supported S x)) :
    OBall sharp 1 x (wnorm 1 x) :=
  .of_ball (filter_all _i => (((¡hx).finSupp ¡(m.finite)).fits 1).self)

private theorem control (ht : Ev (t ∈ Icc 0 T)) (hx : Ev (Supported S x)) :
    wnorm 1 x ^ 2 ≲[sharp] F (E t) x ∧ 1 ≲[sharp] F (E t) x := by
  have e : Ev (0 ≤ (pair x (E t x)).re) := filter_all _i => (¡(m.nn)) _ ¡ht _ ¡hx
  unfold F
  ugrow [e, m.coercive ht hx]

private theorem upper (ht : Ev (t ∈ Icc 0 T)) (hb : sharp ≤ b) (hx : OBall b 1 x 1)
    (supp : Ev (Supported S x)) :
    F (E t) x ≲[b] 1 := by
  have p := pair_re (m.self supp) ((m.bound ht).ap (m.self supp))
  unfold F
  ugrow [p.mono hb, show wnorm 1 x ≲[b] 1 from hx.norm]

private theorem F_lip (hs : Ev (s ∈ Icc 0 T)) (ht : Ev (t ∈ Icc 0 T))
    (hx : Ev (Supported S x)) (hk : L ≲[sharp] k) :
    F (E t) x - F (E s) x ≲[sharp] k * (t-s) * F (E s) x := by
  have p := pair_re (m.self hx) ((m.lip hs ht).ap (m.self hx))
  have e : Ev (F (E t) x - F (E s) x = (pair x ((E t - E s) x)).re) :=
    .of_forall (by intro; rw [F, F, add_sub_add_left_eq_sub, LinearMap.sub_apply,
        pair_sub_right, Complex.sub_re])
  refine (Budget.Bound.of_ev_eq e).trans (p.trans ?_)
  ugrow [(m.control hs hx).1, hk]

omit m in
private theorem pos_transfer {x y z : Hy ℝ}
    (hx : x⁺ ≲[sharp] z) (hy : y - x ≲[sharp] z) :
    (2*y)⁺ ≲[sharp] z := by
  by_cases h : Ev (0 ≤ 2*y)
  · have e : Ev ((2*y)⁺ = 2*y) := h.mono fun h => max_eq_left h
    have p : Ev (x ≤ x⁺) := .of_forall (le_posPart _)
    ugrow [e, p, hx, hy, h]
  · have e : Ev ((2*y)⁺ = 0) :=
      (ev_not.mpr h).mono fun h => max_eq_right (le_of_not_ge h)
    ugrow [e]

private theorem D_bound (ht : Ev (t ∈ Icc 0 T)) (hx : Ev (Supported S x))
    (hk : L ≲[sharp] k)
    (src : OBall sharp 1 (y - A t x) (k * (1 + wnorm 1 x))) :
    (D (E t) x y)⁺ ≲[sharp] k * F (E t) x := by
  obtain ⟨v, o⟩ := m.control ht hx
  refine pos_transfer ((m.sign ht hx).trans (hk.mul v)) ?_
  have p := pair_re (m.self hx) ((m.bound ht).ap src)
  simp only [map_sub, pair_sub_right, Complex.sub_re, one_mul] at p
  refine p.trans ?_
  ugrow [v, o]

/-- Energy estimate on one path, from time s to t. The source is measured
relative to the instantaneous size of the path (plus one). -/
theorem path (hT : Ev (T ≤ 1))
    (ht : Ev (t ∈ Icc 0 T)) (hs : Ev (s ∈ Icc 0 t))
    (fee : Accepts b k) (hk : L ≲[sharp] k)
    {x x' : Hy (Traj I)} (der : Ev (PathDerivOn (Icc 0 T) x x'))
    (supp : Ev (∀ r ∈ Icc 0 T, Supported S (x r) ∧ Supported S (x' r)))
    (init : OBall b 1 (x s) 1)
    (src : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 T) → Ev (s ≤ r) →
      OBall sharp 1 (x' r - A r (x r)) (k * (1 + wnorm 1 (x r)))) :
    OBall b 1 (x t) 1 := by
  let f : Hy (ℝ → ℝ → ℝ) := fun r u => F (E r) (x u)
  let d : Hy (ℝ → ℝ) := fun r => D (E r) (x r) (x' r)
  have st := hs.mono fun g => g.2
  have sub : Ev (Icc s t ⊆ Icc 0 T) :=
    filter_all _i => Icc_subset_Icc (¡hs).1 (¡ht).2
  have span : t-s ≲[sharp] 1 := .of_le (st.mono fun g => sub_nonneg.mpr g)
    (filter_all _i => (sub_le_self _ (¡hs).1).trans ((¡ht).2.trans ¡hT))
  have step {r : Hy ℝ} (hr : Ev (r ∈ Icc s t)) : Ev (r ∈ Icc 0 T) :=
    filter_all _i => (¡sub) ¡hr
  have keep {r : Hy ℝ} (hr : Ev (r ∈ Icc 0 T)) : Ev (Supported S (x r)) :=
    filter_all _i => ((¡supp) _ ¡hr).1
  have cost : f t t ≲[b] f s s := by
    apply grow st span fee (d := d)
    · exact filter_all _i => fun _ hr _ hu => add_pos_of_pos_of_nonneg zero_lt_one
        ((¡(m.nn)) _ ((¡sub) hr) _ ((¡supp) _ ((¡sub) hu)).1)
    · exact filter_all _i => fun _ hr =>
        (F_deriv ¡(m.finite) ¡der ¡supp ((¡sub) hr) ((¡(m.sym)) _ ((¡sub) hr))).mono ¡sub
    · intro _ hr
      exact m.D_bound (step hr) (keep (step hr)) hk (src _ (step hr) (hr.mono fun g => g.1))
    · intro _ _ _ hr hv hu
      exact m.F_lip (step hr) (step hv) (keep (step hu)) hk
  have sh := step (r := s) (st.mono fun g => ⟨le_rfl, g⟩)
  have v := ((m.control ht (keep ht)).1.mono fee.enlarge).trans
    (cost.trans (m.upper sh fee.enlarge init (keep sh)))
  exact ((m.self (keep ht)).mono fee.enlarge).trans (by ugrow [v])

/-- Propagator estimate if the actual generator is a bounded perturbation
of the model generator. -/
theorem propagate (hT : Ev (T ≤ 1))
    (ht : Ev (t ∈ Icc 0 T)) (hs : Ev (s ∈ Icc 0 t))
    (fee : Accepts b k) (hk : L ≲[sharp] k)
    {G : Hy (ℝ → Op I I)} (gen : Ev (FGenOn (Icc 0 T) S G))
    (err : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 T) → OBd sharp 1 1 (G r - A r) k) :
    OBd b 1 1 (prop G t s) 1 := by
  have sh : Ev (s ∈ Icc 0 T) :=
    filter_all _i => ⟨(¡hs).1, (¡hs).2.trans (¡ht).2⟩
  apply RBd.of_unit_ball
  intro v hv
  have ini : OBall b 1 (projOp S v) 1 := .of_ball (filter_all _i => (¡hv).proj _)
  let x : Hy (Traj I) := fun r => prop G r s (projOp S v)
  have keep : Ev (∀ r ∈ Icc 0 T, Supported S (x r)) :=
    filter_all _i => fun r hr => (¡gen).prop_supported ¡sh hr (supported_projOp _ _)
  have fin : OBall b 1 (x t) 1 := by
    apply m.path hT ht hs fee hk (x := x) (x' := fun r => G r (x r))
    · exact filter_all _i => (¡gen).prop_deriv ¡sh _
    · exact filter_all _i => fun r hr => ⟨(¡keep) _ hr, ((¡gen).box hr).out.write _⟩
    · simpa only [x, prop_self, LinearMap.id_apply]
    · intro r hr _
      have lo : Ev (0 ≤ wnorm 1 (x r)) := .of_forall (wnorm_nonneg ..)
      apply (err r hr).ap
      exact (m.self (x := x r) (filter_all _i => (¡keep) _ ¡hr)).trans (by ugrow [lo])
  exact ((fin.sub ini).add (.of_ball hv)).congr (filter_all _i =>
    eq_sub_iff_add_eq.mp ((¡gen).prop_sub_reads ¡sh ¡ht |>.proj v))

end Meter

end Energy

/-! ## Elliptic combination for the nonlinear energy estimate

It suffices to commute pure derivatives in the three coordinate
directions through the equation, up to controlled errors. Combine
these derivatives (of order divisible by four) into one elliptic
operator at the given frequency scale. Thus apply energy to a single
path, this operator applied to the solution.
-/

namespace Energy

/-- Pure spatial derivative operator in direction i. -/
def dx (i : Fin 3) (n : ℕ) : FOp 3 I I :=
  vdiffsOp (List.replicate n i)

/-- Rf8 top energy certificate including a commuted equation estimate. -/
structure TopMeter (P : Hy ℝ)
    (S : Hy (Set (Λ 3 × I))) (T L : Hy ℝ) (A E : Hy (ℝ → FOp 3 I I))
    (u v : Hy (ℝ → FSeq 3 I)) : Prop
    extends Meter S T L A E where
  one : Ev (1 ≤ P)
  order {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → OBd sharp (vsob 1) 1 (A t) L
  commuted {t X : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) (hX : Ev (1 ≤ X))
      (i : Fin 3) (n : ℕ)
      (hu : ∀ m ≤ n, OBall sharp (vsob m) (u t) (P ^ m * X)) :
      OBall sharp 1 (dx i n (v t) - A t (dx i n (u t))) (P ^ n * (L * X))

theorem dx_zero (i : Fin 3) : dx (I := I) i 0 = LinearMap.id := vdiffsOp_nil

theorem bd_dx (i : Fin 3) (n : ℕ) (a : ℝ) :
    Bd (vsob (a+n)) (vsob a) (dx (I := I) i n) 1 := by
  simpa only [List.length_replicate, dx] using bd_vdiffsOp_sob (I := I) a (List.replicate n i)

namespace TopMeter

private def ep (p : ℝ) (j : ℕ) (z : Fin 3 → ℝ) : ℝ :=
  1 + (p ^ (4*j))⁻¹ * ∑ i, |z i| ^ (4*j)

private def elliptic (p : ℝ) (j : ℕ) : FOp 3 I I :=
  diagOp fun k => ↑(ep p j (freq k.1))

private theorem ell_eq (p j) (x : FSeq 3 I) :
    elliptic p j x = x + (((p ^ (4*j))⁻¹ : ℝ) : ℂ) • ∑ i, dx i (4*j) x := by
  funext k
  have ev : Even (4*j) := ⟨2*j, by omega⟩
  simp only [elliptic, diagOp_apply, ep, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_sum, ev.pow_abs, Complex.ofReal_pow,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, dx, vdiffsOp_apply,
    diffWord, List.map_replicate, List.prod_replicate, mul_pow, smul_eq_mul]
  rw [add_mul, one_mul, mul_assoc, Finset.sum_mul]
  simp only [pow_mul, Complex.I_pow_four, one_pow, one_mul]

private theorem ep_bound {p : ℝ} (hp : 1 ≤ p) {j m : ℕ} (hm : m ≤ 4*j) (z : Fin 3 → ℝ) :
    brk z ^ m ≤ (4*p) ^ m * ep p j z := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |z i|) Finset.univ_nonempty
  have small : ‖z‖ ≤ |z i| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun k => hi k (Finset.mem_univ _))
  have upper := brk_le z
  rw [Fintype.card_fin, Nat.cast_ofNat] at upper
  let M := max 1 (|z i| / p)
  have one : 1 ≤ M := le_max_left ..
  have p0 := zero_lt_one.trans_le hp
  have big : brk z ≤ (4*p)*M := by
    rw [mul_assoc]
    have lo := one_le_mul_of_one_le_of_one_le hp one
    have dom : |z i| ≤ p*M := (div_le_iff₀' p0).mp (le_max_right ..)
    linarith only [upper, lo, dom, small]
  refine (pow_le_pow_left₀ (brk_pos _).le big m).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ one hm).trans ?_) (by positivity)
  have nn (i) : 0 ≤ |z i| ^ (4*j) := by positivity
  unfold M ep
  rcases max_choice 1 (|z i|/p) with h | h
  · rw [h, one_pow]; exact le_add_of_nonneg_right (by positivity)
  · rw [h, div_pow, div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ => nn k) (Finset.mem_univ i))
      (by positivity)).trans (le_add_of_nonneg_left zero_le_one)

variable {P : Hy ℝ} {b : Budget} {x : Hy (FSeq 3 I)} {X : Hy ℝ} {j : ℕ}

private theorem lower (hP : Ev (1 ≤ P)) (h : OBall b 1 (elliptic P j x) X) (m : ℕ) (hm : m ≤ 4*j) :
    OBall b (vsob m) x (P ^ m * X) := by
  obtain ⟨r, hr, c⟩ := h
  refine ⟨(4*P)^m * r, ?_, ?_⟩
  · exact filter_all _i => by
      have hp := ¡hP
      have h0 : 0 ≤ (4*P)^m :=
        pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hp)) _
      refine (¡hr).dom_mul h0 (fun i => ?_)
      beta_reduce
      rw [vsob_apply, sob_nat, Wt.one_apply, one_mul, elliptic, diagOp_apply, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((ep_bound hp hm _).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) h0)) (norm_nonneg _)
  · simp only [mul_pow]
    exact ((Budget.Bound.const _).mul_left (.refl _)).mul c

private theorem join {w : Wt (Λ 3 × I)} {y : Hy (Fin 3 → FSeq 3 I)} (n : ℕ)
    (low : OBall b w x X) (high : ∀ i : Fin 3, OBall b w (y i) (P ^ n * X)) :
    OBall b w (x + (((P^n)⁻¹ : ℝ) : ℂ) • ∑ i, y i) X := by
  refine low.add (((RBall.sum (fun i _ => high i)).smul (.refl _)).trans ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs]
  ugrow []

private theorem upper (h : ∀ m : ℕ, OBall b (vsob m) x (P^m))
    (j d : ℕ) :
    OBall b (vsob d) (elliptic P j x) (P ^ d) := by
  simp only [ell_eq]
  apply join _ (h d)
  intro i
  have c := h (d + 4*j)
  rw [Nat.cast_add] at c
  refine ((RBd.of_ball (.of_forall (bd_dx i _ _))).ap c).trans (.of_ev_eq ?_)
  exact .of_forall (by intro; rw [one_mul, pow_add, mul_comm])

variable {S : Hy (Set (Λ 3 × I))} {T L : Hy ℝ} {A E : Hy (ℝ → FOp 3 I I)}
  {u v : Hy (ℝ → FSeq 3 I)} {t : Hy ℝ}
variable (h : TopMeter P S T L A E u v)
include h

private theorem residual (ht : Ev (t ∈ Icc 0 T)) (supp : Ev (Supported S (u t))) (j : ℕ) :
    OBall sharp 1 (elliptic P j (v t) - A t (elliptic P j (u t)))
      (L * (1 + wnorm 1 (elliptic P j (u t)))) := by
  let Z : Hy ℝ := 1 + wnorm 1 (elliptic P j (u t))
  have hZ : Ev (1 ≤ Z) := .of_forall (le_add_of_nonneg_right (wnorm_nonneg ..))
  have base : OBall sharp 1 (elliptic P j (u t)) Z := by
    refine (h.toMeter.self (filter_all _i => (¡supp).diag _)).trans
      (.of_le (.of_forall (wnorm_nonneg ..)) (.of_forall (le_add_of_nonneg_left zero_le_one)))
  have high i := h.commuted ht hZ i (4*j) (lower h.one base)
  have low : OBall sharp 1 (v t - A t (u t)) (L * Z) := by
    simpa only [pow_zero, one_mul, dx_zero, LinearMap.id_apply] using
      h.commuted ht hZ 0 0 (fun m hm => lower h.one base m (hm.trans (Nat.zero_le _)))
  exact (join _ low high).congr (Ev.of_forall (by
    intro
    rw [ell_eq, ell_eq, map_add, map_smul, map_sum, Finset.sum_sub_distrib,
      smul_sub, add_sub_add_comm]))

theorem propagate (fee : Accepts b L) (hT : Ev (T ≤ 1))
    (der : Ev (PathDerivOn (Icc 0 T) u v))
    (supp : Ev (∀ r ∈ Icc 0 T, Supported S (u r) ∧ Supported S (v r)))
    (init : ∀ j : ℕ, OBall b (vsob j) (u 0) (P ^ j))
    (ht : Ev (t ∈ Icc 0 T)) (j : ℕ) :
    OBall b (vsob j) (u t) (P ^ j) ∧
    OBall b (vsob j) (v t) (P ^ (j+1)) := by
  -- Estimate each combined path by energy.
  have cost (m : ℕ) : OBall b 1 (elliptic P m (u t)) 1 := by
    have start : Ev (0 ∈ Icc 0 t) := ht.mono fun g => ⟨le_rfl, g.1⟩
    apply h.toMeter.path hT ht start fee (.refl _)
      (x := fun r => elliptic P m (u r)) (x' := fun r => elliptic P m (v r))
    · exact filter_all _i => fun i r hr => ((¡der) i r hr).const_mul _
    · exact filter_all _i => fun r hr =>
        ⟨((¡supp) r hr).1.diag _, ((¡supp) r hr).2.diag _⟩
    · simpa only [pow_zero, Nat.cast_zero, vsob_zero] using upper init m 0
    · exact fun r hr _ => h.residual hr (filter_all _i => ((¡supp) _ ¡hr).1) m
  have all (m : ℕ) : OBall b (vsob m) (u t) (P ^ m) := by
    simpa only [mul_one] using lower h.one (cost m) m (by omega)

  -- Substitute the resulting control of high derivatives into
  -- the residual estimate; pay for the principal term one order up.
  have hi : OBall b (vsob 1) (elliptic P j (u t)) P := by
    simpa only [Nat.cast_one, pow_one] using upper all j 1
  have gain : OBall b 1 (elliptic P j (v t)) P := by
    have model : OBall b 1 (A t (elliptic P j (u t))) P := by
      simpa only [one_mul] using (((h.order ht).mono fee.enlarge).trans fee.bound).ap hi
    have hl := fee.bound
    have large : 1 ≲[b] P := .of_le (.of_forall zero_le_one) h.one
    have c := h.residual ht (filter_all _i => ((¡supp) _ ¡ht).1) j
    simpa only [sub_add_cancel] using
      ((c.mono fee.enlarge).trans
        (hl.mul_left (((Budget.Bound.refl _).add (cost j).norm).trans large))).add
        model
  simp only [pow_succ]
  exact ⟨all j, lower h.one gain j (by omega)⟩

end TopMeter
end Energy

end

/-! ## For insertion estimates -/

namespace Energy

open Micro Ultra Set Real CT
open scoped FastInstances

variable {I : Type} {X : Indices}

local notation "N" => Freq.N
local notation "R" => radius Freq.N

def kb (i : Port I) : ℝ := brk (freq i.1)

/-! ## Scales -/

section
variable [Freq]

theorem big : Ev (1 ≤ N) := Freq.huge.one_lt.mono (fun h => h.le)

theorem mu_one (f : Flavor) : Ev (1 ≤ f.mu N) := big.mono fun h => f.mu_one h
theorem nu_one (f : Flavor) : Ev (1 ≤ f.nu N) := big.mono fun h => f.nu_one h

theorem mu_nu (f : Flavor) : f.mu N ≺ₛ f.nu N := by
  cases f <;> simp only [Flavor.mu, Flavor.nu] <;> ugrow [Freq.large, Freq.huge.pos]

theorem nu_freq (f : Flavor) : f.nu N ≺ₛ N := by
  cases f <;> simp only [Flavor.nu] <;> ugrow [Freq.large, Freq.huge.pos]

theorem radius_small [Later] : R/N ≺[sharp] 1 := by
  ugrow [radius_soft.1, Freq.large, sharp_le]

theorem mu_small [Later] (f : Flavor) : f.mu N * (R/N) ≺[sharp] 1 := by
  ugrow [radius_soft.1, mu_nu f, nu_freq f, sharp_le]

end

section

variable (s : Sys I X) (n : ℝ) (f : Flavor) (t : ℝ)

def gatedQ : FSeq 3 I →ₗ[ℂ] FOp 3 I I :=
  LinearMap.lcomp ℂ _ (gate f n) ∘ₗ s.q n t

def gatedC : FSeq 3 I →ₗ[ℂ] FSeq 3 I →ₗ[ℂ] FOp 3 I I :=
  (s.c n t).compr₂ (LinearMap.lcomp ℂ _ (gate f n))

theorem ins_eq (v : FSeq 3 I) :
    s.ins n f t v =
      (2:ℂ) • gatedQ s n f t (low f n v) +
      (3:ℂ) • gatedC s n f t (low f n v) (low f n v) := by
  rw [Sys.ins, Sys.pot]
  rfl

end

/-! ## Summing at low ports -/

/-- Low inputs supported through frequency 3m. -/
structure Thin (m : Hy ℝ) (x : Hy (FSeq 3 I)) (r : Hy ℝ) : Prop where
  supp : Ev (Supported (fball (3*m)) x)
  sob : OBall sharp (vsob 0.5025) x r

namespace Thin

variable {m : Hy ℝ} {x : Hy (FSeq 3 I)} {r : Hy ℝ}

theorem of_low [Freq] (f : Flavor) (hx : OBall sharp (vsob 0.5025) x r) :
    Thin (f.mu N) (low f N x) r where
  supp := filter_all _i => supported_low f ¡big _
  sob := (RBd.of_ball (.of_forall (low_bd ..))).ap₁ hx

theorem of_input [Freq] (f : Flavor) (hx : InsInput x) :
    Thin (f.mu N) (low f N x) (R/N) := by
  apply of_low
  apply RBall.wmono hx
  intro k
  exact .of_le (.of_forall ((vsob _).nonneg k))
    (.of_forall (vsob_mono (by norm_num : (0.5025:ℝ) ≤ 0.505) k))

variable [Fintype I]

def indices (m : ℝ) : Finset (Port I) :=
  (finite_fball (3 * m)).toFinset

theorem mem {k : Port I} {m : ℝ} : k ∈ indices m ↔ kb k ≤ 3*m :=
  Finite.mem_toFinset _

theorem span {x : FSeq 3 I} {m : ℝ} (hx : Supported (fball (3*m)) x) :
    ∑ k ∈ indices m, x k • unit k = x := by
  rw [sum_unit, indices, Finite.coe_toFinset, hx.proj]

theorem basis (hx : Thin m x r) :
    Ev (∑ k ∈ indices m, x k • unit k = x) :=
  hx.supp.mono fun h => span h

theorem dual_fits : Fits (vsob 0.5025)⁻¹ (fun k : Port I => ((kb k)⁻¹ : ℝ)) := by
  obtain ⟨c,hc⟩ := fits_one_vsob (I := I)
    (by norm_num : ((3:ℕ):ℝ)/2 < 0.5025+1)
  rw [vsob_add, mul_inv] at hc
  have h := ball_weightOp_iff.mpr hc
  refine ⟨c, ?_⟩
  convert h using 1
  funext k
  change _ = (↑((kb k ^ (1:ℝ))⁻¹) : ℂ) * 1
  rw [rpow_one, mul_one]

end Thin

theorem band {A : Hy (FOp 3 I I)} {c : Hy ℝ}
    (h : OBd sharp (vsob 1) 1 A c) (p : Hy ℝ) :
    OBd sharp 1 1 (A ∘ₗ projOp (fball p)) (c * p) := by
  apply h.comp
  refine ⟨|p|, .of_forall ?_, .abs (.refl _)⟩
  intro
  change Bd 1 (vsob 1) (projOp (fball (I := I) p)) |p|
  by_cases hp : 0 ≤ p
  · simpa only [abs_of_nonneg hp, vsob_zero, zero_add] using
      fball_raises (I := I) hp (0:ℝ)
  · have e : fball (I := I) p = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ g => hp ((brk_nonneg _).trans g)
    have z : projOp (∅ : Set (Λ 3 × I)) = 0 :=
      LinearMap.ext fun x => funext fun i => supported_projOp ∅ x i (notMem_empty _)
    rw [e, z]
    exact Bd.zero_of_nonneg (abs_nonneg _)

end Energy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
