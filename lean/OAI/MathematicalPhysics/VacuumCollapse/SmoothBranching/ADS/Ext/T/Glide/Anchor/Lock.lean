module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Anchor.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ModelAPI

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Finite anchoring of plane tests

This file proves the finite plane tests (`Anchor.Theory`).
Given the plane laws and bounds in K, the jets have a real limit
through order six. This is proved simply by passing the mean value
theorem to the limit on each consecutive pair.

We include the width and drift primitives themselves in the convergence
argument, with limitedness bounds by their first derivatives. Thus, for
example, we can follow a half circuit in the shadow.

1. `capture`: the plane profile has a standard part model, still
   with bounds (`Edition`).
2. `sampling`: finite samples of real models can ensure any property
   stable along nets converging through order six.
3. Study the torque test through both limits.
4. `lock`: choose finite samples to anchor nearby planes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Anchor

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Filter Set
open scoped Topology

open scoped ZoomCalc.Fast

/-- Mean value property, closed under passing to the limit. -/
def Chord (f g : ℝ → ℝ) : Prop :=
  ∀ a b, ∃ c ∈ uIcc a b, f b - f a = g c * (b-a)

theorem Chord.der {f g} (h : Chord f g) (cg : Continuous g) (a : ℝ) :
    HasDerivAt f (g a) a := by
  choose c hc ec using h a
  have tc : Tendsto c (𝓝 a) (𝓝 a) :=
    (tendsto_const_nhds.uIcc tendsto_id).of_smallSets (.of_forall hc)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((cg.tendsto a).comp (tc.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [slope_def_field, ec, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hb)]
  rfl

/-- Lipschitz estimate. -/
def Lip {R : Type} [Field R] [LinearOrder R] (f : R → R) (M : R) : Prop :=
  ∀ a b, |f b - f a| ≤ M * |b-a|

theorem Lip.continuous {f M} (h : Lip f (M : ℝ)) : Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) ?_).continuous
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  exact (h y x).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

section capture
variable [Zoom]

def Across (u : K → K) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃s x⦄, Shadows s x → Shadows (u s) (f x)

variable {u v : K → K} {f g : ℝ → ℝ} {M : ℝ}

open Classical in
def photo (u : K → K) (x : ℝ) : ℝ :=
  if h : Limited (u (K.real x)) then h.choose else 0

theorem Lip.across (h : Lip u (K.real M)) (z : Limited (u 0)) :
    Across u (photo u) := by
  intro s x sx
  have L : Limited (u (K.real x)) := by
    have d : Limited (u (K.real x) - u 0) :=
      ((Limited.real M).mul (((Limited.real x).sub Limited.zero).abs)).of_abs_le
        ((h _ _).trans (le_abs_self _))
    simpa using d.add z
  rw [photo, dite_eq_left L]
  have d : Shadows (K.real M * |s-K.real x|) 0 := by
    simpa using (Shadows.real M).mul (sx.sub (.real x)).abs
  simpa using (d.of_abs_le (h _ _)).add L.choose_spec

theorem Across.lip (h : Across u f) (l : Lip u (K.real M)) : Lip f M := by
  intro a b
  exact ((h (.real b)).sub (h (.real a))).abs.le
    ((Shadows.real M).mul ((Shadows.real b).sub (.real a)).abs) (l _ _)

/-- Liftable differentiated pair, with global derivative bound. -/
structure Settle (u v : K → K) (M : ℝ) : Prop where
  lifts : Lifts u
  der (s) : HasDifZ u s 1 (v s)
  bound (s) : |v s| ≤ K.real M
  zero : Limited (u 0)

namespace Settle

variable [IntegrationTheory]

theorem mean (h : Settle u v M) (a b : K) :
    ∃ c ∈ uIcc a b, u b-u a = v c * (b-a) := by
  have step {a b} (lt : a < b) := mean_valueZ lt
    (h.lifts.mono (subset_univ _)) (fun s _ => h.der s)
  rcases lt_trichotomy a b with l|rfl|l
  · obtain ⟨c,hc,e⟩ := step l
    rw [uIcc_of_le l.le]
    exact ⟨c, Ioo_subset_Icc_self hc, e⟩
  · exact ⟨a, left_mem_uIcc, by simp⟩
  · obtain ⟨c,hc,e⟩ := step l
    rw [uIcc_of_ge l.le]
    exact ⟨c, Ioo_subset_Icc_self hc, by rw [← neg_sub, e, ← mul_neg, neg_sub]⟩

theorem lip (h : Settle u v M) : Lip u (K.real M) := by
  intro a b
  obtain ⟨c,-,e⟩ := h.mean a b
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right (h.bound _) (abs_nonneg _)

theorem across (h : Settle u v M) : Across u (photo u) :=
  h.lip.across h.zero

theorem chord (h : Settle u v M) (vg : Across v g) : Chord (photo u) g := by
  intro a b
  obtain ⟨c,hc,e⟩ := h.mean (K.real a) (K.real b)
  have sa := Shadows.real a; have sb := Shadows.real b
  have sc := sa.min sb; have sc' := sa.max sb
  obtain ⟨t,ct⟩ := sc.limited.squeeze sc'.limited hc.1 hc.2
  refine ⟨t, ⟨sc.le ct hc.1, ct.le sc' hc.2⟩, ?_⟩
  exact ((h.across sb).sub (h.across sa)).uniq (e.symm ▸ (vg ct).mul (sb.sub sa))

end Settle

/-! ## Jet limits -/

def dk (u : K → K) (j : ℕ) (s) := iterZ j u s (fun _ => 1)

theorem dk_zero : dk u 0 = u := by ext; simp [dk]
theorem dk_succ (j) : dk u (j+1) = fun s => difZ (dk u j) s 1 := by
  ext; exact iterZ_succ ..

/-- Compactness data for an observed profile. -/
structure Coat (M : ℝ) (f : ℝ → ℝ) : Prop extends J.Model.Reg f where
  lip (j : ℕ) : j ≤ 6 → Lip (iteratedDeriv j f) M
  bound (j : ℕ) : j ≤ 6 → ∀ x, |iteratedDeriv j f x| ≤ M

theorem Bound.base (h : Bound M u) (s) : |u s| ≤ K.real M := by
  simpa using h s 0 (by decide)

theorem Bound.first (h : Bound M u) (s) : |difZ u s 1| ≤ K.real M := by
  simpa [iterZ_succ] using h s 1 (by decide)

theorem Bound.capture [TransferTheory] [FilterTheory] [ArcTheory] [IntegrationTheory]
    (h : Bound M u) {w} (r : J.Plane.Reg u w) :
    J.Plane.ModelsSix u (photo u) ∧ Coat M (photo u) := by
  have put j (l : j ≤ 9) : Settle (dk u j) (dk u (j+1)) M := by
    refine ⟨?_, ?_, fun s => h s _ (by omega), Limited.of_bound (h 0 j (by omega))⟩
    · have t := r.lifts.iterZ_local (fun a _ => ⟨subset_univ _, r.hol a⟩) j
      exact t.comp (.pair .id (.const _)) (fun _ hx => ⟨hx,trivial⟩)
    · intro s
      rw [dk_succ]
      exact ((HolAt.holAt_iterZ_const (f:=u) ⟨w, r.hol s⟩ _ _).hasDifZ _)
  have lip j l := (put j l).across.lip (put j l).lip
  have der j (l : j < 9) := ((put j l.le).chord (put (j+1) l).across).der
    (lip _ l).continuous
  have eq j (l : j ≤ 9) : iteratedDeriv j (photo u) = photo (dk u j) := by
    induction j with
    | zero => rw [iteratedDeriv_zero, dk_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      exact funext fun x => (der j l x).deriv
  have across : Across u (photo u) := by
    simpa only [dk_zero] using (put 0 (by decide)).across
  constructor
  · intro j l s x sx
    rw [eq j (by omega)]
    exact (put j (by omega)).across sx
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · apply (contDiff_iff_iteratedDeriv (n:=6)).mpr
    refine ⟨fun j l => ?_, fun j l => ?_⟩
    · have l : j ≤ 6 := by exact_mod_cast l
      rw [eq j (by omega)]
      exact (lip j (by omega)).continuous
    · have l : j < 6 := by exact_mod_cast l
      rw [eq j (by omega)]
      exact fun x => (der j (by omega) x).differentiableAt
  · intro x
    apply (across (Shadows.real x).neg).uniq
    rw [r.even]
    exact across (.real x)
  · intro x
    apply (across ((Shadows.real x).add ((Shadows.ofNat 2).mul .pi_const))).uniq
    rw [show u _ = u (K.real x) by simpa using r.periodic (K.real x) _ .one]
    exact across (.real x)
  · intro j l
    rw [eq j (by omega)]
    exact lip j (by omega)
  · intro j l x
    rw [eq j (by omega)]
    exact ((put j (by omega)).across (.real x)).abs.le (.real M) (h _ _ (by omega))

omit [Zoom] in
theorem Chord.unique {f' : ℝ → ℝ} (h : Chord f' (deriv f)) (z : f' 0 = f 0)
    (r : ContDiff ℝ 7 f) : f' = f := by
  have d x := (h.der (r.continuous_deriv (by decide)) x).sub
    ((r.differentiable (by decide) x).hasDerivAt)
  funext x
  have e := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => ((d x).deriv).trans (sub_self _)) x 0
  simpa [z, sub_eq_zero] using e

section primitive
variable [IntegrationTheory]

theorem Settle.tracked (h : Settle u v M) (z : Shadows (u 0) (f 0))
    (r : ContDiff ℝ 7 f) (vf : Across v (deriv f)) :
    Across u f :=
  ((h.chord vf).unique ((h.across .zero).uniq z) r) ▸ h.across

theorem settle_primitive (l : Lifts v) (b : ∀ s, |v s| ≤ K.real M) :
    Settle (fun t => integralZ (boxZ 0 t) v) v M ∧ integralZ (boxZ 0 0) v = 0 := by
  have z : integralZ (boxZ 0 0) v = 0 := by
    have h := boxZ_add_k (a:=0) (b:=0) (c:=0) (l.mono (subset_univ _))
    exact add_left_cancel (h.trans (add_zero _).symm)
  refine ⟨⟨?_, fun s => hasDifZ_primitive l (subset_univ _) .univ, b, z.symm ▸ Limited.zero⟩, z⟩
  exact liftsOn_boxZ (f := fun _ => v) (.const _) .id (l.comp LiftsOn.id.snd fun _ _ => trivial)

end primitive

/-! ## Model capture -/

namespace Six

theorem base (h : J.Plane.ModelsSix u f) : Across u f := by
  intro s x sx
  simpa using h 0 (by decide) s x sx

theorem first (h : J.Plane.ModelsSix u f) : Across (fun s => difZ u s 1) (deriv f) := by
  intro s x sx
  simpa [iterZ_succ] using h 1 (by decide) s x sx

theorem second (h : J.Plane.ModelsSix u f) :
    Across (fun s => difZ (fun t => difZ u t 1) s 1) (deriv (deriv f)) := by
  intro s x sx
  simpa [iterZ_succ, iteratedDeriv_succ] using h 2 (by decide) s x sx

theorem pos (h : J.Plane.ModelsSix u f) (m : 1 ≤ M) (e : ∀ s, 1 ≤ K.real M * u s)
    (x : ℝ) : 0 < f x := by
  have l := Shadows.one.le ((Shadows.real M).mul (base h (.real x))) (e _)
  exact pos_of_mul_pos_right (zero_lt_one.trans_le l) (zero_le_one.trans m)

end Six

variable {p : J.Plane} {w : ℝ} {q : J.Model}

/-- Jet data in the real limit. -/
structure Sleeve (M : ℝ) (q : J.Model) : Prop extends q.Valid where
  A : Coat M q.A
  B : Coat M q.B
  C : Coat M q.C
  ρ : Coat M q.ρ
  ξ : Coat M q.ξ

theorem sleeve [TransferTheory] [FilterTheory] [ArcTheory] [IntegrationTheory]
    (m : 1 ≤ M) (r : Wing.Law p w) (b : Bounds M p) :
    ∃ q, Sleeve M q ∧ p.Models q := by
  obtain ⟨a,A⟩ := b.A.capture r.A_reg
  obtain ⟨d,B⟩ := b.B.capture r.B_reg
  obtain ⟨c,C⟩ := b.C.capture r.C_reg
  obtain ⟨e,P⟩ := b.ρ.capture r.ρ_reg
  obtain ⟨g,X⟩ := b.ξ.capture r.ξ_reg
  let q : J.Model := ⟨photo p.A, photo p.B, photo p.C, photo p.ρ, photo p.ξ⟩
  have ha := Six.pos a m (fun s => (b.pos s).1)
  have he := Six.pos e m (fun s => (b.pos s).2.1)
  have hg := Six.pos g m (fun s => (b.pos s).2.2)
  have k : Across p.k q.k := by
    intro s x sx
    exact (((Six.base d sx).pow 2).div ((Six.base a sx).pow 2)
      (pow_ne_zero _ (ha x).ne')).sub (Six.base c sx)
  refine ⟨q, ⟨?_, A,B,C,P,X⟩, a,d,c,e,g⟩
  refine ⟨A.toReg,B.toReg,C.toReg,P.toReg,X.toReg, ha,he,hg, ?_,?_,?_⟩ <;>
    intro x <;> have sx := Shadows.real x
  · apply (Six.base c sx).uniq
    rw [r.vacuum]
    have ax := Six.base a sx; have pos := ha x
    exact ((Six.second a sx).neg.div ax pos.ne').add
      (((Six.base d sx).pow 2).div ((Shadows.ofNat 2).mul (ax.pow 2)) (by positivity))
  · apply ((Six.second e sx).add ((k sx).mul (Six.base e sx))).uniq
    rw [r.width]
    exact Shadows.one.div ((Six.base e sx).pow 3) (pow_ne_zero _ (he x).ne')
  · apply ((Six.second g sx).add ((k sx).mul (Six.base g sx))).uniq
    rw [r.center]
    exact (Six.base d sx).div ((Six.base a sx).pow 2) (pow_ne_zero _ (ha x).ne')

/-- Lipschitz bound for W. -/
def wind (M : ℝ) : ℝ := M^2 + M*M^2*M

def majorant (M : ℝ) : ℝ := max M (8 * wind M)

/-- Compactness data for real limit curves used in the tests. -/
structure Edition (M : ℝ) (q : J.Model) : Prop extends Sleeve M q where
  psi : Lip q.ψ (M^2)
  drift : Lip q.W (wind M)

/-- Shadow relation including primitives. -/
structure Tracks (p : J.Plane) (q : J.Model) : Prop extends p.Models q where
  psi : Across p.ψ q.ψ
  drift : Across p.W q.W
  psi_der (s) : HasDifZ p.ψ s 1 (1 / p.ρ s ^ 2)
  drift_der (s) : HasDifZ p.W s 1 (1 / p.A s ^ 2 - p.f s * p.ξ s)

private theorem arch {x y : K} (hx : 0 < x) (hy : 1 ≤ y*x) :
    |(x^2)⁻¹| ≤ y^2 := by
  rw [← inv_pow, abs_of_pos (by positivity)]
  exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ hx).mpr hy) _

def driftSpeed (p : J.Plane) (s : K) := 1 / p.A s ^ 2 - p.f s * p.ξ s

section
variable (r : Wing.Law p w) (b : Bounds M p)
include r b

theorem speed (s : K) : |driftSpeed p s| ≤ K.real (wind M) := by
  have h := arch (r.A_pos s) (b.pos s).1
  rw [driftSpeed, J.Plane.f, one_div, div_eq_mul_inv]
  apply (abs_sub _ _).trans
  simp only [wind, abs_mul, map_add, map_pow, map_mul]
  have t := b.B.base s
  have t' := b.ξ.base s
  have y := (abs_nonneg _).trans t
  gcongr

variable [IntegrationTheory]

theorem drift : Settle p.W (driftSpeed p) (wind M) ∧ p.W 0 = 0 := by
  have a := r.A_reg.lifts.pow 2
  have ap : ∀ s ∈ univ, p.A s ^ 2 ≠ 0 := fun s _ => pow_ne_zero _ (r.A_pos s).ne'
  exact settle_primitive (((LiftsOn.const 1).div a ap).sub
    ((r.B_reg.lifts.div a ap).mul r.ξ_reg.lifts)) (speed r b)

theorem psi : Settle p.ψ (fun s => 1 / p.ρ s ^ 2) (M^2) ∧ p.ψ 0 = 0 :=
  settle_primitive ((LiftsOn.const 1).div (r.ρ_reg.lifts.pow 2)
    (fun s _ => pow_ne_zero _ (r.ρ_pos s).ne'))
    (fun s => by rw [map_pow, one_div]; exact arch (r.ρ_pos s) (b.pos s).2.1)

theorem capture [J.ModelTheory] [TransferTheory] [FilterTheory] [ArcTheory] (m : 1 ≤ M) :
    ∃ q, Edition M q ∧ Tracks p q := by
  obtain ⟨q,t,e⟩ := sleeve m r b
  have c := t.toValid.calculus
  obtain ⟨P,P0⟩ := psi r b
  obtain ⟨D,D0⟩ := drift r b
  have pa : Across p.ψ q.ψ := by
    apply P.tracked ?_ c.ψ_smooth
    · intro s x sx
      rw [c.ψ_deriv]
      exact Shadows.one.div ((Six.base e.ρ sx).pow 2) (pow_ne_zero _ (t.ρ_pos x).ne')
    · rw [P0, c.ψ_odd.map_zero]
      exact .zero
  have da : Across p.W q.W := by
    apply D.tracked ?_ c.W_smooth
    · intro s x sx
      rw [c.W_deriv]
      have a := (Six.base e.A sx).pow 2
      have n := pow_ne_zero 2 (t.A_pos x).ne'
      exact (Shadows.one.div a n).sub (((Six.base e.B sx).div a n).mul (Six.base e.ξ sx))
    · rw [D0, c.W_odd.map_zero]
      exact .zero
  exact ⟨q, ⟨t, pa.lip P.lip, da.lip D.lip⟩, e,pa,da,P.der,D.der⟩

theorem majorize {L : K} (m : 1 ≤ M) (l : K.real (majorant M) ≤ L) : PlaneBound L p := by
  obtain ⟨D,z⟩ := drift r b
  have mL := (K.real_strictMono.monotone (le_max_left M _)).trans l
  have lpos : 0 < L := ((Shadows.real M).pos (zero_lt_one.trans_le m)).trans_le mL
  have w := (abs_nonneg _).trans (D.bound 0)
  have wL : K.real (wind M) * 8 ≤ L := by
    simpa only [map_mul, map_ofNat, mul_comm (8:K)] using
      (K.real_strictMono.monotone (le_max_right _ (8 * wind M))).trans l
  have bw (x : K) (h : 1 ≤ K.real M*x) (h' : |x| ≤ K.real M) (p : 0 < x) :
      Between L x :=
    ⟨(div_le_iff₀' lpos).mpr (h.trans (by gcongr)), (le_abs_self x).trans (h'.trans mL)⟩
  exact {
    A s := bw _ (b.pos s).1 (b.A.base s) (r.A_pos _)
    B s := (b.B.base s).trans mL
    ξ s := bw _ (b.pos s).2.2 (b.ξ.base s) (r.ξ_pos _)
    ρ s := bw _ (b.pos s).2.1 (b.ρ.base s) (r.ρ_pos _)
    A' s := (b.A.first s).trans mL
    ξ' s := (b.ξ.first s).trans mL
    ρ' s := (b.ρ.first s).trans mL
    W {s} h := by
      have a := D.lip 0 s
      rw [z, sub_zero, sub_zero] at a
      exact a.trans ((mul_le_mul_of_nonneg_left h w).trans wL)
    W' s := by
      rw [(D.der s).difZ]
      exact (D.bound s).trans ((le_mul_of_one_le_right w (by norm_num)).trans wL)
  }

end

end capture

/-! ## Recapture for a net

To get finite tests we pass to the limit just as above, now with
real profiles from finer and finer tests. The chords again let
us pass the derivatives to the limit.
-/

variable {ι : Type} {F : Ultrafilter ι} {u v : ι → ℝ → ℝ} {f g : ℝ → ℝ} {M : ℝ}

theorem Chord.of_der (d : Differentiable ℝ f) : Chord f (deriv f) := by
  have step {a b} (l : a < b) :
      ∃ c ∈ uIcc a b, f b - f a = deriv f c * (b-a) := by
    obtain ⟨c,hc,e⟩ := exists_deriv_eq_slope f l d.continuous.continuousOn d.differentiableOn
    rw [uIcc_of_le l.le]
    exact ⟨c, Ioo_subset_Icc_self hc, ((eq_div_iff (sub_ne_zero.mpr l.ne')).mp e).symm⟩
  intro a b
  rcases lt_trichotomy a b with l|rfl|l
  · exact step l
  · exact ⟨a,left_mem_uIcc,by simp⟩
  · obtain ⟨c,hc,e⟩ := step l
    rw [uIcc_comm]
    exact ⟨c,hc,by rw [← neg_sub, e, ← mul_neg, neg_sub]⟩

def TracksNet (F : Ultrafilter ι) (u : ι → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃s : ι → ℝ⦄ ⦃x⦄, Tendsto s F (𝓝 x) → Tendsto (fun i => u i (s i)) F (𝓝 (f x))

theorem via_compact {S : Set ℝ} (k : IsCompact S) {s : ι → ℝ} (h : ∀ᶠ i in F, s i ∈ S) :
    ∃ x ∈ S, Tendsto s F (𝓝 x) :=
  k.ultrafilter_le_nhds' (F.map s) h

namespace TracksNet

theorem point (h : TracksNet F u f) (x) : Tendsto (fun i => u i x) F (𝓝 (f x)) :=
  h tendsto_const_nhds

theorem of_point (l : ∀ i, Lip (u i) M)
    (p : ∀ x, Tendsto (fun i => u i x) F (𝓝 (f x))) :
    TracksNet F u f := by
  intro s x sx
  have t : Tendsto (fun i => M * |x - s i|) F (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=x)).sub sx).abs.const_mul M
  exact (p x).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [Real.dist_eq]; exact l i _ _) t)

theorem get (F : Ultrafilter ι) (l : ∀ i, Lip (u i) M)
    (b : ∀ x, ∃ C : ℝ, ∀ i, |u i x| ≤ C) :
    ∃ f, TracksNet F u f ∧ Continuous f := by
  have h x : ∃ y, Tendsto (fun i => u i x) F (𝓝 y) := by
    obtain ⟨C,hC⟩ := b x
    obtain ⟨y,-,t⟩ := via_compact (F:=F) isCompact_Icc (.of_forall fun i => abs_le.mp (hC i))
    exact ⟨y,t⟩
  choose f t using h
  have lip : Lip f M := fun a b =>
    le_of_tendsto ((t b).sub (t a)).abs (.of_forall fun i => l i a b)
  exact ⟨f, of_point l t, lip.continuous⟩

theorem chord (hu : TracksNet F u f) (hv : TracksNet F v g)
    (e : ∀ i, Chord (u i) (v i)) : Chord f g := by
  intro a b
  choose s hs es using fun i => e i a b
  obtain ⟨c,hc,t⟩ := via_compact (F:=F) isCompact_uIcc (.of_forall hs)
  exact ⟨c,hc, tendsto_nhds_unique_of_eventuallyEq ((hu.point b).sub (hu.point a))
    ((hv t).mul_const _) (.of_forall es)⟩

theorem primitive (l : ∀ i, Lip (u i) M) (z : ∀ i, u i 0 = 0) (z' : f 0 = 0)
    (r : ContDiff ℝ 7 f) (s : ∀ i, ContDiff ℝ 7 (u i))
    (d : TracksNet F (fun i => deriv (u i)) (deriv f)) :
    TracksNet F u f := by
  have b x : ∃ C, ∀ i, |u i x| ≤ C :=
    ⟨M * |x|, fun i => by simpa [z] using l i 0 x⟩
  obtain ⟨g,h,-⟩ := get F l b
  have e := h.chord d (fun i => .of_der ((s i).differentiable (by decide)))
  have z0 : g 0 = f 0 :=
    tendsto_nhds_unique (h.point 0) (by simp [z,z'])
  exact (e.unique z0 r) ▸ h

end TracksNet

theorem uniform {S P : ι → ℝ → Prop}
    (h : ∀ s : ι → ℝ, (∀ᶠ i in F, S i (s i)) → ∀ᶠ i in F, P i (s i)) :
    ∀ᶠ i in F, ∀ x, S i x → P i x := by
  by_contra hh
  have bad := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hh)
  push Not at bad
  obtain ⟨s,hs⟩ := eventually_iff_exists_mem.mp bad
  choose! x hx using hs.2
  have e := h x (eventually_mem_set.mpr hs.1 |>.mono fun i hi => (hx i hi).1)
  obtain ⟨i,hi,p⟩ := ((eventually_mem_set.mpr hs.1).and e).exists
  exact (hx i hi).2 p

structure Reel (F : Ultrafilter ι) (u : ι → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  tracks (j : ℕ) : j ≤ 6 →
    TracksNet F (fun i => iteratedDeriv j (u i)) (iteratedDeriv j f)
  close {ε} : 0 < ε → ∀ᶠ i in F, ∀ j : ℕ, j ≤ 6 → ∀ x,
    |iteratedDeriv j f x - iteratedDeriv j (u i) x| ≤ ε

private theorem period (r : J.Model.Reg f) (j) :
    Function.Periodic (iteratedDeriv j f) (2 * Real.pi) := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; exact r.periodic
  | succ j ih =>
    rw [iteratedDeriv_succ]
    intro x
    rw [← deriv_comp_add_const, funext ih]

theorem reel (r : J.Model.Reg f) (c : ∀ i, Coat M (u i))
    (p : ∀ x, Tendsto (fun i => u i x) F (𝓝 (f x))) :
    Reel F u f := by
  have tr j (l : j ≤ 6) : TracksNet F (fun i => iteratedDeriv j (u i)) (iteratedDeriv j f) := by
    induction j with
    | zero =>
      apply TracksNet.of_point (fun i => (c i).lip _ l)
      simpa using p
    | succ j ih =>
      obtain ⟨g,h,cg⟩ := TracksNet.get F (fun i => (c i).lip _ l)
        (fun x => ⟨M, fun i => (c i).bound _ l x⟩)
      have d := (ih (by omega)).chord h (fun i => by
        rw [iteratedDeriv_succ]
        exact .of_der ((c i).smooth.differentiable_iteratedDeriv _
          (by exact_mod_cast (show j < 6 from l))))
      have eq : iteratedDeriv (j+1) f = g := by
        rw [iteratedDeriv_succ]
        exact funext fun x => (d.der cg x).deriv
      exact eq.symm ▸ h
  refine ⟨tr, fun {ε} pos => ?_⟩
  apply (finite_Iic 6).eventually_all.mpr
  intro j l
  have close : ∀ᶠ i in F, ∀ x ∈ Icc 0 (2 * Real.pi),
      |iteratedDeriv j f x - iteratedDeriv j (u i) x| ≤ ε := by
    apply uniform
    intro s hs
    obtain ⟨x,-,sx⟩ := via_compact isCompact_Icc hs
    have cu := r.smooth.continuous_iteratedDeriv j (by exact_mod_cast (show j ≤ 6 from l))
    exact (((cu.tendsto x).comp sx).sub (tr j l sx)).abs.eventually
      (ge_mem_nhds (by simpa))
  filter_upwards [close] with i hi x
  obtain ⟨y,hy,e⟩ := ((period r j).sub (period (c i).toReg j)).exists_mem_Ico₀ Real.two_pi_pos x
  simp only [Pi.sub_apply] at e
  rw [e]
  exact hi y (Ico_subset_Icc_self hy)

theorem Reel.base (r : Reel F u f) : TracksNet F u f := by
  simpa using r.tracks 0 (by decide)

theorem Reel.first (r : Reel F u f) : TracksNet F (fun i => deriv (u i)) (deriv f) := by
  simpa using r.tracks 1 (by decide)

theorem Reel.second (r : Reel F u f) :
    TracksNet F (fun i => deriv (deriv (u i))) (deriv (deriv f)) := by
  simpa [iteratedDeriv_succ] using r.tracks 2 (by decide)

structure Reels (F : Ultrafilter ι) (p : ι → J.Model) (q : J.Model) : Prop where
  source (i) : (p i).Valid
  target : q.Valid
  A : Reel F (fun i => (p i).A) q.A
  B : Reel F (fun i => (p i).B) q.B
  C : Reel F (fun i => (p i).C) q.C
  ρ : Reel F (fun i => (p i).ρ) q.ρ
  ξ : Reel F (fun i => (p i).ξ) q.ξ
  psi : TracksNet F (fun i => (p i).ψ) q.ψ
  drift : TracksNet F (fun i => (p i).W) q.W

variable [J.ModelTheory] {p : ι → J.Model} {q : J.Model}

theorem Reels.jcond (h : Reels F p q) (j : q.JCond) :
    ∀ᶠ i in F, (p i).JCond := by
  obtain ⟨ε,w,k⟩ := J.ModelTheory.jcond_open j
  filter_upwards [h.A.close w,h.B.close w,h.C.close w,h.ρ.close w,h.ξ.close w] with i a b c d e
  exact k _ (h.source i) fun x n l => ⟨a n l x, b n l x,c n l x,d n l x,e n l x⟩

theorem recapture (r : q.Valid) (c : ∀ i, Edition M (p i))
    (a : ∀ x, Tendsto (fun i => (p i).A x) F (𝓝 (q.A x)))
    (b : ∀ x, Tendsto (fun i => (p i).B x) F (𝓝 (q.B x)))
    (d : ∀ x, Tendsto (fun i => (p i).ρ x) F (𝓝 (q.ρ x)))
    (e : ∀ x, Tendsto (fun i => (p i).ξ x) F (𝓝 (q.ξ x))) :
    Reels F p q := by
  have A := reel r.A_reg (fun i => (c i).A) a
  have B := reel r.B_reg (fun i => (c i).B) b
  have D := reel r.ρ_reg (fun i => (c i).ρ) d
  have E := reel r.ξ_reg (fun i => (c i).ξ) e
  have s i := (c i).toValid
  have g i := (s i).calculus
  have t := r.calculus
  refine ⟨s,r,A,B,reel r.C_reg (fun i => (c i).C) ?_, D,E,?_,?_⟩
  · intro x
    have h := r.A_pos x
    simp_rw [r.vacuum, fun i => (s i).vacuum x]
    exact ((A.second.point x).neg.div (a x) h.ne').add
      (((b x).pow 2).div (((a x).pow 2).const_mul 2) (by positivity))
  · apply TracksNet.primitive (fun i => (c i).psi) (fun i => (g i).ψ_odd.map_zero)
      t.ψ_odd.map_zero t.ψ_smooth (fun i => (g i).ψ_smooth)
    intro y x yx
    simp_rw [t.ψ_deriv, fun i => (g i).ψ_deriv]
    exact tendsto_const_nhds.div ((D.base yx).pow 2) (pow_ne_zero _ (r.ρ_pos x).ne')
  · apply TracksNet.primitive (fun i => (c i).drift) (fun i => (g i).W_odd.map_zero)
      t.W_odd.map_zero t.W_smooth (fun i => (g i).W_smooth)
    intro y x yx
    simp_rw [t.W_deriv, fun i => (g i).W_deriv]
    have z := (A.base yx).pow 2
    have n := pow_ne_zero 2 (r.A_pos x).ne'
    exact (tendsto_const_nhds.div z n).sub (((B.base yx).div z n).mul (E.base yx))

/-! ## Finite sampling

Good properties of real nets yield shadow properties of K planes,
on testing finitely many values of A, B, ρ, ξ.
-/

def TestOn (δ : ℝ) (S : Finset ℝ) (q p : J.Model) : Prop :=
  ∀ x ∈ S, |p.A x - q.A x| ≤ δ ∧ |p.B x - q.B x| ≤ δ ∧
    |p.ρ x - q.ρ x| ≤ δ ∧ |p.ξ x - q.ξ x| ≤ δ

omit [J.ModelTheory] in
theorem Fit.test [Zoom] {p : J.Plane} {p' : J.Model} {n}
    (h : Fit n q p) (t : Tracks p p') : TestOn n.δ n.points q p' := by
  intro x hx
  obtain ⟨a,b,d,e⟩ := h x hx
  have sx := Shadows.real x
  exact ⟨((Six.base t.A sx).sub (.real _)).abs.le (.real _) a,
    ((Six.base t.B sx).sub (.real _)).abs.le (.real _) b,
    ((Six.base t.ρ sx).sub (.real _)).abs.le (.real _) d,
    ((Six.base t.ξ sx).sub (.real _)).abs.le (.real _) e⟩

/-- Sample criterion for a stable real property of the limit model. -/
theorem sampling (M : ℝ) (r : q.Valid) {P : J.Model → ℝ → Prop}
    (test : ∀ {ι : Type} {F : Ultrafilter ι} {p : ι → J.Model} {δ : ι → ℝ},
      Reels F p q → Tendsto δ F (𝓝 0) → ∀ᶠ i in F, P (p i) (δ i)) :
    ∃ δ > 0, ∃ S, ∀ p, Edition M p → TestOn δ S q p → P p δ := by
  classical
  by_contra! h
  let I := Finset ℝ × ℕ
  let F : Ultrafilter I := Ultrafilter.of atTop
  have up (i : I) : ∀ᶠ j in F, i ≤ j := (Ultrafilter.of_le _) (eventually_ge_atTop i)
  let δ (i : I) : ℝ := 1 / (i.2 + 1 : ℝ)
  have count : Tendsto (fun i : I => i.2) F atTop :=
    tendsto_atTop.2 (fun m => (up (∅, m)).mono fun _ e => e.2)
  have small : Tendsto δ F (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp count
  choose p c fit bad using fun i : I => h (δ i) (by unfold δ; positivity) i.1
  have step x {f : J.Model → ℝ → ℝ}
      (k : ∀ i, x ∈ i.1 → |f (p i) x - f q x| ≤ δ i) :
      Tendsto (fun i => f (p i) x) F (𝓝 (f q x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ small
    filter_upwards [up ({x},0)] with i hi
    rw [Real.dist_eq]
    exact k i (hi.1 (Finset.mem_singleton_self _))
  have reels := recapture r c
    (fun x => step x (fun i hx => (fit i x hx).1))
    (fun x => step x (fun i hx => (fit i x hx).2.1))
    (fun x => step x (fun i hx => (fit i x hx).2.2.1))
    (fun x => step x (fun i hx => (fit i x hx).2.2.2))
  obtain ⟨i,t⟩ := (test reels small).exists
  exact bad i t

end

/-!
## Torque

Finishes `Anchor.Theory`. The area and torque tests are rational
expressions in a few readings. We use one dial recording these
expressions for both the plane and the real model, using the equations
to simplify the axial derivative entry. Transport through both limits;
strict inequalities in the final limit give the result.
-/

section

open ZoomCalc Filter Set
open scoped Topology

open scoped ZoomCalc.Fast

/-- Readings from the observation and center; prime entries are first
derivatives at the observation. -/
structure Dial (R : Type) where
  A : R
  A' : R
  B : R
  ξ : R
  ξ' : R
  W : R
  Wc : R
  radial : R
  radial' : R

namespace Dial
variable {R : Type} [Field R] (d : Dial R)

def f := d.B / d.A ^ 2

def axial := d.ξ * d.radial' - d.ξ' * d.radial
def axial' := -(d.f * d.radial)

def shift := -2/5 + d.W - d.Wc
def shift' := 1 / d.A ^ 2 - d.f * d.ξ
def x := d.radial + d.ξ / 5
def x' := d.radial' + d.ξ' / 5
def y := d.axial + d.shift / 5
def y' := d.axial' + d.shift' / 5
def z := d.A * d.y
def z' := d.A' * d.y + d.A * d.y'
def sz := d.A * d.axial
def sz' := d.A' * d.axial + d.A * d.axial'

def area := d.ξ * d.axial - d.shift * d.radial
def shortArea := d.ξ * d.axial - (d.W - d.Wc) * d.radial

def torque :=
  d.x * d.z' - d.z * d.x' +
    d.B / (2 * d.A) * (d.x ^ 2 + d.z ^ 2)

def shortTorque :=
  d.radial * d.sz' - d.sz * d.radial' +
    d.B / (2 * d.A) * (d.radial ^ 2 + d.sz ^ 2)

def shortTest (d : Dial ℝ) : Prop :=
  1/100 < d.shortArea ∧ d.shortTorque < -(1/100)

structure Safe {ι : Type} (P : (ι → R) → ℝ → Prop) : Prop where
  one : P (fun _ => 1) 1
  two : P (fun _ => 2) 2
  five : P (fun _ => 5) 5
  add {u v a b} : P u a → P v b → P (fun i => u i + v i) (a+b)
  sub {u v a b} : P u a → P v b → P (fun i => u i - v i) (a-b)
  neg {u a} : P u a → P (fun i => -u i) (-a)
  mul {u v a b} : P u a → P v b → P (fun i => u i * v i) (a*b)
  div {u v a b} : P u a → P v b → b ≠ 0 → P (fun i => u i / v i) (a/b)
  sq {u a} : P u a → P (fun i => (u i)^2) (a^2)

variable {ι : Type}

structure Pass (P : (ι → R) → ℝ → Prop) (d : ι → Dial R) (e : Dial ℝ) : Prop where
  area : P (fun i => (d i).area) e.area
  torque : P (fun i => (d i).torque) e.torque
  shortArea : P (fun i => (d i).shortArea) e.shortArea
  shortTorque : P (fun i => (d i).shortTorque) e.shortTorque

theorem Safe.pass {P : (ι → R) → ℝ → Prop} (p : Safe P)
    {d : ι → Dial R} {e : Dial ℝ} (ne : e.A ≠ 0)
    (A : P (fun i => (d i).A) e.A)
    (A' : P (fun i => (d i).A') e.A')
    (B : P (fun i => (d i).B) e.B)
    (ξ : P (fun i => (d i).ξ) e.ξ)
    (ξ' : P (fun i => (d i).ξ') e.ξ')
    (W : P (fun i => (d i).W) e.W)
    (Wc : P (fun i => (d i).Wc) e.Wc)
    (radial : P (fun i => (d i).radial) e.radial)
    (radial' : P (fun i => (d i).radial') e.radial') :
    Pass P d e := by
  have f := p.div B (p.sq A) (pow_ne_zero _ ne)
  have axial := p.sub (p.mul ξ radial') (p.mul ξ' radial)
  have axial' := p.neg (p.mul f radial)
  have n : (5:ℝ) ≠ 0 := by norm_num
  have shift := p.sub (p.add (p.div (p.neg p.two) p.five n) W) Wc
  have shift' := p.sub (p.div p.one (p.sq A) (pow_ne_zero _ ne)) (p.mul f ξ)
  have x := p.add radial (p.div ξ p.five n)
  have x' := p.add radial' (p.div ξ' p.five n)
  have y := p.add axial (p.div shift p.five n)
  have y' := p.add axial' (p.div shift' p.five n)
  have z := p.mul A y
  have z' := p.add (p.mul A' y) (p.mul A y')
  have sz := p.mul A axial
  have sz' := p.add (p.mul A' axial) (p.mul A axial')
  have b := p.div B (p.mul p.two A) (mul_ne_zero (by norm_num) ne)
  exact ⟨p.sub (p.mul ξ axial) (p.mul shift radial),
    p.add (p.sub (p.mul x z') (p.mul z x')) (p.mul b (p.add (p.sq x) (p.sq z))),
    p.sub (p.mul ξ axial) (p.mul (p.sub W Wc) radial),
    p.add (p.sub (p.mul radial sz') (p.mul sz radial'))
      (p.mul b (p.add (p.sq radial) (p.sq sz)))⟩

theorem shortTest_of_center (e : Dial ℝ) (r : e.radial = 0) (r' : e.radial' = 1)
    (a : 1/2 < e.A) (x : 1/2 < e.ξ) (b : e.B = 0) : e.shortTest := by
  simp [shortTest, shortArea, shortTorque, sz, axial, r, r', b]
  constructor <;> nlinarith

/-- Derivative of the radial product. -/
def velocity (ρc ρ ρ' sin cos : R) := ρc * (ρ' * sin + cos / ρ)

theorem velocity_eq {c r r' s t : R} (ne : r ≠ 0) :
    c * r' * s + (c * r) * (t * (1 / r ^ 2)) = velocity c r r' s t := by
  unfold velocity; field_simp

theorem restore {c r r' r'' k s t : R} (ne : r ≠ 0) (w : r'' + k*r = 1 / r^3) :
    c * (r''*s + r' * (t * (1 / r^2)) +
      ((-s * (1 / r^2)) * r - t*r') / r^2) = -k * (c*r*s) := by
  rw [eq_sub_of_add_eq w]
  field_simp; ring

theorem wronskian {r r' g g' g'' k f : R} (e : g'' + k*g = f) :
    (g' * r' + g * (-k * r)) - (g'' * r + g' * r') = -(f*r) := by
  rw [← e]; ring

end Dial

/-! ## Real models -/

section Real
open Test.Torque

def gauge (q : J.Model) (c s : ℝ) : Dial ℝ :=
  ⟨q.A s, deriv q.A s, q.B s, q.ξ s, deriv q.ξ s,
    q.W s, q.W c, radial q c s, deriv (radial q c) s⟩

section
variable {q : J.Model}

private theorem d1 {f} (h : J.Model.Reg f) (s) : HasDerivAt f (deriv f s) s :=
  (h.smooth.differentiable (by decide) s).hasDerivAt

private theorem d2 {f} (h : J.Model.Reg f) (s) :
    HasDerivAt (deriv f) (deriv (deriv f) s) s := by
  simpa using (h.smooth.differentiable_iteratedDeriv 1 (by decide) s).hasDerivAt

variable [J.ModelTheory] (h : q.Valid) (c : ℝ)
include h

private theorem dpsi (s) :
    HasDerivAt (fun x => q.ψ x - q.ψ c) (1 / q.ρ s ^ 2) s := by
  rw [← h.calculus.ψ_deriv]
  exact (h.calculus.ψ_smooth.differentiable (by decide) s).hasDerivAt.sub_const _

theorem velocity_real (s) : HasDerivAt (radial q c)
    (Dial.velocity (q.ρ c) (q.ρ s) (deriv q.ρ s)
      (Real.sin (q.ψ s - q.ψ c)) (Real.cos (q.ψ s - q.ψ c))) s :=
  (((d1 h.ρ_reg s).const_mul _).mul (dpsi h c s).sin).congr_deriv
    (Dial.velocity_eq (h.ρ_pos s).ne')

theorem gauge_real (s) : (gauge q c s).torque = torque q c s := by
  let d := gauge q c s
  have rad := (velocity_real h c s).differentiableAt.hasDerivAt
  have n := (h.ρ_pos s).ne'
  have rad2 : HasDerivAt (deriv (radial q c)) (-q.k s * radial q c s) s := by
    rw [funext fun x => (velocity_real h c x).deriv]
    have t := dpsi h c s
    exact ((((d2 h.ρ_reg s).mul t.sin).add
      (t.cos.div (d1 h.ρ_reg s) n)).const_mul _).congr_deriv (Dial.restore n (h.width s))
  have u := d1 h.ξ_reg s
  have a : HasDerivAt (axial q c) d.axial' s :=
    ((u.mul rad2).sub ((d2 h.ξ_reg s).mul rad)).congr_deriv (Dial.wronskian (h.center s))
  have w : HasDerivAt q.W d.shift' s :=
    (h.calculus.W_smooth.differentiable (by decide) s).hasDerivAt.congr_deriv
      (h.calculus.W_deriv s)
  have sh : HasDerivAt (shift q c) d.shift' s := (w.const_add _).sub_const _
  have dx : HasDerivAt (x q c) d.x' s := rad.add (u.div_const _)
  have dz : HasDerivAt (z q c) d.z' s := (d1 h.A_reg s).mul (a.add (sh.div_const _))
  rw [torque, dx.deriv, dz.deriv]
  rfl

theorem center_real (a : 1/2 < q.A c) (v : 1/2 < q.ξ c) (b : q.B c = 0) :
    (gauge q c c).shortTest := by
  refine Dial.shortTest_of_center _ ?_ ?_ a v b
  · simp [gauge, radial]
  · simp [gauge, (velocity_real h c c).deriv, Dial.velocity, (h.ρ_pos c).ne']

end

section

variable {ι : Type} {F : Ultrafilter ι} {p : ι → J.Model} {q : J.Model}

theorem safe_limit : Dial.Safe (fun (u : ι → ℝ) a => Tendsto u F (𝓝 a)) :=
  ⟨tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds,
    Tendsto.add, Tendsto.sub, Tendsto.neg, Tendsto.mul, Tendsto.div, fun h => h.pow 2⟩

variable [J.ModelTheory]

theorem Reels.pass (h : Reels F p q) {s : ι → ℝ} {x : ℝ}
    (sx : Tendsto s F (𝓝 x)) (c : ℝ) :
    Dial.Pass (fun u a => Tendsto u F (𝓝 a))
      (fun i => gauge (p i) c (s i)) (gauge q c x) := by
  have t := (h.psi sx).sub (h.psi.point c)
  have si := (Real.continuous_sin.tendsto _).comp t
  have co := (Real.continuous_cos.tendsto _).comp t
  have r := h.ρ.base sx
  have r0 := h.ρ.base.point c
  refine safe_limit.pass (h.target.A_pos x).ne' (h.A.base sx) (h.A.first sx)
    (h.B.base sx) (h.ξ.base sx) (h.ξ.first sx)
    (h.drift sx) (h.drift.point c) ((r0.mul r).mul si) ?_
  simp only [gauge, (velocity_real h.target c x).deriv,
    fun i => (velocity_real (h.source i) c _).deriv]
  exact r0.mul (((h.ρ.first sx).mul si).add (co.div r (h.target.ρ_pos x).ne'))

def Long (q : J.Model) (c : ℝ) : Prop :=
  ∀ s, |s - c| ≤ Real.pi/2 →
    1/100 < (gauge q c s).area ∧ (gauge q c s).torque < -(1/100)

def Short (q : J.Model) (c δ : ℝ) : Prop :=
  ∀ s, |s - c| ≤ 2*δ → (gauge q c s).shortTest

theorem Reels.long (h : Reels F p q) {c} (t : Test.Torque.Good q c) :
    ∀ᶠ i in F, Long (p i) c := by
  apply uniform
  intro s hs
  obtain ⟨x,hx,sx⟩ := via_compact (isCompact_closedBall c (Real.pi/2)) hs
  obtain ⟨a,b⟩ := t x hx
  rw [← gauge_real h.target] at b
  have m := h.pass sx c
  exact (m.area.eventually (lt_mem_nhds a)).and (m.torque.eventually (gt_mem_nhds b))

theorem Reels.short (h : Reels F p q) {c} (t : 1/2 < q.A c ∧ 1/2 < q.ξ c ∧ q.B c = 0)
    {δ : ι → ℝ} (d : Tendsto δ F (𝓝 0)) :
    ∀ᶠ i in F, Short (p i) c (δ i) := by
  apply uniform
  intro s hs
  have sx : Tendsto s F (𝓝 c) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) hs (by simpa using d.const_mul 2))
  obtain ⟨a,b⟩ := center_real h.target c t.1 t.2.1 t.2.2
  have m := h.pass sx c
  exact (m.shortArea.eventually (lt_mem_nhds a)).and (m.shortTorque.eventually (gt_mem_nhds b))

structure Secure (short : Prop) (q : J.Model) (δ : ℝ) : Prop where
  jcond : q.JCond
  half : Long q (Real.pi/2)
  half' : Long q (3*Real.pi/2)
  brief (h : short) : Short q 0 δ ∧ Short q Real.pi δ

theorem Reels.secure (h : Reels F p q) {short} (t : Good q short)
    {δ : ι → ℝ} (d : Tendsto δ F (𝓝 0)) :
    ∀ᶠ i in F, Secure short (p i) (δ i) := by
  have ev : ∀ᶠ i in F, short → Short (p i) 0 (δ i) ∧ Short (p i) Real.pi (δ i) := by
    rw [eventually_imp_distrib_left]
    exact fun u => (h.short (t.localTest u _ (.inl rfl)) d).and
      (h.short (t.localTest u _ (.inr rfl)) d)
  filter_upwards [h.jcond t.jcond, h.long t.half, h.long t.half', ev] with i a b c d
  exact ⟨a,b,c,d⟩

end

end Real

/-! ## K dials -/

section
open Half

variable [Zoom]

def meter (p : J.Plane) (c s : K) : Dial K :=
  ⟨p.A s, difZ p.A s 1, p.B s, p.ξ s, difZ p.ξ s 1,
    p.W s, p.W c, radial p c s, difZ (radial p c) s 1⟩

variable {p : J.Plane} {w : ℝ} {q : J.Model}

def Dz (u : K → K) (s : K) := difZ u s 1

private theorem by5 {u : K → K} {s v} (d : HasDifZ u s 1 v) :
    HasDifZ (fun t => u t / 5) s 1 (v / 5) := by
  simpa [div_eq_mul_inv] using d.mul (HasDifZ.const 5⁻¹)

private theorem dpsiZ (t : Tracks p q) (c s) :
    HasDifZ (fun x => p.ψ x - p.ψ c) s 1 (1 / p.ρ s ^ 2) := by
  simpa using (t.psi_der s).sub (.const (p.ψ c))

variable [ArcTheory]

private theorem d1Z {u} (h : J.Plane.Reg u w) (s) : HasDifZ u s 1 (Dz u s) :=
  HolAt.hasDifZ ⟨_,h.hol s⟩ _

private theorem d2Z {u} (h : J.Plane.Reg u w) (s) :
    HasDifZ (Dz u) s 1 (Dz (Dz u) s) :=
  (HolAt.holAt_difZ_const ⟨_,h.hol s⟩ _).hasDifZ _

variable [ElemTheory]

section
variable (h : Wing.Law p w) (t : Tracks p q) (c : K)
include h t

theorem velocity_zoom (s) : HasDifZ (radial p c) s 1
    (Dial.velocity (p.ρ c) (p.ρ s) (Dz p.ρ s)
      (K.sin (p.ψ s - p.ψ c)) (K.cos (p.ψ s - p.ψ c))) := by
  rw [← Dial.velocity_eq (h.ρ_pos s).ne']
  exact ((d1Z h.ρ_reg s).const_smul _).mul (dpsiZ t c s).sin

theorem meter_zoom (s) :
    (meter p c s).torque = torque p c s ∧
    (meter p c s).shortTorque = Half.Short.torque p c s := by
  let d := meter p c s
  have rad : HasDifZ (radial p c) s 1 (difZ (radial p c) s 1) := by
    rw [(velocity_zoom h t c s).difZ]; exact velocity_zoom h t c s
  have n := (h.ρ_pos s).ne'
  have rad2 : HasDifZ (Dz (radial p c)) s 1 (-p.k s * radial p c s) := by
    unfold Dz
    rw [funext fun x => (velocity_zoom h t c x).difZ]
    unfold radial
    rw [← Dial.restore n (h.width s)]
    have b := dpsiZ t c s
    exact (((d2Z h.ρ_reg s).mul b.sin).add
      (b.cos.div (d1Z h.ρ_reg s) n)).const_smul _
  have u := d1Z h.ξ_reg s
  have a : HasDifZ (axial p c) s 1 (-(p.f s * radial p c s)) := by
    rw [← Dial.wronskian (h.center s) (r' := difZ (radial p c) s 1)]
    exact (u.mul rad2).sub ((d2Z h.ξ_reg s).mul rad)
  have sh : HasDifZ (shift p c) s 1 d.shift' := by
    simpa only [zero_add, sub_zero] using!
      (((HasDifZ.const (-2/5)).add (t.drift_der s)).sub (.const (p.W c)))
  have dx : HasDifZ (x p c) s 1 d.x' := rad.add (by5 u)
  have dz : HasDifZ (z p c) s 1 d.z' := (d1Z h.A_reg s).mul (a.add (by5 sh))
  have sz : HasDifZ (Half.Short.z p c) s 1 d.sz' := (d1Z h.A_reg s).mul a
  rw [torque, dz.difZ, dx.difZ, Half.Short.torque, sz.difZ]
  exact ⟨rfl,rfl⟩

end

omit [ArcTheory] [ElemTheory] in
theorem safe_shadows : Dial.Safe (fun u : Unit → K => Shadows (u ())) :=
  ⟨Shadows.one,Shadows.ofNat 2,Shadows.ofNat 5,
    Shadows.add, Shadows.sub, Shadows.neg, Shadows.mul, Shadows.div, fun h => h.pow 2⟩

variable [J.ModelTheory]

theorem pass_zoom (h : Wing.Law p w) (t : Tracks p q) (r : q.Valid)
    {c s a x} (ca : Shadows c a) (sx : Shadows s x) :
    Dial.Pass (fun u => Shadows (u ())) (fun _ => meter p c s) (gauge q a x) := by
  have b := (t.psi sx).sub (t.psi ca)
  have y := Six.base t.ρ sx
  have y0 := Six.base t.ρ ca
  refine safe_shadows.pass (r.A_pos x).ne'
    (Six.base t.A sx) (Six.first t.A sx) (Six.base t.B sx)
    (Six.base t.ξ sx) (Six.first t.ξ sx)
    (t.drift sx) (t.drift ca) ((y0.mul y).mul b.sin) ?_
  simp only [meter, gauge, (velocity_real r a x).deriv, (velocity_zoom h t c s).difZ]
  exact y0.mul (((Six.first t.ρ sx).mul b.sin).add (b.cos.div y (r.ρ_pos x).ne'))

omit [ArcTheory] [ElemTheory] [J.ModelTheory] in
theorem around {c a r ρ s} (ca : Shadows (c : K) a) (rr : Shadows (r : K) ρ)
    (d : |s-c| ≤ r) :
    ∃ x, Shadows s x ∧ |x-a| ≤ ρ := by
  have l : Limited (s-c) := rr.limited.of_abs_le (d.trans (le_abs_self _))
  have l' := l.add ca.limited
  rw [sub_add_cancel] at l'
  obtain ⟨x,sx⟩ := l'
  exact ⟨x,sx,(sx.sub ca).abs.le rr d⟩

omit [ArcTheory] [ElemTheory] [J.ModelTheory] in
theorem threshold : Shadows (1/100 : K) (1/100) :=
  Shadows.one.div (.ofNat 100) (by norm_num)

theorem long_zoom (h : Wing.Law p w) (t : Tracks p q) (r : q.Valid)
    {c a} (ca : Shadows c a) (l : Long q a) : Half.Test p c := by
  intro s d
  obtain ⟨x,sx,dx⟩ := around ca (Shadows.pi_const.div (.ofNat 2) (by norm_num)) d
  have m := pass_zoom h t r ca sx
  obtain ⟨u,v⟩ := l x dx
  rw [← (meter_zoom h t c s).1]
  exact ⟨(threshold.lt m.area u).le, (m.torque.lt threshold.neg v).le⟩

theorem short_zoom (h : Wing.Law p w) (t : Tracks p q) (r : q.Valid)
    {c a d δ} (ca : Shadows c a) (l : Short q a δ) (le : d ≤ K.real δ) :
    Half.Short.Test p c d := by
  intro s ds
  obtain ⟨x,sx,dx⟩ := around ca ((Shadows.ofNat 2).mul (.real δ)) (ds.trans (by gcongr))
  have m := pass_zoom h t r ca sx
  obtain ⟨u,v⟩ := l x dx
  rw [← (meter_zoom h t c s).2]
  exact ⟨(threshold.lt m.shortArea u).le, (m.shortTorque.lt threshold.neg v).le⟩

end

/-! ## Finite tests -/

theorem lock [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [ElemTheory] [J.ModelTheory] : Theory := by
  constructor
  intro M q short m h
  obtain ⟨δ,d,S,e⟩ := sampling M h.jcond.toValid (P := Secure short)
    (fun r => r.secure h)
  refine ⟨⟨majorant M,δ,S⟩, d, ?_⟩
  intro _ p w law b fit
  obtain ⟨g, ed, t⟩ := capture law b m
  have r := ed.toValid
  have z := e g ed (fit.test t)
  refine ⟨{law with has_model := ⟨g,z.jcond,t.toModels⟩}, ?_, fun _ => majorize law b m, ?_⟩
  · exact ⟨long_zoom law t r (Shadows.pi_const.div (.ofNat 2) (by norm_num)) z.half,
      long_zoom law t r
        (((Shadows.ofNat 3).mul .pi_const).div (.ofNat 2) (by norm_num)) z.half'⟩
  · intro s a l
    exact ⟨short_zoom law t r .zero (z.brief s).1 l,
      short_zoom law t r .pi_const (z.brief s).2 l⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.Anchor.lock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Anchor
