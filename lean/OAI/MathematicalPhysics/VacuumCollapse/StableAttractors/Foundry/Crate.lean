module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PulseAPI
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSteps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Crating the remote corrections

Pure profile argument. Remote.2: how to add arbitrarily many longitudinal
vanishing moments by a very late correction which is tiny after
rescaling. Our corrections automatically come with explicit compact
primitives (finite but arbitrarily many). We control the cost by shipping
the correction *by itself* to the unit scale using the echo action.

`pack`: for a fixed number `n` of additional primitives, and norm order
`q` within budget, get corrections in a sequence, tending to zero after
shipping (in that norm). No uniformity needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Set Filter Topology Cyl

variable {c : Source.Config}

open Source Wedge

/-- Later than any echo hitting the upper edge at small angular radius. -/
@[expose] public def Late (v : Rates) (C : ℝ) (φ : Profile) : Prop :=
  ∀ x ∈ tsupport φ, C * rho v (X.tail x) < x 0

/-- Ship into a fixed box away from the origin though not away from the axis. -/
@[expose] public def locker : Set (X 3) := {x | x 0 ∈ Icc 1 2 ∧ ‖X.tail x‖ ≤ 1}

namespace Crate
open Extensions
open scoped Est PD

def tube (I : Set ℝ) (K : Set (X 2)) : Set (X 3) :=
  {x | x 0 ∈ I ∧ X.tail x ∈ K}

theorem compact_tube {I K} (hi : IsCompact I) (hk : IsCompact K) :
    IsCompact (tube I K) :=
  (X.consEquiv 2).symm.toHomeomorph.isCompact_preimage.mpr (hi.prod hk)

public theorem compact_locker : IsCompact locker :=
  compact_tube (K := {x | ‖x‖ ≤ 1}) isCompact_Icc (by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : X 2) 1)

/-! ## Diagonal changes of variable -/

def diag (b x : X 3) : X 3 := fun i => b i * x i

@[local est]
theorem diag_reg (b x : X 3) {k : ℕ∞} : CAt k (diag b) x := by unfold diag; est

theorem pds_diag (b x : X 3) (w : List (Fin 3)) {f : Profile}
    (hf : ∀ y, CAt ⊤ f y) :
    pds w (fun y => f (diag b y)) x =
      (w.map b).prod • pds w f (diag b x) := by
  have e y i : pd i (diag b) y = b i • axis (X 3) i := by
    funext j
    unfold diag
    pdiff
    by_cases h : j = i <;> simp [h]
  rw [pds_steps id b (fun _ => (diag_reg b _).diff1) e w ((hf _).lower le_top),
    List.map_id]

/-! ## Primitive from −∞ -/

def up (A : ℝ) (f : Profile) : Profile :=
  fun x => ∫ t in -A..x 0, f (X.cons t (X.tail x))

variable {A : ℝ} {f φ ψ : Profile}

theorem up_reg (hf : ∀ y, CAt ⊤ f y) (A : ℝ) (x : X 3) :
    CAt ⊤ (up A f) x :=
  contDiffAt_intervalIntegral' (f := fun _ => -A) (g := fun y => y 0)
    (c := fun z => f (X.cons z.2 (X.tail z.1)))
    contDiffAt_const (by fun_prop) (fun _ _ => by change CAt _ _ _; est)

theorem slice (hf : ∀ y, CAt ⊤ f y) (z : X 2) :
    Continuous (fun t => f (X.cons t z)) :=
  (continuous_iff_continuousAt.mpr fun _ => (hf _).continuousAt).comp (by fun_prop)

theorem pd_up (hf : ∀ y, CAt ⊤ f y) (A : ℝ) : pd 0 (up A f) = f := by
  funext x
  let t := x 0
  let z := X.tail x
  have hx : X.cons t z = x := X.cons_tail x
  rw [← hx]
  apply ((up_reg hf A _).diff le_top).along_time.unique
  simpa [up] using
    ((slice hf z).integral_hasStrictDerivAt (-A) t).hasDerivAt

def squish (h : ℝ) (x : X 3) : X 3 := X.cons (h * x 0) (X.tail x)

variable {K : Set (X 2)} {n : ℕ}

/-- A primitive with no left tail. The (polynomial) right tail
is smooth at scale `h⁻¹`, after multiplying by `h^n`. -/
structure Bag (A : ℝ) (K : Set (X 2)) (φ : Profile) (n : ℕ) (ψ : Profile) : Prop where
  smooth (x) : CAt ⊤ ψ x
  eq : pds (List.replicate n 0) ψ = φ
  van (x) : x 0 ≤ -A ∨ X.tail x ∉ K → ψ x = 0
  right : ∃ g : ℝ × X 3 → X 2, (∀ y, CAt ⊤ g y) ∧
    ∀ h x, A ≤ x 0 → g (h, squish h x) = h ^ n • ψ x

/-- One more primitive. On the right tail use an integral from
the threshold A; under longitudinal rescaling, the extra `h`
accounts for change of variables. -/
theorem Bag.up (b : Bag A K φ n ψ) :
    Bag A K φ (n+1) (up A ψ) := by
  refine ⟨up_reg b.smooth _, ?_, ?_, ?_⟩
  · rw [List.replicate_add, pds_append]
    change pds _ (pd 0 (Crate.up A ψ)) = _
    rw [pd_up b.smooth, b.eq]
  · intro x hx
    unfold Crate.up
    apply (intervalIntegral.integral_congr (g := fun _ => 0) _).trans (by simp)
    intro t ht
    apply b.van
    rcases hx with h | h
    · rw [uIcc_of_ge h] at ht
      exact Or.inl (by simpa using ht.2)
    · exact Or.inr (by simpa)
  obtain ⟨g, hg, eg⟩ := b.right
  let G (z : ℝ × X 3) (t : ℝ) := g (z.1, X.cons t (X.tail z.2))
  refine ⟨fun z => z.1 ^ (n+1) • Crate.up A ψ (X.cons A (X.tail z.2)) +
    (∫ t in z.1 * A..z.2 0, G z t), ?_, ?_⟩
  · intro z
    refine ContDiffAt.add ?_ (contDiffAt_intervalIntegral' (c := fun z => G z.1 z.2)
      (f := fun w => w.1 * A) (g := fun w => w.2 0) (by fun_prop) (by fun_prop)
      (fun _ _ => by unfold G; change CAt _ _ _; est))
    have r := up_reg b.smooth A
    change CAt _ _ _
    est
  · intro h x hx
    simp only [G, squish, Crate.up, X.tail_cons, X.cons_zero]
    rw [← intervalIntegral.smul_integral_comp_mul_left]
    have e : (∫ t in A..x 0, g (h, X.cons (h*t) (X.tail x))) =
        h ^ n • ∫ t in A..x 0, ψ (X.cons t (X.tail x)) := by
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx]
      intro t ht
      simpa [squish] using eg h (X.cons t (X.tail x)) (by simpa using ht.1)
    have i := slice b.smooth (X.tail x)
    rw [e, smul_smul, ← pow_succ', ← smul_add,
      intervalIntegral.integral_add_adjacent_intervals
        (i.intervalIntegrable _ _) (i.intervalIntegrable _ _)]

structure Boxed (A : ℝ) (K : Set (X 2)) (φ : Profile) : Prop where
  compact : IsCompact K
  off : 0 ∉ K
  valid : Valid φ
  supp : tsupport φ ⊆ tube (Ioo (-A) A) K

theorem Boxed.bag (B : Boxed A K φ) (n : ℕ) :
    ∃ ψ, Bag A K φ n ψ := by
  induction n with
  | succ n ih => obtain ⟨_, h⟩ := ih; exact ⟨_, h.up⟩
  | zero =>
    refine ⟨φ, B.valid.reg, rfl, ?_, (fun _ => 0), (fun _ => contDiffAt_const), ?_⟩
    · intro x hx
      by_contra h
      have b := B.supp (subset_tsupport _ h)
      exact hx.elim (not_le.mpr b.1.1) (fun k => k b.2)
    · intro _ x hx
      simp only [pow_zero, one_smul]
      symm
      by_contra h
      exact not_lt.mpr hx (B.supp (subset_tsupport _ h)).1.2

theorem boxed (v : Valid φ) : ∃ A K, Boxed A K φ := by
  have c : IsCompact (tsupport φ) := v.compact
  obtain ⟨A, hA⟩ := c.exists_bound_of_continuousOn
    (f := fun x => x 0) (by fun_prop)
  refine ⟨A+1, X.tail '' tsupport φ, c.image (by fun_prop), ?_, v, ?_⟩
  · rintro ⟨x, hx, e⟩
    exact v.offAxis x hx e
  · intro x hx
    exact ⟨abs_lt.mp ((hA x hx).trans_lt (lt_add_one A)), mem_image_of_mem _ hx⟩

/-! ## Cutting off -/

def curtain (x : ℝ) := 1 - Real.smoothTransition (x - 1)

@[local est]
theorem curtain_reg (x : ℝ) : CAt ⊤ curtain x :=
  contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const))

theorem curtain_one {x} (hx : x ≤ 1) : curtain x = 1 := by
  simp [curtain, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

theorem curtain_zero {x} (hx : 2 ≤ x) : curtain x = 0 := by
  have e : 1 ≤ x-1 := by linarith
  simp [curtain, Real.smoothTransition.one_of_one_le e]

def wrap (ψ : Profile) (h : ℝ) : Profile := fun x => curtain (h * x 0) • ψ x

/-- At longitudinal distance `~ 1/h` cut off the n-th primitive;
this is the difference made in the profile. -/
def delta (n : ℕ) (φ ψ : Profile) (h : ℝ) : Profile :=
  pds (List.replicate n 0) (wrap ψ h) - φ

theorem Bag.wrap_reg (b : Bag A K φ n ψ) (h : ℝ) (x : X 3) :
    CAt ⊤ (wrap ψ h) x := by
  have := b.smooth x
  unfold wrap
  est

theorem wrap_valid (B : Boxed A K φ) (b : Bag A K φ n ψ) {h : ℝ} (hp : 0 < h) :
    Valid (wrap ψ h) := by
  have c := compact_tube (I := Icc (-A) (2 / h)) isCompact_Icc B.compact
  refine Valid.mk' ⟨c, fun x hx e => B.off (e ▸ hx.2)⟩ (b.wrap_reg _) ?_
  refine closure_minimal ?_ c.isClosed
  intro x hx
  change curtain _ • ψ x ≠ 0 at hx
  obtain ⟨u, v⟩ := smul_ne_zero_iff.mp hx
  have h₁ : -A < x 0 := not_le.mp fun e => v (b.van x (.inl e))
  have h₂ : h * x 0 < 2 := not_le.mp fun e => u (curtain_zero e)
  exact ⟨⟨h₁.le, (le_div_iff₀' hp).mpr h₂.le⟩, by_contra fun e => v (b.van x (.inr e))⟩

theorem delta_supp (B : Boxed A K φ) (b : Bag A K φ n ψ) {h : ℝ}
    (hp : 0 < h) (ha : h * A ≤ 1) :
    tsupport (delta n φ ψ h) ⊆ tube (Icc (1 / h) (2 / h)) K := by
  refine closure_minimal ?_ (compact_tube isCompact_Icc B.compact).isClosed
  intro x hx
  change pds _ _ x - φ x ≠ 0 at hx
  have c : ContinuousAt (fun y : X 3 => h * y 0) x := by apply Continuous.continuousAt; fun_prop
  have h₁ : 1 ≤ h * x 0 := by
    by_contra! e
    have u : wrap ψ h =ᶠ[𝓝 x] ψ := by
      filter_upwards [c.eventually (gt_mem_nhds e)] with y (hy : _ < _)
      simp [wrap, curtain_one hy.le]
    exact hx (by rw [pds_congr _ u, b.eq, sub_self])
  have v : φ x = 0 := by
    by_contra e
    exact (B.supp (subset_tsupport _ e)).1.2.not_ge
      (le_of_mul_le_mul_left (ha.trans h₁) hp)
  have nz (e : wrap ψ h =ᶠ[𝓝 x] fun _ => 0) : False :=
    hx (by rw [pds_congr _ e, pds_zero, v, sub_self])
  refine ⟨⟨(div_le_iff₀' hp).mpr h₁, (le_div_iff₀' hp).mpr ?_⟩, ?_⟩
  · by_contra! e
    apply nz
    filter_upwards [c.eventually (lt_mem_nhds e)] with y (hy : _ < _)
    simp [wrap, curtain_zero hy.le]
  · by_contra e
    have t : ContinuousAt X.tail x := by apply Continuous.continuousAt; fun_prop
    apply nz
    filter_upwards [t.eventually (B.compact.isClosed.isOpen_compl.mem_nhds e)] with y hy
    simp [wrap, b.van y (.inr hy)]

theorem delta_valid (B : Boxed A K φ) (b : Bag A K φ n ψ) {h : ℝ}
    (hp : 0 < h) (ha : h * A ≤ 1) : Valid (delta n φ ψ h) :=
  Valid.mk' ⟨compact_tube isCompact_Icc B.compact, fun _ hx e => B.off (e ▸ hx.2)⟩
    (fun x => ((b.wrap_reg _ x).pds _ le_top).sub (B.valid.reg x))
    (delta_supp B b hp ha)

def zdiag (h : ℝ) : X 3 := X.cons h (fun _ => 1)

theorem zdiag_apply (h x) : diag (zdiag h) x = squish h x := by
  funext i
  cases i using Fin.cases <;> simp [diag, zdiag, squish, X.tail]

theorem pds_scale (a : ℝ) (w) (x) {f : Profile} (hf : CAt ⊤ f x) :
    pds w (fun y => a • f y) x = a • pds w f x :=
  pds_clm (a • ContinuousLinearMap.id ℝ (X 2)) w (hf.lower le_top)

/-- Smooth shape through reciprocal distance zero. Differentiate
the smooth right-tail formula (times curtain-minus-one) n times
longitudinally; each derivative supplies an `h`, as needed. -/
theorem shape (b : Bag A K φ n ψ) :
    ∃ G : ℝ × X 3 → X 2, (∀ y, CAt ⊤ G y) ∧
      ∀ h : ℝ, 0 < h → h * A ≤ 1 →
        ∀ x, delta n φ ψ h x = G (h, squish h x) := by
  obtain ⟨g, hg, eg⟩ := b.right
  let F (y : ℝ × X 3) := (curtain (y.2 0)-1) • g y
  have hf (y) : CAt ⊤ F y := by unfold F; est
  let w : List (Fin 3) := List.replicate n 0
  refine ⟨pds (w.map Sum.inr) F, fun y => (hf y).pds _ le_top, ?_⟩
  intro h hp ha x
  have e : (fun y => F (h, diag (zdiag h) y)) =
      fun y => h ^ n • (wrap ψ h y - ψ y) := by
    funext y
    simp only [zdiag_apply, F, wrap]
    have d : squish h y 0 = h * y 0 := by simp [squish]
    rw [d]
    rcases le_total A (y 0) with l | l
    · rw [eg _ _ l, smul_comm, sub_smul, one_smul]
    · rw [curtain_one ((mul_le_mul_of_nonneg_left l hp.le).trans ha)]
      simp
  have hf' (y) : CAt ⊤ (fun z => F (h, z)) y := (hf _).chain (f := fun z => (h, z)) (by est)
  have z := pds_diag (zdiag h) x w hf'
  change pds w (fun y => F (h, diag (zdiag h) y)) x = _ at z
  have d : (w.map (zdiag h)).prod = h ^ n := by simp [w, zdiag]
  rw [zdiag_apply, pds_right w ((hf _).lower le_top), d, e,
    pds_scale _ _ _ ((b.wrap_reg _ _).sub (b.smooth x)),
    pds_sub _ ((b.wrap_reg _ _).lower le_top) ((b.smooth x).lower le_top),
    show pds w ψ = φ from b.eq] at z
  exact smul_right_injective _ (pow_pos hp n).ne' z

/-! ## Smallness after echo -/

/-- Only angular costs after shipping. -/
def tax (v : Rates) : X 3 := X.cons 0 (αs v)

def bloat (v : Rates) (h : ℝ) : X 3 := fun i => h ^ (-tax v i)

variable {v : Rates}

theorem squash {h : ℝ} (hp : 0 < h) (x : X 3) :
    squish h (dil v h⁻¹ x) = diag (bloat v h) x := by
  funext i
  cases i using Fin.cases with
  | zero => simp [diag, bloat, tax, squish, mul_inv_cancel_left₀ hp.ne']
  | succ i =>
    simp only [diag, bloat, tax, squish, X.cons_succ, tail_dil, adil,
      Real.rpow_neg hp.le, Real.inv_rpow hp.le, X.tail]

theorem affordable (hw : Weights v) {q : ℕ} (hq : q / (100 : ℝ) < m v + c.moments)
    (w : List (Fin 3)) (hl : w.length ≤ q) :
    0 < m v + c.moments - (w.map (tax v)).sum := by
  have bound (l : List (Fin 3)) : (l.map (tax v)).sum ≤ l.length / (100 : ℝ) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have h : tax v i < 0.01 := by
        cases i using Fin.cases with
        | zero => norm_num [tax]
        | succ i => simpa [tax] using (hw i).2
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [ih, h]
  exact sub_pos.mpr ((bound w).trans_lt ((by gcongr : (w.length : ℝ)/100 ≤ q/100).trans_lt hq))

abbrev Params := ℝ × ℝ × ℝ

def lift (G : ℝ × X 3 → X 2) (z : Params × X 3) : X 2 :=
  let p := G (z.1.1, z.2)
  ![z.1.2.1 * p 0 - z.1.2.2 * p 1, z.1.2.2 * p 0 + z.1.2.1 * p 1]

def dep (v : Rates) (s : ℝ) := Real.exp (v.κ * s)

def params (v : Rates) (s : ℝ) : Params :=
  (dep v s, Real.cos (2 * v.ω * s), Real.sin (2 * v.ω * s))

/-- After echo and differentiating, show the correction is small
power times a continuous function of:
* reciprocal distance, sine and cosine of rotation angle;
* the argument with angular dilation undone (`bloat`).
So on support all arguments range over a fixed compact. -/
theorem echo_shape (c : Config) (v : Rates) (b : Bag A K φ n ψ)
    (w : List (Fin 3)) :
    ∃ F : Params × X 3 → X 2, Continuous F ∧
      ∀ s : ℝ, dep v s * A ≤ 1 → ∀ x,
        pds w (echo c v s (delta n φ ψ (dep v s))) x =
          dep v s ^ (m v + c.moments - (w.map (tax v)).sum) •
            F (params v s, diag (bloat v (dep v s)) x) := by
  obtain ⟨G, hG, eG⟩ := shape b
  have hg (z) : CAt ⊤ (lift G) z := by
    rw [CAt, contDiffAt_pi]
    intro i
    change CAt ⊤ (fun y => lift G y i) z
    fin_cases i <;>
      simp only [lift, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Matrix.cons_val_zero] <;> est
  refine ⟨pds (w.map Sum.inr) (lift G),
    continuous_iff_continuousAt.mpr fun z =>
      ((hg z).pds (l := 0) _ le_top).continuousAt, ?_⟩
  intro s hs x
  let h := dep v s
  have hp : 0 < h := Real.exp_pos _
  let f (y) := lift G (params v s, y)
  have hf (y) : CAt ⊤ f y := (hg _).chain (f := fun y => (params v s, y)) (by est)
  have e : echo c v s (delta n φ ψ h) =
      fun y => h ^ (m v + c.moments) • f (diag (bloat v h) y) := by
    funext y
    change h ^ (m v + c.moments) • rot _ (delta n φ ψ h (dil v h⁻¹ y)) = _
    rw [eG h hp hs, squash hp]
    rfl
  have prod (l : List (Fin 3)) :
      (l.map (bloat v h)).prod = h ^ (-(l.map (tax v)).sum) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, neg_add, Real.rpow_add hp]
      rfl
  rw [e, pds_scale _ _ _ ((hf _).chain (diag_reg (bloat v h) _)),
    pds_diag _ _ _ hf, smul_smul, prod, ← Real.rpow_add hp]
  unfold f
  rw [pds_right _ ((hg _).lower le_top)]
  rfl

variable {s : ℋ ℝ}

/-- The echoed support, measured before the angular dilation,
lies in a fixed compact. -/
theorem scaled_supp (B : Boxed A K φ) (b : Bag A K φ n ψ) {s : ℝ}
    (ha : dep v s * A ≤ 1) {x : X 3}
    (hx : x ∈ tsupport (echo c v s (delta n φ ψ (dep v s)))) :
    diag (bloat v (dep v s)) x ∈ tube (Icc 1 2) K := by
  let h := dep v s
  have hp : 0 < h := Real.exp_pos _
  let y := dil v h⁻¹ x
  have e : y ∈ tube (Icc (1/h) (2/h)) K := delta_supp B b hp ha (echo_tsupport hx)
  rw [← squash hp]
  change squish h y ∈ _
  refine ⟨?_, by simpa [squish] using e.2⟩
  simpa [squish] using
    show h * y 0 ∈ Icc 1 2 from ⟨(div_le_iff₀' hp).mp e.1.1, (le_div_iff₀' hp).mp e.1.2⟩

theorem cv_params (hs : Cv (dep v s) 0) : ∃ p, Cv (params v s) p := by
  obtain ⟨a, -, ha⟩ := exists_cv_mem isCompact_Icc (Ev.all
    ⟨Real.neg_one_le_cos (2 * v.ω * s), Real.cos_le_one _⟩)
  obtain ⟨b, -, hb⟩ := exists_cv_mem isCompact_Icc (Ev.all
    ⟨Real.neg_one_le_sin (2 * v.ω * s), Real.sin_le_one _⟩)
  exact ⟨_, hs.prodMk_nhds (ha.prodMk_nhds hb)⟩

theorem small (B : Boxed A K φ) (b : Bag A K φ n ψ)
    (hw : Weights v) {q : ℕ} (hq : q / (100 : ℝ) < m v + c.moments)
    (hs : Cv (dep v s) 0) (ha : Ev (dep v s * A ≤ 1))
    (ε : ℝ) (hε : 0 < ε) :
    Ev (CBd q (echo c v s (delta n φ ψ (dep v s))) ε) := by
  let g : ℋ Profile := echo c v s (delta n φ ψ (dep v s))
  refine Ev.cBd (fun x => ha.mono fun ha =>
    (((delta_valid B b (Real.exp_pos _) ha).echo c v s).reg x).lower le_top)
    (.all hε.le) fun w hl x hx => ?_
  obtain ⟨p, hp⟩ := cv_params hs
  obtain ⟨y, -, hy⟩ := exists_cv_mem (compact_tube isCompact_Icc B.compact)
    ((ha.and hx).mono (fun h => scaled_supp B b h.1 h.2))
  have cost := affordable hw hq w hl
  obtain ⟨F, hF, eF⟩ := echo_shape c v b w
  have h := (hs.rpow_const (.inr cost.le)).smul
    (Cv.post (hp.prodMk_nhds hy) hF.continuousAt)
  rw [Real.zero_rpow cost.ne', zero_smul] at h
  have hz : Cv (pds w g x) 0 :=
    Cv.congr_ev h (ha.mono fun h => (eF s h x).symm)
  exact hz.norm.eventually (ge_mem_nhds (by simpa))

theorem stowed (B : Boxed A K φ) (b : Bag A K φ n ψ) (hw : Weights v)
    (hs : Cv (dep v s) 0) (ha : Ev (dep v s * A ≤ 1)) :
    Ev (tsupport (echo c v s (delta n φ ψ (dep v s))) ⊆ locker) := by
  suffices h : Ev (∀ y ∈ K, ‖adil v (dep v s) y‖ ≤ 1) by
    evt [ha, h] with ha h
    intro x hx
    have hp : 0 < dep v s := Real.exp_pos _
    have r := scaled_supp B b ha hx
    rw [← squash hp] at r
    have a : adil v (dep v s)⁻¹ (X.tail x) ∈ K := by simpa [squish] using r.2
    exact ⟨by simpa [squish, mul_inv_cancel_left₀ hp.ne'] using r.1,
      by simpa [adil_adil_inv hp] using h _ a⟩
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  obtain ⟨p, -, hp⟩ := exists_cv_mem B.compact hy
  have hz : Cv (adil v (dep v s) y) 0 := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h := (hs.rpow_const (.inr (hw i).1.le)).mul (tendsto_pi_nhds.mp hp i)
    rw [Real.zero_rpow (hw i).1.ne', zero_mul] at h
    exact h
  exact hz.norm.eventually (ge_mem_nhds (by simp))

theorem late (B : Boxed A K φ) (b : Bag A K φ n ψ) (hw : Weights v)
    (hs : Cv (dep v s) 0) (ha : Ev (dep v s * A ≤ 1)) (C : ℝ) :
    Ev (Late v C (delta n φ ψ (dep v s))) := by
  suffices h : Ev (∀ y ∈ K, dep v s * (C * rho v y) < 1) by
    evt [ha, h] with ha h
    have hp : 0 < dep v s := Real.exp_pos _
    intro x hx
    have r := delta_supp B b hp ha hx
    exact ((lt_div_iff₀' hp).mpr (h _ r.2)).trans_le r.1.1
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  obtain ⟨p, -, hp⟩ := exists_cv_mem B.compact hy
  exact (hs.mul ((Cv.post hp hw.rho_reg.continuous.continuousAt).const_mul C)).eventually
    (gt_mem_nhds (by simp))

/-! ## The correction theorem -/

/-- A remote correction to the profile, irrespective of echoes. -/
public structure Correction (v : Rates) (φ : Profile) (n : ℕ) (C : ℝ)
    (δ : Profile) : Prop where
  valid : Valid δ
  late : Late v C δ
  moments : ∃ ψ, Valid ψ ∧ pds (List.replicate n 0) ψ = φ + δ

/-- Obtain remote profile corrections tending to zero after re-echoing. -/
public theorem pack {L : ℝ} (hL : 0 < L) (hw : Weights v) (hv : 0 < v.κ)
    (h : Valid φ) (n q : ℕ) (hq : q / (100 : ℝ) < m v + c.moments)
    (C : ℝ) :
    let ship : ℋ (Profile → Profile) := echo c v (-(Cur.n * L))
    ∃ δ : ℋ Profile, Ev (Correction v φ n C δ) ∧
      Ev (tsupport (ship δ) ⊆ locker) ∧
      ∀ ε > 0, Ev (CBd q (ship δ) ε) := by
  intro ship
  obtain ⟨A, K, B⟩ := boxed h
  obtain ⟨ψ, b⟩ := B.bag n
  let s : ℋ ℝ := -(Cur.n * L)
  have hs : Cv (dep v s) 0 :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atBot_iff.mpr
      ((tendsto_natCast_atTop_atTop.comp follows_n).atTop_mul_const hL)).const_mul_atBot hv)
  have ha : Ev (dep v s * A ≤ 1) := (hs.mul_const A).eventually (ge_mem_nhds (by simp))
  refine ⟨_, ?_, stowed B b hw hs ha, small B b hw hq hs ha⟩
  evt [ha, late B b hw hs ha C] with ha hl
  have hp : 0 < dep v s := Real.exp_pos _
  exact ⟨delta_valid B b hp ha, hl,
    ⟨_, wrap_valid B b hp, (add_sub_cancel _ _).symm⟩⟩

end Crate

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry
