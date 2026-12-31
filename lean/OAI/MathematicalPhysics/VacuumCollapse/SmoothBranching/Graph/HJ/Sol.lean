module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Hamilton--Jacobi solutions

This is the interface for the comparison arguments in the block iteration
constructing the null graph. See `Comparison` below and
`Comparison.lean` in this directory for the proof.

Time is real, space a normed vector space; we work on the open ball
of radius 10. Solutions are classical, derivatives taken in the ambient
space (even at slab endpoints). The dependent variables—height and
gradient—already incorporate scaling. The gradient variable has an extra
factor `τ` in the scaling. The Hamiltonian `H` is normalized so that
`∂ₜ u(t, x) = H(t, x, u, τ ∂ₓu)`. There is a comparison principle on compact
time intervals; for lateral boundary control we arrange that `H` is independent
of the gradient outside a smaller ball.

Crucially, there is also an invariant region for heights with bounded spatial slope:
stay in the unit box, and additionally stay above a certain timelike anchor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Y" => ℝ × (E →L[ℝ] ℝ)

open ContinuousLinearMap in
/-- The HJ equation together with the contact condition at a point. -/
def SolAt (τ : ℝ) (H : ℝ × E × Y → ℝ) (u : ℝ × E → Y) (q : ℝ × E) : Prop :=
  HasFDerivAt (fun r => (u r).1)
    (H (q.1, q.2, u q) • fst ℝ ℝ E + τ⁻¹ • (u q).2.comp (snd ℝ ℝ E)) q

/-- Classical solution on a slab. -/
structure Sol (τ : ℝ) (H : ℝ × E × Y → ℝ) (u : ℝ × E → Y) (I : Set ℝ) : Prop where
  sol (t : ℝ) (ht : t ∈ I) (x : E) (hx : ‖x‖ < 10) : SolAt τ H u (t, x)
  cts (t : ℝ) (ht : t ∈ I) (x : E) (hx : ‖x‖ < 10) : ContinuousAt u (t, x)

/-- Regularity hypotheses used in comparison. -/
structure Reg (τ : ℝ) (H : ℝ × E × Y → ℝ) : Prop where
  pos : 0 < τ
  cd : ContDiff ℝ 1 H
  outer (t : ℝ) (x : E) (hx : 8 ≤ ‖x‖) (z : ℝ) (p : E →L[ℝ] ℝ) :
    H (t, x, z, p) = H (t, x, z, 0)

/-- Hypotheses to trap the height. The lower barrier for the neutral-contact problem
is allowed to fail near the anchor. A controlled-slope solution lying above the anchor
there is then above the lower barrier anyway. -/
structure Barriers (τ : ℝ) (H : ℝ × E × Y → ℝ) (I : Set ℝ) (K : ℝ) (a : ℝ → E × ℝ) :
    Prop where
  angle (t : ℝ) (ht : t ∈ I) : ‖(a t).1‖ < 8
  height (t : ℝ) (ht : t ∈ I) : |(a t).2| ≤ 1 / 3
  path (t : ℝ) (ht : t ∈ I) :
    ContinuousAt a t ∧ ∃ v : E × ℝ, HasDerivWithinAt a v (Ici t) t ∧
      ∀ p : E →L[ℝ] ℝ, ‖p‖ ≤ τ * K →
        v.2 < H (t, (a t).1, (a t).2, p) + τ⁻¹ * p v.1
  upper (t : ℝ) (ht : t ∈ I) (x : E) (hx : ‖x‖ < 10) : H (t, x, 1, 0) < 0
  lower (t : ℝ) (ht : t ∈ I) (x : E) (hx : ‖x‖ < 10)
      (h : 1 / 3 ≤ K * ‖x - (a t).1‖) : 0 < H (t, x, -1, 0)

/-- Slice in the unit height box, above the anchor. -/
structure Box (a : E × ℝ) (f : E → Y) : Prop where
  bound (x : E) (hx : ‖x‖ < 10) : |(f x).1| ≤ 1
  above : a.2 ≤ (f a.1).1

/-- Contact condition for a spatial section. -/
def LegendrianAt (τ : ℝ) (f : E → Y) (x : E) : Prop :=
  HasFDerivAt (fun y => (f y).1) (τ⁻¹ • (f x).2) x

/-- Contract for the comparison and trapping lemmas. -/
class Comparison : Prop where
  compare {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {τ s r : ℝ} {H : ℝ × F × ℝ × (F →L[ℝ] ℝ) → ℝ}
    {u v : ℝ × F → ℝ × (F →L[ℝ] ℝ)}
    (hu : Sol τ H u (Icc s r)) (hv : Sol τ H v (Icc s r)) (reg : Reg τ H)
    (hinit : ∀ x, ‖x‖ < 10 → (u (s, x)).1 ≤ (v (s, x)).1) :
    ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 → (u (t, x)).1 ≤ (v (t, x)).1
  inv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {τ K s r : ℝ} {H : ℝ × F × ℝ × (F →L[ℝ] ℝ) → ℝ}
    {u : ℝ × F → ℝ × (F →L[ℝ] ℝ)} {a : ℝ → F × ℝ}
    (hu : Sol τ H u (Icc s r)) (reg : Reg τ H) (b : Barriers τ H (Icc s r) K a)
    (slope : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 → ‖(u (t, x)).2‖ ≤ τ * K)
    (init : Box (a s) (fun x => u (s, x))) :
    ∀ t ∈ Icc s r, Box (a t) (fun x => u (t, x))

namespace Sol
export Comparison (compare inv)
end Sol

variable {τ K s r t : ℝ} {H : ℝ × E × ℝ × (E →L[ℝ] ℝ) → ℝ} {u v : ℝ × E → ℝ × (E →L[ℝ] ℝ)}
  {a : ℝ → E × ℝ} {x : E} {I J : Set ℝ}

lemma Sol.mono (h : Sol τ H u I) (ss : J ⊆ I) : Sol τ H u J :=
  ⟨fun t ht => h.sol t (ss ht), fun t ht => h.cts t (ss ht)⟩

lemma Barriers.mono (h : Barriers τ H I K a) (ss : J ⊆ I) : Barriers τ H J K a :=
  ⟨fun t ht => h.angle t (ss ht), fun t ht => h.height t (ss ht),
    fun t ht => h.path t (ss ht), fun t ht => h.upper t (ss ht),
    fun t ht => h.lower t (ss ht)⟩

lemma Barriers.init (h : Barriers τ H I K a) (t : ℝ) (ht : t ∈ I) :
    Box (a t) (fun _ => (1, 0)) :=
  ⟨fun _ _ => abs_one.le, (le_abs_self _).trans ((h.height t ht).trans (by norm_num))⟩

lemma SolAt.congr {q : ℝ × E} (h : SolAt τ H u q) (heq : v =ᶠ[𝓝 q] u) :
    SolAt τ H v q := by
  unfold SolAt
  rw [heq.self_of_nhds]
  exact HasFDerivAt.congr_of_eventuallyEq h (heq.mono fun _ => congrArg Prod.fst)

lemma SolAt.legendrian (h : SolAt τ H u (t, x)) :
    LegendrianAt τ (fun y => u (t, y)) x := by
  refine (HasFDerivAt.comp x h (hasFDerivAt_prodMk_right t x)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  change (_ : ℝ) • (0 : ℝ) + _ = _
  rw [smul_zero, zero_add]
  rfl

lemma SolAt.alongWithin {γ : ℝ → E} {γ' : E} (h : SolAt τ H u (t, γ t))
    (hg : HasDerivWithinAt γ γ' I t) :
    HasDerivWithinAt (fun r => (u (r, γ r)).1)
      (H (t, γ t, u (t, γ t)) + τ⁻¹ * (u (t, γ t)).2 γ') I t := by
  have h' := HasFDerivAt.comp_hasDerivWithinAt (f := fun s => (s, γ s)) t h
    ((hasDerivAt_id' t).hasDerivWithinAt.prodMk hg)
  change HasDerivWithinAt _ ((_ : ℝ) * 1 + _) I t at h'
  rwa [mul_one] at h'

lemma SolAt.along {γ : ℝ → E} {γ' : E} (h : SolAt τ H u (t, γ t)) (hg : HasDerivAt γ γ' t) :
    HasDerivAt (fun r => (u (r, γ r)).1)
      (H (t, γ t, u (t, γ t)) + τ⁻¹ * (u (t, γ t)).2 γ') t :=
  hasDerivWithinAt_univ.mp (h.alongWithin hg.hasDerivWithinAt)

lemma SolAt.time (h : SolAt τ H u (t, x)) :
    HasDerivAt (fun r => (u (r, x)).1) (H (t, x, u (t, x))) t := by
  have h' := h.along (hasDerivAt_const t x)
  rwa [map_zero, mul_zero, add_zero] at h'

lemma LegendrianAt.eq_of_germ {f g : E → Y}
    (hf : LegendrianAt τ f x) (hg : LegendrianAt τ g x) (hτ : τ ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, (f y).1 = (g y).1) : f x = g x :=
  Prod.ext h.self_of_nhds ((smul_right_inj (inv_ne_zero hτ)).mp
    (HasFDerivAt.unique hf (HasFDerivAt.congr_of_eventuallyEq hg h)))

open ContinuousLinearMap in
lemma LegendrianAt.slope {f : E → Y} (hf : LegendrianAt τ f x) (pos : 0 < τ)
    (d : DifferentiableAt ℝ f x) (bd : ‖fderiv ℝ f x‖ ≤ K) :
    ‖(f x).2‖ ≤ τ * K := by
  have e := HasFDerivAt.unique hf d.hasFDerivAt.fst
  rw [← inv_mul_le_iff₀ pos, ← Real.norm_of_nonneg (inv_nonneg.mpr pos.le),
    ← norm_smul, e]
  refine opNorm_le_bound _ ((norm_nonneg (fderiv ℝ f x)).trans bd) (fun v => (norm_fst_le _).trans ?_)
  exact (le_opNorm (fderiv ℝ f x) v).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))

open ContinuousLinearMap in
lemma SolAt.slope (h : SolAt τ H u (t, x)) (pos : 0 < τ)
    (d : DifferentiableAt ℝ u (t, x)) (bd : ‖fderiv ℝ u (t, x)‖ ≤ K) :
    ‖(u (t, x)).2‖ ≤ τ * K := by
  have hx := d.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  apply h.legendrian.slope pos hx.differentiableAt
  rw [show (fun y => u (t, y)) = u ∘ Prod.mk t from rfl, hx.fderiv]
  exact ((opNorm_comp_le ..).trans (mul_le_of_le_one_right (norm_nonneg _)
    (norm_inr_le_one ..))).trans bd

lemma Sol.uniq [ProperSpace E] [Comparison]
    (hu : Sol τ H u (Icc s r)) (hv : Sol τ H v (Icc s r)) (reg : Reg τ H)
    (init : ∀ x, ‖x‖ < 10 → (u (s, x)).1 = (v (s, x)).1)
    (t : ℝ) (ht : t ∈ Icc s r) (x : E) (hx : ‖x‖ < 10) :
    u (t, x) = v (t, x) := by
  apply (hu.sol t ht x hx).legendrian.eq_of_germ (hv.sol t ht x hx).legendrian reg.pos.ne'
  refine (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono fun y hy => ?_
  exact le_antisymm (hu.compare hv reg (fun x hx => (init x hx).le) t ht y hy)
    (hv.compare hu reg (fun x hx => (init x hx).ge) t ht y hy)

/-! ### Time translation of functions and solutions -/

section Shift

variable {A F : Type*}

/-- Translation of time by `s`, i.e., putting the new origin at `s`. -/
def shift (s : ℝ) (f : ℝ × A → F) (q : ℝ × A) : F :=
  f (s + q.1, q.2)

lemma shift_zero (f : ℝ × A → F) : shift 0 f = f := by
  funext q
  rw [shift, zero_add]

lemma shift_shift (s t : ℝ) (f : ℝ × A → F) :
    shift t (shift s f) = shift (s + t) f := by
  funext q
  change f (s + (t + q.1), _) = _
  rw [← add_assoc]
  rfl

variable {f : ℝ × A → F} {q : ℝ × A}

lemma shift_continuousAt [TopologicalSpace A] [TopologicalSpace F]
    (h : ContinuousAt f (s + q.1, q.2)) : ContinuousAt (shift s f) q :=
  h.comp (g := f) (x := q) (f := fun r : ℝ × A => (s + r.1, r.2))
    ((continuousAt_const.add continuousAt_fst).prodMk continuousAt_snd)

private lemma shift_point [AddMonoid A] (s : ℝ) (q : ℝ × A) :
    (s, (0 : A)) + q = (s + q.1, q.2) := by
  cases q
  rw [Prod.mk_add_mk, zero_add]

lemma shift_eq [AddMonoid A] (s : ℝ) (f : ℝ × A → F) :
    shift s f = fun q => f ((s, 0) + q) := by
  funext q
  rw [shift_point]
  rfl

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞}

lemma shift_contDiffAt (h : ContDiffAt ℝ n f (s + q.1, q.2)) :
    ContDiffAt ℝ n (shift s f) q :=
  h.comp (f := fun r => (s + r.1, r.2)) q
    ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd)

lemma shift_contDiff (s : ℝ) (h : ContDiff ℝ n f) : ContDiff ℝ n (shift s f) :=
  contDiff_iff_contDiffAt.mpr fun _ => shift_contDiffAt h.contDiffAt

lemma shift_hasFDerivAt {d : (ℝ × A) →L[ℝ] F} (h : HasFDerivAt f d (s + q.1, q.2)) :
    HasFDerivAt (shift s f) d q := by
  rwa [shift_eq, hasFDerivAt_comp_add_left, shift_point]

lemma fderiv_shift (s : ℝ) (f : ℝ × A → F) (q : ℝ × A) :
    fderiv ℝ (shift s f) q = fderiv ℝ f (s + q.1, q.2) := by
  rw [shift_eq, fderiv_comp_add_left, shift_point]

lemma iteratedFDeriv_shift (k : ℕ) (s : ℝ) (f : ℝ × A → F) (q : ℝ × A) :
    iteratedFDeriv ℝ k (shift s f) q = iteratedFDeriv ℝ k f (s + q.1, q.2) := by
  rw [shift_eq, iteratedFDeriv_comp_add_left, shift_point]

end Shift

lemma Reg.shift (h : Reg τ H) (s : ℝ) : Reg τ (shift s H) :=
  ⟨h.pos, shift_contDiff s h.cd, fun t => h.outer (s + t)⟩

lemma SolAt.shift {q : ℝ × E} (h : SolAt τ H u (s + q.1, q.2)) :
    SolAt τ (shift s H) (shift s u) q :=
  shift_hasFDerivAt (s := s) (q := q) h

lemma Sol.shift (h : Sol τ H u I) (map : MapsTo (s + ·) J I) :
    Sol τ (shift s H) (shift s u) J :=
  ⟨fun _ ht _ hx => SolAt.shift (h.sol _ (map ht) _ hx),
    fun _ ht _ hx => shift_continuousAt (h.cts _ (map ht) _ hx)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ
