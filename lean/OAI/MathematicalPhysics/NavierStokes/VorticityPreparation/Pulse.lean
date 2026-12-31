module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import OAI.Analysis.VectorCalculus.Definition
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Definition
public import OAI.Analysis.Calculus.JetBounds.Definition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Pulse trains (Paper I)

Finite sets of slots with disjoint interiors. A slot can occupy the whole
time interval; it already has long silent collars. The shape of each
pulse is the common profile times a spatial generator. For convenience
regard the clock factor (inverse duration) as part of this generator.

`Profile` satisfies the condition on `β` at `harm:pulse` in Paper I (mass
specified by a primitive with unit total rise). Different
applications allow different instruments (`A` in `ScoreOn`, the set
of allowed instantaneous fields); in particular see `BasicOn`
here for the four instruments used for synthesis.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace VorticityPreparation

/-- Polynomials of degree at most three, i.e. linear combinations of
products of three affine polynomials (including constants). -/
def cubicSpace : Submodule ℝ (R3 → ℝ) :=
  Submodule.span ℝ {f | ∃ (a b c : R3) (u v w : ℝ),
    f = fun x => (dot a x + u) * (dot b x + v) * (dot c x + w)}

/-- Is the gradient of a harmonic polynomial of degree at most three. -/
def IsHarGrad3 (v : R3 → R3) : Prop :=
  ∃ φ ∈ cubicSpace, coordLaplacian φ = 0 ∧ v = grad φ

end VorticityPreparation

namespace VorticityPreparation.PotentialSynthesis

/-- The (symmetric, unit-mass) profile for pulses. -/
structure Profile (β : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ β t
  supp : ∀ t ∉ Ioo (1 / 4 : ℝ) (3 / 4), β t = 0
  symm : ∀ t, β (1 - t) = β t
  smooth : ContDiff ℝ ∞ β
  primitive : ∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ (β t) t) ∧ θ 0 = 0 ∧ θ 1 = 1

structure Slot where
  a : ℝ
  b : ℝ

def Slot.times (i : Slot) := Ioo i.a i.b

def Slot.clock (i : Slot) (t : ℝ) := (t - i.a) / (i.b - i.a)

/-- Every nonzero time covered; every slot a single pulse. The spatial
generator is `w` sampled somewhere in the slot, so bounds/restrictions
on instantaneous fields apply to generators as well.
(This convention costs nothing: β of unit mass takes the value 1.) -/
structure TrainOn (β : ℝ → ℝ) (a b P : ℝ) (w : ℝ → R3 → R3) (s : Set Slot) : Prop where
  fin : s.Finite
  apart : s.PairwiseDisjoint Slot.times
  cover (t) : w t ≠ 0 → ∃ i ∈ s, t ∈ i.times
  sub : ∀ i ∈ s, i.times ⊆ Ioo a b
  length : ∀ i ∈ s, P⁻¹ ≤ i.b - i.a
  pulse : ∀ i ∈ s, ∃ u ∈ i.times, ∀ t ∈ i.times, w t = β (i.clock t) • w u

/-- Pulse train, inverse durations ≤ `P`. Used with `a ≤ b`, `0 < P`,
`Profile β`. Thus pulse count ≤ `P*(b-a)` (see `TrainOn.count`). -/
def Pulsed (β : ℝ → ℝ) (a b P : ℝ) (w : ℝ → R3 → R3) : Prop :=
  ∃ s, TrainOn β a b P w s

/-- An actual pulse train and its closeness to the reference velocity. -/
structure ScoreOn (a b : ℝ) (F : Motion) (β : ℝ → ℝ) (S : Set R3) (A : Set (R3 → R3))
    (P ε : ℝ) (w : ℝ → R3 → R3) : Prop where
  pulsed : Pulsed β a b P w
  support : ∀ t x, x ∉ S → w t x = 0
  solenoidal : ∀ t, coordDivergence (w t) = 0
  allowed : ∀ t, w t ∈ A
  smooth : ContDiff ℝ ∞ (Function.uncurry w)
  error : ∀ k z, JetBoundAt k 2 P⁻¹ (Function.uncurry (F.velocity - w)) z ε

abbrev IsScore := ScoreOn 0 1

/-- Four basic controls:
* coordinate translations,
* the gradient of the harmonic cubic `x₁ x₂ x₃`.
-/
def instrument : Option (Fin 3) → R3 → R3
  | some i, _ => unitVec i
  | none, x => WithLp.toLp _ (fun i => x (i + 1) * x (i + 2))

/-- On the workspace the control is a scalar multiple of one instrument. -/
def BasicOn (s : Set R3) : Set (R3 → R3) :=
  {v | ∃ (i : Option (Fin 3)) (c : ℝ), Set.EqOn v (c • instrument i) s}

theorem zero_mem_BasicOn (s : Set R3) : 0 ∈ BasicOn s :=
  ⟨none, 0, by rw [zero_smul]; exact fun _ _ => rfl⟩

theorem smul_mem_BasicOn {s : Set R3} {v : R3 → R3} (a : ℝ) (h : v ∈ BasicOn s) :
    a • v ∈ BasicOn s := by
  obtain ⟨i, c, hc⟩ := h
  exact ⟨i, a * c, by rw [mul_smul]; exact fun _ hx => congrArg (a • ·) (hc hx)⟩

/-- A pulse uses a single instrument throughout its slot. It suffices to know the
instrument condition at each time, since the spatial generator is sampled from the slot. -/
theorem TrainOn.exists_instrument {β : ℝ → ℝ} {a b P : ℝ} {w : ℝ → R3 → R3}
    {slots : Set Slot} (h : TrainOn β a b P w slots) {D : Set R3}
    (hw : ∀ t, w t ∈ BasicOn D) {i : Slot} (hi : i ∈ slots) :
    ∃ (j : Option (Fin 3)) (c : ℝ), ∀ t ∈ i.times,
      EqOn (w t) ((β (i.clock t) * c) • instrument j) D := by
  obtain ⟨u, _, hu⟩ := h.pulse i hi
  obtain ⟨j, c, hc⟩ := hw u
  refine ⟨j, c, fun t ht => ?_⟩
  rw [hu t ht, mul_smul]
  exact fun _ hx => congrArg (β (i.clock t) • ·) (hc hx)

/-- A wider family of controls. -/
def HarmOn (s : Set R3) : Set (R3 → R3) :=
  {u | ∃ v, IsHarGrad3 v ∧ Set.EqOn u v s}

variable {β : ℝ → ℝ} {a b P : ℝ} {w : ℝ → R3 → R3}

theorem Pulsed.rest (h : Pulsed β a b P w) (t : ℝ) (ht : t ∉ Ioo a b) : w t = 0 := by
  obtain ⟨s, h⟩ := h
  by_contra hw
  obtain ⟨i, hi, ht'⟩ := h.cover t hw
  exact ht (h.sub i hi ht')

/-! ## The common profile for synthesis -/

open Real

def ramp (t : ℝ) : ℝ := smoothTransition (2 * t - 1 / 2)

/-- A smooth pulse, supported in `[1/4, 3/4]`. -/
def envelope : ℝ → ℝ := deriv ramp

lemma smooth_ramp : ContDiff ℝ ∞ ramp :=
  smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma ramp_nonneg (t : ℝ) : 0 ≤ ramp t := smoothTransition.nonneg _

lemma ramp_le (t : ℝ) : ramp t ≤ 1 := smoothTransition.le_one _

lemma ramp_left {t : ℝ} (h : t ≤ 1 / 4) : ramp t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma ramp_right {t : ℝ} (h : 3 / 4 ≤ t) : ramp t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

@[simp] lemma ramp_zero : ramp 0 = 0 := ramp_left (by norm_num)

@[simp] lemma ramp_one : ramp 1 = 1 := ramp_right (by norm_num)

lemma ramp_deriv (t : ℝ) : HasDerivAt ramp (envelope t) t :=
  (smooth_ramp.differentiable (by simp) t).hasDerivAt

lemma ramp_symm (t : ℝ) : ramp (1 - t) = 1 - ramp t := by
  unfold ramp smoothTransition
  rw [show 2 * (1 - t) - 1 / 2 = 1 - (2 * t - 1 / 2) by ring]
  set x := 2 * t - 1 / 2
  rw [sub_sub_cancel, add_comm, eq_sub_iff_add_eq, ← add_div, add_comm]
  exact div_self (smoothTransition.pos_denom x).ne'

theorem profile_envelope : Profile envelope where
  nonneg t := by
    have h : Monotone ramp := fun _ _ h => smoothTransition.monotone (by gcongr)
    exact h.deriv_nonneg
  supp t ht := by
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · have h : IsLocalMin ramp t := Filter.Eventually.of_forall fun s =>
        (ramp_left ht).trans_le (ramp_nonneg s)
      exact h.deriv_eq_zero
    · have h : IsLocalMax ramp t := Filter.Eventually.of_forall fun s =>
        (ramp_le s).trans_eq (ramp_right ht).symm
      exact h.deriv_eq_zero
  symm t := by
    have h : HasDerivAt (fun s => ramp (1 - s)) (-(envelope (1 - t))) t := by
      simpa only [mul_neg_one] using! (ramp_deriv (1 - t)).comp t ((hasDerivAt_id' t).const_sub 1)
    simp_rw [ramp_symm] at h
    exact neg_injective (h.unique ((ramp_deriv t).const_sub 1))
  smooth := (contDiff_infty_iff_deriv.mp smooth_ramp).2
  primitive := ⟨ramp, ramp_deriv, ramp_zero, ramp_one⟩

end VorticityPreparation.PotentialSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
