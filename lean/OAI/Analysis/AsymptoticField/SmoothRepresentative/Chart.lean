module

public import OAI.Analysis.Calculus.JetBounds.Inverse
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.Analysis.AsymptoticField.ElemBasic

/-!
# Smooth representatives in charts

Besides the Jacobian interface (see Euclid), here:

* Cancel a change of variables in an `SMRepOn` hypothesis.
  This is a descent assertion for smooth representatives. Combine
  the inversion result of Descent with descent of ordinary jet
  bounds and control on the inverse derivative.
* Some other operations: field derivatives, scalar operations
  including square root of a strictly positive element.
-/

open OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace SmoothRepresentative

open Function

variable [Scale]
variable {E F G : ℕ → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
variable {x : ∀ i, E i}

/-- If `g ∘ f` and `f` are tame and `Df` has a moderate inverse, then `g` is tame. -/
theorem TameAt.left_of_comp [∀ i, CompleteSpace (E i)]
    {f : ∀ i, E i → F i} {g : ∀ i, F i → G i}
    (hf : TameAt f x)
    (hd : Ev i, (_root_.fderiv ℝ (f i) (x i)).IsInvertible)
    (hp : PolyGrowth (fun i => (_root_.fderiv ℝ (f i) (x i)).inverse))
    (hg : TameAt (fun i x => g i (f i x)) x) :
    TameAt g (fun i => f i (x i)) := by
  apply tameAt_iff_jetAt.mpr
  intro k
  obtain ⟨B, hB, hb⟩ := hf.jetAt (k + 1)
  obtain ⟨A, hA, ha⟩ := hg.jetAt (k + 1)
  have h := PolyGrowth.max (PolyGrowth.max (PolyGrowth.const 2) hB) hp.mag
  refine ⟨_, (PolyGrowth.pow h (6 * (k + 1))).mul hA, ?_⟩
  internal i
  exact (JetBoundAt.left_of_comp (by simp) (hb.weaken (le_max_of_le_left (le_max_right _ _))) hd
    (le_max_right _ _) (le_max_of_le_left (le_max_left _ _)) ha).mono (Nat.le_succ _) le_rfl le_rfl

theorem TameAt.congr_arg {f : ∀ i, E i → F i} (hf : TameAt f x) {y : ∀ i, E i}
    (h : Ev i, x i = y i) : TameAt f y := by
  refine tameAt_iff_jetAt.mpr fun k => ?_
  obtain ⟨A, hA, ha⟩ := hf.jetAt k
  refine ⟨_, hA, ?_⟩
  internal i
  rwa [← h]

namespace SMRepOn

section

variable {X Y : Type} [Model X E] [Model Y F]
variable {g : ∀ i, E i → F i} {f : X → Y} {S : Set X}

theorem cover {T : Set X} (h : SMRepOn g f S) (k : SMRepOn g f (T \ S)) :
    SMRepOn g f T where
  tameOn _ z hz hx := by
    by_cases hs : z ∈ S
    · exact h.tameOn hs hx
    · exact k.tameOn ⟨hz, hs⟩ hx
  repOn _ z hz hx := by
    by_cases hs : z ∈ S
    · exact h.repOn hs hx
    · exact k.repOn ⟨hz, hs⟩ hx

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

theorem dirDerivWithin_field (h : SMRepOn g f S) (hS : UniqueDiffOn 𝓡 S)
    {v : X → X} {u : ∀ i, E i → E i} (hv : SMRepOn u v S) :
    SMRepOn (fun i x => fderiv ℝ (g i) x (u i x))
      (fun z => AsymptoticField.dirDerivWithin S (v z) f z) S where
  tameOn _ _ hz hx := (h.tameOn.fderiv hz hx).clm_apply (hv.tameOn hz hx)
  repOn _ _ hz hx := h.fderiv_apply hz hx (hS _ hz) (hv.repOn hz hx)

end

variable {X : Type} [Model X E] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
variable [∀ i, FiniteDimensional ℝ (E i)]
variable {f : ∀ i, E i → E i} {u : X → X} {S : Set X}

/-- Invertibility with moderate bound. The internal linear map
has exact right lifting by `surj_reps` and so its inverse represents
the inverse of the Col linear map. -/
private theorem inverse_linear {d : ∀ i, E i →L[ℝ] E i} {D : X →L[𝓡] X}
    (h : SMRep (fun i => d i) D)
    (hd : Ev i, (d i).IsInvertible) (hD : D.IsInvertible) :
    PolyGrowth (fun i => (d i).inverse) := by
  have hr : RepOn (fun i => (d i).inverse) D.inverse Set.univ := by
    rintro v w - hv
    obtain ⟨z, rfl⟩ := hD.surjective w
    rw [hD.inverse_apply_eq.mpr rfl]
    obtain ⟨x, hx, he⟩ := h.surj_reps (Set.mem_univ z) uniqueDiffWithinAt_univ
      (by simpa using hD.surjective) hv
    apply hx.congr
    internal i
    exact (hd.inverse_apply_eq.mpr he.symm).symm
  exact ⟨_, (norm_CLM_repOn hr).mp
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩

variable [FiniteDimensional 𝓡 X]

theorem inverse_fderiv (hf : SMRepOn f u S) {z : X} (hz : z ∈ S) (hx : Represents x z)
    (hu : UniqueDiffWithinAt 𝓡 S z)
    (hd : Injective (fderivWithin 𝓡 u S z)) :
    (Ev i, (fderiv ℝ (f i) (x i)).IsInvertible) ∧
    PolyGrowth (fun i => (fderiv ℝ (f i) (x i)).inverse) := by
  have hi := (hf.inj_fderiv hz hu hd hx).mono fun _ => clm_isInvertible
  refine ⟨hi, inverse_linear ?_ hi (clm_isInvertible hd)⟩
  exact ⟨fun _ _ _ hv => (TameAt.id hv.poly).map (hf.tameOn.fderiv hz hx).value,
    fun _ _ _ hv => hf.fderiv_apply hz hx hu hv⟩

/-- In finite dimensions an invertible-derivative smooth representative
allows cancellation in a smooth representative assertion. In short,
`g ∘ f` representing `v ∘ u` implies `g` represents `v` on the image of `u`. -/
theorem left_of_comp
    {Y : Type} [Model Y G] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y G]
    {g : ∀ i, E i → G i} {v : X → Y}
    (hf : SMRepOn f u S) (hu : UniqueDiffOn 𝓡 S)
    (hd : ∀ z ∈ S, Injective (fderivWithin 𝓡 u S z))
    (hg : SMRepOn (fun i x => g i (f i x)) (v ∘ u) S) :
    SMRepOn g v (u '' S) := by
  constructor
  all_goals
    rintro y _ ⟨z, hz, rfl⟩ hy
    obtain ⟨x, hx, he⟩ := hf.surj_reps hz (hu _ hz) (clm_isInvertible (hd _ hz)).surjective hy
  · obtain ⟨hi, hp⟩ := hf.inverse_fderiv hz hx (hu _ hz) (hd _ hz)
    exact ((hf.tameOn hz hx).left_of_comp hi hp (hg.tameOn hz hx)).congr_arg he
  · exact (hg.repOn hz hx).congr (he.mono fun _ => congrArg _)

end SMRepOn

end SmoothRepresentative

/-! ## Scalar operations

Use multiplicativity to reduce tameness to tameness at `1`.
-/

namespace SmoothRepresentative.SMRepOn

variable [Scale]

open scoped ContDiff

private theorem scalar {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 1)
    {x : RepresentativeSequence ℝ} {a : 𝓡} (hx : Represents x a) (ha : a ≠ 0)
    (hp : PolyGrowth (fun i => f (x i)))
    (hs : Ev i, ∀ y, f (x i * y) = f (x i) * f y) :
    TameAt (fun _ => f) x := by
  have hne := hx.ev_ne_zero ha
  have hfa : TameAt (fun _ => f) (fun i => (x i)⁻¹ * x i) :=
    TameAt.congr_arg (x := fun _ => 1)
      ⟨(fun _ => holds_of_all fun _ => hf.of_le (WithTop.coe_le_coe.mpr le_top)),
        fun _ => PolyGrowth.const _⟩
      (hne.mono fun _ h => (inv_mul_cancel₀ h).symm)
  have hb := (TameAt.const (hx.inv ha).poly).mul (TameAt.id hx.poly)
  apply ((TameAt.const hp).mul (hfa.comp hb)).congr
  internal i
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  rw [← hs, mul_inv_cancel_left₀ hne]

variable {E : ℕ → Type} {X : Type} [Model X E]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

theorem inv {f : ∀ i, E i → ℝ} {g : X → 𝓡} {S}
    (h : SMRepOn f g S) (hn : ∀ z ∈ S, g z ≠ 0) :
    SMRepOn (fun i x => (f i x)⁻¹) (fun z => (g z)⁻¹) S where
  repOn _ _ hz hx := (h.repOn hz hx).inv (hn _ hz)
  tameOn _ _ hz hx := (scalar (contDiffAt_inv _ one_ne_zero)
    (h.repOn hz hx) (hn _ hz) ((h.repOn hz hx).inv (hn _ hz)).poly
    (holds_of_all fun _ y => mul_inv _ y)).comp (h.tameOn hz hx)

theorem csqrt {f : ∀ i, E i → ℝ} {g : X → 𝓡} {S}
    (h : SMRepOn f g S) (hn : ∀ z ∈ S, 0 < g z) :
    SMRepOn (fun i x => Real.sqrt (f i x)) (fun z => AsymptoticField.csqrt (g z)) S where
  repOn _ _ hz hx := (h.repOn hz hx).csqrt
  tameOn _ _ hz hx := (scalar (Real.contDiffAt_sqrt one_ne_zero)
    (h.repOn hz hx) (hn _ hz).ne' (h.repOn hz hx).csqrt.poly
    ((Represents.zero.lt (h.repOn hz hx) (hn _ hz)).mono
      fun _ hh => Real.sqrt_mul hh.le)).comp (h.tameOn hz hx)

end SmoothRepresentative.SMRepOn

end

end OAI.Analysis.AsymptoticField
