module

public import OAI.NumberTheory.Langlands.Length.ProfileDefs
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.EquivDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Regular
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Windows for the transverse theorem of Paper 1

The formal-bundle alternative in `calculus:transverse`, including
noncentral models. We ask for local data needed by the proof, and here
separate off shifts (on windows only). Depths may be abstract as in
`OAI.NumberTheory.Langlands.DepthBasic`: images of depth-$d$ transitions (shifted back), etc.
No trivialization of shifts is needed; compare `TailTensor`
(central setting).

Subobject completeness in mean length is always a separate assumption.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

/-- Length evaluations, tensor law on profiles, and virtual unit. A component
of `Model`, separated out to facilitate construction in stages. -/
structure ModelData (C : Ac.{0}) [Abel C] [Depths C] [Measured C] [SemTensor C] where
  Ω : Type
  [top : TopologicalSpace Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  [t2 : T2Space Ω]
  [compact : CompactSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  [regular : μ.Regular]
  [pos : μ.IsOpenPosMeasure]
  ev : Ω → Length C ℝ
  continuous : ∀ X : C, Continuous (fun e => ev e X)
  mean : ∀ X : C, (∫ e, ev e X ∂μ) = len C X
  torsion : ∀ X : C, ∃ d, Killed d X
  balanced : ∀ e, (ev e).Balanced
  bound : ∀ X : C, ∃ r, ∀ e t, (ev e).h X t ≤ max t 0 * r
  product (e : Ω) (X Y : C) (t : ℝ) :
    (ev e).profile (X ⊗ₒ Y) t = (ev e).profile X t * (ev e).profile Y t
  I : ℝ → C
  i_len (e : Ω) (d : ℝ) : ev e (I d) = max d 0
  drop {d b : ℝ} (h : d ≤ b) : Mor (I b) (I d)
  drop_seq {d b c : ℝ} (h : d ≤ b) (k : b ≤ c) :
    drop k ≫ₐ drop h = drop (h.trans k)
  drop_epic {d b : ℝ} (h : d ≤ b) : (drop h).Epic
  drop_ker {d b : ℝ} (h : d ≤ b) : (drop h).ker = D d (I b)
  χ (d : ℝ) (X : C) : Mor X (X ⊗ₒ I d)
  χ_epic (d : ℝ) (X : C) : (χ d X).Epic
  χ_ker (d : ℝ) (X : C) : (χ d X).ker = D d X
  χ_nat (d : ℝ) {X Y : C} (f : Mor X Y) :
    f ≫ₐ χ d Y = χ d X ≫ₐ f ▷ₐ I d
  χ_triangle (d : ℝ) (X Y : C) :
    χ d X ▷ₐ Y ≫ₐ (tAssoc X (I d) Y).hom =
    X ◁ₐ (χ d Y ≫ₐ (tBraid Y (I d)).hom)
  χ_drop {d b : ℝ} (h : d ≤ b) (X : C) :
    χ b X ≫ₐ X ◁ₐ drop h = χ d X

attribute [instance] ModelData.top ModelData.meas ModelData.borel ModelData.t2 ModelData.compact
  ModelData.prob ModelData.regular ModelData.pos

instance {C : Ac} [Abel C] [Depths C] [Measured C] [SemTensor C]
    (w : ModelData C) (e : w.Ω) : (w.ev e).DepthBounded where
  toBalanced := w.balanced e
  bound X := (w.bound X).imp (fun _ h => h e)

/-- Axioms for the transverse theorem's local window system. -/
structure Model where
  C : Ac.{0}
  [abel : Abel C]
  [depths : Depths C]
  [measured : Measured C]
  [tensor : SemTensor C]
  [rightExact : TensorRightExact C]
  w : ModelData C

attribute [instance] Model.abel Model.depths Model.measured Model.tensor Model.rightExact

/-- A shift, used for translating window estimates to other intervals.
Only minimal data retained; e.g., no comparison with identity needed. -/
structure Shift (M : Model) where
  F : AF M.C M.C
  eqv : F.IsEquiv
  length (e : M.w.Ω) (X : M.C) : M.w.ev e (F X) = M.w.ev e X
  swap (X Y : M.C) : IsoA (F X ⊗ₒ Y) (F (X ⊗ₒ Y))
  natural {X Y X' Y' : M.C} (f : Mor X X') (g : Mor Y Y') :
    (F.map f ⊗ₐ g) ≫ₐ (swap X' Y').hom = (swap X Y).hom ≫ₐ F.map (f ⊗ₐ g)

variable {M : Model}

theorem Model.h_eq (ℓ : Length M.C ℝ) (X : M.C) (t : ℝ) :
    ℓ.h X t = ℓ (X ⊗ₒ M.w.I t) := by
  rw [← ℓ.rk_epic (M.w.χ_epic t X), ℓ.rk_eq_quot_ker, M.w.χ_ker]
  rfl

namespace Shift
variable (s : Shift M)

theorem h (e : M.w.Ω) (X : M.C) (t : ℝ) :
    (M.w.ev e).h (s.F X) t = (M.w.ev e).h X t := by
  rw [Model.h_eq, Model.h_eq, (M.w.ev e).iso (s.swap _ _), s.length]

theorem profile (e : M.w.Ω) (X : M.C) (t : ℝ) :
    (M.w.ev e).profile (s.F X) t = (M.w.ev e).profile X t := by
  simp only [Length.profile, s.h]

theorem len_eq (X : M.C) : len M.C (s.F X) = len M.C X := by
  simp only [← M.w.mean, s.length]

theorem len_h (X : M.C) (t : ℝ) :
    (len M.C).h (s.F X) t = (len M.C).h X t := by
  rw [Model.h_eq, Model.h_eq, (len M.C).iso (s.swap _ _), s.len_eq]

theorem killed_iff (X : M.C) (t : ℝ) : Killed t (s.F X) ↔ Killed t X := by
  have h (Y : M.C) : (len M.C).sb (D t Y) = len M.C Y - (len M.C).h Y t :=
    eq_sub_of_add_eq ((len M.C).sb_add_quot _)
  simp only [Killed, ← (len_faithful M.C).sb_eq_zero, h, s.len_eq, s.len_h]

end Shift

namespace Model

variable (M : Model)

theorem integrable (X : M.C) : Integrable (fun e => M.w.ev e X) M.w.μ :=
  (M.w.continuous X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

instance : (len M.C).DepthBounded where
  sb_K X t := by
    unfold Length.sb Length.h
    simp only [← M.w.mean]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun e => (M.w.balanced e).sb_K X t
  bound X := by
    obtain ⟨r, h⟩ := M.w.bound X
    refine ⟨r, fun t => ?_⟩
    unfold Length.h
    rw [← M.w.mean]
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (M.integrable (T t X)) (integrable_const (max t 0 * r)) (fun e => h e t)

end Model

end OAI.CategoryTheory.Langlands.Skew
