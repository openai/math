module

public import OAI.NumberTheory.Langlands.Loose

/-!
# Audit markers: whole interval

Mostly definitional identification through `includeWhole`.
-/

public section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} (R : AR n) (p : Policy)
  (h : p = .zero → ∀ X, R.d X ⊤ = 0)
  (S : R.Stationary)

local notation "E" => R.includeWhole p h
local notation "Q" => R.loose p
local notation "T" => S.loose p

theorem whole_compatible :
    (Q).G = R.G ∧ (Q).abelG = R.abelG ∧ (Q).measuredG = R.measuredG ∧
    (Q).L = R.L ∧ (Q).abelL = R.abelL ∧ (Q).measuredL = R.measuredL ∧
    (E).seq (Q).gen = R.gen ∧
    (∀ v, (E).seq ((Q).win v) = R.win v) ∧
    (∀ v X, (Q).sp v (X := E X) = R.sp v (X := X)) ∧
    (∀ X, (Q).d (E X) = R.d X) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem whole_stationary :
    (∀ v X, (T).clock v (E X) = S.clock v X) ∧
    (T).shift = S.shift ∧
    (∀ v t X, (((T).iso v t).app (E X)).hom = ((S.iso v t).app X).hom) := by
  refine ⟨fun _ _ => rfl, rfl, fun v t X => Mor.seg_ext fun a b => ?_⟩
  refine ((E X).segment.square_shiftIso S v t a b).unique ?_
  change ((S.shift_exact v t).sq (Sq.refl (R.win v X a b))).Square
    (Sq.refl (R.win v X (a+t) (b+t))) (((S.iso v t).app X).hom.seg a b)
    (((S.iso v t).app X).hom.seg a b)
  rw [AF.Exact.sq_refl]
  exact Sq.square_refl _

end OAI.NumberTheory.Langlands.AR
