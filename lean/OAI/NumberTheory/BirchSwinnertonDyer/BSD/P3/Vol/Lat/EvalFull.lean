module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalDisc

/-!
# Fullness on the tame endomorphism rings

For `Λ`, evaluation identifies maps with all tame maps between
the evaluated lattices. For `A`, with tame integral maps.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

open Log

section Frame

open Raw

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [Preadditive C]
    {W : C} {ρ : R →+* End W} {X Y : Raw R}

-- Argument of Frame.map_surjective_of_bijective
private theorem entry_mul {m n k : Type} [Fintype n]
    (a : Matrix m n R) (b : Matrix n k R) (i j) :
    ∑ l, ρ (b l j) ≫ ρ (a i l) = ρ ((a*b) i j) := by
  rw [Matrix.mul_apply, map_sum]
  simp only [map_mul, End.mul_def]

private theorem map_exists_of_entry (S : Frame ρ X) (T : Frame ρ Y)
    (hρ : Function.Injective ρ) (p : S.obj ⟶ T.obj)
    (he : ∀ j i, ∃ a, ρ a = S.incl i ≫ p ≫ T.proj j) :
    ∃ f, S.map T f = p := by
  choose m hm using he
  refine ⟨hom (Matrix.of m) ?_ ?_, S.entry_ext T (by
    intro i j; rw [Frame.incl_map_proj]; exact hm j i)⟩
  · ext j i
    apply hρ
    rw [← entry_mul, Matrix.of_apply, hm, S.comp_eq_sum]
    simp [hm]
  · ext j i
    apply hρ
    rw [← entry_mul, Matrix.of_apply, hm, ← Category.assoc, T.comp_eq_sum]
    simp [hm]

end Frame

variable {P : Probe.{u}} [P.Saturated] {W : Lat P}

theorem evalRaw_range_iff {R : Type*} [Ring R] (ρ : R →+* End W)
    {X Y : Raw R} (hρ : Function.Injective ρ)
    (p : (evalRaw ρ).obj X ⟶ (evalRaw ρ).obj Y) :
    (∃ f, (evalRaw ρ).map f = p) ↔
      ∀ j i, ∃ a, (ρ a).coeHom = evalIncl ρ X i ≫ p ≫ evalProj ρ Y j := by
  constructor
  · rintro ⟨f, rfl⟩ j i
    exact ⟨_, (evalIncl_map_proj ..).symm⟩
  · intro he
    obtain ⟨f, hf⟩ := map_exists_of_entry (rawFrame ρ X) (rawFrame ρ Y) hρ p he
    exact ⟨f, (rawFrame_map ρ f).symm.trans hf⟩

variable (W)

/-- Evaluation on the tame rational endomorphism ring. -/
abbrev eval : Raw W.Λ ⥤ Lat P := evalRaw W.act

instance : W.eval.Faithful := faithful_evalRaw _ W.act_injective

section Lambda

variable {X Y : Raw W.Λ}

theorem isTame_eval (f : X ⟶ Y) : (W.eval.map f).IsTame :=
  isTame_evalRaw W.isTame_act f

theorem eval_range_iff (p : W.eval.obj X ⟶ W.eval.obj Y) :
    (∃ f, W.eval.map f = p) ↔ p.IsTame := by
  refine ⟨by rintro ⟨f, rfl⟩; exact W.isTame_eval f, fun hp => ?_⟩
  rw [evalRaw_range_iff _ W.act_injective]
  exact fun _ _ => ⟨W.mkΛ _ ((isTame_evalIncl W.isTame_act _).comp
    (hp.comp (isTame_evalProj _))), rfl⟩

def evalPreimage (p : W.eval.obj X ⟶ W.eval.obj Y) (h : p.IsTame) : X ⟶ Y :=
  ((W.eval_range_iff p).mpr h).choose

@[simp] theorem eval_evalPreimage (p : W.eval.obj X ⟶ W.eval.obj Y) (h : p.IsTame) :
    W.eval.map (W.evalPreimage p h) = p :=
  ((W.eval_range_iff p).mpr h).choose_spec

end Lambda

/-- Evaluation on the tame integral endomorphism ring. -/
abbrev evalA : Raw W.A ⥤ Lat P := evalRaw W.actA

instance : W.evalA.Faithful := faithful_evalRaw _ W.actA_injective

theorem eval_baseChange : Raw.baseChange W.toΛ ⋙ W.eval = W.evalA := rfl

abbrev evalDiscA : Raw W.A ⥤ P.RAb := evalDisc W.actA W.integral_actA

variable {X Y : Raw W.A}

theorem integral_evalA (f : X ⟶ Y) : (W.evalA.map f).Integral :=
  integral_evalRaw _ W.integral_actA f

theorem isTame_evalA (f : X ⟶ Y) : (W.evalA.map f).IsTame :=
  isTame_evalRaw W.isTame_actA f

theorem evalA_range_iff (p : W.evalA.obj X ⟶ W.evalA.obj Y) :
    (∃ f, W.evalA.map f = p) ↔ p.IsTame ∧ p.Integral := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨W.isTame_evalA f, W.integral_evalA f⟩
  · rintro ⟨ht, hi⟩
    rw [evalRaw_range_iff _ W.actA_injective]
    exact fun _ _ => ⟨W.mkA _
      ((isTame_evalIncl W.isTame_actA _).comp (ht.comp (isTame_evalProj _)))
      ((integral_evalIncl_of_integral _ W.integral_actA ..).comp
        (hi.comp (integral_evalProj ..))), rfl⟩

def evalAPreimage (p : W.evalA.obj X ⟶ W.evalA.obj Y)
    (h : p.IsTame) (hi : p.Integral) : X ⟶ Y :=
  ((W.evalA_range_iff p).mpr ⟨h, hi⟩).choose

@[simp] theorem evalA_evalAPreimage (p : W.evalA.obj X ⟶ W.evalA.obj Y)
    (h : p.IsTame) (hi : p.Integral) :
    W.evalA.map (W.evalAPreimage p h hi) = p :=
  ((W.evalA_range_iff p).mpr ⟨h, hi⟩).choose_spec

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
