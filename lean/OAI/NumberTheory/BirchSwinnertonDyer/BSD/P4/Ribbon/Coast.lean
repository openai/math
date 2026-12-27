module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.ShoreRibbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Object

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Finite

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-! # From ribbons to Shore -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound


namespace Ribbon

variable {C : Context}

namespace Valid
variable {X : Ribbon} (h : X.Valid C) (Y : Primary)


private theorem viaRat {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear ℚ B]
    (F : A ⥤ B) [F.Additive] {X Y : A} (f : X ⟶ Y) {g} {n : ℕ} (hn : n ≠ 0)
    (e : f ≫ g = n • 𝟙 _) (e' : g ≫ f = n • 𝟙 _) : IsIso (F.map f) := by
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨(n : ℚ)⁻¹ • F.map g, ?_, ?_⟩
  · rw [Linear.comp_smul, ← F.map_comp, e, F.map_nsmul, F.map_id,
      ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hq]
  · rw [Linear.smul_comp, ← F.map_comp, e', F.map_nsmul, F.map_id,
      ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hq]

theorem regular :
    ((h.tide Y).toTide.push (Shore.rat C.R)).Regular := by
  intro q r e v k l
  rw [Tide.push_alphaBand]
  cases v with
  | infinite v =>
    cases v
    have := (h.tide Y).port.iso e k l
    infer_instance
  | finite p =>
    obtain ⟨g,a,b,_⟩ := primary_le_finite h e Y p k l
    exact viaRat _ _ (pow_ne_zero _ p.2.ne_zero) a b

/-- Arithmetic object associated to a ribbon. -/
@[instance_reducible] def shore : Shore C.R where
  toXTide := h.tide Y
  tame := (Ctrl.const _ h).tide_tame Y
  regular := h.regular Y

end Valid

namespace Ctrl
variable {I : Type} {u : I → ℝ} {X : I → Ribbon} (h : Ctrl C u X)

lemma shore_tame (Y : Primary) :
    Shore.Tame u (fun i => (h.valid i).shore Y) :=
  h.tide_tame Y

end Ctrl
end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
