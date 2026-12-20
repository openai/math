module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Sea

/-! Composition and powers for the sea action. -/

public section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Sea

open La Sel

variable {p : ℕ} [Fact p.Prime]
variable (σ τ : k p ≃+* k p) (A : SystemCoeff p)

lemma spin_one :
    Shore.spin ((1 : k p ≃+* k p).toRingHom) = 𝟙 _ :=
  (congrArg Sp.map (RingHom.ext fun _ => by ext; rfl)).trans Sp.map_id

lemma spin_mul :
    Shore.spin ((σ * τ).toRingHom) =
      Shore.spin σ.toRingHom ≫ Shore.spin τ.toRingHom := by
  simp only [Shore.spin, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun _ => by ext; rfl)

lemma main_one :
    (sweep ((1 : k p ≃+* k p).toRingHom)).main = 𝟙 _ :=
  (congrArg Sp.map (RingHom.ext fun _ => by ext; rfl)).trans Sp.map_id

lemma main_mul :
    (sweep ((σ * τ).toRingHom)).main =
      (sweep σ.toRingHom).main ≫ (sweep τ.toRingHom).main := by
  simp only [sweep, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun _ => by ext; rfl)

lemma act_one : act 1 A = .id _ := by
  apply (pack_pulling _ _).arrow_ext
  · rw [act_U, Pocket.Arrow.id_U]
    have : (unit A).IsPull := (down p).isPull_pullAbArrow A
    refine this.cancel ?_ ((act_unit ..).trans (AbSh.Arrow.id_comp _).symm)
    rw [act_base, main_one, EtSite.map_id]
    rfl
  · intro v
    rw [act_rim, spin_one, EtSite.map_id]; rfl

lemma act_mul : act (σ * τ) A = (act σ A).comp (act τ A) := by
  apply (pack_pulling _ _).arrow_ext
  · rw [Pocket.Arrow.comp_U, act_U, act_U, act_U]
    have : (unit A).IsPull := (down p).isPull_pullAbArrow A
    apply this.cancel
    · rw [AbSh.Arrow.comp_base, act_base, act_base, act_base, main_mul, EtSite.map_comp]
    · rw [act_unit, AbSh.Arrow.comp_assoc, act_unit, act_unit]
  · intro v
    rw [Pocket.Arrow.comp_L, AbSh.Arrow.comp_base, act_rim, act_rim, act_rim,
      spin_mul, EtSite.map_comp]

lemma act_pow_H (r : ℕ) (i : ℤ) (x) :
    (act (σ ^ r) A).C.H i x = ((act σ A).C.H i)^[r] x := by
  induction r with
  | zero => rw [pow_zero, act_one, Pocket.Arrow.id_C, Cx.Hom.id_H]; rfl
  | succ r ih =>
    rw [pow_succ', act_mul, Pocket.Arrow.comp_C, Cx.Hom.comp_H,
      AddMonoidHom.comp_apply, ih, iterate_succ_apply']

lemma bijective_act_H (i : ℤ) : Bijective ((act σ A).C.H i) := by
  refine bijective_iff_has_inverse.mpr ⟨(act σ⁻¹ A).C.H i, fun x => ?_, fun x => ?_⟩ <;>
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Pocket.Arrow.comp_C, ← act_mul]
  · rw [inv_mul_cancel]
    rw [act_one, Pocket.Arrow.id_C, Cx.Hom.id_H]; rfl
  · rw [mul_inv_cancel]
    rw [act_one, Pocket.Arrow.id_C, Cx.Hom.id_H]; rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Sea
