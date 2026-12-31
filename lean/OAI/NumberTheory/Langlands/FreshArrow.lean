module

public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import Mathlib.RingTheory.Ideal.Span
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.StrictPoint

/-!
# Strict arrows at primitive evaluations
-/

noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac
public lemma preserves_diffuse {C D : Ac} [Tensor C] [Tensor D] (F : TFun C D)
    {X : C} {t : Mor X X} (ht : t.Diffuse) : (F.map t).Diffuse := by
  unfold Mor.Diffuse at *
  have e : ((F.map t ▷ₐ F X) - (F X ◁ₐ F.map t)) ≫ₐ (F.mul X X).hom =
      (F.mul X X).hom ≫ₐ F.map ((t ▷ₐ X) - (X ◁ₐ t)) := by
    rw [Mor.sub_seq, ← F.map_aid, F.mul_nat, F.mul_nat, AF.map_sub, Mor.seq_sub]
  have h := (F.mul X X).hom_isIso.seq (F.map_isIso ht)
  rw [← e] at h
  simpa using h.seq (F.mul X X).inv_isIso


variable [HaveDiffuse] {B : Type} [CommRing B] {n : ℕ} {a : Fin n → B}
variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

lemma primitive_one {X Z : C} {t : Mor Z Z} (ht : t.Diffuse)
    (ρ : B →+* Mor X X) (ha : Ideal.span (Set.range a) = ⊤) :
    Mor.IsIso (∑ i, ρ (a i) ⊗ₐ (t ^ i.val)) := by
  have hj : JointMono (fun i => ρ (a i)) := by
    intro x hx
    have h (b) (hb : b ∈ Ideal.span (Set.range a)) : (ρ b) x = 0 := by
      induction hb using Submodule.span_induction with
      | mem b hb => obtain ⟨i,rfl⟩ := hb; exact hx _
      | zero => simp
      | add _ _ _ _ h k => simp [h,k]
      | smul b _ _ h => simp [smul_eq_mul,h]
    simpa using h 1 (ha ▸ trivial)
  have h := HaveDiffuse.pencil_monic ht (fun _ => X) (fun _ i => ρ (a i)) (fun _ => hj)
    (fun _ i j => show ρ (a j) * ρ (a i) = ρ (a i) * ρ (a j) by
      rw [← map_mul,← map_mul,mul_comm])
  exact h.isIso ((len_faithful C).epic_of_rk ((len C).rk_monic h))

set_option backward.isDefEq.respectTransparency.types false in
lemma primitive_map {D : Ac.{0}} [Tensor D] (F : TFun D C)
    {X Z : D} {t : Mor Z Z} (ht : (F.map t).Diffuse)
    (ρ : B →+* Mor X X) (ha : Ideal.span (Set.range a) = ⊤) :
    (F.map (∑ i, ρ (a i) ⊗ₐ (t ^ i.val))).IsIso := by
  have h := primitive_one ht ((F.endHom X).comp ρ) ha
  have g := (F.mul X Z).inv_isIso.seq (h.seq (F.mul X Z).hom_isIso)
  have ee (n) : F.map (t^n) = F.map t ^ n := map_pow (F.endHom Z) _ _
  have hh (s : Finset (Fin n)) :
      (∑ i ∈ s, F.map (ρ (a i)) ⊗ₐ F.map (t ^ i.val)) ≫ₐ (F.mul X Z).hom =
      (F.mul X Z).hom ≫ₐ F.map (∑ i ∈ s, ρ (a i) ⊗ₐ (t ^ i.val)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs, Mor.add_seq, ih, F.mul_nat,
        AF.map_add,Mor.seq_add]
  simpa [← ee,hh] using g

namespace ArithmeticIntersections.Arith.Bundle

variable {R : Arith}

set_option backward.isDefEq.respectTransparency.types false in
/-- A primitive evaluation with diffuse parameter is reversibly strict. -/
public theorem primitive_strict {X : R.Bundle} {Z : R.B} {t : Mor Z Z} (ht : t.Diffuse)
    (ρ : B →+* Mor X.gen X.gen) (hρ : ∀ b, X.Strict X (ρ b))
    (ha : Ideal.span (Set.range a) = ⊤) :
    ∃ i, (X.tensor Z).StrictIso (X.tensor Z) i ∧
      i.hom = ∑ j, ρ (a j) ⊗ₐ (R.gen.map t ^ j.val) := by
  let D := R.StrictCat
  let T : @Mor D Z Z := ⟨R.gen.map t, strict_map ..⟩
  let r : B →+* @Mor D X X :=
    { toFun := fun b => ⟨ρ b,hρ b⟩
      map_zero' := Subtype.ext (_root_.map_zero ρ)
      map_add' := fun _ _ => Subtype.ext (_root_.map_add ρ ..)
      map_one' := Subtype.ext (map_one ρ)
      map_mul' := fun _ _ => Subtype.ext (map_mul ρ ..) }
  let z := ∑ j, r (a j) ⊗ₐ (T ^ j.val)
  have e : ∑ j, ρ (a j) ⊗ₐ (R.gen.map t ^ j.val) = z.val := by
    let F := R.strictClass.gen
    change _ = F.endHom _ z
    have ey (n) : F.map (T^n) = R.gen.map t ^ n := map_pow (F.endHom _) T n
    unfold z
    rw [_root_.map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ = ρ (a j) ⊗ₐ F.map (T ^ j.val)
    rw [ey]
    rfl
  rw [e]
  have hs : (X.tensor Z).Strict (X.tensor Z) z.val := z.2
  apply hs.exists_iso_of_spec
  intro x
  change (x.rep.specFun.map z).IsIso
  apply primitive_map _ ?_ _ ha
  change Mor.Diffuse (x.rep.specArrow Z Z (map Z Z (R.obj.map t)))
  rw [x.rep.specMap]
  exact preserves_diffuse x.rep.F (preserves_diffuse R.objT ht)

end ArithmeticIntersections.Arith.Bundle
end OAI.NumberTheory.Langlands
