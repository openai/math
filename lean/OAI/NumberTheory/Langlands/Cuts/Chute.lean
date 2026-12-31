module
import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.Price.Torque
import OAI.NumberTheory.Langlands.SbFactor

/-! Heart presentations, in the ambient category. -/

public section
namespace OAI.NumberTheory.Langlands.Cuts
open CategoryTheory Limits
open scoped Ac
variable {C : TriCat.{0}} (Q : Cuts C) (p : ℝ)

structure Chute {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  x : Q.Ioc p (p+1) X
  y : Q.Ioc p (p+1) Y
  z : Q.Ioc p (p+1) Z
  exact : ExactA (C := Q.heart p) (X := (⟨_, x⟩ : Q.heart p)) (Y := ⟨_, y⟩) (Z := ⟨_, z⟩) (.heart f) (.heart g)
  epic : Mor.Epic (C := Q.heart p) (X := (⟨_, y⟩ : Q.heart p)) (Y := ⟨_, z⟩) (.heart g)

@[expose] def Sluice {X Y : C} (f : X ⟶ X) (g : X ⟶ Y) : Prop :=
  ∀ p, Q.Ioc p (p+1) X → Q.Chute p f g

variable {Q p}
namespace Chute
variable {X Y Z T : C} {f : X ⟶ Y} {g : Y ⟶ Z}
  (s : Q.Chute p f g)
include s

theorem zero : f ≫ g = 0 := s.exact.seq_eq_zero

theorem cancel (t : Q.Ioc p (p+1) T) {a b : Z ⟶ T} (h : g ≫ a = g ≫ b) : a = b := by
  let a' : Mor (C := Q.heart p) ⟨_, s.z⟩ ⟨_, t⟩ := .heart a
  change a'.unheart = b
  exact congrArg Mor.unheart (show a' = .heart b from s.epic.cancel.mp h)

theorem desc (t : Q.Ioc p (p+1) T) (a : Y ⟶ T) (h : f ≫ a = 0) :
    ∃ b : Z ⟶ T, g ≫ b = a := by
  let a' : Mor (C := Q.heart p) ⟨_, s.y⟩ ⟨_, t⟩ := .heart a
  exact ⟨_, s.exact.seq_desc s.epic a' h⟩


variable {X' Y' Z' : C} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

theorem compare (s' : Q.Chute p f' g')
    (a : X ≅ X') (b : Y ≅ Y') (h : f ≫ b.hom = a.hom ≫ f') :
    ∃ c : Z ≅ Z', g ≫ c.hom = b.hom ≫ g' := by
  have k : f' ≫ b.inv = a.inv ≫ f := by
    rw [← cancel_epi a.hom, a.hom_inv_id_assoc, ← Category.assoc, ← h]
    simp
  obtain ⟨c, hc⟩ := s.desc s'.z (b.hom ≫ g') (by rw [← Category.assoc, h, Category.assoc, s'.zero, comp_zero])
  obtain ⟨d, hd⟩ := s'.desc s.z (b.inv ≫ g) (by rw [← Category.assoc, k, Category.assoc, s.zero, comp_zero])
  refine ⟨⟨c, d, s.cancel s.z ?_, s'.cancel s'.z ?_⟩, hc⟩
  · rw [← Category.assoc, hc, Category.assoc, hd, b.hom_inv_id_assoc, Category.comp_id]
  · rw [← Category.assoc, hd, Category.assoc, hc, b.inv_hom_id_assoc, Category.comp_id]

omit s in
theorem cone_charge {P : Price C} (t : P.Chute p f g)
    {b : Y ⟶ T} (h : C.tri f b) :
    P.Z (P.piece p (p+1) T) = P.Z Z :=
  Price.Z_cok t.exact t.epic h

theorem of_iso (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (h : f ≫ b.hom = a.hom ≫ f') (k : g ≫ c.hom = b.hom ≫ g') :
    Q.Chute p f' g' :=
  ⟨⟨Q.high_iso s.x.1 a, Q.low_iso s.x.2 a⟩,
   ⟨Q.high_iso s.y.1 b, Q.low_iso s.y.2 b⟩,
   ⟨Q.high_iso s.z.1 c, Q.low_iso s.z.2 c⟩,
   s.exact.of_iso (.heart a) (.heart b) (.heart c) h k,
   s.epic.of_iso (.heart b) (.heart c) k⟩

omit s in
theorem of_heart {A B D : Q.heart p} {a : Mor A B} {b : Mor B D}
    (h : ExactA a b) (k : b.Epic) : Q.Chute p a.unheart b.unheart :=
  ⟨A.2, B.2, D.2, h, k⟩

end Chute
end OAI.NumberTheory.Langlands.Cuts
