module

public import OAI.NumberTheory.Langlands.AG.ThinPatch.Patch

/-!
# Descent of maps
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

namespace ThinPatch
variable {t : Param X} {f : U ⟶ X}

lemma map_desc [FpqcSheaf Y] [FpqcSheaf Z]
    (h : Both t f) (hf : Thin t f) (r : Reduced (pb f f))
    {p : Y ⟶ Z} (s : Separated p) (g : X ⟶ Z)
    (a : U ⟶ Y) (b : (left t).space ⟶ Y)
    (ha : a ≫ p = f ≫ g) (hb : b ≫ p = (left t).ι ≫ g)
    (agree : ∀ ⦃A⦄ (x : U A) (hx : IsUnit (t.val (f.app x))),
      a.app x = b.app (leftPoint t f (f.app x) hx)) :
    ∃ d, d ≫ p = g ∧ f ≫ d = a ∧ (left t).ι ≫ d = b := by
  let m : ∀ i, Patch t f i ⟶ Y
    | true => a
    | false => b
  have comp (i) : m i ≫ p = side t f i ≫ g := by cases i; exact hb; exact ha
  have gen {i A} (x : Patch t f i A) (hx : UnitAt t f x) :
      (m i).app x = b.app (leftPoint t f _ hx) := by
    cases i
    · rfl
    exact agree x hx
  have both {i j A} (x : Patch t f i A) (y : Patch t f j A)
      (e : (side t f i).app x = (side t f j).app y) (hx : UnitAt t f x) :
      (m i).app x = (m j).app y := by
    rw [gen x hx, gen y (hx.tr e)]
    exact congrArg _ (Subtype.ext e)
  have pair : pb.fst f f ≫ a = pb.snd f f ≫ a := by
    apply s.eq_on_fields r
    · rw [Category.assoc,Category.assoc,ha, (pb.isPullback f f).w_assoc]
    intro A ha x
    by_cases d : t.val (f.app x.1.1) = 0
    · exact congrArg a.app (hf.zero x.2 d)
    exact both (i := true) (j := true) x.1.1 x.1.2 x.2 (isUnit_iff_exists_inv.mpr (ha.mul_inv_cancel d))
  obtain ⟨d,z⟩ := FpqcJoint.exists_desc h m (by
    intro i j A x y e
    by_cases hx : UnitAt t f x
    · exact both _ _ e hx
    have hy : ¬UnitAt t f y := fun d => hx (d.tr e.symm)
    obtain rfl := true_of hx
    obtain rfl := true_of hy
    exact congrArg (fun u : pb f f ⟶ Y => Hom.app u ⟨⟨x,y⟩,e⟩) pair)
  refine ⟨d,FpqcJoint.hom_ext h (fun i => ?_),z true,z false⟩
  rw [← Category.assoc,z,comp]

lemma desc [FpqcSheaf Y] [FpqcSheaf Z]
    (h : Both t f) (hf : Thin t f) (r : Reduced (pb f f))
    {p : Y ⟶ Z} (s : Separated p) (g : X ⟶ Z)
    (a : U ⟶ Y) (ha : a ≫ p = f ≫ g)
    (one : ∀ ⦃A⦄ (x : X A), IsUnit (t.val x) → ∃! y, p.app y = g.app x) :
    ∃ d, d ≫ p = g ∧ f ≫ d = a := by
  have lifts {A} (x : (left t).space A) : ∃! y, p.app y = g.app x.1 :=
    one x.1 ((in_locus _ _).mp x.property)
  choose b eq un using @lifts
  dsimp only at eq un
  let b' : (left t).space ⟶ Y :=
    { app := b
      naturality := fun φ x => by
        symm; apply un
        rw [p.naturality, eq, ← g.naturality]; rfl }
  obtain ⟨d,i,j,-⟩ := map_desc h hf r s g a b' ha (hom_ext fun _ => eq)
    (fun _ x _ => un _ _ (congrArg (fun u => Hom.app u x) ha))
  exact ⟨d,i,j⟩

end ThinPatch
end OAI.NumberTheory.Langlands.AG
