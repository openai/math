module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Atlas
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Associativity and unit of width comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped Ac

namespace Merge

open CategoryTheory.Langlands

/-! Abstract ribbon action. At energy y use I(y) ⊗ X.
At x+y=z, `act` is the merge. -/

variable {C : Ac} [Tensor C] (I : Ribbon C) (X : C)

def mul (x y z : ℝ) := (I.mul x y).hom ≫ₐ I.change (x+y) z

def act (x y z : ℝ) : Mor (I.obj x ⊗ₒ (I.obj y ⊗ₒ X)) (I.obj z ⊗ₒ X) :=
  (tAssoc _ _ _).inv ≫ₐ mul I x y z ▷ₐ X

private theorem assoc {x y z u v d : ℝ} (hu : x+y=u) (hv : y+z=v) (hd : x+v=d) :
    mul I x y u ▷ₐ _ ≫ₐ mul I u z d =
      (tAssoc _ _ _).hom ≫ₐ _ ◁ₐ mul I y z v ≫ₐ mul I x v d := by
  subst u v d
  simpa only [mul, I.change_self, Mor.seq_aid] using I.assoc x y z

omit [Tensor C] in
private theorem pre {A B D : C} (e : IsoA A B) {f g : Mor B D}
    (h : e.hom ≫ₐ f = e.hom ≫ₐ g) : f = g := by
  rw [← e.inv_hom_seq f, h, e.inv_hom_seq]

theorem act_assoc {x y z u v d : ℝ} (hu : x+y=u) (hv : y+z=v) (hd : x+v=d) :
    mul I x y u ▷ₐ _ ≫ₐ act I X u z d =
      (tAssoc _ _ _).hom ≫ₐ _ ◁ₐ act I X y z v ≫ₐ act I X x v d := by
  apply pre (tAssoc (I.obj x ⊗ₒ I.obj y) (I.obj z) X)
  unfold act
  rw [← raₐ% tAssoc_nat₁, IsoA.hom_inv_seq, ← wr_seq, assoc I hu hv hd, wr_seq,
    wr_seq, ← raₐ% tPentagon, ← raₐ% wl_seq, IsoA.hom_inv_seq, ← raₐ% tAssoc_nat₂,
    IsoA.hom_inv_seq]

theorem act_unit (x : ℝ) :
    I.unit.hom ▷ₐ _ ≫ₐ act I X 0 x x = (tLUnit _).hom := by
  apply pre (tAssoc (tUnit C) (I.obj x) X)
  unfold act mul
  rw [← raₐ% tAssoc_nat₁, IsoA.hom_inv_seq, ← wr_seq, I.lunit, tAssoc_tLUnit]

end Merge

variable {R : Arith}

/-- In `R.B` apply `Merge` with energies equal to negative log-width adjustments:
the action on the starting bundle is exactly the atlas merge. So for associativity
or unit the appropriate merges are the atlas comparisons with additive argument
equalities identified. -/
theorem Hub.atlasIso_inv (x : Hub R) (I : Ribbon R.B) (a b : ℝ) :
    (x.atlasIso I a b).inv = R.obj.map (Merge.act I x.X.inB (-a) (-b) (-(a+b))) :=
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
