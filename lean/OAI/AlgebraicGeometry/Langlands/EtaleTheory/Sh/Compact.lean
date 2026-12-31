module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Border
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Triangle

/-!
# Independence of compactification

For torsion images of extensions by zero along immersions.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function
set_option autoImplicit false

namespace Sh

variable [ProperBC] {U X Y Z : Spc}
variable {F : Sh etale U} {A : Sh etale X} {B : Sh etale Y}
variable {i : U ⟶ X} {j : U ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
variable {ℓ n : ℕ} [Fact ℓ.Prime]

lemma compact_triangle [IsScheme Y]
    {v : X ⟶ Y} (hv : Proper v) (hj : Immersion j) (e : i ≫ v = j)
    (inv : InvertibleOn Y ℓ) (k : A.Killed (ℓ^n))
    (a : A.Extension i F) (b : B.Extension j F)
    (g : Y ⟶ Z) (m) : (A.image (v ≫ g) m).Iso (B.image g m) := by
  subst j
  have bc := ProperBC.bc hv k inv
  have t : ((A.image v 0).pull (i ≫ v)).Iso (A.pull i) :=
    ⟨(A.review v).pull i,triangle_review hv hj bc a.support⟩
  have c : (A.image v 0).Extension (i ≫ v) F :=
    ⟨triangle_off hj bc a.support 0, t.trans a.iso⟩
  have ac := A.acyclic_review v (triangle_higher hv hj bc a.support)
  have step : ((A.image v 0).image g m).Iso (A.image (v ≫ g) m) :=
    ⟨_,ac.composeImage g m⟩
  exact step.symm.trans (((border hj).unique c b).image g m)

theorem compact_image [IsScheme Z]
    (hi : Immersion i) (hj : Immersion j) (hf : Proper f) (hg : Proper g)
    (e : i ≫ f = j ≫ g) (inv : InvertibleOn Z ℓ)
    (k : F.Killed (ℓ^n))
    (a : A.Extension i F) (b : B.Extension j F) (m) :
    (A.image f m).Iso (B.image g m) := by
  have sq := pb.isPullback f g
  have l := hg.base sq.flip
  have r := hf.base sq
  have := hf.finiteType.locallyFiniteType.representable.scheme
  have := hg.finiteType.locallyFiniteType.representable.scheme
  have := l.finiteType.locallyFiniteType.representable.scheme
  have im : Immersion (pb.lift i j e) := Immersion.of_comp (f := pb.lift i j e) hi l.separated
  have c := F.extension (border im)
  have k' := k.extend (border im)
  refine (compact_triangle l hi (i := pb.lift i j e) rfl (inv.pull f) k' c a f m).symm.trans ?_
  rw [sq.w]
  exact compact_triangle r hj (i := pb.lift i j e) rfl (inv.pull g) k' c b g m

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
