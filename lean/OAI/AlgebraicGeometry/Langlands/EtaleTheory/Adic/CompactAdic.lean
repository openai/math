module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicSupport
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Border
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Triangle

/-!
# Independence of compactification

For adic images of extensions by zero along immersions.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function
set_option autoImplicit false

namespace Adic

variable [ProperBC] {U X Y Z : Spc}
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {F : Adic ℓ etale U} {A : Adic ℓ etale X} {B : Adic ℓ etale Y}
variable {i : U ⟶ X} {j : U ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

lemma compact_triangle [IsScheme Y]
    {v : X ⟶ Y} (hv : Proper v) (hj : Immersion j) (e : i ≫ v = j)
    (inv : InvertibleOn Y ℓ)
    (a : A.Extension i F) (b : B.Extension j F)
    (g : Y ⟶ Z) (m) : (A.image (v ≫ g) m).Iso (B.image g m) := by
  subst j
  have bc (n) := ProperBC.bc hv (A.killed n) inv
  have t : ((A.image v 0).pull (i ≫ v)).Iso (A.pull i) :=
    ⟨(A.review v).pull i,fun n => Sh.triangle_review hv hj (bc n) (a.support n)⟩
  have c : (A.image v 0).Extension (i ≫ v) F :=
    ⟨fun n => Sh.triangle_off hj (bc n) (a.support n) 0, t.trans a.iso⟩
  have ac := A.acyclic_review v (fun n => Sh.triangle_higher hv hj (bc n) (a.support n))
  have step : ((A.image v 0).image g m).Iso (A.image (v ≫ g) m) :=
    ⟨_,ac.composeImage g m⟩
  exact step.symm.trans (((border hj).unique_adic c b).image g m)

theorem compact_image [IsScheme Z]
    (hi : Immersion i) (hj : Immersion j) (hf : Proper f) (hg : Proper g)
    (e : i ≫ f = j ≫ g) (inv : InvertibleOn Z ℓ)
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
  refine (compact_triangle l hi (i := pb.lift i j e) rfl (inv.pull f) c a f m).symm.trans ?_
  rw [sq.w]
  exact compact_triangle r hj (i := pb.lift i j e) rfl (inv.pull g) c b g m

end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
