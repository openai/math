module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
public import OAI.NumberTheory.Langlands.AF.TensorCarries

/-!
# Comparisons under an arithmetic map, allowing specified comparison isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

namespace AddMap

variable (m : AddMap R S) {A B : R.Bundle} {A' B' : S.Bundle}

/-- Generic comparison from a comparison on bundles. -/
def cmp (A : R.Bundle) (A' : S.Bundle) (i : IsoA (m.c A.obj) A'.obj) :
    IsoA (m.g A.gen) A'.gen :=
  (m.bundle A).mapIso A' i

@[simp]
lemma cmp_refl (A : R.Bundle) :
    m.cmp A (m.bundle A) (.refl _) = .refl _ := IsoA.ext (Bundle.map_aid _)

lemma carries_iff (A B : R.Bundle) (A' B' : S.Bundle) (i : IsoA (m.c A.obj) A'.obj)
    (j : IsoA (m.c B.obj) B'.obj) (f : Mor A.obj B.obj) (f' : Mor A'.obj B'.obj) :
    m.c.Carries i j f f' ↔
      m.g.Carries (m.cmp A A' i) (m.cmp B B' j) (A.map B f) (A'.map B' f') := by
  unfold AF.Carries
  rw [← Bundle.map_inj (m.bundle A) B', Bundle.map_seq _ (m.bundle B),
    Bundle.map_seq _ A', m.bundle_map]
  rfl

end AddMap

namespace TMap

variable (m : TMap R S)

lemma cmp_unit : m.cmp R.unit S.unit m.tc.unit.symm = m.tg.unit.symm :=
  IsoA.ext m.unit_inv

lemma cmp_tensor (A B : R.Bundle) (A' B' : S.Bundle)
    (i : IsoA (m.c A.obj) A'.obj) (j : IsoA (m.c B.obj) B'.obj) :
    m.cmp (A.tensor B) (A'.tensor B') (m.tc.cmul i j) =
      m.tg.cmul (m.cmp A A' i) (m.cmp B B' j) := by
  apply IsoA.ext
  change (m.bundle (A.tensor B)).map (A'.tensor B') ((m.tc.mul ..).inv ≫ₐ i.hom ⊗ₐ j.hom) = _
  rw [Bundle.map_seq _ ((m.bundle A).tensor (m.bundle B)), Bundle.map_tensor,
    m.mul_inv]
  rfl

end TMap

namespace AddMap

variable (m : AddMap R S)

lemma carries_reframe (A : R.Bundle) (A' : S.Bundle) (i : IsoA (m.c A.obj) A'.obj)
    {P : R.G} {P' : S.G} (e : IsoA A.gen P) (e' : IsoA A'.gen P') :
    m.g.Carries (m.cmp A A' i) (m.cmp (A.reframe e) (A'.reframe e') i) e.hom e'.hom := by
  have h := (m.carries_iff A (A.reframe e) A' (A'.reframe e') i i _ _).mp (m.c.carries_aid i)
  rw [Bundle.map_to_reframe, Bundle.map_to_reframe, Bundle.map_aid, Bundle.map_aid,
    Mor.aid_seq, Mor.aid_seq] at h
  exact h

lemma cmp_reframe (A : R.Bundle) (A' : S.Bundle) (i : IsoA (m.c A.obj) A'.obj)
    {P : R.G} {P' : S.G} (e : IsoA A.gen P) (e' : IsoA A'.gen P') (j : IsoA (m.g P) P')
    (h : m.g.Carries (m.cmp A A' i) j e.hom e'.hom) :
    m.cmp (A.reframe e) (A'.reframe e') i = j := IsoA.ext <|
  (m.g.iso e).hom_isIso.cancel_left.mp ((m.carries_reframe A A' i e e').comm.trans h.comm.symm)

end AddMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
