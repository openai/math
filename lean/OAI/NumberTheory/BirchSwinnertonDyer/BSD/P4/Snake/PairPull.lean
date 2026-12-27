module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Coinc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl.PairPull

/-!
# Matching pulled pairs

Existence of isos between pulled pairs with matching prescriptions,
and extensionality after pull (and on external slots).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C D V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] [Category* D] [Abelian D] [Category* V] [Abelian V]
  {S : Scene ι T} {P : Pull T C V} {Q : Pull T D V}

variable {K L : Finset ι} {i j k : ι} {F G : List (Edge ι)}

variable [LinearOrder ι]
variable {H X : Bundle S C} {H' X' : Bundle S D}

namespace PPair

variable {r : PReq K j H X} {r' : PReq K j H' X'}
  (A : PPair r) (B : PPair r') {Y : T ⥤ V}

lemma pull_slot_ext (p : P.Pins S K j) (out : Outside K F)
    {f g : Y ⟶ P.u.obj (A.bundle.slot F)}
    (s : f ≫ P.u.map (A.short.ar F .nil) =
      g ≫ P.u.map (A.short.ar F .nil))
    (t : f ≫ P.u.map (A.top.ar F .nil) =
      g ≫ P.u.map (A.top.ar F .nil)) : f = g := by
  exact Impl.pos_pair_pull_ext A p out s t

lemma pull_ext (p : P.Pins S K j)
    {f g : Y ⟶ P.u.obj A.bundle.obj}
    (s : f ≫ P.u.map A.short.hom = g ≫ P.u.map A.short.hom)
    (t : f ≫ P.u.map A.top.hom = g ≫ P.u.map A.top.hom) : f = g :=
  A.pull_slot_ext p .nil s t

lemma pull_exists (p : P.Pins S K j) (q : Q.Pins S K j)
    (s : Coinc P Q H H') (t : Coinc P Q X X')
    (sq : ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map ((r.arm hi).ar _ .refl) ≫ (t.slot (p.slot hi) (q.slot hi)).hom =
      (s.slot (p.slot hi) (q.slot hi)).hom ≫ Q.u.map ((r'.arm hi).ar _ .refl)) :
    ∃ e : Coinc P Q A.bundle B.bundle,
      P.u.map A.short.hom ≫ s.hom = e.hom ≫ Q.u.map B.short.hom ∧
      P.u.map A.top.hom ≫ t.hom = e.hom ≫ Q.u.map B.top.hom := by
  exact Impl.pos_pair_pull_exists A B p q s t sq

end PPair

namespace NPair

variable {r : NReq K j H X} {r' : NReq K j H' X'}
  (A : NPair r) (B : NPair r') {Y : T ⥤ V}

lemma pull_slot_ext (p : P.Pins S K j) (out : Outside K F)
    (reg : ∀ ⦃i⦄, i ∈ K → QSlot.Reg Y (S.cut (i,j)))
    {f g : P.u.obj (A.bundle.slot F) ⟶ Y}
    (s : P.u.map (A.short.ar F .nil) ≫ f =
      P.u.map (A.short.ar F .nil) ≫ g)
    (t : P.u.map (A.top.ar F .nil) ≫ f =
      P.u.map (A.top.ar F .nil) ≫ g) : f = g := by
  exact Impl.neg_pair_pull_ext A p out reg s t

lemma pull_ext (p : P.Pins S K j)
    (reg : ∀ ⦃i⦄, i ∈ K → QSlot.Reg Y (S.cut (i,j)))
    {f g : P.u.obj A.bundle.obj ⟶ Y}
    (s : P.u.map A.short.hom ≫ f = P.u.map A.short.hom ≫ g)
    (t : P.u.map A.top.hom ≫ f = P.u.map A.top.hom ≫ g) : f = g :=
  A.pull_slot_ext p .nil reg s t

lemma pull_exists (p : P.Pins S K j) (q : Q.Pins S K j)
    (s : Coinc P Q H H') (t : Coinc P Q X X')
    (sq : ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map ((r.arm hi).ar _ .refl) ≫ (s.slot (p.slot hi) (q.slot hi)).hom =
      (t.slot (p.slot hi) (q.slot hi)).hom ≫ Q.u.map ((r'.arm hi).ar _ .refl)) :
    ∃ e : Coinc P Q A.bundle B.bundle,
      P.u.map A.short.hom ≫ e.hom = s.hom ≫ Q.u.map B.short.hom ∧
      P.u.map A.top.hom ≫ e.hom = t.hom ≫ Q.u.map B.top.hom := by
  exact Impl.neg_pair_pull_exists A B p q s t sq

end NPair

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
