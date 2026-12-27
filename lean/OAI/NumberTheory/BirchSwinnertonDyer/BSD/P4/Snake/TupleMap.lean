module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Tuple

/-!
# Morphisms of systems

`PosSys.Hom F X Y` (similarly negative) encodes a system map on
slots after F. It gives a map of tuples when F is outside the list.
Mostly this will be used for `F=[]` and singleton edges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {K L M : Finset ι} {i j k : ι} {F G : List (Edge ι)}

namespace PosSys

/-- Compatible family on F. -/
structure Hom (F : List (Edge ι)) (X Y : PosSys S C K) where
  v {i : ι} (hi : i ∈ K) : On F (X.v hi) (Y.v hi)
  sq {i j : ι} (hi : i ∈ K) (hj : j ∈ K) (lt : i < j)
    (G : List (Edge ι)) (g : S.Covers G F) (e : S.Covers G [(i,j)]) :
    (v hi).ar G g ≫ (Y.t hi hj lt).ar G e =
      (X.t hi hj lt).ar G e ≫ (v hj).ar G g

namespace Hom
attribute [reassoc] sq

variable {X Y Z : PosSys S C K}

@[ext (iff := false)]
lemma ext {a b : Hom F X Y} (h : ∀ ⦃i⦄ (hi : i ∈ K), a.v hi = b.v hi) : a = b := by
  cases a; cases b
  congr
  funext i hi
  exact h hi

@[simps v]
def id : Hom F X X where
  v _ := .id
  sq _ _ _ _ _ _ := by simp

@[simps v]
def more (a : Hom F X Y) (g : S.Covers G F) : Hom G X Y where
  v hi := (a.v hi).more g
  sq _ _ _ _ h _ := a.sq _ _ _ _ (h.trans g) _

@[simps v]
def comp (a : Hom F X Y) (b : Hom F Y Z) : Hom F X Z where
  v hi := (a.v hi).comp (b.v hi)
  sq _ _ _ _ _ _ := by
    simp only [On.comp_ar]
    rw [Category.assoc, b.sq, a.sq_assoc]

@[simps v]
def sub (a : Hom F X Y) (s : L ⊆ K) : Hom F (X.sub s) (Y.sub s) where
  v hi := a.v (s hi)
  sq hi hj := a.sq (s hi) (s hj)

/-- Induced map on tuples. -/
def map (a : Hom F X Y) (out : Outside K F) : On F X.tuple Y.tuple :=
  Y.lift out (fun _ hi => (a.v hi).pre (X.leg hi)) fun _ _ hi hj lt G g e => by
    simp only [On.pre_ar]
    rw [Category.assoc, a.sq, X.law_assoc]

@[reassoc (attr := simp)]
lemma map_leg (a : Hom F X Y) (out : Outside K F) (g : S.Covers G F) (hi : i ∈ K) :
    (a.map out).ar G g ≫ (Y.leg hi).ar G .nil =
      (X.leg hi).ar G .nil ≫ (a.v hi).ar G g :=
  Y.lift_leg _ _ _ g hi

@[reassoc (attr := simp)]
lemma map_leg_hom (a : Hom [] X Y) (hi : i ∈ K) :
    (a.map .nil).hom ≫ (Y.leg hi).hom = (X.leg hi).hom ≫ (a.v hi).hom :=
  a.map_leg .nil (G := []) .nil hi

@[simp]
lemma map_id (out : Outside K F) : map (X := X) id out = On.id := by
  apply On.ext
  apply X.ext out
  intro i hi
  simp

lemma map_comp (a : Hom F X Y) (b : Hom F Y Z) (out : Outside K F) :
    (a.comp b).map out = (a.map out).comp (b.map out) := by
  apply On.ext
  apply Z.ext out
  intro i hi
  simp [Category.assoc]

lemma map_more (a : Hom F X Y) (out : Outside K F) (out' : Outside K G) (g : S.Covers G F) :
    (a.more g).map out' = (a.map out).more g := by
  apply On.ext
  apply Y.ext out'
  intro i hi
  simp

lemma map_res (a : Hom F X Y) (out : Outside K F) (s : L ⊆ K) :
    (a.map out).post (Y.res s) = ((a.sub s).map (out.mono s)).pre (X.res s) := by
  apply On.ext
  apply (Y.sub s).ext (out.mono s)
  intro i hi
  simp [Category.assoc]

@[reassoc]
lemma map_res_hom (a : Hom [] X Y) (s : L ⊆ K) :
    (a.map .nil).hom ≫ (Y.res s).hom =
      (X.res s).hom ≫ ((a.sub s).map .nil).hom :=
  congrArg On.hom (a.map_res .nil s)

end Hom

end PosSys

namespace NegSys

/-- Compatible family on F. -/
structure Hom (F : List (Edge ι)) (X Y : NegSys S C K) where
  v {i : ι} (hi : i ∈ K) : On F (X.v hi) (Y.v hi)
  sq {i j : ι} (hi : i ∈ K) (hj : j ∈ K) (lt : i < j)
    (G : List (Edge ι)) (g : S.Covers G F) (e : S.Covers G [(i,j)]) :
    (v hj).ar G g ≫ (Y.t hi hj lt).ar G e =
      (X.t hi hj lt).ar G e ≫ (v hi).ar G g

namespace Hom
attribute [reassoc] sq

variable {X Y Z : NegSys S C K}

@[ext (iff := false)]
lemma ext {a b : Hom F X Y} (h : ∀ ⦃i⦄ (hi : i ∈ K), a.v hi = b.v hi) : a = b := by
  cases a; cases b
  congr
  funext i hi
  exact h hi

@[simps v]
def id : Hom F X X where
  v _ := .id
  sq _ _ _ _ _ _ := by simp

@[simps v]
def more (a : Hom F X Y) (g : S.Covers G F) : Hom G X Y where
  v hi := (a.v hi).more g
  sq _ _ _ _ h _ := a.sq _ _ _ _ (h.trans g) _

@[simps v]
def comp (a : Hom F X Y) (b : Hom F Y Z) : Hom F X Z where
  v hi := (a.v hi).comp (b.v hi)
  sq _ _ _ _ _ _ := by
    simp only [On.comp_ar]
    rw [Category.assoc, b.sq, a.sq_assoc]

@[simps v]
def sub (a : Hom F X Y) (s : L ⊆ K) : Hom F (X.sub s) (Y.sub s) where
  v hi := a.v (s hi)
  sq hi hj := a.sq (s hi) (s hj)

/-- Induced map on tuples. -/
def map (a : Hom F X Y) (out : Outside K F) : On F X.tuple Y.tuple :=
  X.desc out (fun _ hi => (a.v hi).post (Y.leg hi)) fun _ _ hi hj lt G g e => by
    simp only [On.post_ar]
    rw [← a.sq_assoc, Y.law]

@[reassoc (attr := simp)]
lemma map_leg (a : Hom F X Y) (out : Outside K F) (g : S.Covers G F) (hi : i ∈ K) :
    (X.leg hi).ar G .nil ≫ (a.map out).ar G g =
      (a.v hi).ar G g ≫ (Y.leg hi).ar G .nil :=
  X.desc_leg _ _ _ g hi

@[reassoc (attr := simp)]
lemma map_leg_hom (a : Hom [] X Y) (hi : i ∈ K) :
    (X.leg hi).hom ≫ (a.map .nil).hom = (a.v hi).hom ≫ (Y.leg hi).hom :=
  a.map_leg .nil (G := []) .nil hi

@[simp]
lemma map_id (out : Outside K F) : map (X := X) id out = On.id := by
  apply On.ext
  apply X.ext out
  intro i hi
  simp

lemma map_comp (a : Hom F X Y) (b : Hom F Y Z) (out : Outside K F) :
    (a.comp b).map out = (a.map out).comp (b.map out) := by
  apply On.ext
  apply X.ext out
  intro i hi
  simp [Category.assoc]

lemma map_more (a : Hom F X Y) (out : Outside K F) (out' : Outside K G) (g : S.Covers G F) :
    (a.more g).map out' = (a.map out).more g := by
  apply On.ext
  apply X.ext out'
  intro i hi
  simp

lemma map_res (a : Hom F X Y) (out : Outside K F) (s : L ⊆ K) :
    (a.map out).pre (X.res s) = ((a.sub s).map (out.mono s)).post (Y.res s) := by
  apply On.ext
  apply (X.sub s).ext (out.mono s)
  intro i hi
  simp

@[reassoc]
lemma map_res_hom (a : Hom [] X Y) (s : L ⊆ K) :
    (X.res s).hom ≫ (a.map .nil).hom =
      ((a.sub s).map .nil).hom ≫ (Y.res s).hom :=
  congrArg On.hom (a.map_res .nil s)

end Hom

end NegSys

namespace On

omit [LinearOrder ι]

variable {A B C' D : List (Edge ι)} {W X Y Z : Bundle S C}

/-- Reduce a triangle test to a smaller restriction. -/
lemma tri {a : On A X Y} {b : On B Y Z} {c : On C' X Z}
    (h : S.Covers G F) (ha : S.Covers F A) (hb : S.Covers F B) (hc : S.Covers F C')
    (test : a.ar F ha ≫ b.ar F hb = c.ar F hc) :
    a.ar G (h.trans ha) ≫ b.ar G (h.trans hb) = c.ar G (h.trans hc) := by
  rw [← cancel_epi (X.res h), a.res_assoc ha, b.res hb, c.res hc, ← Category.assoc, test]

/-- Reduce a square test to a smaller restriction. -/
lemma square {a : On A X Y} {b : On B Y Z} {c : On C' X W} {d : On D W Z}
    (h : S.Covers G F) (ha : S.Covers F A) (hb : S.Covers F B)
    (hc : S.Covers F C') (hd : S.Covers F D)
    (test : a.ar F ha ≫ b.ar F hb = c.ar F hc ≫ d.ar F hd) :
    a.ar G (h.trans ha) ≫ b.ar G (h.trans hb) = c.ar G (h.trans hc) ≫ d.ar G (h.trans hd) := by
  rw [← cancel_epi (X.res h), a.res_assoc ha, b.res hb, c.res_assoc hc, d.res hd,
    ← Category.assoc, test, Category.assoc]

end On

omit [LinearOrder ι]

/-- Disjoint lists give external single-edge test. -/
lemma Outside.one (d : Disjoint K L) (hi : i ∈ L) (j : ι) :
    Outside K [(i,j)] :=
  outside_singleton.mpr (Finset.disjoint_right.mp d hi)

/-- Disjoint lists give external two-edge test. -/
lemma Outside.two (d : Disjoint K L) (hi : i ∈ L) (hj : j ∈ L)
    (ne : i ≠ j) (a b : ι) :
    Outside K [(i,a), (j,b)] where
  forest := by simp [Ne.symm ne]
  avoids := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Finset.disjoint_right.mp d hi
    obtain rfl := List.mem_singleton.mp he
    exact Finset.disjoint_right.mp d hj

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
