module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh.Psh

/-! Constant coefficient complexes and maps out of them. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory

variable (X : Spc) {M N P : Ab}

def plain (M : Ab) : Psh X where
  val _ := M
  r _ _ := AddMonoidHom.id M
  laws := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

abbrev cache (M : Ab) : Coeff X := (plain X M).one

def plainMap (f : M →+ N) : (plain X M).Hom (plain X N) where
  app _ := f
  natural _ _ _ := rfl

def plainPair (m : M →+ N →+ P) : (plain X M).Pair (plain X N) (plain X P) where
  app _ := m
  natural _ _ _ _ := rfl

abbrev stash (f : M →+ N) : (cache X M).Hom (cache X N) := (plainMap X f).one

abbrev knit (m : M →+ N →+ P) : (cache X M).Pair (cache X N) (cache X P) :=
  (plainPair X m).one

variable {X} {Y : Spc} {A B C : Coeff X}

abbrev item (f : (cache X M).Hom A) : M →+ A.Ob.X 0 := f.atX.f 0

lemma at_item (f : (cache X M).Hom A) (u : Y ⟶ X) (x : M) :
    (A.ρ u).f 0 (item f x) = (f.app u).f 0 x :=
  f.natural (𝟙 X) u 0 x

set_option backward.isDefEq.respectTransparency.types false in
lemma cache_ext {f g : (cache X M).Hom A} (h : ∀ x, item f x = item g x) : f = g := by
  ext U u i x
  cases i with
  | zero => rw [← at_item, ← at_item, h]
  | succ i =>
    rw [show x = 0 from Subsingleton.elim (α := (Cx.one M).X _) _ _, map_zero, map_zero]

set_option backward.isDefEq.respectTransparency.types false in
def pack (f : M →+ A.Ob.X 0) (h : ∀ x, A.Ob.d 0 (f x) = 0) :
    (cache X M).Hom A where
  app u := (A.ρ u).comp (Cx.augment f h)
  natural u v i x := by
    cases i with
    | zero => exact A.r_ρ u v 0 (f x)
    | succ i =>
      rw [show x = 0 from Subsingleton.elim (α := (Cx.one M).X _) _ _]
      simp

lemma item_pack (f : M →+ A.Ob.X 0) (h) (x) : item (pack f h) x = f x := A.ρ_id ..

lemma item_stash (f : M →+ N) (x) : item (stash X f) x = f x := rfl

lemma item_comp (g : A.Hom B) (f : (cache X M).Hom A) (x) :
    item (g.comp f) x = g.atX.f 0 (item f x) := rfl

lemma item_pull (f : (cache X M).Hom A) (u : Y ⟶ X) (x) :
    item (f.pull u) x = (A.ρ u).f 0 (item f x) := (at_item f u x).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma knit_comm (m : M →+ N →+ P) (q : A.Pair B C)
    (a : (cache X M).Hom A) (b : (cache X N).Hom B) (c : (cache X P).Hom C)
    (h : ∀ x y, item c (m x y) = q.atX.cup (i:=0) (j:=0) rfl (item a x) (item b y)) :
    (knit X m).Comm q a b c := by
  rintro U u i j _ rfl x y
  cases i with
  | succ =>
    rw [show x = 0 from Subsingleton.elim (α := (Cx.one M).X _) _ _]
    simp
  | zero =>
    cases j with
    | succ =>
      rw [show y = 0 from Subsingleton.elim (α := (Cx.one N).X _) _ _]
      simp
    | zero =>
      rw [← at_item, ← at_item, ← at_item]
      exact (congrArg ((C.ρ u).f _) (h x y)).trans
        (q.natural (𝟙 X) u (show 0+0=0 from rfl) _ _)

lemma weave {f : (cache X M).Hom A} {g : (cache X N).Hom B}
    (m : M →+ N) (a : A.Hom B)
    (h : ∀ x, a.atX.f 0 (item f x) = item g (m x))
    (S : Site) (i x) :
    a.HH S i (f.HH S i x) = g.HH S i ((stash X m).HH S i x) := by
  have e : a.comp f = g.comp (stash X m) := cache_ext h
  simpa only [Coeff.Hom.comp_HH, AddMonoidHom.comp_apply]
    using congrArg (fun z => z.HH S i x) e

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
