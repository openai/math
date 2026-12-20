module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Move

/-! # Closure law for the domains of a reading

For deriving Reading properties uniformly. Intended that typeclass
synthesis can infer `ob` given `adm`. As usual for these dependent
matrix domains, unification of a concrete matrix admissibility
predicate against `adm A` might not infer `adm`; the reading will
normally be given explicitly at a use site.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mold

class Shapes (ob : Mold → Prop) : Prop where
  one : ob 1
  add {X Y} : ob X → ob Y → X.grade = Y.grade → ob (X+Y)
  mul {X Y} : ob X → ob Y → ob (X*Y)

instance {g : Ground} : Shapes (Good g) := ⟨good_one, Good.add, Good.mul⟩
instance : Shapes Basic := ⟨basic_one, Basic.add, Basic.mul⟩

class Domains (ob : outParam (Mold → Prop)) (adm : {X Y : Mold} → X.Mat Y → Prop) :
    Prop where
  src {X Y} {A : Mat X Y} : adm A → ob X
  tgt {X Y} {A : Mat X Y} : adm A → ob Y
  good {X Y} {A : Mat X Y} : adm A → A.Good ⊤
  congr {X Y} {A B : Mat X Y} : adm A → A ≈ₘ B → adm B
  id {X} : ob X → adm X.id
  zero {X Y} : ob X → ob Y → X.grade = Y.grade → adm (0 : Mat X Y)

  add {X Y} {A B : Mat X Y} : adm A → adm B → adm (A+B)
  neg {X Y} {A : Mat X Y} : adm A → adm (-A)
  comp {X Y Z} {A : Mat Y Z} {B : Mat X Y} : adm A → adm B → adm (A ⊚ₘ B)
  ten {X Y Z T} {A : Mat X Y} {B : Mat Z T} : adm A → adm B → adm (A.ten B)
  pair {X Y Z} {A : Mat X Y} {B : Mat X Z} : adm A → adm B → adm (A.pair B)
  copair {X Y Z} {A : Mat X Z} {B : Mat Y Z} : adm A → adm B → adm (A.copair B)
  move {X Y} (m : Move X Y) : ob X → ob Y → adm m.mat

instance {g : Ground} : Domains (Good g) (fun A => A.Good g) where
  src := Mat.Good.src
  tgt := Mat.Good.tgt
  good h := h.mono le_top
  congr := Mat.Good.congr
  id := Mat.good_id
  zero := Mat.good_zero
  add := Mat.Good.add
  neg := Mat.Good.neg
  comp := Mat.Good.comp
  ten := Mat.Good.ten
  pair := Mat.Good.pair
  copair := Mat.Good.copair
  move := Move.good

namespace Domains

variable {ob : Mold → Prop} {adm : {X Y : Mold} → X.Mat Y → Prop} [Domains ob @adm]
variable {X Y Z T : Mold} {A A' : X.Mat Y}

include ob
lemma grade (h : adm A) : X.grade = Y.grade := (good h).grade

lemma good_ob (adm : {X Y : Mold} → X.Mat Y → Prop) [Domains ob @adm] (hx : ob X) :
    X.Good ⊤ := (good (id (adm := @adm) hx)).src

lemma sub (ha : adm A) (ha' : adm A') : adm (A-A') := by
  rw [sub_eq_add_neg]; exact add ha (neg ha')

lemma sum {ι : Type*} {s : Finset ι} {A : ι → X.Mat Y}
    (hx : ob X) (hy : ob Y) (hd : X.grade = Y.grade) (h : ∀ i ∈ s, adm (A i)) :
    adm (∑ i ∈ s, A i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero hx hy hd) h

lemma both {B : Z.Mat T} (ha : adm A) (hb : adm B) (hd : X.grade = Z.grade) :
    adm (A.both B) := by
  rw [Mat.both_pair]
  exact pair
    (copair ha (zero (src hb) (tgt ha) (hd.symm.trans (grade ha))))
    (copair (zero (src ha) (tgt hb) (hd.trans (grade hb))) hb)

lemma fst (hx : ob X) (hy : ob Y) (hd : X.grade = Y.grade) :
    adm (X.fst Y) :=
  copair (id hx) (zero hy hx hd.symm)

lemma snd (hx : ob X) (hy : ob Y) (hd : X.grade = Y.grade) :
    adm (X.snd Y) :=
  copair (zero hx hy hd) (id hy)

lemma inl (hx : ob X) (hy : ob Y) (hd : X.grade = Y.grade) :
    adm (X.inl Y) :=
  pair (id hx) (zero hx hy hd)

lemma inr (hx : ob X) (hy : ob Y) (hd : X.grade = Y.grade) :
    adm (X.inr Y) :=
  pair (zero hy hx hd.symm) (id hy)

variable [Shapes ob]

lemma swap (hx : ob X) (hy : ob Y) :
    adm (X.swap Y) :=
  move (Move.swap X Y) (Shapes.mul hx hy) (Shapes.mul hy hx)

lemma assoc (hx : ob X) (hy : ob Y) (hz : ob Z) :
    adm (X.assoc Y Z) :=
  move (Move.assoc X Y Z) (Shapes.mul (Shapes.mul hx hy) hz) (Shapes.mul hx (Shapes.mul hy hz))

lemma lunit (hx : ob X) : adm X.lunit :=
  move (Move.lunit X) (Shapes.mul Shapes.one hx) hx

lemma runit (hx : ob X) : adm X.runit :=
  move (Move.runit X) (Shapes.mul hx Shapes.one) hx

lemma smul {x : ℕ → KB} (hx : adm (num x)) (ha : adm A) : adm (x • A) := by
  let m := Move.lunit X
  have hm : adm m.symm.mat := move m.symm (src ha) (Shapes.mul Shapes.one (src ha))
  apply congr (comp (comp (lunit (tgt ha)) (ten hx ha)) hm)
  apply ((lunit_comp_num (good ha) x).whiskerRight _).trans
  rw [Mat.comp_assoc]
  have e := m.mat_symm (good_one.mul (good ha).src) (good ha).src
  apply (e.whiskerLeft _).trans
  rw [Mat.smul_comp]
  exact (good ha).comp_id.smul _

end Domains
end OAI.NumberTheory.BSD.RADCOM.Mold
