module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Scenic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Main

/-!
# Calibration on the physical scenery

Physical staging of the whole abstract theorem. All coefficients
and product compatibilities now live on scenery. Given a rendering
on sound and restored decks we have the maneuver, with strict
coefficient conclusion on rendering the calibration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat BSD.P4.Snake BSD.P4.Maneuver
namespace BSD.P4.Dawn

set_option maxHeartbeats 20000

universe u v k l r s

section
variable {A B C : Room.{u,v,k,l,r,s}} {X X' : A.View} {a a' : A.P} {i : ℤ}

namespace Stamp

def Natural (u : Stamp A a X i) (v : Stamp A a' X' i) (g : a ⟶ a') (f : X ⟶ X') :
    Prop :=
  A.rep.map g ≫ v.iso.hom = u.iso.hom ≫ homologyMap f i

lemma Natural.pull
    {u : Stamp A a X i} {v : Stamp A a' X' i} {g : a ⟶ a'} {f : X ⟶ X'}
    {Y Y' : A.View} {x : Y ≅ X} {y : Y' ≅ X'} {h : Y ⟶ Y'}
    (n : Natural u v g f) (k : ProjectsTo x y h f) :
    Natural (u.move x.symm) (v.move y.symm) g h := by
  rw [Natural, move_hom, move_hom, ← assoc, n]
  simp only [Iso.symm_hom,assoc,← homologyMap_comp,k.inv]

section
variable (m : Socket Form A B C)
    {Y : B.View} {Z : C.View} {b : B.P} {c : C.P} {j n : ℤ}

variable {m} {u : Stamp A a X i} {v : Stamp B b Y j} {p : Mix m.outer X Y Z}
    {U : A.View} {V : B.View} {W : C.View}
    {x : U ≅ X} {y : V ≅ Y} {z : W ≅ Z} {q : Mix m.outer U V W}

lemma Product.pull {w : Stamp C (m.μ.obj a b) Z n}
    (h : Product m u v w p) (xm : A.Mild X) (ym : B.Mild Y)
    (k : Mix.Matches q p x y z) :
    Product m (u.move x.symm) (v.move y.symm) (w.move z.symm) q := by
  have := A.lower xm
  have := B.lower ym
  exact Cross.move h x.symm y.symm z.symm k.inv

lemma Product.pull_along {w : Stamp C c Z n} {e : m.μ.obj a b ≅ c}
    (h : Product m u v (w.along e) p) (xm : A.Mild X) (ym : B.Mild Y)
    (k : Mix.Matches q p x y z) :
    Product m (u.move x.symm) (v.move y.symm) ((w.move z.symm).along e) q := by
  have a : (w.along e).move z.symm = (w.move z.symm).along e := by
    ext
    exact assoc ..
  rw [← a]
  exact h.pull xm ym k

end

/-- Physical credit under a rendering. -/
def credit (s : Stamp A a X i) {Y : A.Ch} (x : A.see.obj Y ≅ X) : Credit A a :=
  (s.move x.symm).native

end Stamp
end
variable {A : Room}

variable {T : Theme} {p : ℤ} {o : Pit}

namespace Scenery

variable {s K : Finset ℝ} (r : Scenery T s A)

structure Arc (u : K ⊆ T.posLists) (v : K ⊆ s) (d : Form)
    (Y : Faces K ⥤ A.P) (p : ℤ) where
  cell (i) : Stamp A (Y.obj i) (r.scene u v d i) p
  natural {i j} (f : i ⟶ j) :
    Stamp.Natural (cell i) (cell j) (Y.map f) (r.face u v d f)

variable {r} {u : K ⊆ T.posLists} {v : K ⊆ s} {d : Form} {Y : Faces K ⥤ A.P}
    {D : Deck T s A.Ch}

def Arc.stamps (a : r.Arc u v d Y p) (t : r.Render D) :
    Stamps A Y (A.picture (D.pos u v) d) p where
  cell i := (a.cell i).move (t.view (tip u v i) (rays i) d).symm
  comm f := (a.natural f).pull (t.face u v d f)

end Scenery

namespace Scenic

variable (S : Scenic T o)

lemma restore (T : Theme) : Here T.A T.restore := T.crop_restore_a

abbrev eve (T : Theme) (a : ℝ) : Form :=
  (T.scene.prev T.A a : Form) + T.raise (after T a)

lemma eve_here {a} (ha : a ∈ T.A) : Here T.A (eve T a) :=
  (Here.prev ha).add (T.crop_raise_same (after_sub ..))

abbrev mixL (i : Faces T.L) :=
  S.slot' (.l (apex_in i)) (restore T).l.flip (.rays i)

abbrev mixB (i : Faces T.B) :=
  S.slot (.b (apex_in i)) (restore T).b (.rays i)

abbrev mixBA {a} (ha : a ∈ T.A) (i : Faces T.B) :=
  S.slot (.ba (apex_in i) ha) (eve_here ha).ba (.rays i)

abbrev mixAL {a} (ha : a ∈ T.A) (i : Faces T.L) :=
  S.slot' (.al ha (apex_in i)) (eve_here ha).al.flip (.rays i)

structure Vest (x : Lyrics T o.key p) where
  L : (S.part .l).Arc T.L_pos (Finset.Subset.refl _) 0 x.left.faces p
  B : (S.part .b).Arc T.B_pos (Finset.Subset.refl _) 0 x.right.faces p
  Y : (S.part .joint).Arc (Finset.Subset.refl _) T.pos_all T.restore x.joint.faces p
  U : Stamp _ x.u ((S.part .ba).base .vac T.restore) 0
  W : Stamp _ x.w ((S.part .al).base .vac T.restore) 0
  left (i) :
    Stamp.Product (o.merge T .bal).rev (L.cell i) U
      ((Y.cell _).along (x.r.bell i)) (S.mixL i).flip
  right (i) :
    Stamp.Product (o.merge T .bal').forward (B.cell i) W
      ((Y.cell _).along (x.s.bell i)) (S.mixB i)

@[reducible]
def Stem (x : Lyrics T o.key p) {n} (a : Notehead T p n) :=
  Stamp _ (x.back n) ((S.part .a).base (.a a.mem) (eve T a.a)) (1-p)

variable {S} {x : Lyrics T o.key p}

structure Trim (v : S.Vest x) {n} (a : Notehead T p n) where
  neg : S.Stem x a
  ba (i : Faces T.B) :
    Stamp _ ((o.key.μ .ba).obj (x.right.faces.obj i) (x.back n))
      ((S.part .ba).slot (.ba' (apex_in i) a.mem) (rays i) (eve T a.a)) 1
  al (i : Faces T.L) :
    Stamp _ ((o.key.μ .al).obj (x.back n) (x.left.faces.obj i))
      ((S.part .al).slot (.al' a.mem (apex_in i)) (rays i) (eve T a.a)) 1
  left (i) : Stamp.Product (o.merge T .al).rev (v.L.cell i) neg (al i) (S.mixAL a.mem i).flip
  right (i) : Stamp.Product (o.merge T .ba).forward (v.B.cell i) neg (ba i) (S.mixBA a.mem i)

variable (S) in
structure Regalia (x : Lyrics T o.key p) where
  vest : S.Vest x
  trim {n} (a : Notehead T p n) : Trim vest a

variable {D : Show T o} (r : S.Render D)

def Vest.tips (v : S.Vest x) : Tips x where
  u := v.U.credit ((r.part _).see ..)
  w := v.W.credit ((r.part _).see ..)

def Trim.staff {v : S.Vest x} {n} {a : Notehead T p n} (k : Trim v a) : Staff x n where
  neg := k.neg.credit ((r.part _).see ..)
  ba i := (k.ba i).credit ((r.part _).view ..)
  al i := (k.al i).credit ((r.part _).view ..)

def Regalia.credits (m : S.Regalia x) : Credits x where
  vac := m.vest.tips r
  back a := (m.trim a).staff r

variable (c : S.Clear)

def Vest.wings (v : S.Vest x) : Wings D x where
  left := v.L.stamps (r.part .l)
  right := v.B.stamps (r.part .b)

lemma flip_matches
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    {μ : BiAdd A B C} {X X' : A} {Y Y' : B} {Z Z' : C}
    {i : Mix μ X Y Z} {j : Mix μ X' Y' Z'}
    {a : X ≅ X'} {b : Y ≅ Y'} {c : Z ≅ Z'}
    (h : Mix.Matches i j a b c) :
    Mix.Matches i.flip j.flip b a c :=
  h

lemma Render.rev_matches {d : Duet} {i j k} (z : d.Join i j k)
    {t a b w} (h : (Fork T d).flip.Spot t a b w) {F} (l : Bright (d.right.axes T) F) :
    Mix.Matches ((o.merge T d).rev.raw
        ((r.exposure c).slot' z (l.active (Fork.active' T d))) h)
      (S.slot' z h.flip l).flip
      ((r.part _).view j F a) ((r.part _).see i b) ((r.part _).view k F w) :=
  (without_expected_type flip_matches (r.slot'_matches c z h.flip l))

lemma Vest.onLeft (v : S.Vest x) (i) :
    Stamp.Product (o.merge T .bal).rev
      ((v.wings r).left.cell i)
      (v.U.move ((r.part _).see .vac T.restore).symm)
      (((v.Y.stamps (r.part .joint)).cell _).along (x.r.bell i))
      ((r.exposure c).left (Tuning.reset T p).vac.here i) :=
  (without_expected_type (v.left i).pull_along
    ((r.part .l).mild_slot _ (forest_rays i) 0)
    ((S.part .ba).mild ..)
    (r.rev_matches c (.l (apex_in i)) (restore T).l (.rays i)))

lemma Vest.onRight (v : S.Vest x) (i) :
    Stamp.Product (o.merge T .bal').forward
      ((v.wings r).right.cell i)
      (v.W.move ((r.part _).see .vac T.restore).symm)
      (((v.Y.stamps (r.part .joint)).cell _).along (x.s.bell i))
      ((r.exposure c).right (Tuning.reset T p).vac.here i) :=
  (without_expected_type (v.right i).pull_along
    ((r.part .b).mild_slot _ (forest_rays i) 0)
    ((S.part .al).mild ..)
    (r.slot_matches c (.b (apex_in i)) (restore T).b (.rays i)))

def Vest.ends (v : S.Vest x) :
    Ends (r.exposure c) (v.wings r) (Tuning.reset T p).vac where
  u := v.U.move ((r.part _).see .vac T.restore).symm
  w := v.W.move ((r.part _).see .vac T.restore).symm
  joint := v.Y.stamps (r.part .joint)
  left := v.onLeft r c
  right := v.onRight r c

namespace Trim
variable {v : S.Vest x} {n} {a : Notehead T p n} (k : Trim v a)

abbrev wt := k.neg.move ((r.part .a).see ..).symm
abbrev tongue (i) := (k.ba i).move ((r.part .ba).view ..).symm
abbrev groove (i) := (k.al i).move ((r.part .al).view ..).symm

lemma onLeft (i) :
    Stamp.Product (o.merge T .al).rev
      ((v.wings r).left.cell i)
      (k.wt r) (k.groove r i)
      ((r.exposure c).al a.mem ((Tuning.reset T p).back a).here i) :=
  (without_expected_type (k.left i).pull
    ((r.part .l).mild_slot _ (forest_rays i) 0)
    ((S.part .a).mild ..)
    (r.rev_matches c (.al a.mem (apex_in i)) (eve_here a.mem).al (.rays i)))

lemma onRight (i) :
    Stamp.Product (o.merge T .ba).forward
      ((v.wings r).right.cell i)
      (k.wt r) (k.tongue r i)
      ((r.exposure c).ba a.mem ((Tuning.reset T p).back a).here i) :=
  (without_expected_type (k.right i).pull
    ((r.part .b).mild_slot _ (forest_rays i) 0)
    ((S.part .a).mild ..)
    (r.slot_matches c (.ba (apex_in i) a.mem) (eve_here a.mem).ba (.rays i)))

def node : Node (r.exposure c) (v.wings r) a ((Tuning.reset T p).back a) where
  neg := k.wt r
  ba := k.tongue r
  al := k.groove r
  left := k.onLeft r c
  right := k.onRight r c

end Trim

def Regalia.calibration (m : S.Regalia x) :
    Calibration (r.exposure c) x (Tuning.reset T p) where
  wings := m.vest.wings r
  ends := m.vest.ends r c
  node a := (m.trim a).node r c

lemma Regalia.credits_eq (m : S.Regalia x) :
    (m.calibration r c).credits = m.credits r :=
  rfl

variable (sound : D.Sound) (restores : D.Restores)
include r c sound restores

lemma Regalia.encore (strict : D.Strict) (m : S.Regalia x) :
    (m.credits r).Encore := by
  rw [← m.credits_eq r c]
  obtain ⟨f,t,h⟩ := (m.calibration r c).perform (r.clear c) sound restores
  exact ⟨f,t,h strict⟩

lemma Vest.finale (v : S.Vest x)
    (negative : ∀ {n} (a : Notehead T p n), Nonempty (S.Stem x a)) : x.Finale := by
  have nodes {n} (a : Notehead T p n) :
      Nonempty (Node (r.exposure c) (v.wings r) a ((Tuning.reset T p).back a)) := by
    obtain ⟨k⟩ := negative a
    obtain ⟨node,-⟩ := Node.exists (r.exposure c) (v.wings r) a
      ((Tuning.reset T p).back a) (k.move ((r.part .a).see ..).symm)
    exact ⟨node⟩
  let g : Calibration (r.exposure c) x (Tuning.reset T p) :=
    ⟨v.wings r,v.ends r c,fun a => (nodes a).some⟩
  obtain ⟨f,t,-⟩ := g.perform (r.clear c) sound restores
  exact ⟨f,t⟩

end Scenic
end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
