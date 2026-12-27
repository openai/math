module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Sight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex

/-!
# Sensor tube apertures

Cut a pane in x, y or both. The comparison `tube` becomes
`openX`, `openY`, `openBoth` respectively (the last with regularity
of the pair slot as input). Passing from sections to the slot
corresponds to reading in the indicated axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Log

variable (q : Couple) (R : Realization) [R.World] (p : Nat.Primes) (n : ℕ)

abbrev Files {v : Place ℚ} (x : Pane v) :=
  x.Filed (TMap.ofHom (STw.path p))

/-- Extension of a unary cut. -/
def step {p} (i : Bool) (c : Cut (STw p Unit)) : Cut (STw p Bool) :=
  (TMap.ofHom (LegTwist.extendHom (AxBlock.spot i))).cut c

@[simp] lemma coe_step (i : Bool) (c : Cut (STw p Unit)) :
    (step i c).val = LegTwist.extend c.val (AxBlock.spot i) := rfl

lemma Files.step_val {p} {v : Place ℚ} {x : Pane v} {a c}
    (hx : Files p x a c) (i : Bool) :
    (step i c).val = STw.ofTT p (.unary i x.depth) := by
  rw [hx.eq]
  simp [STw.path_apply]

namespace Sight
variable {q R p} (t : q.Sight R p)
    {ps qs : List (Cut (STw p Unit))} {ls : List (Cut (STw p Bool))}

abbrev Desc (ps qs ls) := t.square.Descends ps qs ls

lemma desc
    (rx : QSlot.Regular (t.SX.X 1) ps) (ry : QSlot.Regular (t.SY.X 1) qs)
    (r : QSlot.Regular (t.S.X 1) ls)
    (cuts : ∀ c, c ∈ ls ↔ c ∈ ps.map (step false) ++ qs.map (step true)) :
    t.Desc ps qs ls :=
  t.SX.square_descends xE yE t.xSub t.ySub t.sep rx ry r cuts

variable {v w : Place ℚ} {x : Pane v} {y : Pane w}
    {cx cy : Cut (STw p Unit)} {c : Cut (STw p Bool)}

lemma descX (e : c = step false cx) : t.Desc [cx] [] [c] :=
  t.desc (QSlot.regular_singleton.mpr (t.SX.reg 1 cx)) (QSlot.regular_nil _)
    (QSlot.regular_singleton.mpr (t.S.reg 1 c)) (by simp [e])

lemma descY (e : c = step true cy) : t.Desc [] [cy] [c] :=
  t.desc (QSlot.regular_nil _) (QSlot.regular_singleton.mpr (t.SY.reg 1 cy))
    (QSlot.regular_singleton.mpr (t.S.reg 1 c)) (by simp [e])

lemma descBoth (r : QSlot.Regular (t.S.X 1) ls)
    (e : ∀ c, c ∈ ls ↔ c = step false cx ∨ c = step true cy) : t.Desc [cx] [cy] ls :=
  t.desc (QSlot.regular_singleton.mpr (t.SX.reg 1 cx))
    (QSlot.regular_singleton.mpr (t.SY.reg 1 cy)) r (by simp [e])

variable {a a' b b' : Pole} {d d' : STw p Bool}

abbrev openX (h : d = shape p a b) (hx : Files p x a cx)
    (e : c = step false cx) :
    t.δ.obj ((q.K R).obj (x.obj (q.wx R)) ((q.wy R).obj b)) ≅
    (Γ (QSlot (t.S.X 1) [c])).obj d :=
  t.display (t.square.qslot (t.descX e)) (t.SX.breeze.flashIso hx) (t.SY.breeze.app b) h

abbrev openY (h : d = shape p a b) (hy : Files p y b cy)
    (e : c = step true cy) :
    t.δ.obj ((q.K R).obj ((q.wx R).obj a) (y.obj (q.wy R))) ≅
    (Γ (QSlot (t.S.X 1) [c])).obj d :=
  t.display (t.square.qslot (t.descY e)) (t.SX.breeze.app a) (t.SY.breeze.flashIso hy) h

abbrev openBoth (h : d = shape p a b)
    (hx : Files p x a cx) (hy : Files p y b cy) (e : t.Desc [cx] [cy] ls) :
    t.δ.obj ((q.K R).obj (x.obj (q.wx R)) (y.obj (q.wy R))) ≅
    (Γ (QSlot (t.S.X 1) ls)).obj d :=
  t.display (t.square.qslot e) (t.SX.breeze.flashIso hx) (t.SY.breeze.flashIso hy) h


section Display

variable {X X' : RawOver (q.left R)} {Y Y' : RawOver (q.right R)}
    {A A' : Rooms t.SX} {B B' : Rooms t.SY} {C C' : t.Halls}
    {s : t.StackOf A B C} {s' : t.StackOf A' B' C'}
    {u : t.δx.obj X ≅ (Γ A).obj (STw.path p a)}
    {z : t.δy.obj Y ≅ (Γ B).obj (STw.path p b)}
    {f : X ⟶ X'} {g : Y ⟶ Y'}

lemma display_nat
    {u' : t.δx.obj X' ≅ (Γ A').obj (STw.path p a)}
    {z' : t.δy.obj Y' ≅ (Γ B').obj (STw.path p b)}
    {α : A ⟶ A'} {β : B ⟶ B'} {r : C ⟶ C'}
    (h : d = shape p a b) (rel : s.NatRel s' α β r)
    (i : t.δx.map f ≫ u'.hom = u.hom ≫ (Γmap α).app _)
    (j : t.δy.map g ≫ z'.hom = z.hom ≫ (Γmap β).app _) :
    t.δ.map ((q.K R).map f g) ≫ (t.display s' u' z' h).hom =
      (t.display s u z h).hom ≫ (Γmap r).app d := by
  cases t.join_eq h
  rw [display_join, display_join]
  exact t.touch_transfer i j (rel _ _)


lemma display_go
    {u' : t.δx.obj X' ≅ (Γ A).obj (STw.path p a')}
    {z' : t.δy.obj Y' ≅ (Γ B).obj (STw.path p b')}
    (h : d = shape p a b) (h' : d' = shape p a' b')
    (i : a ≤ a') (j : b ≤ b') (l : d ≤ d')
    (m : t.δx.map f ≫ u'.hom = u.hom ≫ (Γ A).go ((STw.path p).monotone' i))
    (n : t.δy.map g ≫ z'.hom = z.hom ≫ (Γ B).go ((STw.path p).monotone' j)) :
    t.δ.map ((q.K R).map f g) ≫ (t.display s u' z' h').hom =
      (t.display s u z h).hom ≫ (Γ C).go l := by
  cases t.join_eq h
  cases t.join_eq h'
  rw [display_join, display_join]
  exact t.touch_transfer m n (s.naturality _ _)
end Display

variable (h : d = shape p a b)

@[reassoc]
lemma read_openX (hx : Files p x a cx) (e : c = step false cx) :
    t.δ.map ((q.K R).map (x.read (q.wx R) a) (𝟙 _)) ≫ (t.openX h hx e).hom =
      (t.tube h).hom ≫ (Γmap (QSlot.π (t.S.X 1) [c])).app d := by
  refine t.display_nat h (t.square.natRel_π (t.descX e)) (t.SX.breeze.read_flash hx) ?_
  erw [CategoryTheory.Functor.map_id, Category.id_comp, QSlot.π_nil, Γmap, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id]

@[reassoc]
lemma read_openY (hy : Files p y b cy) (e : c = step true cy) :
    t.δ.map ((q.K R).map (𝟙 _) (y.read (q.wy R) b)) ≫ (t.openY h hy e).hom =
      (t.tube h).hom ≫ (Γmap (QSlot.π (t.S.X 1) [c])).app d := by
  refine t.display_nat h (t.square.natRel_π (t.descY e)) ?_ (t.SY.breeze.read_flash hy)
  erw [CategoryTheory.Functor.map_id, Category.id_comp, QSlot.π_nil, Γmap,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]

@[reassoc]
lemma read_openBoth (hx : Files p x a cx) (hy : Files p y b cy) (e : t.Desc [cx] [cy] ls) :
    t.δ.map ((q.K R).map (x.read (q.wx R) a) (y.read (q.wy R) b)) ≫
        (t.openBoth h hx hy e).hom =
      (t.tube h).hom ≫ (Γmap (QSlot.π (t.S.X 1) ls)).app d :=
  t.display_nat h (t.square.natRel_π e) (t.SX.breeze.read_flash hx)
    (t.SY.breeze.read_flash hy)

variable (h' : d' = shape p a' b') {x' : Pane v} {y' : Pane w}
    (i : a ≤ a') (j : b ≤ b') (l : d ≤ d')
include i j

@[reassoc]
lemma openX_go (hx : Files p x a cx) (hx' : Files p x' a' cx) (sub : x'.region ⊆ x.region)
    (e : c = step false cx) :
    t.δ.map ((q.K R).map (x.move x' (q.wx R)) ((q.wy R).go j)) ≫ (t.openX h' hx' e).hom =
      (t.openX h hx e).hom ≫ (Γ (QSlot (t.S.X 1) [c])).go l :=
  t.display_go h h' i j l (t.SX.breeze.move_flash_go hx hx' sub i) (t.SY.breeze.naturality j)

@[reassoc]
lemma openY_go (hy : Files p y b cy) (hy' : Files p y' b' cy) (sub : y'.region ⊆ y.region)
    (e : c = step true cy) :
    t.δ.map ((q.K R).map ((q.wx R).go i) (y.move y' (q.wy R))) ≫ (t.openY h' hy' e).hom =
      (t.openY h hy e).hom ≫ (Γ (QSlot (t.S.X 1) [c])).go l :=
  t.display_go h h' i j l (t.SX.breeze.naturality i) (t.SY.breeze.move_flash_go hy hy' sub j)


@[reassoc]
lemma openBoth_go
    (hx : Files p x a cx) (hx' : Files p x' a' cx) (sx : x'.region ⊆ x.region)
    (hy : Files p y b cy) (hy' : Files p y' b' cy) (sy : y'.region ⊆ y.region)
    (e : t.Desc [cx] [cy] ls) :
    t.δ.map ((q.K R).map (x.move x' (q.wx R)) (y.move y' (q.wy R))) ≫
        (t.openBoth h' hx' hy' e).hom =
      (t.openBoth h hx hy e).hom ≫ (Γ (QSlot (t.S.X 1) ls)).go l :=
  t.display_go h h' i j l (t.SX.breeze.move_flash_go hx hx' sx i)
    (t.SY.breeze.move_flash_go hy hy' sy j)

end Sight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple
