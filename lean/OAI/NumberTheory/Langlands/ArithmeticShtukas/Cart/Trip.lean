module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Rein

/-!
# An abacus trip

A pair of abaci on two playbills, with stamps and rulers in lockstep.
If the receipts match after posting (`Post`), we have a rein for rolls and
agreement on matched arrows (as well as agreement on cleared squares).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I J D ι : Type} {M : Machine I} {N : Machine J}

open _root_.CategoryTheory DG

variable [AddCommGroup D] {G G' : Graph} {T : Type} [SmallCategory T]
variable {P : Playbill M D ι} {Q : Playbill N D ι}

structure Leg (P : Playbill M D ι) (G : Graph) (T : Type) [SmallCategory T] where
  seed : G.Map P.seeds
  count : Abacus M D T
  allow : Allow M D

namespace Leg
variable (a : Leg P G T)

abbrev desk : Desk M D ι :=
  ⟨P.edict.st, P.edict.head, P.reader, a.count.stamp.mark, a.allow⟩

abbrev sheet (x : G.Obj) := P.grove.sheet (a.seed.obj x)

abbrev matrix {x y} (e : G.edge x y) : MX M (a.sheet x).box (a.sheet y).box :=
  P.grove.mx _ (a.seed.map e)

abbrev plate (x t) := a.count.plate P (a.seed.obj x) t

abbrev roll := (a.count.roll P).pre a.seed

abbrev stroke {x y} (e : G.edge x y) (t) :
    MX M (a.plate x t).box (a.plate y t).box :=
  a.count.stroke P (a.seed.map e) t

abbrev nav (x) {t u} (f : t ⟶ u) :
    MX M (a.plate x t).box (a.plate x u).box :=
  a.count.nav P (a.seed.obj x) f

structure Safe : Prop where
  ready (x t) : a.roll.live x t → a.desk.On (a.plate x t)
  nav (x) {t u} (f : t ⟶ u) :
    a.roll.live x t → a.roll.live x u →
    a.allow (a.plate x t) (a.plate x u) (a.nav x f)
  stroke {x y} (e : G.edge x y) (t) :
    a.roll.live x t → a.roll.live y t →
    a.allow (a.plate x t) (a.plate y t) (a.stroke e t)

def CoLive (x y : G.Obj) : Prop :=
  ∀ t, a.roll.live x t ↔ a.roll.live y t

lemma coLive {x y}
    (hw : (a.sheet x).tag.width = (a.sheet y).tag.width)
    (hy : (a.sheet x).tag.yaw = (a.sheet y).tag.yaw) : a.CoLive x y := by
  intro t
  change a.desk.head.Live (a.plate x t).tag ↔ a.desk.head.Live (a.plate y t).tag
  simp only [Heading.Live, plate, Abacus.plate, Abacus.start, Sheet.mul_tag, Entry.width_add,
    Entry.yaw_add]
  unfold sheet at hw hy
  rw [hw, hy]

end Leg

structure Trip (B : Bridge M N) (v : G.Obj → G'.Obj) (a : Leg P G T) (b : Leg Q G' T) where
  safeL : a.Safe
  safeR : b.Safe
  head : P.edict.head = Q.edict.head
  seed (x) : B.Pair (a.sheet x) (b.sheet (v x))
  stamp : B.Wrapped a.count.stamp.batch b.count.stamp.batch
  ruler (t) : B.Pair (a.count.ruler.sheet t) (b.count.ruler.sheet t)
  navigate {t u} (f : t ⟶ u) : B.Matched (a.count.ruler.reel.map f) (b.count.ruler.reel.map f)
  post : Post B a.desk b.desk

namespace Trip

variable {B : Bridge M N} {v : G.Obj → G'.Obj} {a : Leg P G T} {b : Leg Q G' T}
variable (r : Trip B v a b)

abbrev left : Roll G T r.post.H.C := a.roll.post r.post.L.inRoll

abbrev right : Roll G' T r.post.H.C := b.roll.post r.post.R.inRoll

include r

lemma start (x) : B.Pair (a.count.start P (a.seed.obj x))
    (b.count.start Q (b.seed.obj (v x))) :=
  Bridge.Pair.mul (p := a.count.stamp.sheet D) (p' := b.count.stamp.sheet D)
    ⟨r.stamp, rfl, rfl⟩ (r.seed x)

lemma plate (x t) : B.Pair (a.plate x t) (b.plate (v x) t) :=
  (r.start x).mul (r.ruler t)

lemma live {x t} : a.roll.live x t ↔ b.roll.live (v x) t := by
  change P.edict.head.Live (a.plate x t).tag ↔ Q.edict.head.Live (b.plate (v x) t).tag
  unfold Heading.Live
  rw [r.head, (r.plate x t).width, (r.plate x t).yaw]

lemma joint {x t} (h : a.roll.live x t) :
    Joint B a.desk b.desk (a.plate x t) (b.plate (v x) t) :=
  ⟨r.plate .., r.safeL.ready _ _ h, r.safeR.ready _ _ (r.live.mp h)⟩

set_option backward.isDefEq.lazyProjDelta false

def rein : Roll.Rein r.left r.right v where
  live := r.live
  iso _ _ h :=
    let e := r.post.iso (r.joint h)
    ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩
  natural x _ _ f ht hu := r.post.natural (r.joint ht) (r.joint hu)
    (r.safeL.nav x f ht hu) (r.safeR.nav _ f (r.live.mp ht) (r.live.mp hu))
    ((r.navigate f).wl (r.start x).wrapped)

lemma edge {x y} (f : G.edge x y) (g : G'.edge (v x) (v y))
    (h : B.Matched (a.matrix f) (b.matrix g)) :
    r.rein.cable f = r.right.hook g := by
  funext t hx hy
  apply (Iso.inv_comp_eq _).mpr
  have h₁ := r.live.mpr hx
  have h₂ := r.live.mpr hy
  exact r.post.natural (r.joint h₁) (r.joint h₂)
    (r.safeL.stroke f t h₁ h₂)
    (r.safeR.stroke g t hx hy)
    ((h.wl r.stamp).wr (r.ruler t).wrapped)

lemma square {x y z w}
    (f : G.edge x y) (g : G'.edge (v y) (v w)) (h : G'.edge (v x) (v z)) (k : G.edge z w)
    (e : B.Cleared (a.matrix f) (b.matrix g) (b.matrix h) (a.matrix k))
    (t hx hy hz hw) :
    r.rein.cable f t hx hy ≫ r.right.stroke g t =
    r.right.stroke h t ≫ r.rein.cable k t hz hw := by
  simp only [Roll.Rein.cable, Category.assoc]
  apply (Iso.inv_comp_eq _).mpr
  have hx' := r.live.mpr hx
  have hy' := r.live.mpr hy
  have hz' := r.live.mpr hz
  have hw' := r.live.mpr hw
  exact r.post.mixed (r.joint hx') (r.joint hy') (r.joint hz') (r.joint hw')
    (r.safeL.stroke f t hx' hy') (r.safeR.stroke g t hy hw)
    (r.safeR.stroke h t hx hz) (r.safeL.stroke k t hz' hw')
    ((e.wl r.stamp).wr (r.ruler t).wrapped)

end Trip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
