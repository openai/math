module

public import OAI.NumberTheory.EllipticRank.Inv.API.Tap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {g : Grid} {α β K I : Shape g} {C : Catalog g} {P : Ports}

namespace Bundle

variable (x y : Bundle C α) (b : Bundle C (K.prod I)) (k : Bundle C K) (i : Bundle C I)

/-- Unpack product-bundle label into individual labels. -/
def prodView (x : Bundle C α) (z : Bundle C β) :
    (x.prod z).ctx.Reindex (x.ctx.prod z.ctx) where
  a := Equiv.refl (x.l.I ⊕ z.l.I)
  b := {
    toFun u := (fun r => (u r).1,fun r => (u r).2)
    invFun u r := (u.1 r,u.2 r)
    left_inv _ := rfl
    right_inv _ := rfl }
  ha := by rintro (_|_) <;> rfl
  hb := by rintro (_|_) u <;> rfl

def piView {ι : Type} [Fintype ι] {X : ι → Shape g} (u : ∀ j, Bundle C (X j)) :
    (pi u).ctx.Reindex (.pi fun j => (u j).ctx) where
  a := Equiv.refl (Σ j, (u j).l.I)
  b := {
    toFun v j r := v r j
    invFun w r j := w j r
    left_inv _ := rfl, right_inv _ := rfl }
  ha _ := rfl
  hb _ _ := rfl

def turnView (x : Bundle C α) (e : α.Iso β) :
    (x.turn e).ctx.Reindex x.ctx where
  a := Equiv.refl x.l.I
  b := Equiv.arrowCongr (.refl _) e.symm.toEquiv
  ha _ := rfl
  hb _ _ := rfl

/-- Block for `Db.diff`. -/
@[implicit_reducible] def diff (x y : Bundle C α) : Block C.Sym P :=
  (x.prod y).read 1 (fun u r => (u r).1 - (u r).2)

/-- Block for `Db.minusK`. -/
@[implicit_reducible] def minusK (b : Bundle C (K.prod I)) (k : Bundle C K) : Block C.Sym P :=
  (b.prod k).read 1 (fun u r => (u r).1 - ((u r).2,0))

/-- Block for `Db.minusI`. -/
@[implicit_reducible] def minusI (i : Bundle C I) (b : Bundle C (K.prod I)) : Block C.Sym P :=
  (i.prod b).read 1 (fun u r => (u r).1 - (u r).2.2)

@[slot_simp] theorem slots_diff :
    (diff (P := P) x y).slots = x.slots.prod y.slots := slots_prod ..
@[slot_simp] theorem slots_minusK :
    (minusK (P := P) b k).slots = b.slots.prod k.slots := slots_prod ..
@[slot_simp] theorem slots_minusI :
    (minusI (P := P) i b).slots = i.slots.prod b.slots := slots_prod ..

def Delta (α : Shape g) (v : α.Label × α.Label) : α.Label :=
  v.1 - v.2

theorem diff_tap :
    (diff (P := P) x y).Same ((x.ctx.prod y.ctx).tap 1 (Delta α)) :=
  Block.Same.tap (prodView x y) 1 (fun u r => (u r).1 - (u r).2)
    (Delta α) (fun _ _ => Iff.rfl)

theorem diff_comm : (diff (P := P) x y).Same (diff y x) := by
  refine (diff_tap x y).trans (Block.Same.trans
    (Block.Same.tap (.swap x.ctx y.ctx) 1 (Delta α) (Delta α) ?_) (diff_tap y x).symm)

  change ∀ u v : α.Label × α.Label,
    u.1 - u.2 = v.1 - v.2 ↔ u.2 - u.1 = v.2 - v.1
  intro u v
  rw [← neg_sub u.1 u.2, ← neg_sub v.1 v.2, neg_inj]

end Bundle

theorem Db.Invariant.diff_comm {S : Clock} {p : Db C.Sym S}
    (h : p.Invariant) (x y : Bundle C α) :
    p.diff x y = p.diff y x :=
  Block.Same.cost (v := none) (Bundle.diff_comm x y) h

end OAI.NumberTheory.EllipticRank.Gems
