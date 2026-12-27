module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SkipVec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sight

/-!
# Section vector transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {W V U : WX C} {g : Glass C.R}

namespace Box

variable (x : W.Box)

def pt (v : Vec (x.secG g)) : Pt (x.slotG g) := ⟨x.d, v⟩

@[simp] lemma deg_pt (v : Vec (x.secG g)) : (x.pt v).deg = x.d := rfl
@[simp] lemma val_pt (v : Vec (x.secG g)) : (x.pt v).val = v := rfl

lemma pt_injective : Function.Injective (x.pt (g := g)) := by
  intro v w e; cases e; rfl

@[simp] lemma pt_inj {v w : Vec (x.secG g)} : x.pt v = x.pt w ↔ v = w :=
  x.pt_injective.eq_iff

variable (g) (k : g.Over)

/-- Further change of coefficients. -/
def moreVec (v : Vec (x.secG g)) : Vec (x.secG (g.trans k)) :=
  (x.moreSlot g k).vec v

lemma pt_more (v : Vec (x.secG g)) :
    x.pt (x.moreVec g k v) = (x.moreSlot g k).pt (x.pt v) := rfl

lemma moreVec_def (v) : x.moreVec g k v =
    (Vec.push (k.change W) v).ap (x.moreSec g k).hom := rfl

lemma travel (v) :
    (x.skip g k).Travel (k.change W) v (x.moreVec g k v) :=
  Skip.travel _ _

lemma moreVec_id (v) : x.moreVec g (.id _) v = v :=
  x.pt_injective (x.moreSlot_id_pt g (x.pt v))

lemma moreVec_trans (l : k.Over) (v) :
    x.moreVec g (k.trans l) v = x.moreVec (g.trans k) l (x.moreVec g k v) :=
  x.pt_injective (x.moreSlot_trans_pt g k l (x.pt v))

open Skip in
lemma moreVec_ap (y : W.Box) {f : x.secG g ⟶ y.secG g} {f'}
    (h : here f ≫ₛ y.skip g k = x.skip g k ≫ₛ here f') (v) :
    y.moreVec g k (v.ap f) = (x.moreVec g k v).ap f' :=
  (y.travel g k (v.ap f)).pre.congr ((x.travel g k v).ap _) h

abbrev pushVec (v : Vec x.sec) : Vec (x.secG g) :=
  x.moreVec (.clear _) g v

end Box

namespace Step

variable {x : W.Box} {y : V.Box} {z : U.Box}
variable (s : W.Step V) (t : V.Step U)

section
variable (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchBox x y)

/-- Transport of section vector. -/
def vec (v : Vec (x.secG g)) : Vec (y.secG g) :=
  (s.slotTxnG hx hy e.toMatchTray).vecTo e.d v

lemma pt_vec (v) :
    y.pt (s.vec hx hy e v) =
      (s.slotTxnG hx hy e.toMatchTray).pt (x.pt v) :=
  Txn.pt_vecTo ..

lemma vec_def (v) :
    s.vec hx hy e v = (Vec.push (s.obsG g) v).ap (s.secIso hx hy e).hom := rfl

lemma travel (v) :
    (s.skip hx hy e).Travel (s.obsG g) v (s.vec hx hy e v) :=
  Skip.travel _ _

open Skip in
lemma vec_ap {x' : W.Box} {y' : V.Box} {hx' : x'.BlankG g} {hy' : y'.BlankG g}
    {e' : s.MatchBox x' y'} {f : x.secG g ⟶ x'.secG g} {a}
    (h : here f ≫ₛ s.skip hx' hy' e' = s.skip hx hy e ≫ₛ here a) (v) :
    s.vec hx' hy' e' (v.ap f) = (s.vec hx hy e v).ap a :=
  (s.travel hx' hy' e' (v.ap f)).pre.congr ((s.travel hx hy e v).ap a) h

lemma vec_more (k : g.Over) (v : Vec (x.secG g)) :
    s.vec (hx.more k) (hy.more k) e (x.moreVec g k v) =
      y.moreVec g k (s.vec hx hy e v) := by
  rw [← y.pt_inj, pt_vec, x.pt_more, y.pt_more, pt_vec]
  exact s.pt_slot_more ..

end

lemma vec_refl (hx : x.BlankG g) (v) :
    (refl W).vec hx hx (.refl x) v = v := by
  rw [← x.pt_inj, pt_vec]
  exact pt_slot_refl ..

lemma vec_trans (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
    (e : s.MatchBox x y) (f : t.MatchBox y z) (v) :
    (s.trans t).vec hx hz (e.trans f) v =
      t.vec hy hz f (s.vec hx hy e v) := by
  rw [← z.pt_inj, pt_vec, pt_vec, pt_vec]
  exact s.pt_slot_trans ..

end Step
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
