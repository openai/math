module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Shelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.IArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BumpLight

/-!
# Trails through shelf spots

A spot is a twist and a panel; the ordering encodes available formal
vertical steps (increases, restrictions, tails). Trail notation helps
keep track of many commutative squares through such spots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory

structure Trail (I : Type*) [Preorder I] (C : Type*) [Category* C] where
  obj : I → C
  hop {i j} (h : i ≤ j) : obj i ⟶ obj j
  hop_id {i} : hop (i := i) le_rfl = 𝟙 _
  hop_hop {i j k} (h : i ≤ j) (g : j ≤ k) : hop h ≫ hop g = hop (h.trans g)

namespace Trail
attribute [simp] hop_id
attribute [reassoc (attr := simp)] hop_hop

variable {I J C D : Type*} [Preorder I] [Preorder J] [Category* C] [Category* D]
    (F G : Trail I C)

instance : CoeFun (Trail I C) (fun _ => I → C) := ⟨obj⟩

def map (K : C ⥤ D) : Trail I D where
  obj i := K.obj (F i)
  hop h := K.map (F.hop h)
  hop_id := by simp
  hop_hop _ _ := by rw [← K.map_comp, hop_hop]

def along (a : J →o I) : Trail J C where
  obj j := F (a j)
  hop h := F.hop (a.monotone h)
  hop_id := F.hop_id
  hop_hop _ _ := F.hop_hop _ _

structure Hom where
  app (i : I) : F i ⟶ G i
  nat {i j} (h : i ≤ j) : F.hop h ≫ app j = app i ≫ G.hop h

attribute [reassoc] Hom.nat

def Hom.map {F G : Trail I C} (f : F.Hom G) (K : C ⥤ D) : (F.map K).Hom (G.map K) where
  app i := K.map (f.app i)
  nat h := (K.map_comp ..).symm.trans ((congrArg _ (f.nat h)).trans (K.map_comp ..))

def Hom.along {F G : Trail I C} (f : F.Hom G) (a : J →o I) : (F.along a).Hom (G.along a) where
  app _ := f.app _
  nat _ := f.nat _

end Trail

open P2 Log Short SharedCat

variable {α β I : Type}

@[ext]
structure ShelfSpot (b : Budget α) (I : Type) where
  twist : OTb b I
  panel : Panel b I

variable {b : Budget α} {c : Budget β}

namespace ShelfSpot

instance : Preorder (ShelfSpot b I) where
  le x y := QSlot.Stamp x.twist x.panel.cuts y.twist y.panel.cuts
  le_refl _ := .refl ..
  le_trans _ _ _ := QSlot.Stamp.trans

lemma stamp {x y : ShelfSpot b I} (h : x ≤ y) :
    QSlot.Stamp x.twist x.panel.cuts y.twist y.panel.cuts := h

def wire (d : OTb b I) : ShelfSpot b I := ⟨d,.nil⟩

def mark (x : I) (d : OTb b I) (s : Cut (Ctrl b.u ℝ)) : ShelfSpot b I :=
  ⟨d,.ofList [iarch x s]⟩

def shift (d : OTb b I) : ShelfSpot b I →o ShelfSpot b I where
  toFun x := ⟨x.twist+d,x.panel⟩
  monotone' := fun x y h =>
    show QSlot.Stamp (_+d) _ (_+d) _ from
      ⟨by simpa using (stamp h).le, by simpa using (stamp h).covers⟩

def reindex (r : β → α) (le : (b.comp r).LinLe c) : ShelfSpot b I →o ShelfSpot c I where
  toFun x := ⟨x.twist.reindex r le.lin, x.panel.pull r le⟩
  monotone' _ _ h := (stamp h).map (Twist.reindexMap r le.lin)

def lift : ShelfSpot b I →o ShelfSpot b.bump I :=
  reindex Prod.fst b.linLe_bump

variable {d e : OTb b I}

lemma le_shift (a : ShelfSpot b I) (h : 0 ≤ d) : a ≤ shift d a :=
  QSlot.Stamp.inc (le_add_of_nonneg_right h)

lemma wi (h : d ≤ e) : wire d ≤ wire e := QSlot.Stamp.inc h

lemma wm (x : I) (h : d ≤ e) (s) : wire d ≤ mark x e s := QSlot.Stamp.nil h

lemma rd (x : I) (d : OTb b I) (s) : wire d ≤ mark x d s := wm x le_rfl s

lemma mi (x : I) (h : d ≤ e) (s) : mark x d s ≤ mark x e s := QSlot.Stamp.inc h

lemma short (x : I) (d : OTb b I) {s t} (h : t ≤ s) : mark x d s ≤ mark x d t :=
  (QSlot.Stamp.refl d []).cons (by rw [sub_self, add_zero]; exact iarch_mono x h)

/-- The exact-sequence shapes, with third twist equal to second. -/
structure Bar (a b' c : ShelfSpot b I) : Prop where
  stripe : Stripe a.twist b'.twist a.panel b'.panel c.panel
  eq : c.twist = b'.twist

lemma bar_cut {x : I} {s} (h : d + (iarch x s).val = e) :
    Bar (wire d) (wire e) (mark x e s) :=
  ⟨QSlot.Stripe.cut h, rfl⟩

lemma bar_tail {x : I} {s t u} (h : d + (iarch x t).val = e) (h' : s+t=u) :
    Bar (mark x d s) (mark x e u) (mark x e t) :=
  ⟨QSlot.Stripe.tail h ((iarch_add ..).symm.trans (congrArg _ h')), rfl⟩

variable {z w v : ShelfSpot b I}

lemma Bar.first (h : Bar z w v) : z ≤ w := QSlot.Stripe.fst h.stripe

lemma Bar.last (h : Bar z w v) : w ≤ v := by
  change QSlot.Stamp _ _ _ _
  rw [h.eq]
  exact QSlot.Stripe.snd h.stripe

lemma Bar.reindex (h : Bar z w v) (r : β → α) (le : (b.comp r).LinLe c) :
    Bar (reindex r le z) (reindex r le w) (reindex r le v) :=
  ⟨QSlot.Stripe.map h.stripe (Twist.reindexMap r le.lin),
   congrArg (Twist.reindexMap r le.lin) h.eq⟩

private lemma stripe_shift {ps qs rs : List (Cut (OTb b I))}
    (h : QSlot.Stripe d e ps qs rs) (d') : QSlot.Stripe (d+d') (e+d') ps qs rs := by
  induction h with
  | cut he => exact .cut (by rw [add_right_comm, he])
  | tail he hf => exact .tail (by rw [add_right_comm, he]) hf
  | perm _ x y z ih => exact ih.perm x y z

lemma Bar.shift (h : Bar z w v) (d : OTb b I) :
    Bar (shift d z) (shift d w) (shift d v) :=
  ⟨stripe_shift h.stripe _, congrArg (· + d) h.eq⟩

variable [Finite I] [LinearOrder I] (R : Realization) [R.World] (B : α → AxBlock ℝ I)

lemma step (h : z ≤ w) : Step R B z.twist z.panel w.twist w.panel :=
  .stamp (stamp h)

def seats (p : α → Wrd I) : Trail (ShelfSpot b I) (Seen R b B) where
  obj z := seat R B p z.twist z.panel
  hop h := (step R B h).arrow p
  hop_id := Step.arrow_id ..
  hop_hop _ _ := Step.arrow_trans ..

lemma Bar.ses (h : Bar z w v) (p : α → Wrd I)
    (hr : Regular R B v.panel) (hc : Lit R B p z.twist z.panel) :
    IsSES ((seats R B p).hop h.first) ((seats R B p).hop h.last) := by
  rcases v with ⟨t,y⟩
  have : t = w.twist := h.eq
  subst t
  exact h.stripe.ses hr hc

end ShelfSpot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
