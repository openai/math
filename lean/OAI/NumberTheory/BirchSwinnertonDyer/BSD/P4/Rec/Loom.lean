module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Service
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Loft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RecCuff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pack

/-! # The residue stack -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

/-! ## Tame stage decompositions -/

namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rect

variable {C : Type*} [Category C] [Preadditive C]
  {T : TameSys C}
  {I : Type} {u : I → ℝ} {A B Z : I → C}

structure GoodFrame (T : TameSys C) (u : I → ℝ)
    (s : ∀ i, SumFrame (A i) (B i) (Z i)) : Prop where
  left : T.GoodObj u A
  right : T.GoodObj u B
  pt : T.GoodObj u Z
  fst : T.GoodMap u (fun i => (s i).fst)
  snd : T.GoodMap u (fun i => (s i).snd)
  inl : T.GoodMap u (fun i => (s i).inl)
  inr : T.GoodMap u (fun i => (s i).inr)

variable {s : ∀ i, SumFrame (A i) (B i) (Z i)}

lemma GoodFrame.map [T.Law] {A' B' Z' : I → C}
    {t : ∀ i, SumFrame (A' i) (B' i) (Z' i)}
    (h : GoodFrame T u s) (k : GoodFrame T u t)
    {f : ∀ i, A i ⟶ A' i} {g : ∀ i, B i ⟶ B' i}
    (hf : T.GoodMap u f) (hg : T.GoodMap u g) :
    T.GoodMap u (fun i => (s i).bin.map (t i).bin (f i) (g i)) := by
  refine ((h.fst.comp (hf.comp k.inl)).add (h.snd.comp (hg.comp k.inr))).congr fun i => ?_
  apply (s i).hom_ext' <;> simp

def GoodBin (T : TameSys C) (bin : ∀ x y : C, BinSum x y) : Prop :=
  ∀ {A B : ℤ → C}, T.GoodObj intParam A → T.GoodObj intParam B →
    GoodFrame T intParam (fun i => (bin (A i) (B i)).fixed)

namespace Clamp

abbrev pair (x y : C) : Bool → C
  | false => x
  | true => y

variable (P : Pack C)

def raw (x y : C) : BinSum x y where
  pt := P.sum (pair x y)
  fst := P.π (pair x y) false
  snd := P.π (pair x y) true
  inl := P.ι (pair x y) false
  inr := P.ι (pair x y) true
  inl_fst := P.ι_π_self ..
  inl_snd := P.ι_π_ne (pair x y) (by decide)
  inr_fst := P.ι_π_ne (pair x y) (by decide)
  inr_snd := P.ι_π_self ..
  total := by rw [add_comm]; simpa using P.total (pair x y)

/- Opaque implementation for definitional equality hygiene. -/
opaque aux : {f : ∀ x y : C, BinSum x y // f = raw P} := ⟨_,rfl⟩

def bin := (aux P).1

open TameSys
lemma good [T.Law] [T.Packs P] : GoodBin T (bin P) := by
  rw [bin,(aux P).2]
  intro A B ha hb
  have h : T.GoodObj (fun p : Σ _ : ℤ, Bool => intParam p.1)
      (fun p => pair (A p.1) (B p.1) p.2) := by
    refine .glue (fun p => p.2 = false) ?_ ?_
    · refine (ha.reindex _).congr fun i => ?_
      rw [i.property]
    · refine (hb.reindex _).congr fun i => ?_
      have e : i.val.2 = true := by simpa using i.property
      rw [e]
  have hc : Moderate intParam (fun _ => (Nat.card Bool:ℝ)) := .const ..
  have g := Packs.ι (P:=P) (X:=fun i => pair (A i) (B i)) hc h
  have p := Packs.π (P:=P) (X:=fun i => pair (A i) (B i)) hc h
  exact ⟨ha,hb,Packs.sum (X:=fun i => pair (A i) (B i)) hc h,
    p.reindex (fun i => ⟨i,false⟩), p.reindex (fun i => ⟨i,true⟩),
    g.reindex (fun i => ⟨i,false⟩), g.reindex (fun i => ⟨i,true⟩)⟩

end Clamp

structure GoodBand (T : TameSys C) (u : I → ℝ) (P : I → Panel C) : Prop where
  K (a) : T.GoodObj u (fun i => (P i).K a)
  proj {a b} (e : a ≤ b) : T.GoodMap u (fun i => (P i).proj e)
  pad {a b} (e : a ≤ b) : T.GoodMap u (fun i => (P i).pad e)

lemma GoodBand.move [T.Law] {P : I → Panel C} (h : GoodBand T u P) (a b) :
    T.GoodMap u (fun i => (P i).move a b) :=
  (h.proj _).comp (h.pad _)

variable [IntegralCat C]

structure Cuff.CoreLaw {R : Stack C} (X : Cuff R) (T : TameSys C) : Prop where
  stack : R.CoreLaw T
  int_lie (s : ℝ) : IntMap (R.lie s).hom
  int_inv (s : ℝ) : IntMap (R.lie s).inv
  hem (s : ℝ) : GoodFrame T.integral intParam (X.hem s)
  band : GoodBand T.strong intParam X.band

structure Bolt.Price (b : Bolt C) (T : TameSys C) : Prop where
  band : GoodBand T.strong intParam b.band
  lamp : T.integral.GoodObj intParam b.lamp
  bin : GoodBin T.integral b.bin

lemma GoodFrame.strong (h : GoodFrame T.integral u s) :
    GoodFrame T.strong u s :=
  ⟨h.left,h.right,h.pt,h.fst.strong,h.snd.strong,h.inl.strong,h.inr.strong⟩

variable [T.Law]

namespace Bolt.Price
variable {b : Bolt C} (h : b.Price T)
include h

omit [T.Law] in
lemma hem (t) : GoodFrame T.integral intParam (b.cuff.hem t) :=
  h.bin h.lamp (h.band.K _)

lemma slot (t) : (b.slot t).CoreLaw T := by
  have p := (h.hem t).pt
  have g := h.bin ((p.reindex _).mono (poly_minus 1)) p
  exact ⟨p,g.pt,g.fst,g.snd,g.inl,g.inr⟩

lemma move (t t') : T.strong.GoodMap intParam (b.move t t') :=
  (h.hem t).strong.map (h.hem t').strong (.id h.lamp) (h.band.move ..)

lemma core : b.cuff.CoreLaw T where
  stack := {
    J := h.lamp.2 0
    slot := h.slot
    lie t := ⟨1,one_pos, by rw [one_smul]; exact (h.hem t).inl.2 0⟩
    lie_inv t := ⟨1,one_pos, by rw [one_smul]; exact (h.hem t).fst.2 0⟩
    move := h.move
  }
  int_lie t := (h.hem t).inl.2 0
  int_inv t := (h.hem t).fst.2 0
  hem := h.hem
  band := h.band

end Bolt.Price

namespace Cuff.CoreLaw
variable {R : Stack C} {X : Cuff R} (h : X.CoreLaw T)
include h

lemma enter (t i) : T.strong.GoodMap intParam (X.enter t i) :=
  (h.band.move ..).comp (h.hem t).strong.inr

lemma exit (t i) : T.strong.GoodMap intParam (X.exit t i) :=
  (h.hem t).strong.snd.comp (h.band.move ..)

variable [RankCat C] [T.RankComplete] [T.AllObj] [T.AllMap]
  (r : Regime)

lemma step (i) :
    Easy (fun n => ((X.image (RCat.core T r)).band n).K i) :=
  .core (h.band.K i)

lemma charge_enter (t i) : ChargedLo 0 ((X.image (RCat.core T r)).enter t i) :=
  (ChargeAt.core (h.band.K _) (h.stack.slot t).lane (h.enter t i)).congr fun _ =>
    X.map_enter ..

lemma charge_exit (t i) : ChargedLo 0 ((X.image (RCat.core T r)).exit t i) :=
  (ChargeAt.core (h.stack.slot t).lane (h.band.K _) (h.exit t i)).congr fun _ =>
    X.map_exit ..

lemma up {a b} (ha : R.base ≤ a) (hab : a ≤ b) :
    EasyFrame ((X.image (RCat.core T r)).up ha hab) where
  fst := h.stack.charged ..
  snd := h.charge_exit ..
  inl := h.stack.charged ..
  inr := h.charge_enter ..

lemma whole_lie (t) : Whole ((R.image (RCat.core T r)).lie t).hom :=
  .core r h.stack.J ((h.stack.slot t).lane.2 _) (h.int_lie t)

lemma whole_inv (t) : Whole ((R.image (RCat.core T r)).lie t).inv :=
  .core r ((h.stack.slot t).lane.2 _) h.stack.J (h.int_inv t)

end Cuff.CoreLaw

end BSD.P4.Rec

/-! ## The residue stack -/

namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rect Log P2

variable {R : Realization}

section

open XTide

variable {V : Type} [Nontrivial V] {v : V}
  {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]
  {T : TameSys C} [T.Law] {h : V → ℝ}
  {I : Type} {u : I → ℝ} {X : I → XTide v C}

lemma good_band (w : ∀ i, Wing (X i).toTide)
    (s : Service T h u (fun i => (w i).atlas))
    (dead : ∀ a : Slab, a.hi ≤ a.lo → T.GoodObj u (fun i => (w i).K a)) :
    GoodBand T u (fun i => (w i).panel) where
  K a := by
    rcases le_total a.lo a.hi with ok | no
    · exact s.anchored.K ok
    · exact dead a no
  proj {a b} e := by
    rcases le_total b.lo b.hi with ok | no
    · exact (s.proj (Wing.back e ok) ok e.1 e.2).congr (fun i => ((w i).proj_eq e ok).symm)
    · refine TameSys.GoodMap.zero.congr (fun i => ?_)
      exact ((w i).empty no).eq_of_tgt ..
  pad {a b} e := by
    rcases le_total b.lo b.hi with ok | no
    · exact (s.inject (Wing.back e ok) ok e.1 e.2).congr (fun i => ((w i).pad_eq e ok).symm)
    · refine TameSys.GoodMap.zero.congr (fun i => ?_)
      exact ((w i).empty no).eq_of_src ..

lemma layer_eq (Y : XTide v D) (P : Pack D) {a b r : ℝ} (e : min a r = min b r) :
    Y.layer P a r = Y.layer P b r := by
  have aux : ∀ {s t : ℝ}, s = t → ∀ (g : s ≤ r) (g' : t ≤ r),
      (Y.berth P g).K = (Y.berth P g').K := by rintro s _ rfl; intros; rfl
  exact aux e _ _

lemma good_band_pilot {Y : I → XTide v D} {P : Pack D}
    {F : D ⥤ C} [F.Additive]
    (p : ∀ i, (Y i).Pilot P F)
    (s : Service T h u (fun i => (p i).atlas)) :
    GoodBand T u (fun i => (wingPilot (p i)).panel) :=
  good_band _ s fun a no =>
    (s.anchored.K (le_refl a.hi)).congr fun _ =>
      congrArg F.obj (layer_eq _ _ (by simp [min_eq_right no]))

end

/-- Working category with weak propagation. -/
abbrev Hall (R : Realization) := RCat R.W.tameΛ .H

abbrev small (R : Realization) : Raw R.W.Λ ⥤ Hall R :=
  RCat.core _ _

abbrev earth (R : Realization) : Raw R.A ⥤ Hall R :=
  R.W.extend ⋙ small R

abbrev deckWing {X : Shore R} (p : X.QPilot) : Wing X.deck.toTide :=
  wingPilot (XTide.Pilot.iter (Raw.baseChange R.W.aqΛ) p)

lemma deckWing_atlas {X : Shore R} (p : X.QPilot) : (deckWing p).atlas = Shore.QPilot.chart p :=
  rfl

/-- Input to the residue stack. `r` fixed radii separated. The quantity
`gain` here is an upper bound on delay in log frequency. -/
structure Loom (r : Radii) (X : ℤ → Shore R) where
  lamp : Raw R.A
  pilot (n) : (X n).QPilot
  mute {n} : n ≤ 0 → ∀ s t, IsZero ((X n).step s t)
  service : XTide.Service R.W.tameΛ.strong Place.sizeR intParam
    (fun n => Shore.QPilot.chart (pilot n))


section

variable {C : Type*} [Category C] [Preadditive C]
  {A B D : Slots C} {R : Stack C} {s t : ℝ}

lemma Layers.seat_inl_slide (M : Layers (R.slot s) B (R.slot t))
    (e : ∀ n, (M.lane n).inl = R.move s t n) (i) :
    (M.seat i).inl = R.slide s t i := by
  have g : M.inl = R.move s t := funext e
  rw [seat_inl,g]
  rfl

lemma Layers.seat_fst_slide (M : Layers (R.slot s) B (R.slot t))
    (e : ∀ n, (M.lane n).fst = R.move t s n) (i) :
    (M.seat i).fst = R.slide t s i := by
  have g : M.fst = R.move t s := funext e
  rw [seat_fst,g]
  rfl

lemma Layers.seat_inr_dia (M : Layers A B D)
    {f : ∀ n, B.lane n ⟶ D.lane n}
    (e : ∀ n, (M.lane n).inr = f n) (i) :
    (M.seat i).inr = B.dia D f i := by
  have g : M.inr = f := funext e
  rw [seat_inr,g]

lemma Layers.seat_snd_dia (M : Layers A B D)
    {f : ∀ n, D.lane n ⟶ B.lane n}
    (e : ∀ n, (M.lane n).snd = f n) (i) :
    (M.seat i).snd = D.dia B f i := by
  have g : M.snd = f := funext e
  rw [seat_snd,g]

structure SpliceFrame {x y z : C}
    (p : x ⟶ z) (i : z ⟶ x)
    (q : y ⟶ z) (j : z ⟶ y) : Prop where
  inl_fst : p ≫ i = 𝟙 _
  inl_snd : p ≫ j = 0
  inr_fst : q ≫ i = 0
  inr_snd : q ≫ j = 𝟙 _
  total : i ≫ p + j ≫ q = 𝟙 _

lemma split_of {x y z : C} (F : SumFrame x y z)
    {p : x ⟶ z} {i : z ⟶ x} {q : y ⟶ z} {j : z ⟶ y}
    (hp : F.inl = p) (hi : F.fst = i) (hq : F.inr = q) (hj : F.snd = j) :
    SpliceFrame p i q j := by
  subst p; subst i; subst q; subst j
  exact ⟨F.inl_fst,F.inl_snd,F.inr_fst,F.inr_snd,F.total⟩

end

namespace Loom

variable {r : Radii} {X : ℤ → Shore R} (L : Loom r X)

abbrev panel (n) := (deckWing (L.pilot n)).panel

lemma step_eq (n i) :
    (L.panel n).K i = R.W.extend.obj ((X n).step i.lo i.hi) := rfl

lemma good_band : GoodBand R.W.tameΛ.strong intParam L.panel :=
  good_band_pilot (fun n => XTide.Pilot.iter (Raw.baseChange R.W.aqΛ) (L.pilot n)) L.service

/-- Reserve a payload on lane zero. The cases are written with
recursors so that the zero branch is visible at low transparency. -/
@[instance_reducible]
def lodge {α : Sort*} (z w : α) : ℤ → α :=
  Int.rec (Nat.rec z (fun _ _ => w)) (fun _ => w)

@[instance_reducible]
def socket (n : ℤ) : Raw R.W.Λ :=
  lodge (R.W.extend.obj L.lamp) ((L.panel n).K ⟨0,0⟩) n

lemma socket_eq (n) : L.socket n = if n = 0 then R.W.extend.obj L.lamp else (L.panel n).K ⟨0,0⟩ := by
  rcases n with (_|_)|_ <;> rfl

lemma good_socket : R.W.tameΛ.integral.GoodObj intParam L.socket := by
  refine .glue (· = 0) ?_ ?_
  · refine (R.W.preserves_extend.obj (TameSys.AllObj.const_obj _ L.lamp)).congr ?_
    intro n; rw [socket_eq,_root_.ite_eq_left n.property]
  · refine ((L.good_band.K ⟨0,0⟩).reindex Subtype.val).congr ?_
    intro n; rw [socket_eq,_root_.ite_eq_right n.property]

abbrev bolt : Bolt (Raw R.W.Λ) where
  base := r.ν
  gain := 7*r.T
  nonneg := by linarith [r.large]
  band := L.panel
  mute h i := R.W.extend.map_isZero (L.mute h _ _)
  lamp := L.socket
  dark {n} h := by rw [socket_eq,_root_.ite_eq_right h]; exact (L.panel n).empty le_rfl
  bin := Clamp.bin (Raw.pack _)

abbrev raw := L.bolt.stack
abbrev stack := L.raw.image (small R)
abbrev cuff := L.bolt.cuff.image (small R)

lemma price : L.bolt.Price R.W.tameΛ where
  band := L.good_band
  lamp := L.good_socket
  bin := Clamp.good _

lemma core : L.bolt.cuff.CoreLaw R.W.tameΛ := L.price.core

lemma lamp_eq : L.stack.J = (earth R).obj L.lamp := rfl
lemma base_eq : L.stack.base = r.ν := rfl
lemma gain_eq : L.stack.gain = 7*r.T := rfl
lemma base_add_gain_eq : L.stack.base + L.stack.gain = r.a := rfl

end Loom

/-- Interval lane (in the weak regime). -/
abbrev toll (X : Shore R) (s t : ℝ) : Hall R :=
  (small R).obj (R.W.extend.obj (X.step s t))

/-- Interval terms (chosen arithmetic sums). -/
abbrev strips (X : ℤ → Shore R) (s t : ℝ) : Slots (Hall R) :=
  weave (fun n => toll (X n) s t)

namespace Loom

variable {r : Radii} {X : ℤ → Shore R} (L : Loom r X)

/-- Insertion and extraction, interval on its own stage. -/
def raise (s t : ℝ) (n) : toll (X n) s t ⟶ (L.stack.slot t).lane n :=
  L.cuff.enter t ⟨s,t⟩ n

def cut (s t : ℝ) (n) : (L.stack.slot t).lane n ⟶ toll (X n) s t :=
  L.cuff.exit t ⟨s,t⟩ n

def add (s t : ℝ) :=
  (strips X s t).dia (L.stack.slot t) (L.raise s t)

def take (s t : ℝ) :=
  (L.stack.slot t).dia (strips X s t) (L.cut s t)

variable {s t : ℝ}

/-- Enlargement along an interval. -/
def up (hs : r.ν ≤ s) (hst : s ≤ t) :
    Layers (L.stack.slot s) (strips X s t) (L.stack.slot t) where
  lane := L.cuff.up hs hst

variable (hs : r.ν ≤ s) (hst : s ≤ t)

lemma up_inl (n) : ((L.up hs hst).lane n).inl = L.stack.move s t n := rfl
lemma up_seat_inl (i) : ((L.up hs hst).seat i).inl = L.stack.slide s t i :=
  (L.up hs hst).seat_inl_slide (L.up_inl hs hst) i

lemma up_fst (n) : ((L.up hs hst).lane n).fst = L.stack.move t s n := rfl
lemma up_seat_fst (i) : ((L.up hs hst).seat i).fst = L.stack.slide t s i :=
  (L.up hs hst).seat_fst_slide (L.up_fst hs hst) i

lemma up_inr (n) : ((L.up hs hst).lane n).inr = L.raise s t n := rfl
lemma up_seat_inr (i) : ((L.up hs hst).seat i).inr = L.add s t i :=
  (L.up hs hst).seat_inr_dia (L.up_inr hs hst) i

lemma up_snd (n) : ((L.up hs hst).lane n).snd = L.cut s t n := rfl
lemma up_seat_snd (i) : ((L.up hs hst).seat i).snd = L.take s t i :=
  (L.up hs hst).seat_snd_dia (L.up_snd hs hst) i

lemma easy_slot (t : ℝ) : EasySlots (L.stack.slot t) :=
  (L.core.stack.slot t).easy .H

include L

lemma easy (s t : ℝ) : Easy (fun n => toll (X n) s t) :=
  L.core.step .H ⟨s,t⟩

lemma weft (s t : ℝ) : Weft (strips X s t) := .weave (L.easy s t)

lemma charge_raise (s t : ℝ) : ChargedLo 0 (L.raise s t) := L.core.charge_enter .H _ _
lemma charge_cut (s t : ℝ) : ChargedLo 0 (L.cut s t) := L.core.charge_exit .H _ _

lemma easy_up : EasyFrame (L.up hs hst).lane := L.core.up .H hs hst

lemma easy_up_term : EasyFrame (L.up hs hst).seat :=
  (L.easy_slot _).seat (L.weft s t).easy (L.easy_slot _) _ (L.easy_up ..)

lemma charge_add (s t : ℝ) : ChargedLo 0 (L.add s t) :=
  (L.weft ..).easy.dia (L.easy_slot _) (L.charge_raise ..)

lemma charge_take (s t : ℝ) : ChargedLo 0 (L.take s t) :=
  (L.easy_slot _).dia (L.weft ..).easy (L.charge_cut ..)

lemma stack_core : L.raw.CoreLaw R.W.tameΛ := L.core.stack

lemma charge_move (s t : ℝ) : ChargedLo 0 (L.stack.move s t) :=
  L.stack_core.charged .H _ _ _

lemma charge_slide (s t : ℝ) : ChargedLo 0 (L.stack.slide s t) :=
  (L.easy_slot _).dia (L.easy_slot _) (L.charge_move ..)

lemma whole_lie (s : ℝ) : Whole (L.stack.lie s).hom := L.core.whole_lie ..
lemma whole_lie_inv (s : ℝ) : Whole (L.stack.lie s).inv := L.core.whole_inv ..

lemma cut_base (t : ℝ) (n) :
    L.cut r.ν t n = (L.cuff.hem t n).snd := L.cuff.exit_all ..

lemma raise_base (t : ℝ) (n) :
    L.raise r.ν t n = (L.cuff.hem t n).inr := L.cuff.enter_all ..

@[reassoc] lemma cut_raise (t : ℝ) {n} (hn : n ≠ 0) :
    L.cut r.ν t n ≫ L.raise r.ν t n = 𝟙 _ := by
  rw [cut_base,raise_base]
  exact SumFrame.snd_inr _ (L.cuff.dark hn)

include hs hst

lemma split (n) :
    SpliceFrame (L.stack.move s t n) (L.stack.move t s n) (L.raise s t n) (L.cut s t n) :=
  split_of _ (L.up_inl hs hst n) (L.up_fst ..) (L.up_inr ..) (L.up_snd ..)

lemma split_term (i) :
    SpliceFrame (L.stack.slide s t i) (L.stack.slide t s i) (L.add s t i) (L.take s t i) :=
  split_of _ (L.up_seat_inl hs hst i) (L.up_seat_fst ..) (L.up_seat_inr ..) (L.up_seat_snd ..)


@[reassoc] lemma raise_cut (n) :
    L.raise s t n ≫ L.cut s t n = 𝟙 _ :=
  (L.split hs hst n).inr_snd

@[reassoc] lemma move_cut (n) :
    L.stack.move s t n ≫ L.cut s t n = 0 :=
  (L.split hs hst n).inl_snd

@[reassoc] lemma raise_move (n) :
    L.raise s t n ≫ L.stack.move t s n = 0 :=
  (L.split hs hst n).inr_fst

@[reassoc] lemma add_take (i) :
    L.add s t i ≫ L.take s t i = 𝟙 _ :=
  (L.split_term hs hst i).inr_snd

@[reassoc] lemma slide_take (i) :
    L.stack.slide s t i ≫ L.take s t i = 0 :=
  (L.split_term hs hst i).inl_snd

@[reassoc] lemma add_slide (i) :
    L.add s t i ≫ L.stack.slide t s i = 0 :=
  (L.split_term hs hst i).inr_fst

lemma total (n) :
    L.stack.move t s n ≫ L.stack.move s t n + L.cut s t n ≫ L.raise s t n = 𝟙 _ :=
  (L.split hs hst n).total

lemma total_seat (i) :
    L.stack.slide t s i ≫ L.stack.slide s t i + L.take s t i ≫ L.add s t i = 𝟙 _ :=
  (L.split_term hs hst i).total

end Loom
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
