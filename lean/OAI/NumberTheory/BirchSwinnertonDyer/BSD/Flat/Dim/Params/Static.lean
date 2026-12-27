module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Delivery.Route
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Covers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow

/-!
# Static kernel

Here is where we check SIMD feasibility at the right size. We get
`StaticReady`, i.e., one SIMD kernel whose runs, varying literals and
assignments, give all the needed terms (`body`). SIMD is a trivalent
constraint description, not fast evaluation.

Construction:

* Fix rows of blocks; each lane gets one from each row. Each worker
  belongs to a block temporarily (depending on the cue). Worker sockets
  are provided in a different SIMD format: a lane has some bits of
  *each* worker.
* Starting with block kernels, compose with transpose-delivery to
  get each socket value from the right source. Use `Delivery`:
  two wide lookup stages (poly(n) cost per bit, as the address length
  is just n⁴), one shift stage.
* The side program is incorporated, sharing tape with workers; and
  the instructions and cables hidden (summed over).
* Variation is only required through external sockets and short literal
  inputs. Encoding these is even wired.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params
namespace StaticBuild

open scoped Classical
open Fintype (card)

lemma keyboard {I A : Type} [Fintype I] [View A] [Fintype A] {w : ℕ}
    (thin : Thin w A) (hc : card A = 2^w) (hw : w ≤ card I) :
    ∃ (enc : A → (I → Bool)) (dec : (I → Bool) → A),
      Wired enc ∧ Wired dec ∧ Function.LeftInverse dec enc := by
  obtain ⟨f,fw,k⟩ := Fits.encode thin
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b ↦ (k.eq_iff (.actual id a) (.actual id b)).mp, by simp [hc]⟩)
  have dw : Wired e.symm := by
    intro s hs
    obtain ⟨t,wt,he⟩ := k s hs
    have eq : (fun z ↦ s (e.symm z)) = t := by
      funext z
      rw [he (e.symm z) (.actual id (e.symm z))]
      exact congrArg t (e.apply_symm_apply z)
    have := wt id rfl
    simpa only [id_eq,show ∀ z, s (e.symm z) = t z from congrFun eq] using this
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show card (Fin w) ≤ card I by simpa)
  refine ⟨(fun a ↦ Function.extend g (e a) (fun _ ↦ false)),
    (fun z ↦ e.symm (fun i ↦ z (g i))), Wired.pi ?_,
    dw.comp (Wired.pi (fun _ ↦ Wired.id.app _)), ?_⟩
  · intro i
    by_cases hi : ∃ j, g j = i
    · obtain ⟨j,rfl⟩ := hi
      simp_rw [g.injective.extend_apply]
      exact fw.app j
    · simp [Function.extend,hi,Wired.const]
  · intro a
    simp [g.injective.extend_apply]

variable (p : Params)

abbrev DataLane := ((p.Static → Bool) × (p.InstrRows → Bool)) × (p.CableRows → Bool)

def volume := card p.Static + card p.InstrRows + card p.CableRows

lemma box : Box (volume p) (DataLane p) := by
  simpa [volume] using ((Box.bool.fun_type p.Static).prod
    (Box.bool.fun_type p.InstrRows)).prod (Box.bool.fun_type p.CableRows)

abbrev Wire := (p.EndPt × p.RailBase) ⊕ p.AuxBase

abbrev Payload := Delivery.Payload (p.n^4) (Wire p)

def packet (z : DataLane p) : Payload p := fun w r ↦
  match r with
  | .inl (e,s) => z.1.1 (.inl (e,w,s))
  | .inr (.inl s) => z.1.1 (.inr (.inl (w,s)))
  | .inr (.inr (.inl s)) => z.1.2 (w,s)
  | .inr (.inr (.inr (false,v,s))) => z.2 (w,v,s)
  | .inr (.inr (.inr (true,v,s))) => z.2 (v,w,s)

lemma packet_wire : Wired (packet p) := by
  refine Wired.pi fun w ↦ Wired.pi ?_
  rintro (⟨e,s⟩|s|s|⟨(_|_),v,s⟩)
  · exact (Wired.id (α := DataLane p)).fst.fst.app (.inl (e,w,s))
  · exact (Wired.id (α := DataLane p)).fst.fst.app (.inr (.inl (w,s)))
  · exact Wired.id.fst.snd.app (w,s)
  · exact Wired.id.snd.app (w,v,s)
  · exact Wired.id.snd.app (v,w,s)

def price (slots : ℕ) :=
  volume p + p.T * card (Wire p) + slots +
  Delivery.overhead (p.n^4) (card (Wire p)) (volume p)

abbrev Opt := Fin p.tiny → Bool

abbrev Setting (R : Type) :=
  p.PubRow × (R → Opt p) × Delivery.Control (p.n^4)

def footprint (rows : ℕ) := p.pubRows + (rows * p.tiny + Delivery.ctlWidth (p.n^4))

lemma setting_thin (R : Type) [Fintype R] :
    Thin (footprint p (card R)) (Setting p R) :=
  ((Box.bits _).prod (((Box.bits _).fun_type R).prod (Delivery.boxCtl _))).thin

lemma setting_card (R : Type) [Fintype R] [DecidableEq R] :
    card (Setting p R) = 2 ^ footprint p (card R) := by
  simp [footprint,Setting,Opt,PubRow,Delivery.Control,Delivery.Table,Delivery.Addr,
    Delivery.ctlWidth,pow_add,mul_two,← pow_mul]
  rw [mul_comm p.tiny, mul_comm (p.n^4)]

variable {p}

set_option synthInstance.maxSize 10000 in
lemma encoded (b : p.Blocks) :
    ∃ (encode : b.O → Opt p) (cell : Opt p × (b.J → p.Inputs) → ℚ),
      Wired encode ∧ Easy b.cost cell ∧
      ∀ o x, cell (encode o, x) = b.ker (o,x) := by
  obtain ⟨encode,w,j⟩ := Thin.encode_inj b.thin
  refine ⟨encode,_,w,b.easy.map ((w.comp Wired.id.fst).pair Wired.id.snd), fun o x ↦ ?_⟩
  rw [Fintype.sum_eq_single (o,x)]
  · exact _root_.ite_eq_left rfl
  · intro i h
    exact _root_.ite_eq_right (fun he ↦ h (Prod.ext (j (Prod.mk.inj he).1) (Prod.mk.inj he).2))

/-- Auxiliary choices for the static kernel. -/
structure Panel (b : p.Blocks) (f : p.Front) where
  R : Type
  [ft : Fintype R]
  block : p.Lanes × R ≃ b.I
  links : p.Lanes × R × b.J ≃ Delivery.Addr (p.n^4)
  encode : b.O → Opt p
  wire : Wired encode
  cell : Opt p × (b.J → p.Inputs) → ℚ
  easy : Easy b.cost cell
  run : ∀ o x, cell (encode o,x) = b.ker (o,x)
  write : Setting p R → p.LitRows → Bool
  read : (p.LitRows → Bool) → Setting p R
  ww : Wired write
  wr : Wired read
  left : Function.LeftInverse read write

attribute [instance] Panel.ft

namespace Panel

variable {b : p.Blocks} {f : p.Front} (P : Panel b f)

def setting (z : DataLane p) :=
  P.read (fun i ↦ z.1.1 (.inr (.inr i)))

def ctl (z : DataLane p) := (P.setting z).2.2

def sidePorts (z : DataLane p) :=
  ((fun i ↦ z.1.1 (.inr (.inl i))), (P.setting z).1, z.1.2)

def gather (pay : Payload p) (r : P.R) (j : b.J) : p.Inputs :=
  ((fun i d s ↦ pay (P.links (s.2,r,j)) (.inl ((i,d), s.1))),
    fun s ↦ pay (P.links (s.2,r,j)) (.inr s.1))

def ports (z : DataLane p) (pay : Payload p) (r : P.R) :=
  ((P.setting z).2.1 r, P.gather pay r)

def route (z : p.Lanes → DataLane p) :=
  Delivery.deliver P.links (packet p ∘ z) (P.ctl ∘ z)

/-- Static circuit with instructions and cables still exposed. -/
def board (z : p.Lanes → DataLane p) : ℚ :=
  let s := P.sidePorts ∘ z
  f.core (fun l ↦ (s l).1) (fun l ↦ (s l).2.1) (fun l ↦ (s l).2.2) *
    ∏ l, ∏ r, P.cell (P.ports (z l) (P.route z l) r)

lemma setting_wire : Wired P.setting :=
  P.wr.comp (Wired.pi fun _ ↦ Wired.id.fst.fst.app _)

lemma sidePorts_wire : Wired P.sidePorts :=
  (Wired.pi fun _ ↦ Wired.id.fst.fst.app _).pair
    (P.setting_wire.fst.pair Wired.id.fst.snd)

lemma ports_wire : Wired (fun z : DataLane p × Payload p ↦ P.ports z.1 z.2) := by
  refine Wired.pi fun r ↦ ((P.setting_wire.snd.fst.comp Wired.id.fst).app r).pair ?_
  unfold gather
  exact Wired.pi fun _ ↦
    (Wired.pi fun _ ↦ Wired.pi fun _ ↦ Wired.pi fun _ ↦ (Wired.id.snd.app _).app _).pair
      (Wired.pi fun _ ↦ (Wired.id.snd.app _).app _)

def cost := price p (f.cost + card P.R * b.cost)

lemma sim : Sim P.cost P.board := by
  have one := Sim.box (L := p.Lanes) ((box p).prod (Delivery.boxPayload
    (n := p.n^4) (B := Wire p)))
  have cap := Easy.pi (fun _ : P.R ↦ P.easy)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at cap
  have both := (one.join f.sim (P.sidePorts_wire.comp Wired.id.fst)).join
    (Sim.of_easy cap) P.ports_wire
  simp only [one_mul] at both
  unfold cost price
  rw [← add_assoc (_+_) f.cost]
  exact Delivery.sim (box p) P.links (packet_wire p) P.setting_wire.snd.snd both

/-- The worker at each position for this cue. -/
def place (a : p.Cue b) (v : p.Lanes × P.R × b.J) : Delivery.Addr (p.n^4) :=
  a.2.perm (P.block (v.1,v.2.1), v.2.2)

def instruction (a : p.Cue b) (l : p.Lanes) : Setting p P.R :=
  (f.pack a.1 l, (fun r ↦ P.encode (a.2.opt (P.block (l,r)))),
   Delivery.configure P.links (P.place a) l)

def lit (a : p.Cue b) : p.Lits :=
  fun l ↦ P.write (P.instruction a l)

lemma lit_wire : Wired P.lit := by
  have raw := (Cataly.Desc.wired_raw (p := p) (I := b.I) (J := b.J) (O := b.O)).comp
    (Wired.id (α := p.Cue b)).snd
  have place : Wired P.place := Wired.pi fun _ ↦ raw.fst.app _
  exact Wired.pi fun l ↦ P.ww.comp <|
    ((f.wire.comp Wired.id.fst).app l).pair <|
    (Wired.pi fun _ ↦ P.wire.comp (raw.snd.fst.app _)).pair <|
    ((Delivery.configure_wire P.links).comp place).app l

section

variable (a : p.Cue b) (t : p.Tape) (x : p.Rails) (i : p.Instr) (c : p.Cables)

def data (l : p.Lanes) : DataLane p :=
  ((p.staticVal a.1.1 (P.lit a) t x l, i l), c l)

lemma setting_eq (l : p.Lanes) :
    P.setting (P.data a t x i c l) = P.instruction a l := P.left _

lemma side_eq (l : p.Lanes) :
    P.sidePorts (P.data a t x i c l) = (t l,f.pack a.1 l,i l) := by
  rw [sidePorts,setting_eq]; rfl

lemma route_eq (l s : p.Lanes) (u : P.R × b.J) :
    P.route (P.data a t x i c) l (P.links (s,u)) =
      packet p (P.data a t x i c s) (P.place a (l,u)) := by
  have e : P.ctl ∘ P.data a t x i c = Delivery.configure P.links (P.place a) := by
    funext l
    rw [Function.comp_apply, ctl, setting_eq]; rfl
  rw [route,e,Delivery.correct]
  rfl

lemma gather_eq (l : p.Lanes) (r : P.R) (j : b.J) :
    P.gather (P.route (P.data a t x i c) l) r j =
      p.setupWorker t x (a.1,i) c (a.2.perm (P.block (l,r), j)) := by
  simp_rw [gather, route_eq]
  refine Prod.ext rfl ?_
  funext ⟨s,v⟩
  rcases s with (s|s|⟨(_|_),y,s⟩) <;> rfl

lemma cell_eq (l : p.Lanes) (r : P.R) :
    P.cell (P.ports (P.data a t x i c l) (P.route (P.data a t x i c) l) r) =
      b.ker (a.2.opt (P.block (l,r)), fun j ↦
        p.setupWorker t x (a.1,i) c (a.2.perm (P.block (l,r), j))) := by
  rw [ports,setting_eq, funext (P.gather_eq a t x i c l r)]
  exact P.run _ _

lemma board_eq :
    P.board (P.data a t x i c) =
      f.score t (a.1,i) * p.chunk b a.2 (p.setupWorker t x (a.1,i) c) := by
  simp only [board,Function.comp_apply,side_eq,cell_eq,Front.score]
  rw [chunk, ← Equiv.prod_comp P.block, Fintype.prod_prod_type (α₂ := P.R)]

end

lemma ready (hc : P.cost * p.H ≤ p.S) : p.StaticReady b f := by
  refine ⟨_,_,P.lit,hc,P.sim.sum_right.sum_right,P.lit_wire,fun a t x ↦ ?_⟩
  exact Fintype.sum_congr _ _ fun i ↦
    Fintype.sum_congr _ _ fun c ↦ P.board_eq a t x i c

end Panel

structure Room (p : Params) : Prop where
  footprint : StaticBuild.footprint p p.T ≤ card p.LitRows
  budget : price p 0 * p.H + (p.D*p.h + p.T*p.P*hpow p.n (7*p.a)) ≤ p.S

lemma room : EventuallySized Room := by
  intro k a s c hk ha ha' hc
  abegin n =>
    intro p _
    constructor
    · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      grow [footprint,Delivery.ctlWidth,pubRows,litRows]
    · simp only [price,volume, Wire, Static, InstrRows, CableRows, AuxBase, EndPt,
        Worker, RailBase, TapeRows, TapeBase, LitRows, InstrBase, LitBase, CableBase,
        Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      grow [railRows,tapeRows,instrRows,litRows,cableRows,Delivery.overhead,Delivery.fee]

lemma panel (b : p.Blocks) (f : p.Front) (h : Room p) : Nonempty (Panel b f) := by
  obtain ⟨rows,rows_eq⟩ := b.dvd
  let R := Fin rows
  have eq : card p.Lanes * card R = card b.I := by
    rw [card_lanes,Fintype.card_fin,← rows_eq]
  have eq' : card p.Lanes * (card R * card b.J) = p.T := by
    rw [← mul_assoc,eq,b.shape]
  have links : card (p.Lanes × R × b.J) = p.T := by
    rw [Fintype.card_prod,← eq']
    exact congrArg _ (Fintype.card_prod _ _)
  have r_le : card R ≤ p.T := by
    apply Nat.le_of_dvd (show 0 < p.T from Nat.two_pow_pos _)
    rw [← eq']
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have fit : footprint p (card R) ≤ card p.LitRows :=
    le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ r_le) _) _)
      h.footprint
  obtain ⟨write,read,ww,wr,left⟩ := keyboard (setting_thin p R) (setting_card p R) fit
  obtain ⟨e,cell,w,easy,run⟩ := encoded b
  exact ⟨{ R, block := Fintype.equivOfCardEq (by rw [Fintype.card_prod,eq])
           links := Fintype.equivFinOfCardEq links
           encode := e, wire := w, cell, easy, run, write, read, ww, wr, left }⟩

lemma ready (h : Room p) (b : p.Blocks) (f : p.Front) : p.StaticReady b f := by
  obtain ⟨P⟩ := panel b f h
  apply P.ready
  have eq := Fintype.card_congr P.block
  rw [Fintype.card_prod,card_lanes] at eq
  unfold Panel.cost
  rw [show ∀ m, price p m = price p 0 + m by intro; unfold price; omega, add_mul,add_mul,
    mul_comm (_*b.cost), ← mul_assoc _ _ b.cost, eq]
  exact le_trans (Nat.add_le_add_left (Nat.add_le_add f.size b.size) _) h.budget

end StaticBuild

public theorem eventually_static : EventuallySized (fun p ↦ ∀ b f, p.StaticReady b f) := by
  intro k a s c hk ha ha' hc
  exact (StaticBuild.room k a s c hk ha ha' hc).mono fun _ h hs ↦ StaticBuild.ready (h hs)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params
