module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Offer

/-!
# Panel recovery

The part panel says, for each port of the part, the bank direction
and slot locally accessing the relevant column (or that the port is
unused). We check it is constant across low lanes and can be
recovered publicly for each part row. This uses routing/layout fields,
both grids, and seat computation, *not* the key caches.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical
open Rows RowAPI

variable {p : Params} {m : Motif} {S : Shape p.rLo} {f : Frame m S} {P Z : Type}
variable {a : ISA S.Slot Z} {k : Book m}
variable {b : Board} {Ω : Type}


/-! ## Shift check -/

lemma Workshop.dir_shift (i : Bool) (k : S.Bank) (u : p.Low) :
    Workshop.dir i (shift k u) = Workshop.dir i k := by
  cases k <;> rfl

namespace Layout
variable {g : Grid S} (l : Layout f g)

lemma via_shift (d : Bool) : ShiftEq p.Low (l.via d) := by
  rintro (i|e|s) u
  · exact congrArg Sum.inl (((l.rt d).move_shift.comp g.shift_place) i u)
  · exact (l.rt d).bypass_shift e u
  · exact (l.rt d).bank_shift s u

lemma tap_shift (c : f.Col) (u : p.Low) :
    l.tap false (shift c u) = (shift (l.tap false c).1 u, (l.tap false c).2) := by
  rcases c with i|e|s
  · exact Prod.ext (congrArg Sum.inl (g.shift_place i u)) rfl
  · change l.tapDemand (shift (false,e) u) _ = _
    simp only [tap,tapDemand,l.which_shift.symm (false,e) u]
    rfl
  · rfl

lemma readsD_shift (d : m.D) (c : Bool) :
    ShiftEq p.Low (fun o => l.readsD d o c) := by
  intro o u
  have h : l.which (d,shift o u) = _ := l.which_shift (d,o) u
  cases c <;> simp only [readsD,h] <;> rfl

lemma reads_shift (x : f.Part) (j : m.Port S) (u : p.Low) :
    l.reads (shift x u) j = (l.reads x j).map (shift · u) := by
  rcases x with x|⟨v,o⟩
  · rcases j with j|z
    · simp [reads,g.shift_inc j x u]
      rfl
    · rfl
  rcases j with j|⟨d,c⟩|⟨e,c⟩
  · rfl
  · rw [shift_inr,shift_prod]
    simp only [reads,l.readsD_shift d c o u]
    split <;> rfl
  · rw [shift_inr,shift_prod]
    simp only [reads]
    split <;> rfl
end Layout

namespace Bid
variable (v : Bid f P a k)

lemma label_shift (t : Bool) (c : f.Col) (u : p.Low) :
    v.shop.label t (shift c u) = v.shop.label t c := by
  dsimp only [Workshop.label, Workshop.slot, shop]
  rw [v.l.via_shift, Workshop.dir_shift, v.l.tap_shift]
  dsimp only
  rw [v.r.pos_shift]
  rfl

lemma panel_shift (x : f.Part) (u : p.Low) :
    v.shop.panel (shift x u) = v.shop.panel x := by
  funext j
  unfold Workshop.panel
  rw [show v.shop.read = v.l.reads from rfl, v.l.reads_shift]
  cases v.l.reads x j with
  | none => rfl
  | some s => exact congrArg some (v.label_shift s.1 s.2 u)
end Bid


/-! ## Public recovery -/

structure BoardView (s : Source b Ω) (v : Ω → Bid f P a k) (e : Ω → ℤ) : Prop where
  room : Desk b f
  info : s.Got 0 (fun ω => (v ω).info (e ω))

variable {v : Ω → Bid f P a k} {e : Ω → ℤ} {s : Source b Ω}
namespace BoardView
variable (h : BoardView s v e)
include h

lemma grid : s.HasGrid 0 (fun ω => (v ω).n.g) :=
  ⟨h.room.src,h.info.fst.snd.fst⟩

lemma which : s.Got 0 (fun ω => rows p.Low (v ω).l.which) :=
  h.info.snd.fst

lemma routing : s.Got 0 (fun ω => routingCode (v ω).r) :=
  h.info.snd.snd

lemma position : s.Got 27 (fun ω => rows p.Low (v ω).r.pos) := by
  have w : s.Got 1 (fun ω => rows p.Low (v ω).r.wherePart) :=
    Source.Got.split (t:=0) (u:=0) h.routing.snd.fst h.routing.snd.snd.fst
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  exact w.pos f.peers

lemma bank : s.Got 64 (fun ω => rows p.Low (v ω).shop.bank) := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  have t := h.grid.place (s.address p.Low (fun i => pair i (0:p.Low)))
  have bnk := ((t.via h.routing.snd.fst (fun ω => (v ω).r.move_shift)).inl
    (Y:=f.dst.Arc)).got
  exact (Source.Got.split bnk (Source.Got.split
    h.routing.snd.snd.snd.fst h.routing.snd.snd.snd.snd)).up

lemma tap : s.Got 64 (fun ω => rows p.Low (Prod.swap ∘ (v ω).l.tap false)) := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  apply Source.Got.split (t:=63) (u:=63)
  · have part := (h.grid.place (s.address p.Low (fun i => pair i (0:p.Low)))).inl (Y:=f.Role)
    exact (part.tag (s.static (fun i => (Sum.inl (Grid.slot (S:=S) (pair i (0:p.Low))) :
      m.Port S)))).got.up
  apply Source.Got.split (t:=62) (u:=62)
  · have a := s.address p.Low (fun i => ((false, pair i (0:p.Low)) : S.Inc))
    have wh := a.viaInv _ h.which (fun ω => (v ω).l.which_shift)
    let t (x : f.Dem) : m.Port S × f.Part :=
      (.inr (.inl (x.1,true)), .inr (m.dem x.1 true,x.2))
    exact (wh.map t (fun _ _ => rfl)).got.up
  · let t (x : f.Sup) : m.Port S × f.Part :=
      (.inr (.inr (x.1,false)), .inr (m.sup x.1 false,x.2))
    exact (s.const (rows p.Low t)).up

lemma label {I : Type} [Finite I] {c : Ω → I → f.Col} {side : Ω → I → Bool}
    (a : s.Adr p.Low 64 c) (hs : s.Reg 64 side)
    (si : Nat.card I ≤ b.L := by board_size) :
    s.Reg 110 (fun ω i => (v ω).shop.label (side ω i) (c ω i)) := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  have bank := a.via h.bank (fun ω => (v ω).l.via_shift _)
  let dir (u : Bool × Row p.Low f.dst.Bank) : Workshop.Dir f.dst :=
    Sum.elim (fun _ => none) (fun r => some (u.1,r.1)) u.2
  have step (i : Bool) (x : f.dst.Bank) :
      dir (i,row p.Low x) = Workshop.dir i x := by cases x <;> rfl
  have dr := ((hs.pair bank.rows).map dir).cong (fun _ _ => step _ _)
  have tap := a.via h.tap (fun ω c u =>
    (congrArg Prod.swap ((v ω).l.tap_shift c u)).trans rfl)
  have atpos := tap.snd.via h.position (fun ω => (v ω).r.pos_shift)
  exact (dr.pair (atpos.fst.pair tap.fst)).up

lemma old_port (j : m.Port S) :
    s.Reg 120 (fun ω i => (v ω).shop.panel (.inl (pair i (0:p.Low))) j) := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  rcases j with j|z
  · have inc := h.grid.inc (s.static fun _ => j) (s.address p.Low (fun i => pair i (0:p.Low)))
    have tag := h.label inc.inl.up (s.static fun _ => false).up
    exact (tag.map some).up
  · exact (s.static (fun _ => (none : Option f.Label))).up

lemma role_port (pt : m.P) (j : m.Port S) :
    s.Reg 120 (fun ω (i : f.O) => (v ω).shop.panel (.inr (pt,i,0)) j) := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  unfold Workshop.panel
  simp_rw [show ∀ ω, (v ω).shop.read = (v ω).l.reads from fun _ => rfl]
  have empty : s.Reg 120 (fun _ (_ : f.O) => (none : Option f.Label)) :=
    (s.static _).up
  rcases j with j|⟨d,t⟩|⟨z,t⟩
  · exact empty
  · by_cases hpt : m.dem d t = pt
    case neg => simp only [Layout.reads,_root_.ite_eq_right hpt]; exact empty
    simp only [Layout.reads,_root_.ite_eq_left hpt]
    have inc := h.which.reps.reindex (Prod.mk d)
    cases t with
    | false =>
      have tag := h.label inc.inl.up (s.static fun _ => true).up
      exact (tag.map some).up
    | true =>
      have tag := h.label inc.snd.inl.inr.up inc.fst.up
      exact (tag.map some).up
  · by_cases hpt : m.sup z t = pt
    case neg => simp only [Layout.reads,_root_.ite_eq_right hpt]; exact empty
    simp only [Layout.reads,_root_.ite_eq_left hpt]
    have tag := h.label (s.address p.Low fun i => .inr (.inr (z,i,0))).up (s.static fun _ => t).up
    exact (tag.map some).up

lemma panelRows :
    s.Reg 125 (fun ω r => (v ω).shop.panel (pair r (0:p.Low))) := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  apply Source.Reg.bundle (t:=122)
  intro j
  refine Source.Reg.split (t:=120) (u:=121) (h.old_port j) ?_
  exact Source.Reg.pi (t:=120) fun pt => h.role_port pt j

lemma panel {I : Type} [Finite I] {x : Ω → I → f.Part} (a : s.Adr p.Low 64 x)
    (si : Nat.card I ≤ b.L := by board_size) :
    s.Reg 127 (fun ω i => (v ω).shop.panel (x ω i)) := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  refine (h.panelRows.gather a.rows).cong fun ω i => ?_
  simpa [shift_pair] using ((v ω).panel_shift (pair (row p.Low (x ω i)) 0)
    (lane p.Low (x ω i))).symm


/-- New grid and new docking, independent of local digit choice. -/
lemma routing_output [Finite P] [Finite Z] (sp : Nat.card P ≤ b.L) (sz : Nat.card Z ≤ b.H) :
    s.Got 56 (fun ω => (gridCode (v ω).r.grid, rows p.Low (v ω).dock.map)) := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  have addr := h.info.fst.snd.snd.reps
  have seat := addr.snd.inl.via h.position (fun ω => (v ω).r.pos_shift)
  have next := seat.snd.tag (seat.fst.pair addr.fst)
  exact (h.routing.fst.pair next.got).up
end BoardView


/-! ## Mask -/

def Frame.point (f : Frame m S) : f.Part → Option m.P := Sum.elim (fun _ => none) (some ∘ Prod.fst)

lemma Frame.point_shift (x : f.Part) (u : p.Low) :
    f.point (shift x u) = f.point x := by cases x <;> rfl

namespace Bid
variable (t : Bid f P a k)

def source (r : f.Seat) (x : f.dst.Cell) : f.Part :=
  pad p.Low t.r.pos (r,x)

lemma source_shift (r : f.Seat) : ShiftEq p.Low (t.source r) :=
  fun x u => pad_shift p.Low t.r.pos (r,x) u

def mask (x : f.dst.Cell) : f.Mask :=
  fun r => (present p.Low t.r.pos (r,x), f.point (t.source r x), t.shop.panel (t.source r x))

lemma mask_shift (x : f.dst.Cell) (u : p.Low) : t.mask (shift x u) = t.mask x := by
  funext r
  refine Prod.ext (present_shift p.Low _ (r,x) u) ?_
  simp only [mask,t.source_shift r x u, Frame.point_shift, panel_shift]
end Bid

namespace BoardView
variable (h : BoardView s v e)
include h

lemma source (r : f.Seat) :
    s.Adr p.Low 64 (fun ω i => (v ω).source r (pair i (0:p.Low))) := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  exact ((s.address p.Low (fun i => (r,pair i (0:p.Low)))).pad h.position
    (fun ω => (v ω).shop.inj) (fun ω => (v ω).r.pos_shift)).up

lemma mask :
    s.Reg 136 (fun ω i => (v ω).mask (pair i (0:p.Low))) := by
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩ := h.room
  apply Source.Reg.bundle (t:=133)
  intro r
  have used := ((s.address p.Low (fun i => (r,pair i (0:p.Low)))).present h.position
    (fun ω => (v ω).shop.inj) (fun ω => (v ω).r.pos_shift)).toReg b.bool4
  let point (i : Row p.Low f.Part) : Option m.P :=
    Sum.elim (fun _ => none) (some ∘ Prod.fst) i
  have ok (x : f.Part) : point (row p.Low x) = f.point x := by cases x <;> rfl
  have pt := ((h.source r).rows.map point).cong fun _ _ => ok _
  exact (used.pair (pt.pair (h.panel (h.source r)))).up

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.BoardView
