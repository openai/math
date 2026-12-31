module

public import OAI.Geometry.Langlands.EF.Shrink.Motion.PollDesk
import OAI.Geometry.Langlands.EF.Shrink.Motion.Canvas.Redraw
import OAI.Geometry.Langlands.EF.Shrink.Motion.Setup.SetupDesk

/-!
# EF Shrink: representing the main pass

From middle bank code (both directions of travel, test, marks and other
fields) we represent:
* shifts determined by chosen test; gathering links by walks and shifts;
* small labels (neighbor reports via links), then patches;
* exponent, acceptance and placement by arithmetic on totals;
* the new rack code by the redraw principle.

Thus coarse fields have the required trivalent representations.
Then assemble the proof of the toolbox modulo scale and primitive laws.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion.Main

open Page Planner Desk

-- Many bit fields.
set_option synthInstance.maxSize 512

variable {s : Scale} {u k d p r d' : ℕ} {A : Type}
variable {S : Schema s d (u+k)}

variable [Fees] [Fees.Laws] {γ : Type} {D : Desk γ}
variable (h : Space s D.g) (room : Ready s u k d r d' A)

section Geometry

variable {bank : γ → (Setup.middle S p).Γ}
variable (input : D.WireRep 0 (fun g => (Setup.middle S p).enc (bank g)))

local notation "M" => fun g => scene S p (bank g)

include h room input

private theorem jump : D.Route 4 (fun g => (M g).jump) := by
  let I := Node s × Face k
  have rows := h.stubs room.face
  have t : D.Symbol 2 (fun g (_ : I) => (bank g).2.2) :=
    receive rows (h.cap room.test) Poll.indicator Poll.indicator_inj
      (h.testWidth room.test) (input.snd.snd.tile _)
  have both := (D.symbols id rows).zip t (h.stubs₂' room.face room.test)
  let move (j : Setup.Test s u k) :=
    shifts S.fib (fun x => join (Setup.shear s u k j) (0, x))
  exact ⟨both.map (fun z => (move z.2).pull z.1),
    both.map (fun z => (move z.2).mask z.1)⟩

private theorem bothWays :
    D.Route 14 (fun g => ((M g).way false).addL ((M g).way true)) := by
  have code := input.fst.snd.snd
  have l : D.Route 6 (fun g => (M g).way false) :=
    routeOfCode h room.curSlot code.fst
  have r : D.Route 6 (fun g => (M g).way true) :=
    routeOfCode h room.curSlot code.snd.fst
  exact l.addL r (h.stubs room.dir)

private theorem walk :
    D.Route (r*35) (fun g => (M g).walk r) :=
  (bothWays h room input).walks h room.dir r room.walk

private theorem gather :
    D.Route (70*r+9) (fun g => (M g).gather r) :=
  ((walk h room input).chain (jump h room input) h (room.walk r le_rfl)
      room.face).mono (by omega)

private theorem labels : D.Symbol 26 (fun g => (M g).label) := by
  have live := input.fst.snd.fst.symbol h.nodes (h.cap h.boolean) D.boolWidth
  have mark := input.snd.fst.symbol (h.benches S.fib) (h.cap h.boolean) D.boolWidth
  have tag := live.zip (D.symbols (copy S.fib) h.nodes) (h.cap room.tagLight)
  have head := tag.zip (mark.reindex (bench S.fib) h.nodes) (h.two room.tagLight h.boolean)
  have tail := (bothWays h room input).pull.map (fun y => (y.2.elim id id, copy S.fib y.1))
  have t := tail.bundle h h.nodes room.dir room.atom room.reports
  have all := head.zip t (h.three room.tagLight h.boolean room.reports)
  refine (all.map (fun y => (y.1.1.1, y.1.1.2, y.1.2, fun b i => y.2 (dir b i)))).congr ?_
  intro g n
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext b i
  cases b <;> rfl

private theorem patch : D.Symbol (r*35+29) (fun g => (M g).patch r) :=
  (((walk h room input).pull.map Prod.fst).read (labels h room input)).bundle
    h h.nodes (room.walk r le_rfl) room.label room.patchLight

end Geometry

section Totals

variable {claims : γ → Audit.Claims s Stat} {j : γ → s.Cost}
variable (hc : D.WireRep 0 claims) (hj : D.WireRep 0 j)

local notation "t" => fun g => tally (claims g)

include h hc in
private theorem tallies (i : Stat) :
    D.Count 2 (fun g (_ : Unit) => t g i) :=
  ((hc.post (.eval i)).nat h.nodes h.smallWidth).total (h.cap h.unit)

include h hj in
private theorem raw : D.Count 1 (fun g (_ : Unit) => (j g).toNat) :=
  (hj.tile Unit).nat (h.cap h.unit) h.word.ge

include h hc in
private theorem place : D.Symbol 5 (fun g (_ : Unit) => (t g).place) :=
  (tallies h hc _).compare (tallies h hc _)

include h hc hj in
private theorem adjust : D.WireRep 10 (fun g => (t g).adjust (j g)) := by
  have a := ((raw h hj).add (tallies h hc .plus)).add (tallies h hc .digit)
  exact ((a.sub (tallies h hc .minus)).vector _).eval ()

include h hj in
private theorem bound (n : ℕ) :
    D.Symbol 7 (fun g (_ : Unit) => decide ((s.exp (j g)).natAbs ≤ n)) := by
  let offset : ℕ := 2^(s.h^2-1)
  have a := raw h hj
  refine ((a.geConst (offset - n)).and (a.leConst (offset + n))).congr (fun g _ => ?_)
  have e : (2 : ℤ)^(s.h^2-1) = offset := by simp [offset]
  rw [Scale.exp, e]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

set_option backward.isDefEq.respectTransparency.types false in
open scoped Classical in
include h hc hj in
private theorem accept (B : ℕ) :
    D.WireRep 25 (fun g => decide ((t g).Accept B (s.exp (j g)))) := by
  have a := bound h hj (2*B)
  have b := (tallies h hc .plus).leConst (3*B)
  have c := (tallies h hc .minus).leConst (8*B)
  have d := (tallies h hc .digit).leConst B
  refine (((a.and (b.and (c.and d))).send D.boolWidth).eval ()).congr (fun g => ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Tally.Accept]

end Totals

theorem board [Fintype A] {C : Type} [Fintype C]
    (K : Kit S p r d' A C) (B : ℕ) {g : TCGrid}
    (h : Space s g) (room : Ready s u k d r d' A) (pin : Light s S.P) :
    (poll K B).Board g (fieldDepth r) := by
  let desk := Poll.desk g (Setup.middle S p) Stat
  let X := Poll.Domain (Setup.middle S p) Stat
  let M (x : X) := scene S p x.1
  let b (x : X) := (tally x.2).place
  have input := desk.encoded.fst
  have claims := desk.encoded.snd
  have j := input.fst.fst
  have bit := place h claims
  have tag := patch h room (bank := fun x : X => x.1) input
  have route := gather h room (bank := fun x : X => x.1) input
  constructor
  · exact (accept h claims j B).weaken (by unfold fieldDepth; omega)
  · have stamp := (bit.reindex (fun _ => ()) h.nodes).zip tag (h.cap room.stamp)
    have code := Canvas.redraw
      (fun x => K.valid (b x) (M x))
      (fun x => (M x).rack.pins) Probe.self
      h room.probeLight room.nextSlot room.block pin room.stamp
      (fun y => K.paint y.1 y.2) (fun _ _ => rfl)
      route input.fst.snd.snd.snd.snd stamp
    exact ((adjust h claims j).pair code).weaken (by unfold fieldDepth; omega)
  · exact ((bit.send desk.boolWidth).eval ()).weaken (by unfold fieldDepth; omega)
  · exact tag.mono (by unfold fieldDepth; omega)
  · have aux := desk.route (Audit.links s) (h.stubs room.axis)
    have both := route.addL aux (h.stubs room.merged)
    exact (both.code h room.merged).weaken (by unfold fieldDepth; omega)

end Motion.Main

namespace Motion

open Filter

def Margins (s : Scale) (d k r d' : ℕ) (A : Type) (steps : ℕ) : Prop :=
  (∀ u ≤ s.b, Ready s u k d r d' A) ∧
    ∃ g, Space s g ∧ g.cost steps ≤ s.tiny 80

def Ample : Prop :=
  ∀ (d k r d' : ℕ) (A : Type) (steps L : ℕ), 100 ≤ L →
    ∀ᶠ n in atTop, Margins ⟨L, n⟩ d k r d' A steps

theorem toolbox [Fees] [Fees.Laws] (ha : Ample) : Toolbox := by
  classical
  intro d k r d' A _ L hL
  refine (ha d k r d' A (Fees.fee (totalDepth r)) L hL).mono ?_
  intro n margin u p C _ S K B z hu fit fit' hc small _
  obtain ⟨ready, g, space, cost⟩ := margin
  have h := ready u hu
  exact K.realized B z h.room fit fit' hc small
    ((Setup.poll S p z).cheap space cost h.tagLight (Setup.board S p z space h))
    ((Main.poll K B).cheap space cost h.patchLight (Main.board K B space h (space.pinSlots fit)))

end Motion

end OAI.Geometry.Langlands.EF.Shrink
