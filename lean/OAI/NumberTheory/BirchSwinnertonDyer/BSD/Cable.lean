module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Moon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Supply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Hat

/-!
# Negative-star cable

Unlike a positive Ribbon, the underlying wire does not have any slot
cuts. Instead one uses seam twists against every predecessor and the
dual word on the distinguished axis. See
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Moon` for the concentration geometry.
Here we implement this in negative prefixes for the probe
argument, using the same cable construction as positive stars.

Frames and wire gauges can be chosen just once across all placements,
at the basic parameter `Place.cost`. Then these presentations work
uniformly with caps at any controlled depth and after reindexing.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P6

set_option maxHeartbeats 30000

open P2 P3.Vol P4 P4.Snake _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Cable
open Log (Budget)

namespace Epoch

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {r : J → I}
variable {e : Epoch} {T : Theme} {hs : e.Zone T.A}

structure Vesper (e : Epoch) (T : Theme) (hs : e.Zone T.A) (u : I → ℝ) where
  coeff : Instruments
  a : ↥T.A
  p : I → Motion.Place
  orbit : Orbit u p

namespace Vesper

variable (X : e.Vesper T hs u)

@[instance_reducible]
def pull (r : J → I) (hr : Lin v (u ∘ r)) : e.Vesper T hs v :=
  ⟨X.coeff, X.a, X.p ∘ r, X.orbit.reindex r hr⟩

/-- Universal family for this vertex, independent of the actual placements X.p. -/
@[instance_reducible]
def hall : e.Vesper T hs Motion.Place.cost :=
  ⟨X.coeff, X.a, id, .star⟩

abbrev veil := X.orbit.veil e.toContext T X.a
abbrev tray := X.orbit.tray hs X.coeff X.a
abbrev dusk := X.orbit.dusk hs X.coeff X.a

lemma stable : X.dusk.Stable := X.orbit.stable hs X.coeff X.a

lemma valid : X.dusk.Valid := WX.WireBox.Stable.valid X.stable

lemma blank : X.tray.Blank := X.valid.blank

lemma matchDusk (hr : Lin v (u ∘ r)) :
    (hs.step r hr).MatchWire X.dusk (X.pull r hr).dusk :=
  X.orbit.match_dusk ..

lemma matchTray (hr : Lin v (u ∘ r)) :
    (hs.step r hr).MatchTray X.tray (X.pull r hr).tray :=
  (X.matchDusk hr).base.toMatchTray

def nightSupply : X.hall.dusk.Supply :=
  (WX.WireBox.Stable.supply X.hall.stable).some

@[instance_reducible]
def wire (i : I) := X.nightSupply.wire (X.p i)

lemma records : X.dusk.Records X.wire :=
  X.nightSupply.records.step
    (X.hall.matchDusk (r := X.p) X.orbit) X.valid

lemma strict : X.records.Strict :=
  X.nightSupply.polished.along (X.hall.matchDusk (r := X.p) X.orbit)

@[instance_reducible]
def physical (i : I) : Oval (Place ℚ) e.R.A :=
  ⟨(X.wire i).wide, X.nightSupply.frame (X.p i)⟩

lemma physical_good :
    e.signal.Good (e.base T.A (Bgt.basic u)) X.physical :=
  signal_good ((X.nightSupply.tame.reindex X.p).mono (Lin.poly X.orbit))
    (fun _ => X.nightSupply.over _)

@[instance_reducible]
def dil (i : I) : Wide.Dilation := .ofPos (X.p i).len_pos

lemma soft_dil : Wide.Dilation.Soft u X.dil :=
  let a := X.orbit.scale
  ⟨(a.len.expLin.mono (Budget.basic_lin u)).moderate,
    (a.invLen.expLin.mono (Budget.basic_lin u)).moderate⟩

@[instance_reducible]
def spool (i : I) := (X.physical i).rescale (X.dil i)

def threshold := T.threshold e.toContext X.coeff X.a

lemma ceil (i) :
    (X.spool i).wide.ceil = X.threshold := by
  have h : (X.physical i).wide.ceil = (X.dil i).val X.threshold :=
    (X.records.ceil i).symm
  change (X.dil i).down (X.physical i).wide.ceil = _
  rw [h,Wide.Dilation.down_val]

lemma floor (i) :
    (X.spool i).wide.floor = -X.threshold := by
  have h : (X.physical i).wide.floor = (X.dil i).val (-X.threshold) :=
    (X.records.floor i).symm
  change (X.dil i).down (X.physical i).wide.floor = _
  rw [h,Wide.Dilation.down_val]

def headD := 2 + ⌈|X.threshold| + |-X.threshold|⌉₊

lemma head_eq (i) : (X.spool i).head = X.headD := by
  rw [Oval.head, X.ceil, X.floor, headD]

lemma good : e.signal.Good (e.base T.A (Bgt.basic u)) X.spool :=
  X.physical_good.rescale X.soft_dil

/-- Negative port in rescaled coordinates. -/
@[instance_reducible]
def ports : PCat (e.base T.A (Bgt.basic u)) :=
  X.good.ports

lemma thin (i) : (X.ports.l i).Thin := X.good.thin_ports i

lemma pull_ports (hr : Lin v (u ∘ r)) :
    (X.pull r hr).ports =
      (PCat.reindex ((Bgt.change_basic u hr).can e T.A)).obj X.ports :=
  rfl


@[instance_reducible]
def cap (d : Rise u) : (hs.wx u).Cap :=
  ⟨fun i => (X.dil i).pole (e.station.high (d i)),
    (e.diag_ctrl (d.bound.mono (Budget.basic_lin_inv u))).smul X.orbit.scale.len.expLin⟩

lemma cap_eq (d : Rise u) (i) :
    X.cap d i = (X.p i).len • e.station.high (d i) := rfl

@[instance_reducible]
def hat (d : Rise u) : (hs.wx u).T :=
  X.veil + (hs.wx u).pole X.a (X.cap d)

lemma hat_dusk (d : Rise u) : X.hat d = (X.dusk.boxE (X.cap d)).d := rfl

lemma cap_mono : Monotone X.cap :=
  fun _ _ h i => (X.dil i).pole_mono (e.station.high_mono (h i))

lemma hat_mono : Monotone X.hat :=
  fun _ _ h => (X.dusk.boxE_le ..).mpr (X.cap_mono h)

lemma hat_pull (hr : Lin v (u ∘ r)) (d : Rise u) :
    (hs.step r hr).tm (X.hat d) = (X.pull r hr).hat (d.pull r hr) :=
  ((X.matchDusk hr).boxE (X.cap d)).d

def Gate (d : Rise u) : Prop := ∀ i, X.headD ≤ d i

variable {X} {d d' : Rise u}

namespace Gate

lemma mono (h : X.Gate d) (k : d ≤ d') : X.Gate d' :=
  fun i => (h i).trans (k i)

lemma deep (h : X.Gate d) : X.good.head ≤ d.level :=
  fun i => (X.head_eq i).le.trans (h i)

lemma pull (h : X.Gate d) (hr : Lin v (u ∘ r)) :
    (X.pull r hr).Gate (d.pull r hr) :=
  fun j => h (r j)

lemma high (h : X.Gate d) :
    X.dusk.High (X.cap d) := by
  refine (X.records.high _).mpr fun i => ?_
  exact (Wide.rescale_high (X.dil i) (X.physical i).wide (a := e.station.high (d i))).mp
    ((X.good.upper h.deep).high i)

end Gate
end Vesper
end Epoch
end BSD.P6


namespace BSD.P4.Snake.Perf

open P2 P6 Cable
variable {I J : Type} {v : I → ℝ} {u : J → ℝ} {T : Theme}
variable (e : Epoch) (P : Perf e.toContext T v u) (a : ↥T.A)

@[instance_reducible]
def vesper : e.Vesper T (P.zone .a) u :=
  ⟨P.coeff, a, P.place, P.orbit⟩

lemma pitch_vesper (d : Rise u)
    (h : ∀ i, P.song.cap a (P.S.idx i) = e.station.low (d i)) :
    P.pitch (.a a.prop) (T.night a) = (P.vesper e a).hat d := by
  classical
  have eq : P.cap a = -(P.vesper e a).cap d :=
    Ctrl.ext (funext fun i => by
      rw [cap_apply, h, Ctrl.neg_apply, Epoch.Vesper.cap_eq]
      change _ = -((P.place i).len • _)
      ext
      simp [Station.low,Station.high,Station.diag_apply]
      split <;> simp)
  have r : P.extra a = (P.W .a).pole a (P.cap a) := P.extra_eq _
  rw [pitch_night,r,eq,map_neg,sub_neg_eq_add]
  rfl

end BSD.P4.Snake.Perf

end OAI.NumberTheory.BirchSwinnertonDyer
