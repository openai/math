module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Cabinet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ManeuverTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailCoherence

/-!
# On grid trays

Readout criterion (`Progress`, `KeepsUp`) at peaks for
adjacent-depths. By the self-transaction along a Turn. Compatible
with pairings by the transaction law of a stack indexed
by a stitch.

We also give the criterion for motions (`Resounds`, `Tremolo`).
This uses exact chamber witnesses. See `Resonance`.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Dawn Motion

variable {C : Context} {s t z : Finset ℝ}

namespace Grid

variable {hs : C.Zone s}

abbrev P (hs : C.Zone s) := rail.paint hs

@[instance_reducible]
def canvasSlot (X : (hs.wx u).Tray) :=
  (P hs).slot X.w X.ps


abbrev combine {hz : C.Zone z} {d : SplitZone s t z}
    {X Y Z} (w : d.Stitch hz u X Y Z) :=
  (rail.pair hz d).stack w

end Grid

namespace Beat.Turn

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid
variable (r : Beat.Turn) (hs : C.Zone s)

abbrev reach := hs.step r.row r.lin

abbrev via (_hs : C.Zone s) := r.change.pass.pull C s



section
variable {hs} {X : (hs.wx u).Tray}

@[instance_reducible]
def stride (hx : X.Blank) (e : (r.reach hs).MatchTray X X) :=
  (r.change.pass.along hs).txn hx hx e

variable {w : (hs.wx u).T} {x : rail.Cat C s}

/-- Criterion at a seal. -/
def Progress (X : (hs.wx u).Tray) (b : Seal (canvasSlot X) w x)
    (a : (r.via hs).obj x ⟶ x) :=
  ∀ hx e, (r.stride hx e).Keeps b (𝟙 _) a

/-- Criterion at the pane corners of a glint. -/
def KeepsUp (X : (hs.wx u).Tray) (g : Glint (canvasSlot X) w x)
    (a : (r.via hs).obj x ⟶ x) :=
  ∀ hx e, (r.stride hx e).TracksGlint g a



end

variable {r}
  {hz : C.Zone z} {d : SplitZone s t z}
  {X Y Z} {w : d.Stitch hz u X Y Z}
  (m : StepStitch r.lin w w)

include m in
lemma transfer :
    (combine w).SelfTrans
      (r.stride w.left_blank m.left) (r.stride w.right_blank m.right)
      (r.stride w.final_blank m.total)
      (r.change.pass.reCmp hz d) :=
  m.paint r.change.pass

variable {i : ((hz.mono d.sub_left).wx u).T} {j : ((hz.mono d.sub_right).wx u).T}
  {x : rail.Cat C s} {y : rail.Cat C t} {k : (hz.wx u).T}
  (e : d.tm hz u i j = k)

private lemma cmp_map (a : (r.change.pass.pull C s).obj x ⟶ x)
    (b : (r.change.pass.pull C t).obj y ⟶ y) :
    ((r.change.pass.reCmp hz d).app x y).hom ≫ (rail.tensor hz d).map a b =
      (rail.tensor hz d).map a b :=
  Category.id_comp _

include m

lemma KeepsUp.right {g : Glint (canvasSlot X) i x} {b : Seal (canvasSlot Y) j y}
    {a c} (px : r.KeepsUp X g a) (py : r.Progress Y b c) :
    r.KeepsUp Z (Glint.extendRight (combine w) g b e) ((rail.tensor hz d).map a c) := by
  intro _ _
  have t := (transfer m).tracks_right (px _ _) (py _ _) (cmp_map a c) e
  exact t



lemma KeepsUp.left {b : Seal (canvasSlot X) i x} {g : Glint (canvasSlot Y) j y}
    {a c} (px : r.Progress X b a) (py : r.KeepsUp Y g c) :
    r.KeepsUp Z (Glint.extendLeft (combine w) b g e) ((rail.tensor hz d).map a c) := by
  intro _ _
  have t := (transfer m).tracks_left (px _ _) (py _ _) (cmp_map a c) e
  exact t

end Beat.Turn


/-! ### Motion readout -/

namespace Cabinet

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid

variable {R : Ray C.R.W.arch} (h : C.Covers R.G s)

abbrev traceTo := h.zone.step (here R.toLens) (here_lin R.toLens)

abbrev shelf (X : (h.wx lamp).Tray) :=
  (h.ink lamp).slot X.w X.ps

variable {X : (h.zone.wx u).Tray} {Y : (h.wx lamp).Tray}

@[instance_reducible]
def tracked (hx : X.Blank) (hy : Y.Blank) (match_ : (traceTo h).MatchTray X Y) :=
  ((Grid.pass R.toLens).along h.zone).txn hx hy match_


variable {n : NT lamp s} {u' : (h.wx lamp).T}
  {B : C.exactCat s (mag lamp R.t)}

@[instance_reducible]
def wash (b : Seal (shelf h Y) u' B) :=
  b.rep.viaTxn ((R.shaft false).softTxn h.zone Y.w Y.ps)


def ringOut (b : Seal (shelf h Y) u' B) (na : h.tm lamp n = u') :=
  h.fade.edge ((h.theta lamp Y.w Y.ps).actAt na b.rep)



variable {w : (h.zone.wx u).T} {x₀ x : rail.Cat C s} {A : h.meterBase.Cat}

/--
Criterion to hear the given action at a pinned coefficient.

Exhibit a nominal high twist on the chamber, matching the
high twist across the scale. Use an exact seal there and an arrow
from its representative to the coefficient at hard precision.
Require:
* Equivariance with θ at the exact seal, reduced to meter precision.
* Factorization: from the global seal to the coefficient (at the
  chamber) via the pin is the same as via the exact seal —
  i.e. applying the horizontal measuring transaction and identifying
  with that seal via the vertical exact-to-soft transaction, then
  mapping with the arrow.

This is stronger than merely hearing the action, as some exact data
is carried along. This is what will allow pairing on parallel
supports before measuring.
-/
def Resonance (X : (h.zone.wx u).Tray) (Y : (h.wx lamp).Tray) (n : NT lamp s)
    (p : Seal (canvasSlot X) w x₀) (pin : x₀ ⟶ x)
    (i : Entry h x A) (a : h.meter.Hom A A) :=
  ∃ u', ∃ (na : h.tm lamp n = u') (l : (traceTo h).tm w = u'),
      ∃ B, ∃ (b : Seal (shelf h Y) u' B) (k : h.dim.obj B ⟶ A),
    h.meter.Equivar k (ringOut h b na) a ∧
    ∀ hx hy e, (tracked h hx hy e).Preview p pin l.le (wash h b) (feed h i k)

def Resounds (X : (h.zone.wx u).Tray) (Y : (h.wx lamp).Tray) (n : NT lamp s)
    (p : Seal (canvasSlot X) w x)
    (i : Entry h x A) (a : h.meter.Hom A A) :=
  Resonance h X Y n p (𝟙 _) i a



def Tremolo (X : (h.zone.wx u).Tray) (Y : (h.wx lamp).Tray) (m : NT lamp s)
    (g : Glint (canvasSlot X) w x)
    (i : Entry h x A) (a : h.meter.Hom A A) :=
  ∃ n, Resonance h X Y n g.hat g.pin i a ∧
    Txn.ArmAngles (traceTo h).tm (h.tm lamp) g.pane m n


variable {h} {p : Seal (canvasSlot X) w x₀} {pin : x₀ ⟶ x}
  {i : Entry h x A} {a : h.meter.Hom A A}

lemma Resonance.angle (r : Resonance h X Y n p pin i a) :
    h.tm lamp n = (traceTo h).tm w := by
  obtain ⟨_,na,l,_⟩ := r
  exact na.trans l.symm


lemma Resonance.carries (r : Resonance h X Y n p pin i a)
    (hx hy e) :
    (tracked h hx hy e).Carries (h.flame false Y.w Y.ps) n p pin (signal h i a) := by
  obtain ⟨_,na,l,B,b,k,sq,g⟩ := r
  refine (g hx hy e).carries l na ?_
  have v : (h.flame false Y.w Y.ps).actAt na (wash h b) =
      (h.fire false).edge (ringOut h b na) :=
    h.flame_act false na b.rep
  rw [v]
  exact feed_signal h i sq



end Cabinet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
