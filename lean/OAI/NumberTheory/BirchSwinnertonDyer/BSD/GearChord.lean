module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Lyre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Inflate

/-!
# Maneuver API

Criterion required in the Gear proof. Single link. Uses
positive schemes **already given** on the positive lists
and on both positive lists jointly.

Recall positive list names in routing nomenclature are B/C;
negative is L. In Theme notation here these are B/L and A
respectively. BA and AL are the adjacent pairs.
All stars are positive. On the joint positive list our scope
is the entire triple, spectators on A. We use pure placement
families.

The criterion can be proved independently per link.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open BSD.P4 BSD.P4.Snake
open BSD.SharedCat BSD.P3.Vol BSD.P3.Stars

namespace BSD.P4.Snake.Theme
open P6

variable (t : Theme)

lemma split_BA : SplitZone t.B t.A t.BA :=
  (SplitZone.union t.trio.ab.disjoint).symm

lemma split_AL : SplitZone t.A t.L t.AL :=
  (SplitZone.union t.trio.la.disjoint).symm

lemma split_B : SplitZone t.B t.AL t.all :=
  (SplitZone.union (Finset.disjoint_union_left.mpr ⟨t.trio.lb.disjoint, t.trio.ab.disjoint⟩)).symm

lemma split_L : SplitZone t.L t.BA t.all :=
  ⟨Finset.disjoint_union_right.mpr ⟨t.trio.la.disjoint, t.trio.lb.disjoint⟩,
    (Finset.union_assoc ..).symm⟩

end BSD.P4.Snake.Theme

namespace BSD.P6.Gear

open Motion Route Epoch

variable {I : Type} {s t : Finset ℝ}


variable (e : Epoch)

section
variable {u : I → ℝ} {k l : I → Docking} {q r : ℝ → ℝ}
variable {p : I → End e.R.W.arch}
variable (hk : (Bgt.basic u).Orb k) (hl : (Bgt.basic u).Orb l)
variable (g : e.Grows s k q t l r p)

abbrev puff : Move g.short_le (g.extend u)
    (e.scheme g.source hk q) (e.scheme g.zone hl r) :=
  ⟨e.inflate hk hl g⟩

lemma puff_flows : (puff e hk hl g).Flows :=
  ⟨e.port_forward hk hl g, e.port_forward_inv hk hl g⟩
end

abbrev PureGrow (q : ℝ → ℝ) (s t) (p) :=
  e.Grows s Docking.plate q t Docking.plate q p

abbrev slots (R : Ray e.R.W.arch) (h : e.Covers R.G s) (q) :
    Sockets (s := e.region s) R (e.plasma h.zone q) :=
  fun A => (e.pulse R h (q A.val.root) A).on

namespace Chord

variable (T : Theme) (h : e.Zone T.all) (q : ℝ → ℝ)

/-- Positive gears. -/
structure Deck where
  b : Lyre (e.plasma (h.mono T.B_all) q)
    (T.good.pos.sub T.B_pos) (Finset.Subset.refl _)
  l : Lyre (e.plasma (h.mono T.L_all) q)
    (T.good.pos.sub T.L_pos) (Finset.Subset.refl _)
  y : Lyre (e.plasma h q) T.good.pos T.pos_all

namespace Deck

variable {e T h q} (d : Deck e T h q)


abbrev Lacing :=
  Tie (T.split_BA.joint (h.mono T.BA_all)) (T.split_AL.joint (h.mono T.AL_all))
    (h.mono T.BA_all).air (h.mono T.AL_all).air d.b.go d.l.go

variable {p p' : Motion.Place → End e.R.W.arch}

abbrev outB (g : PureGrow e q T.B T.all p) :=
  (d.b.go.map (g.extend Place.cost)).cut (e.region T.all).stage.Dcut

abbrev outL (g : PureGrow e q T.L T.all p) :=
  (d.l.go.map (g.extend Place.cost)).cut (e.region T.all).stage.Dcut

abbrev tapB (g : PureGrow e q T.B T.all p) :
    d.y.cut (e.region T.all).stage.Dcut ⟶ d.outB g :=
  d.y.tap T.B_pos d.b (puff_flows e Bgt.orb_plasma Bgt.orb_plasma g) _

abbrev tapL (g : PureGrow e q T.L T.all p) :
    d.y.cut (e.region T.all).stage.Dcut ⟶ d.outL g :=
  d.y.tap T.L_pos d.l (puff_flows e Bgt.orb_plasma Bgt.orb_plasma g) _

/-- Snake chain equation up to homotopy. -/
def PlaysAt (a : d.Lacing) (l : PureGrow e q T.L T.all p)
    (b : PureGrow e q T.B T.all p') : Prop :=
  ∃ f : d.outL l ⟶ d.outB b,
    (∀ n, f.f n = a.snake (l.adds _ T.split_L) (b.adds _ T.split_B) n) ∧
    Nonempty (Homotopy (d.tapL l ≫ f) (d.tapB b))


/-- Since the external idempotents are unique, the snake need
only be proved once. -/
lemma playsAt_mono {r r'}
    {a : d.Lacing} {l : PureGrow e q T.L T.all p}
    {b : PureGrow e q T.B T.all p'}
    (ha : d.PlaysAt a l b)
    (l' : PureGrow e q T.L T.all r)
    (b' : PureGrow e q T.B T.all r') : d.PlaysAt a l' b' := by
  obtain rfl : p = r := funext (l.unique l')
  obtain rfl : p' = r' := funext (b.unique b')
  exact ha

/-- Motion. -/
def Resonant (a : d.Lacing) : Prop :=
  ∀ (R : Ray e.R.W.arch) (j : e.Covers R.G T.all) u v x y,
    Hums R d.b.drv (slots e R (j.mono T.B_all) q) u →
    Hums R d.l.drv (slots e R (j.mono T.L_all) q) v →
    R.Inside x → R.Inside y →
    Nonempty (a.Signal R u v x y)

def Plays (a : d.Lacing) : Prop :=
  ∀ {p p'} (l : PureGrow e q T.L T.all p)
    (b : PureGrow e q T.B T.all p'), d.PlaysAt a l b

end Deck

def Sound : Prop :=
  ∀ d : Deck e T h q, ∃ a : d.Lacing, d.Plays a ∧ d.Resonant a

end Chord

/-- Maneuver criterion for an epoch. -/
def Chord : Prop :=
  ∀ (T : Theme), T.b = e.R.b → ∀ h : e.Zone T.all,
    ∃ q0, ∀ q, Set.EqOn q q0 T.all → Chord.Sound e T h q

end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
