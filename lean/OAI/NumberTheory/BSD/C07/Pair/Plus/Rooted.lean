module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Coupled
public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisStep
public import OAI.NumberTheory.BSD.C14.Box.PointDefs

/-!
# Rooted cuts on a varying axis

For the stability argument when all widths but one are frozen
(and positive diagonal).
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

/-- Unbundled version of `Panel.Stable`. -/
def PanelStable {L : Type*} [Lattice L] [OrderBot L] {G : Type*}
    (width : ℝ) (pkt : G → ℝ → L) (x : L) : Prop :=
  ∀ (s : Finset G) (d : G → ℝ), (∑ g ∈ s, max (d g) 0) = width →
    (s.sup fun g => x ⊓ pkt g (d g)) = x

theorem panelStable_iff {L : Type*} [ValLat L] [BoundedOrder L] {G : Type*}
    (p : Panel L G) (x : L) :
    PanelStable p.width p.pkt x ↔ p.Stable x := .rfl

/-- Positive axis step (target entry positive). -/
def RootLive {κ : Type} (i : κ) (a b : κ → ℚ) : Prop :=
  AxisStep i a b ∧ 0 < b i

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv : Color} {κ : Type} [Finite κ]
variable {pkt : PacketSys S G κ}

abbrev RootFamily (pkt : PacketSys S G κ) (P : S.A.Point) (B : Box) (w : ℝ) :=
  ∀ b : κ → ℚ, (P.obj (pkt.slot (Herm.diag b) B w)).DCut

namespace Marks

variable (M : Marks pkt E cv) (P : S.A.Point) (B : Box) (w : ℝ) (i : κ) (a : κ → ℚ)

def Coherent (F : RootFamily pkt P B w) : Prop :=
  ∀ ⦃b c⦄, RootLive i a b → RootLive i a c → ∀ x,
    (P.map (((M i x).run (Herm.diag b) (Herm.diag c)).rf.slot B w)).dmap (F c) ≤ F b

/-- A coherent homogeneous stable family on the coordinate `i`.
`a` specifies the frozen widths. -/
structure Rooting (F : RootFamily pkt P B w) : Prop where
  coherent : M.Coherent P B w i a F
  ratio {b c} (hb : RootLive i a b) (hc : RootLive i a c) :
    len (F b) / b i = len (F c) / c i
  panel {b} (hb : RootLive i a b) :
    PanelStable (b i)
      (fun g d => P.dspec _ (pkt.Y (Herm.diag b) B w (.axis i) g d))
      (F b)
  band {b} (hb : RootLive i a b) :
    BandStable B
      (fun t => P.dspec _ ((pkt.R (Herm.diag b)).slotCut B w t))
      (F b)

/-- Arises from such a family. Used at positive widths `a`. -/
def Rooted (W : (P.obj (pkt.slot (Herm.diag a) B w)).DCut) : Prop :=
  ∃ F : RootFamily pkt P B w, F a = W ∧ M.Rooting P B w i a F

end Marks
end OAI.NumberTheory.BSD.C07
