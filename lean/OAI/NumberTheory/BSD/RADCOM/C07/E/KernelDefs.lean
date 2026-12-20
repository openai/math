module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Base
public import OAI.NumberTheory.BSD.RADCOM.ST.Separator

/-!
# Profile kernels

Definitions from the raw data of a phase RF. The slot kernel tests vanishing
under one event-mask after restriction, for each level. The tape kernel
uses these tests on all boxes.

For properties we need the laws (in particular metric completeness in
the generic category).
-/

@[expose] public section

open OAI.NumberTheory.HeckeWeil.AR Set

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

variable {G : QGroup}

/-- Testing mask at a level. -/
def Box.zone (B : Box) (P : Profile G) (s : ℝ) : Set (Z G) :=
  B.strip ∩ {z | s ≤ P z}

namespace PhaseRF

variable {W : Coh} {S : GoodSet} (F : PhaseRF W S G)

/-- One test arrow on a slot. -/
def check (B : Box) (w : ℝ) (P : Profile G) (s : ℝ) : W.G.Arr :=
  F.proj (B.box s) w (B.zone P s) ⊚ W.η.arr (F.fam.res B (B.box s) w)

/-- Slot kernel for a profile. Only sees it clipped to the box. -/
def slotKer (B : Box) (w : ℝ) (P : Profile G) : W.G.Cut :=
  ⨅ s : Icc 0 B.h, (F.check B w P s).ker

/-- Tape kernel for a profile. -/
def ker (w : ℝ) (P : Profile G) : W.G.Cut :=
  ⨅ B : Box, (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P)

open Classical in
def cutCost (A : W.C.Ob) (X : W.G.Cut) : EReal :=
  if W.Reg A X then ↑((W.d A - W.deg A X) / F.fam.ρ : ℝ) else ⊤

/-- Profile slot cost: degree of quotient by kernel, divided by
the multiplier; infinity for irrational kernel. -/
def charge (B : Box) (w : ℝ) (P : Profile G) : EReal :=
  F.cutCost (F.fam.S B w) (F.slotKer B w P)

/-- Profile tape cost. -/
def h (w : ℝ) (P : Profile G) : EReal :=
  F.cutCost (F.fam.T w) (F.ker w P)

/-- Rationality of slot kernels. -/
structure Regular (P : Profile G) : Prop where
  reg (B : Box) (w : ℝ) : W.Reg (F.fam.S B w) (F.slotKer B w P)

structure Test (P : Profile G) : Prop where
  regular : F.Regular P
  lsc : P.Lsc

/-- Phase separator supply, in terms of the profile slot cost at width zero. -/
def Separates : Prop :=
  OAI.NumberTheory.BSD.RADCOM.Separates (fun B => F.charge B 0)

/-- Maximal rank profiles (all widths; tape vanishes at nonpositive width). -/
def Interpolates : Prop :=
  ∀ (w : ℝ) (P : Profile G), len (F.ker w P) = F.fam.ρ * max (w - P.mass) 0

/-- Intensity equals product intensity. -/
def Haar : Prop := F.intensity = Intensity.haar G

lemma cutCost_of_reg {A : W.C.Ob} {X : W.G.Cut} (h : W.Reg A X) :
    F.cutCost A X = ↑((W.d A - W.deg A X) / F.fam.ρ : ℝ) :=
  ite_eq_left h

lemma cutCost_ne_top {A : W.C.Ob} {X : W.G.Cut} :
    F.cutCost A X ≠ ⊤ ↔ W.Reg A X := by
  unfold cutCost
  split <;> simp [*]

lemma cutCost_ne_bot (A : W.C.Ob) (X : W.G.Cut) : F.cutCost A X ≠ ⊥ := by
  unfold cutCost
  split <;> simp

variable {B : Box} {w : ℝ} {P : Profile G}

lemma charge_of_reg (h : W.Reg (F.fam.S B w) (F.slotKer B w P)) :
    F.charge B w P =
      ↑((W.d (F.fam.S B w) - W.deg (F.fam.S B w) (F.slotKer B w P)) / F.fam.ρ : ℝ) :=
  F.cutCost_of_reg h

lemma charge_ne_top :
    F.charge B w P ≠ ⊤ ↔ W.Reg (F.fam.S B w) (F.slotKer B w P) :=
  F.cutCost_ne_top

lemma Regular.charge_ne_top {F : PhaseRF W S G} (h : F.Regular P)
    (B : Box) (w : ℝ) : F.charge B w P ≠ ⊤ :=
  F.charge_ne_top.mpr (h.reg B w)

lemma h_ne_top :
    F.h w P ≠ ⊤ ↔ W.Reg (F.fam.T w) (F.ker w P) :=
  F.cutCost_ne_top

variable (B w P)

lemma charge_ne_bot : F.charge B w P ≠ ⊥ :=
  F.cutCost_ne_bot _ _

lemma h_ne_bot : F.h w P ≠ ⊥ :=
  F.cutCost_ne_bot _ _

end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
