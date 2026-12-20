module

public import OAI.NumberTheory.EllipticRank.IPC.Launch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)}

/-- Comparison portfolios. -/
structure Trio (A : D.Arm a) (b : Bundle P.W (K.prod I))
    (k : Bundle P.W K) (i : Bundle P.W I) where
  ub : D.Draw b.slots
  uk : D.Draw k.slots
  ui : D.Draw i.slots
  bk : Disjoint ub.box uk.box
  bi : Disjoint ub.box ui.box
  ki : Disjoint uk.box ui.box

namespace Trio
variable {A : D.Arm a} {b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I} (J : Trio A b k i)

def B := J.ub.beam b
def Ksig := J.uk.beam k
def Isig := J.ui.beam i
def F := right J.B
def Y := D.machine.T A.f I J.F

def minor := J.B - zip J.Ksig 0
def cable := J.Isig - J.Y
def delta := A.src - J.B
def color := A.y - J.Y
def X := A.out - zip J.Ksig J.Isig

variable (T : D.Stage)

structure Runs : Prop extends A.Loaded T where
  b_keep : J.ub.box ⊆ A.cut.keep T
  k_keep : J.uk.box ⊆ A.cut.keep T
  i_keep : J.ui.box ⊆ A.cut.keep T

def minorQ := T.τ.H T.foot J.minor
def cableQ := T.wireAt A.f J.F J.Isig
def deltaQ := T.τ.H T.foot J.delta

def bid := A.spark T + Arm.m D * E.rate D.machine.fuel +
    J.minorQ T + J.cableQ T + J.deltaQ T + 5 * P.s.dust

namespace Runs
variable {J T} (h : J.Runs T)
include h

lemma bu : J.ub.box ⊆ T.box := h.b_keep.trans (A.cut.sub T)
lemma ku : J.uk.box ⊆ T.box := h.k_keep.trans (A.cut.sub T)
lemma iu : J.ui.box ⊆ T.box := h.i_keep.trans (A.cut.sub T)
lemma ab : Disjoint A.x.box J.ub.box := (A.cut.take_dis T).symm.mono_right h.b_keep

lemma typeF : D.machine.Typed I J.F :=
  typed_right h.R (J.ub.typed_beam b h.R h.g.toSafe h.bu)
lemma b0 : tap J.B ≤ T.foot := J.ub.at_zero b h.bu
lemma k0 : tap J.Ksig ≤ T.foot := J.uk.at_zero k h.ku
lemma i0 : tap J.Isig ≤ T.foot := J.ui.at_zero i h.iu
lemma f0 : tap J.F ≤ T.foot := tap_right h.b0
lemma minor0 : tap J.minor ≤ T.foot := Test.tap_sub h.b0 (tap_zip h.k0 tap_zero)
lemma delta0 : tap J.delta ≤ T.foot := Test.tap_sub h.src h.b0

lemma ks : tap J.Ksig ≤ T.base J.ub.box := J.uk.at_side k h.ku J.bk.symm
lemma iside : tap J.Isig ≤ T.base J.ub.box := J.ui.at_side i h.iu J.bi.symm
lemma src_side : tap A.src ≤ T.base J.ub.box := A.x.at_side a h.sub h.ab

lemma liveY : (A.cut.foyer T).Live (A.deck T) J.Y :=
  (h.R.works.known _ _ _ h.typeF _).up
    (Test.both (h.f0.trans (by unfold Arm.deck; skim)) (by unfold Arm.deck; skim))

lemma liveCable : (A.cut.foyer T).Live (A.deck T) J.cable :=
  Live.map₂ (h.promote (.le h.i0)) h.liveY (· - ·)

lemma liveColor : (A.cut.foyer T).Live (A.deck T) J.color := Live.map₂ h.y h.liveY (· - ·)

lemma liveX : (A.cut.foyer T).Live (A.deck T) J.X :=
  Live.map₂ (live_zip (live_left (h.promote (.le h.src))) h.y)
    (live_zip (h.promote (.le h.k0)) (h.promote (.le h.i0))) (· - ·)

lemma cableH : (A.cut.foyer T).H (A.deck T) J.cable = J.cableQ T :=
  h.H_burn (Stage.burn_live (S := T) h.R h.typeF (.le h.i0) (.le h.f0))

end Runs

variable {d : ℝ} {U : Exact E.Ω}
lemma minor_F (m : tap J.minor d ≤ U) : tap J.F d ≤ U := by
  have e : right J.minor = J.F := by
    funext w r; exact sub_zero _
  exact e ▸ tap_right m

lemma minor_left (m : tap J.minor d ≤ U) :
    tap (left J.B - J.Ksig) d ≤ U := tap_left (a := J.minor) m

lemma build (m : tap J.minor d ≤ U) (c : tap J.cable d ≤ U)
    (e : tap J.delta d ≤ U) (f : tap J.color d ≤ U) : tap J.X d ≤ U := by
  have l : tap (left A.src - left J.B) d ≤ U := tap_left (a := J.delta) e
  have l' := Test.tap_add l (J.minor_left m)
  rw [sub_add_sub_cancel] at l'
  have r := Test.tap_sub f c
  rw [color,cable, sub_sub_sub_cancel_right] at r
  exact tap_zip l' r

lemma minor_B (m : tap J.minor d ≤ U) (u : tap J.Ksig d ≤ U) :
    tap J.B d ≤ U :=
  Test.tap_of_sub _ m (tap_zip u tap_zero)

lemma cable_Y (c : tap J.cable d ≤ U) (u : tap J.Isig d ≤ U) : tap J.Y d ≤ U := by
  simpa [cable] using Test.tap_sub u c

end Trio
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
