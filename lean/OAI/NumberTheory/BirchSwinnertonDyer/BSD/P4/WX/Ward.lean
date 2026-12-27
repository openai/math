module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Walk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log
open scoped Cut

variable {C : Context} (W : WX C)

def Orderly (ps : List (Cut W.T)) : Prop :=
  ∀ ⦃w⦄, W.Valid w → W.station.Slot ps w

structure Holster (ps : List (Cut W.T)) : Prop where
  orderly : W.Orderly ps
  bounded : W.b.Bounded

def bandCut (hb : W.b.Light) (x : W.I) {a b : ℝ} (hab : a ≤ b) : Cut W.T :=
  LegTwist.legCut x ⟨ClosedLeg.const hb (Leg.band a b),
    by exact fun _ => by simpa using hab⟩

structure Ward (ps : List (Cut W.T)) (x : W.I) (c : ℝ) : Prop extends W.Holster ps where
  band' : ∃ (a : ℝ) (hac : a ≤ c) (n : ℕ), W.station.Restr [n • W.bandCut bounded.light x hac] ps


variable {W}
variable {ps qs : List (Cut W.T)} {x : W.I} {a b c d : ℝ}

theorem Holster.light (h : W.Holster ps) : W.b.Light :=
  h.bounded.light

theorem Orderly.blank (h : W.Orderly ps) {w} (hw : W.Valid w) (g : Glass C.R) :
    (⟨w,ps⟩ : W.Tray).BlankG g :=
  (Tray.Solid.blank (h hw)).push _

theorem bandCut_mono {l : W.b.Light} {hab : a ≤ b} {hcd : c ≤ d} (ca : c ≤ a) (bd : b ≤ d) :
    W.bandCut l x hab ≤ W.bandCut l x hcd := by
  apply (LegTwist.oneLeg x).monotone'
  intro i
  exact Leg.band_mono ca bd

theorem Holster.ward (h : W.Holster ps) {hab : a ≤ b} {n : ℕ}
    (m : W.station.Restr [n • W.bandCut h.light x hab] ps) (bc : b ≤ c) :
    W.Ward ps x c := by
  refine ⟨h,a,hab.trans bc,n,Station.Restr.trans (W.station.restr_of_le ?_) m⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨_,List.mem_singleton_self _,nsmul_le_nsmul_right (bandCut_mono le_rfl bc) n⟩

theorem Ward.mono (h : W.Ward ps x c) (cd : c ≤ d) : W.Ward ps x d := by
  obtain ⟨a,hac,n,m⟩ := h.band'
  exact h.toHolster.ward m cd


theorem Holster.ward_simple (h : W.Holster ps) {hab : a ≤ b}
    (m : W.station.Restr [W.bandCut h.light x hab] ps) (bc : b ≤ c) :
    W.Ward ps x c :=
  h.ward (hab := hab) (n := 1) (by simpa) bc

theorem Ward.res (h : W.Ward ps x c) (k : W.Orderly qs) (r : W.station.Restr ps qs) :
    W.Ward qs x c := by
  obtain ⟨a,hac,n,m⟩ := h.band'
  exact ⟨⟨k,h.bounded⟩,a,hac,n,m.trans r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
