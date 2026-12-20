module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.RF
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Standard
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ren
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Typed
public import OAI.NumberTheory.BSD.RADCOM.HMat.Span
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Linear

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- Allowed wall rays where we ask for packet data: an axis, or
a sum or difference of axes. -/
inductive PacketRow (s : Finset ℕ) : QRow ℕ → Prop
  | axis {i} (hi : i ∈ s) : PacketRow s (QMat.unitRow i)
  | pair {i j} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
      {z : ℤ} (hz : z = 1 ∨ z = -1) :
      PacketRow s (QMat.unitRow i + z • QMat.unitRow j)

/-- Raw data of a wall restriction system with packet cuts. -/
@[ext] structure PacketRF (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P] (E : Curve)
    extends WallRep (W.R P) ℤ where
  cut : HMat ℕ → Box → ℝ → QRow ℕ → E.dyadic → ℝ → W.G.Cut

namespace PacketRF
open Sheet

variable {W : Coh} {P : GoodSet} {E : Curve}

section Raw

variable [W.Here] [W.RRegular P] (q : PacketRF W P E)

/-- Underlying restriction family at a matrix width. -/
abbrev rf (A : HMat ℕ) : W.C.RF := W.rf (q.X A)

/-- Slot bundle. -/
abbrev S (A : HMat ℕ) (B : Box) (w : ℝ) : W.C.Ob := (q.rf A).S B w

/-- Generic slot. -/
abbrev gS (A : HMat ℕ) (B : Box) (w : ℝ) : W.G.Ob := W.η.ob (q.S A B w)

/-- Fixing width and row. -/
abbrev packet (A : HMat ℕ) (v : QRow ℕ) : W.RFPacket E := fun B w => q.cut A B w v

/-- Axis packets. -/
abbrev axes (A : HMat ℕ) (i : ℕ) : W.RFPacket E := q.packet A (QMat.unitRow i)

/-- The cut on reductions. -/
abbrev spec (p : Nat.Primes) (d : ℝ) (A : HMat ℕ) (B : Box) (w : ℝ)
    (v : QRow ℕ) (g : E.dyadic) (b : ℝ) : W.C.Cut :=
  (W.place p).spec d (q.S A B w) (q.cut A B w v g b)

/-- Translate the widths. -/
def shift (B : HMat ℕ) : PacketRF W P E where
  toWallRep := q.toWallRep.shift B
  cut A := q.cut (B + A)

/-- Precompose by renaming. -/
def preRen (f : ℕ → ℕ) : PacketRF W P E where
  toWallRep := q.toWallRep.preRen f
  cut A B w v := q.cut (A.ren f) B w (v.renR f)

/-- Typing. -/
structure Typed (s : Finset ℕ) : Prop where
  wall : q.toWallRep.Typed (.rat s)
  le {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    q.cut A B w v g b ≤ (q.gS A B w).full

/-- Isomorphism on valid widths/walls/packets. Between typed systems. -/
structure Iso (s : Finset ℕ) (q' : PacketRF W P E) (f : HMat ℕ → (W.R P).Arr) :
    Prop where
  wall : q.toWallRep.Iso (.rat s) q'.toWallRep f
  cut_eq {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    ((W.gv P (.slot B w)).arr (f A)).map (q.cut A B w v g b) = q'.cut A B w v g b

/-- Literal agreement. -/
structure Agree (s : Finset ℕ) (q' : PacketRF W P E) : Prop where
  wall : q.toWallRep.Agree (.rat s) q'.toWallRep
  cut {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    q.cut A B w v g b = q'.cut A B w v g b

end Raw

section Qualitative

variable [W.Zonal] [W.RRegular P] (q : PacketRF W P E)

/-- The core single-column axioms (not including regularity). -/
structure Core (s : Finset ℕ) (c : ℝ) : Prop where
  wall : q.toWallRep.IsRat s c
  le {A v} : (WallDom.rat s).Valid A → PacketRow s v → ∀ B w g b,
    q.cut A B w v g b ≤ (q.gS A B w).full
  packet {A v} : (WallDom.rat s).Valid A → A.PosDefOn s → PacketRow s v →
    (q.rf A).IsRFPacket P (A.span s v) (q.packet A v)
  map_wall {A v} {p : Wall ℤ} : (WallDom.rat s).Valid A → (WallDom.rat s).Step p →
    PacketRow s v → ∀ B w g b,
    ((W.gv P (.slot B w)).arr (q.d p A)).map (q.cut A B w v g b) ≤
      q.cut (A + p.wt) B w v g b
  inf {A v} {t : ℝ} : (WallDom.rat s).Valid A → A.PosDefOn s → PacketRow s v →
    RatReal t → 0 ≤ t → t ≤ A.span s v → ∀ B w g,
    q.cut A B w v g (A.span s v - t) ⊓
      ((W.gv P (.slot B w)).arr (q.into ⟨v, 0, t⟩ A)).im = ⊥
  inf_spec {A v} {t : ℝ} : (WallDom.rat s).Valid A → A.PosDefOn s → PacketRow s v →
    RatReal t → 0 ≤ t → t ≤ A.span s v → ∀ {p : Nat.Primes} {d : ℝ},
    p ∈ P → 0 ≤ d → ∀ B w g,
    q.spec p d A B w v g (A.span s v - t) ⊓
      ((W.place p).redArr d ((W.vertex P (.slot B w)).arr (q.into ⟨v, 0, t⟩ A))).im = ⊥

/-- Also pair conditions. -/
structure Laws (s : Finset ℕ) (c : ℝ) : Prop extends q.Core s c where
  fam {A} : (WallDom.rat s).Valid A → A.PosDefOn s → A.Diagonal → ∀ B w,
    IsFanFam ⊥ (q.gS A B w).full s A.diagonal (fun i => q.axes A i B w)
  pair {A} {i j : ℕ} {z : ℤ} : (WallDom.rat s).Valid A → A.PosDefOn s → A.Diagonal →
    i ∈ s → j ∈ s → i ≠ j → (z = 1 ∨ z = -1) →
    ∀ B w g g' ⦃b b' : ℝ⦄, 0 ≤ b → 0 ≤ b' →
    q.cut A B w (QMat.unitRow i + z • QMat.unitRow j) (g + z • g') (b + b') ≤
      q.cut A B w (QMat.unitRow i) g b ⊔ q.cut A B w (QMat.unitRow j) g' b'

structure Basic (s : Finset ℕ) (c : ℝ) : Prop extends q.Laws s c where
  reg {A v} : (WallDom.rat s).Valid A → PacketRow s v →
    (q.rf A).RFPacketRat (q.packet A v)

end Qualitative

section Marker

variable [W.Coords] [W.RRegular P] (q : PacketRF W P E) {T : Tower}

/-- Also allowing hybrid marking: the markers act on a subset
of grades and we ask for marker-packet compatibility on a specified domain. -/
structure MarkedOn (s : Finset ℕ) (grades : HMat ℕ → Prop)
    (domain : HMat ℕ → QRow ℕ → Prop) (m : MarkMap T (W.R P)) : Prop where
  laws : q.MarkLaws (.rat s) grades m
  cover : q.MarkCover (.rat s) grades m
  linear : q.MarkLinear (.rat s) m
  map_cut {A H f v} : (WallDom.rat s).Valid A → grades H → f ∈ T.H H →
    PacketRow s v → domain A v → ∀ B w g b,
    ((W.gv P (.slot B w)).arr (m H A f)).map (q.cut A B w v g b) ≤
      q.cut (A + H) B w v g b

/-- Standard marking on the whole domain. -/
abbrev Marked (s : Finset ℕ) (m : MarkMap T (W.R P)) : Prop :=
  q.MarkedOn s (WallDom.rat s).Valid (fun _ _ => True) m

end Marker
end PacketRF
end OAI.NumberTheory.BSD.RADCOM
