module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.PlaceDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- Data of packet system and vertical markers. `h` specifies the curve
used horizontally, i.e. the curve of the packet labels (may be unrelated
to the colors used by the vertical markers). -/
@[ext (iff := false)]
structure VMark (T : Tower) (h : Color) (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P] where
  q : PacketRF W P (h.curve T.E)
  V : Pen T (W.R P)

variable {T : Tower} {W : Coh} {P : GoodSet} {h : Color}

section
variable [W.Here] [W.RRegular P]

/-- Canonical marker pencil, completing on all rational symmetric positive
definite tower widths (`HMat.WallPD`), given an action on the packet system. -/
def PacketRF.vmark (q : PacketRF W P (h.curve T.E))
    (y : Finset ℕ) (m : MarkMap T (W.R P)) : VMark T h W P where
  q := q
  V := q.toWallRep.wallPD m y

end

namespace VMark

section
variable [W.Here] [W.RRegular P] (v : VMark T h W P)

/-- The vertical axes (usually provided externally). -/
abbrev y : Finset ℕ := v.V.supp

/-- Vertical marker pencil on slot bundles. -/
abbrev vertical (B : Box) (w : ℝ) : Pen T W.C := v.V.push (W.vertex P (.slot B w))

/-- The width-indexed cut given (on diagonal widths) by a packet. -/
abbrev yKer (B : Box) (w : ℝ) (i : ℕ) (g : (h.curve T.E).dyadic) (b : ℝ)
    (A : HMat ℕ) : W.G.Cut :=
  v.q.axes A i B w g b

/-- Compatibility on the diagonal grid: maps respect packets;
same-axis pencil column detects packet, at least at depths below both widths. -/
structure Compat (y : Finset ℕ) : Prop where
  obj {A : HMat ℕ} : A.DP y → v.V.obj A = v.q.X A
  map_packet {A A' : HMat ℕ} {s i} : A.DP y → A'.DP y → s ∈ T.H (A'-A) → i ∈ y →
    ∀ B w g b, ((v.vertical B w).gen.map A A' s).map (v.q.axes A i B w g b) ≤
      v.q.axes A' i B w g b
  detect_packet {A : HMat ℕ} {i} {r : ℚ} {s t b} :
    A.DP y → i ∈ y → 0 < r → T.Pencil (r • HMat.diagId {i}) s t → b < A.diagonal i →
    ∀ B w g, (v.vertical B w).gen.Detect (v.yKer B w i g b)
      A (A + r • HMat.diagId {i}) s t

/-- Additional pre-rotation requirement: detection even after reduction. -/
structure Spec (y : Finset ℕ) : Prop where
  detect_spec_packet {p : Nat.Primes} {d : ℝ} {A : HMat ℕ} {i} {r : ℚ} {s t b} :
    p ∈ P → 0 ≤ d → A.DP y → i ∈ y → 0 < r →
    T.Pencil (r • HMat.diagId {i}) s t → b < A.diagonal i →
    ∀ B w g,
      ((v.vertical B w).red (W.place p) d).Detect
        ((v.vertical B w).spec (W.place p) d (v.yKer B w i g b))
        A (A + r • HMat.diagId {i}) s t

/-- Additional pre-rotation compatibility for the two-pair calculation. -/
structure Wide (y : Finset ℕ) : Prop where
  obj_wall {A : HMat ℕ} : A.WallPD y → v.V.obj A = v.q.X A
  map_packet_wall {A A' : HMat ℕ} {s x} : A.WallPD y → A'.WallPD y → s ∈ T.H (A'-A) →
    PacketRow y x → ∀ B w g b,
    ((v.vertical B w).gen.map A A' s).map (v.q.cut A B w x g b) ≤ v.q.cut A' B w x g b

end

section
variable [W.Coords] [W.RRegular P] (v : VMark T h W P)

/-- Lawful pencil and compatibility, not including the laws on the packet system. -/
structure Actions (y : Finset ℕ) : Prop extends v.Compat y where
  pd : v.V.PD y

end

end VMark

end OAI.NumberTheory.BSD.RADCOM
