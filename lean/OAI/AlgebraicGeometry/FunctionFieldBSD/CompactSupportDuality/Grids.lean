module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Loom
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Whistle

/-! # The two grids -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}
  {U : X.UVE} {B : Biext X Y} (P : Pulse p B U)

variable (c : Cart (baseFr p) X' X) (d : Cart (baseFr p) Y' Y)

local notation "B'" => B.base c d

section

variable (B)

def shuttleF (x : X.ratPt) :
    Shuttle B x B' (c.fr.pt _ x) (.raw d.fr) where
  val _ _ a := p • a
  move _ _ φ _ y a := by
    rw [← pt_ratMap, map_nsmul, smul_add]
    exact congrArg (· + _) (gap_fr B c d φ _ y).symm
  add _ y z a b := by
    rw [← pt_ratMap, smul_add, smul_add]
    exact congrArg (fun r => r + _ + _) (fr_r B c d _ y z).symm
  zero _ _ := rfl

end

def readF (x : U.E.ratPt) :
    Unwind B' (c.fr.pt _ (U.p.pt _ x)) (scalar p) where
  val h y a := whistle P d h (U.E.ratMap _ x) y a
  move h k φ e y a := by
    rw [← move_rat φ e x, ← pt_ratMap, ← pt_ratMap, whistle_move P c d h]
    rfl
  add _ _ _ _ _ := by rw [← pt_ratMap, ← pt_ratMap, whistle_right]


def loomF (x : U.E.ratPt) :
    Loom B (U.p.pt _ x) B' (c.fr.pt _ (U.p.pt _ x))
      (.raw d.fr) (uLaw P d) (basePC U x) where
  shuttle := shuttleF B c d _
  read := readF P c d x
  ends h y a := whistle_fro P d h _ y a
  edge h a := whistle_zero_right P d h _ a
  defect h y a := by
    change h.C₁ (whistle P d h (U.E.ratMap _ x) y a) = _
    rw [whistle_wild,pc_rat]
    rfl

local notation "C" => Biext.flip (Biext.pull B' (U.p ≫ c.fr) (𝟙 _))

def readV (y : Y'.ratPt) : Unwind C y (scalar p) where
  val h x a := whistle P d h x (Y'.ratMap _ y) a
  move h k φ e x a := by
    rw [Biext.flip_L, gap_flop, Biext.pull_L, gap_fetch, ← move_rat φ e y]
    exact whistle_move P c d h k φ e x _ a
  add h x x' a b := by
    rw [Biext.flip_r,Biext.pull_l]
    exact whistle_left P c d h x x' _ a b

variable (U)
variable {c d} (σ : SBend (B.base c d) B c.versch d.fr)

def shuttleV (y : Y'.ratPt) : Shuttle (B').flip y C y (vLift U c) where
  val _ x a := shift σ x (Y'.ratMap _ y) a
  move h k φ e x a := by
    rw [Biext.flip_L,gap_flop,← move_rat φ e y,shift_move,
        Biext.flip_L, gap_flop, Biext.pull_L, gap_fetch, ← vup_proj U c]
    rfl
  add _ x x' a b := by
    rw [Biext.flip_r,shift_left,Biext.flip_r,Biext.pull_l,
        ← vup_proj U c x, ← vup_proj U c x']
    rfl
  zero _ _ := shift_zero_left ..

variable {U}

def loomV (σ : SBend B' B c.versch d.fr) (y : Y'.ratPt) :
    Loom (B').flip y C y
      (vLift U c) (pcLaw U) (u P d (seed_id p) y) where
  shuttle := shuttleV U σ y
  read := readV P c d y
  ends h x a := whistle_shift P h σ x _ a
  edge h a := whistle_zero_left P d h _ a
  defect h x a := by
    change h.C₁ (whistle P d h x (Y'.ratMap _ y) a) = _
    rw [whistle_wild,u_rat,dotProduct_comm]
    rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
