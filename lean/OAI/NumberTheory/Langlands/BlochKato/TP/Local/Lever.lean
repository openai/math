module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The integral marker operation at scale a

Template generating an operation with controlled cost, designed to act as
a chosen integer on phases/frequencies near a.
Mechanism at a single marker of aperture about 2a:

1. On the lowest width-w tile (w = aperture/20), put into an interval J
   near a. Then read at z (integer 2^L) down to w.
   Jump identity says the latter reading sees precisely multiplication
   by z on this tile, in appropriate short windows.
2. Repeat this operation by conjugation over all the tiles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

universe u v

namespace Lever

theorem exists_marker (a : ℝ) :
    ∃ x, 0 < a → 2 * a ≤ aperture x ∧ aperture x ≤ 21/10 * a := by
  by_cases ha : 0 < a
  · obtain ⟨q, hq, hqe⟩ := exists_rat_btwn (show 2 * a < 21/10 * a by linarith)
    have hq' : 0 < q := Rat.cast_pos.mp (lt_trans (by linarith) hq)
    obtain ⟨x,_,hx⟩ := exists_aperture hq' 0
    exact ⟨x, fun _ => ⟨hx.symm ▸ hq.le,hx.symm ▸ hqe.le⟩⟩
  · exact ⟨0, fun h => (ha h).elim⟩

def x (a : ℝ) : ℕ := (exists_marker a).choose

theorem aperture_bound {a : ℝ} (ha : 0 < a) :
    2 * a ≤ aperture (x a) ∧ aperture (x a) ≤ 21/10 * a :=
  (exists_marker a).choose_spec ha

def w (a : ℝ) : ℝ := aperture (x a) / 20

def tile (a : ℝ) : Tile where
  x := x a
  count := 20
  w := w a
  pos := div_pos (aperture_pos _) (by norm_num)
  total := by unfold w; norm_num; linarith

def lo (a : ℝ) : ℝ := 19/20 * a
def span (a : ℝ) : ℝ := 3/10 * a

theorem fits {a : ℝ} (ha : 0 < a) : FitsMark (x a) (lo a) (span a) := by
  have h := (aperture_bound ha).1
  unfold FitsMark lo span
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

variable {A : Type} [CommRing A] {S : Type u} [Ring S]

/-- Template. -/
def build (op : ℕ → Nib A → S) (a : ℝ) (L : ℕ) : S :=
  (tile a).repeatOp op (op (x a) (.read (2^L) (w a)) * op (x a) (.put (lo a) (span a)))

theorem map_build {R : Type v} [Ring R] (f : S →+* R) (op : ℕ → Nib A → S)
    (a : ℝ) (L : ℕ) :
    f (build op a L) = build (fun i n => f (op i n)) a L := by
  rw [build, build, Tile.map_repeatOp, map_mul]

variable {op : ℕ → Nib A → S}


/-- Action by scalar under a jump identity restricted by a commuting
sector cut Q. -/
theorem scalar (hp : PenRel op) (a : ℝ) (L : ℕ)
    (Q : S) (hq : ∀ n, Commute Q (op (x a) n))
    (h : Q * (op (x a) (.read (2^L) (w a)) *
        (op (x a) (.put (lo a) (span a)) * op (x a) (.read 0 (w a)))) =
        Q * (2^L * op (x a) (.read 0 (w a)))) :
    Q * build op a L = Q * 2^L := by
  let b := op (x a) (.read (2^L) (w a)) * op (x a) (.put (lo a) (span a))
  let T := tile a
  have hb : Q * b * T.e op = (Q * 2^L) * T.e op := by
    dsimp [b]
    rw [mul_assoc Q, mul_assoc _ _ (T.e op), mul_assoc Q]
    exact h
  have hc (n) : Commute (Q * 2^L) (op T.x n) :=
    (hq n).mul_left ((Commute.ofNat_left _ _).pow_left L)
  change Q * T.repeatOp op b = _
  suffices Q * T.repeatOp op b = T.repeatOp op (Q * b) from
    this.trans (T.repeat_scalar hp hb hc)
  apply T.eq_of_send hp
  intro i hi
  have hiq : Commute Q (T.send op i) := (hq _).mul_right (hq _)
  rw [mul_assoc,T.repeat_send hp hi,T.repeat_send hp hi,
    ← mul_assoc,← mul_assoc,hiq.eq,mul_assoc (T.send op i)]

end Lever

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
