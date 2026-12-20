module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Slot

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Couple Filter Topology

namespace Pairs

variable (p : Pairs) (k : Kinds)

/-- Atom on coordinate pair i. -/
def atom (i : ℕ) : AtomPair k :=
  AtomPair.axes k (p.axis false i) (p.axis true i)

/-- Slot of n consecutive coordinate pairs starting at i. -/
def run (i n : ℕ) : Slot k :=
  ∑ j ∈ Finset.range n, (p.atom k (i + j)).slot 1

@[simp] theorem run_zero (i) : p.run k i 0 = 0 := Finset.sum_range_zero _

theorem run_add (i m n) : p.run k i (m+n) = p.run k i m + p.run k (i+m) n := by
  simp [run, Finset.sum_range_add, Nat.add_assoc]

@[simp] theorem run_one (i) : p.run k i 1 = (p.atom k i).slot 1 := by simp [run]

theorem run_succ (i n) : p.run k i (n+1) = p.run k i n + (p.atom k (i+n)).slot 1 := by
  rw [run_add, run_one]

theorem run_fin (i n) : p.run k i n = ∑ j : Fin n, (p.atom k (i+j)).slot 1 :=
  (Fin.sum_univ_eq_sum_range ..).symm

end Pairs

namespace Couple

/-- Increment in the second width. -/
def AtomPair.grade {k} (a : AtomPair k) (d : ℚ) : HMat ℕ := d • a.y.sq

theorem AtomPair.width_add {k} (a : AtomPair k) (t d : ℚ) :
    a.width (t+d) = a.width t + a.grade d := by
  simp only [width, grade, add_smul, add_assoc]

/-- Witness to a suitable change of two-atom frame.
`high_z`: rotated first grade sufficiently high along original first axis;
`high_y`: original second grade sufficiently high along rotated first axis. -/
structure Rotation {k} (a b z w : AtomPair k) : Prop where
  same : (a.slot 1 + b.slot 1).Same (z.slot 1 + w.slot 1)
  width (t : ℚ) : a.width t + b.width t = z.width t + w.width t
  high_z {d : ℚ} (hd : 0 < d) :
    ∃ e : ℚ, 0 < e ∧ ∃ r : ℝ, 2 < r ∧ r • a.grade d ≤ z.grade (5*d) + b.grade e
  high_y {d : ℚ} (hd : 0 < d) :
    ∃ e : ℚ, 0 < e ∧ ∃ r : ℝ, 2 < r ∧ r • z.grade (5*d) ≤ b.grade (40*d) + w.grade e

class AtomAPI : Prop where
  slot_pair {k} (a : AtomPair k) (t : ℚ) : (a.slot t).pair = a.pair
  slot_size {k} (a : AtomPair k) (t : ℚ) : (a.slot t).size = 2
  same {k} (a : AtomPair k) (s t : ℚ) : (a.slot s).Same (a.slot t)
  slot_width {k} (a : AtomPair k) {t : ℚ} (ht : 0 < t) :
    (a.slot t).width = a.width t
  y_rowLE {k} (a : AtomPair k) : a.y.RowLE (a.slot 1).width.mat
  grade_allows {k} (a : AtomPair k) (t d : ℚ) :
    (a.slot t).shape.Allows (a.grade d)
  grade_nonneg {k} (a : AtomPair k) {d : ℚ} (hd : 0 ≤ d) :
    0 ≤ a.grade d
  area {k} (a : AtomPair k) (ha : (a.slot 1).Independent) {t : ℚ} (ht : 0 < t) :
    (a.slot 1).width.relDelta (a.slot t).width = t
  rotation {k} (a b : AtomPair k) (h : (a.slot 1 + b.slot 1).Independent) :
    ∃ z w, Rotation a b z w
  run_shape {p : Pairs} {k pool} (hp : p.Valid k pool) (n : ℕ) :
    (p.run k 0 n).shape = k.coord (p.axes n)
  run_pair {p : Pairs} {k pool} (hp : p.Valid k pool) (n : ℕ) :
    (p.run k 0 n).pair = p.form n
  run_independent {p : Pairs} {k pool} (hp : p.Valid k pool) (n : ℕ) :
    (p.run k 0 n).Independent

namespace AtomPair
export OAI.NumberTheory.BSD.RADCOM.C05.Couple.AtomAPI (slot_pair slot_size same slot_width y_rowLE grade_allows grade_nonneg area
  rotation)
end AtomPair

/-! ## Numerical response -/

/-- Properties of the relative volume with active and spectator slots.
The predicate is admissibility on a total slot. -/
structure Response {k} (Admits : Slot k → Prop) (v : Slot k → Slot k → ℝ) : Prop where
  independent {T} : Admits T → T.Independent
  change {T T'} : Admits T → T.Same T' → Admits T'
  bounds {L R} : Admits (L+R) → 0 ≤ v L R ∧ v L R ≤ 1
  /-- Full if active pairing zero. -/
  full {L R} : Admits (L+R) → L.pair = 0 → v L R = 1
  /-- Insensitive to spectator width/anchor. -/
  spectator {L R R'} : Admits (L+R) → R.Same R' → v L R = v L R'
  mono {L R L'} : Admits (L+R) → L.Same L' → L.width ≤ L'.width →
    v L R ≤ v L' R
  /-- Comes from monotonicity of volume deficit. In particular same v at equal widths
  regardless of anchor. -/
  deficit {L R L'} : Admits (L+R) → L.Same L' → L.width ≤ L'.width →
    1 - v L R ≤ L.width.relDelta L'.width * (1 - v L' R)
  /-- Can get high relative volume by varying just one kind. -/
  cofinal {L R} : Admits (L+R) → ∀ c : Bool, ∀ ε : ℝ, 0 < ε →
    ∃ L', L.Same L' ∧ L.shape.part (!c) = L'.shape.part (!c) ∧ 1 - ε ≤ v L' R
  split_upper {L M R} : Admits (L+M+R) →
    v (L+M) R ≤ v L (M+R)
  split_lower {L M R} : Admits (L+M+R) →
    v L (M+R) + v M (L+R) - 1 ≤ v (L+M) R

/-- Replace any number of active atoms with spectators (keeping widths in their own
frames). -/
class Shear : Prop where
  swap {k} {Admits : Slot k → Prop} {v} (resp : Response Admits v)
    (a b : AtomPair k) {t : ℚ} (ht : 0 < t) (Z R : Slot k)
    (h : Admits (Z + a.slot 1 + b.slot 1 + R)) :
    v (Z + a.slot t) (b.slot 1 + R) = v (Z + b.slot t) (a.slot 1 + R)
  block {k} {Admits : Slot k → Prop} {v} (resp : Response Admits v)
    {ι : Type} [Fintype ι] (a b : ι → AtomPair k)
    (t : ι → ℚ) (ht : ∀ i, 0 < t i) (R : Slot k)
    (h : Admits ((∑ i, (a i).slot 1) + (∑ i, (b i).slot 1) + R)) :
    v (∑ i, (a i).slot (t i)) ((∑ i, (b i).slot 1) + R) =
      v (∑ i, (b i).slot (t i)) ((∑ i, (a i).slot 1) + R)

/-- Density argument to go from paired diagonal tests to all positive definite widths.
`v N S 0` is normalized at `S.width`, with no spectators. -/
class VolumeDensity : Prop where
  tendsto_det {k} {p : Pairs} {pool} (hp : p.Valid k pool)
    (b : ℕ) (hb : 2 ≤ b) (u : Finset ℕ) (hu : u ⊆ p.pad)
    (R : Slot k) (hR : R = Slot.bare (k.coord u))
    (T : Slot k) (hT : T = p.run k 0 b + R)
    (l : Ultrafilter ℕ)
    (Admits : ℕ → Slot k → Prop) (v : ℕ → Slot k → Slot k → ℝ)
    (resp : ∀ N, Response (Admits N) (v N))
    (h : ∀ N, Admits N T)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (diag : ∀ a : Fin b → AtomPair k,
      (p.run k 0 b).Same (∑ i, (a i).slot 1) →
      ∀ t : Fin b → ℚ, (∀ i, 0 < t i) →
      Tendsto (fun N => v N (∑ i, (a i).slot (t i)) R)
        (l : Filter ℕ) (𝓝 (∏ i, max ((t i : ℝ) - κ) 0 / (t i : ℝ))))
    (S : Slot k) (hS : T.Same S) :
    Tendsto (fun N => v N S 0) (l : Filter ℕ)
      (𝓝 (S.width.relDelta (S.width + Real.sqrt κ • S.pair)))

end Couple

namespace Pairs.Valid
export Couple.AtomAPI (run_shape run_pair run_independent)
end Pairs.Valid

end OAI.NumberTheory.BSD.RADCOM.C05
