module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Light
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.MeshBill

/-!
# MS wires: linear combinations and score costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q U : Part E}

namespace Nib

/-- Through a given stop this coefficient is linear from zero. -/
def Straight (H : Set (PhasePair G p)) (r : m.Index) (d : Nib B) :=
  ∀ z, z ∈ H → Through r (fun s => d.foot z s.val)

variable {H : Set (PhasePair G p)} {r : m.Index} {d e : Nib B}

lemma Straight.zero : Straight H r (0 : Nib B) := by
  intro z _
  simp only [Nib.zero]
  exact Through.zero

lemma Straight.add (u : Straight H r d) (v : Straight H r e) :
    Straight H r (d+e) := by
  intro z hz
  simp only [Nib.add]
  exact (u z hz).add (v z hz)

lemma Straight.smul (u : Straight H r d) (c : ℝ) :
    Straight H r (c • d) := by
  intro z hz
  simp only [Nib.smul]
  exact (u z hz).smul c

lemma Straight.sum {J : Type*} (s : Finset J) {f : J → Nib B}
    (u : ∀ j, Straight H r (f j)) : Straight H r (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i _ h ih => rw [Finset.sum_insert h]; exact (u i).add ih

/-- Regardless of overlap in supports or relations between the scores:
a relay with source divisors `d i = ∑ j, c i j • f j` has a dominating scalar,
with correction linear through the stop. -/
lemma upper {J I : Type*} [Fintype J] [Finite I] {f : J → Nib B}
    (nn : ∀ j, 0 ≤ f j) (u : ∀ j, Straight H r (f j))
    {d : I → Nib B} (c : I → J → ℝ) (e : ∀ i, d i = ∑ j, c i j • f j) :
    ∃ a, (∀ i, d i ≤ a) ∧ ∀ z, z ∈ H → ∀ i,
      Through r (fun s => a.foot z s.val - (d i).foot z s.val) := by
  obtain ⟨C,h⟩ := (Set.finite_range (fun x : I × J => c x.1 x.2)).bddAbove
  refine ⟨∑ j, C • f j, fun i => ?_, fun z hz i => ?_⟩
  · rw [e i]
    apply Finset.sum_le_sum; intro j _
    change c i j • (f j).val ≤ C • (f j).val
    exact smul_le_smul_of_nonneg_right
      (h (Set.mem_range_self (i,j))) (show 0 ≤ (f j).val from nn j)
  · rw [e i]
    exact (Straight.sum _ (fun j => (u j).smul C) z hz).sub
      (Straight.sum _ (fun j => (u j).smul (c i j)) z hz)

end Nib

namespace Tale

/-- Single centered finite score times change in its coefficient. -/
def wire {S : Stencil E} (f : PhasePair G p → m.Index → ℝ) (Y : S.I → ℝ) :
    Change G p m S :=
  fun z i => Y i • f z

namespace wire

variable {S : Stencil E} (f : PhasePair G p → m.Index → ℝ) (Y : S.I → ℝ)

lemma price (z) : Tale.price (wire f Y) z =
    ‖tune m (f z)‖^2 * S.avg (fun i => Y i ^ 2) := by
  simp only [Tale.price, wire, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, S.avg_scale]
  exact mul_comm ..

lemma even (H) (light : ∀ s, Light (fun z => f z s)) (center : S.avg Y = 0) :
    Even H (wire f Y) where
  light i s := (Light.const (Y i)).mul (light s)
  center z _ s := by
    change S.avg (fun i => Y i * f z s) = 0
    rw [S.avg_scale, center, zero_mul]

lemma anti (z) (nn : ∀ s, 0 ≤ f z s) (h : Antitone Y) :
    Antitone (wire f Y z) :=
  fun _ _ l s => mul_le_mul_of_nonneg_right (h l) (nn s)

end wire

end Tale

end OAI.NumberTheory.Langlands.BlochKato.Sheets
