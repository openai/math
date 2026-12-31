module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.YearsCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.Pair

/-! Shorter windows ok when at most two nonzero columns. -/

@[expose] public section
noncomputable section
-- Keep ambient hypotheses.
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open TimeGroup _root_.MeasureTheory Profile Set

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {p : Nat.Primes} {L : ℝ}
variable {u : G} {N M : ℕ} {f g : Profile G} {U V W : Cell G}

/-- Uniform column criterion. -/
def SinglePairs (p : Nat.Primes) (N : ℕ) (H d : ℝ) (a : Ages) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ N → 0 < a.col i → 0 < a.col j →
    H * (year p).ratio ^ i * (a.col i + a.col j) ≤ d ∧
    ∀ k : ℕ, j < k → k ≤ N → a.col k = 0

lemma SinglePairs.tail {H d a} (sp : SinglePairs p (N+1) H d a) :
    SinglePairs p N (H * (year p).ratio) d a.tail := by
  intro i j ij hj hi hp
  obtain ⟨h,h'⟩ := sp (i+1) (j+1) (by omega) (by omega) hi hp
  refine ⟨?_,fun k jk hk => h' (k+1) (by omega) (by omega)⟩
  rw [mul_assoc H,← pow_succ']
  exact h

lemma SinglePairs.first {H d a} (sp : SinglePairs p (N+1) H d a) (pos : 0 < a.col 0) :
    ∃ j ≤ N, (∀ k ≤ N, k ≠ j → a.tail.col k = 0) ∧
      (a.tail.col j = 0 ∨ H * (a.col 0 + a.tail.col j) ≤ d) := by
  classical
  by_cases e : ∃ k ≤ N, 0 < a.tail.col k
  · let j := Nat.find e
    obtain ⟨hj,hp⟩ : j ≤ N ∧ _ := Nat.find_spec e
    obtain ⟨h,h'⟩ := sp 0 (j+1) (by omega) (by omega) pos hp
    rw [pow_zero,mul_one] at h
    refine ⟨j,hj,?_,.inr h⟩
    intro k hk kj
    rcases lt_or_gt_of_ne kj with lt|lt
    · exact (not_lt.mp fun hp => Nat.find_min e lt ⟨hk,hp⟩).antisymm (a.tail.nn k)
    · exact h' (k+1) (by omega) (by omega)
  · push Not at e
    exact ⟨N,le_rfl,fun k hk _ => (e k hk).antisymm (a.tail.nn k),
      .inl ((e N le_rfl).antisymm (a.tail.nn N))⟩

lemma years_single (u : G) (pit : Pitched p U) {a : Ages} {j} (hj : j ≤ N)
    (van : ∀ k ≤ N, k ≠ j → a.col k = 0) :
    years p u U a N = (U.right (annual p u ^ j)).layer (a.col j) := by
  apply le_antisymm
  · apply (based_years ..).le
    intro z hz i hi
    rw [years_eval u pit a hi hz]
    by_cases e : i = j
    · subst i
      rw [Cell.layer_mem (by simpa [Cell.mem_right] using hz)]
      exact le_max_left ..
    · rw [van i hi e]
      exact Profile.nonneg_apply ..
  · intro z
    by_cases hz : z ∈ U.right (annual p u ^ j)
    · rw [Cell.layer_mem hz,max_eq_left (a.nn j)]
      rw [Cell.mem_right] at hz
      simpa using (years_eval u pit a hj hz).ge
    · rw [Cell.layer_notMem hz]
      exact Profile.nonneg_apply ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable [LengthComplete R.G] [EvalRank] (r : Track l h e)
variable {U V W : Tile G L} {a b d : ℝ}

/-- Correct contact price upstairs. -/
def Correct (d : ℝ) (f : Profile G) : Prop :=
  rk (r.panel d f) = t.mult * (d * f.mass - contact p (h e) f)

variable [HaveTapeDepth] (U : Tile G L) {a : Ages} {N : ℕ}

lemma short_overlap (d0 : 0 ≤ d) (sp : SinglePairs p (N+1) (U.H p) d a) :
    rk ((r.tile U).rect (a.col 0) d ⊓
        r.block (year p) (U.forward (year p) (h e)) a.tail N d) =
      t.mult * a.col 0 * a.tail.total N * U.load p := by
  rcases (a.nn 0).eq_or_lt with eq|pos
  · rw [← eq,(r.tile U).age_zero d0,bot_inf_eq,RowGeometry.Flow.rk_bot,mul_zero,zero_mul,zero_mul]
  obtain ⟨j,hj,van,dur⟩ := sp.first pos
  let s : Stride p := ⟨j+1,Nat.succ_pos _⟩
  let V := U.forward (year p) (h e)
  have b : a.tail.total N = a.tail.col j := by
    rw [Ages.total_eq, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))
      (fun k hk => van k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))]
  have cell : V.cell.right (annual p (h e) ^ j) = (U.forward s (h e)).cell := by
    ext z
    simp only [V,Tile.forward,Cell.mem_right,year_step]
    rw [show s.step (h e) = annual p (h e) ^ (j+1) from zpow_natCast ..,
      pow_succ', mul_inv_rev, mul_assoc]
  have q : r.block (year p) V a.tail N d = (r.tile (U.forward s (h e))).rect (a.tail.col j) d := by
    change r.panel d (years p (h e) V.cell a.tail N) = _
    rw [years_single _ (r.tile_pitch V) hj van,cell]
    rfl
  rw [q,b]
  rcases dur with zero|pay
  · rw [zero,(r.tile _).age_zero d0,inf_bot_eq,RowGeometry.Flow.rk_bot,mul_zero,zero_mul]
  · exact (r.pair U s (a.nn 0) (a.tail.nn j) pay).1

lemma short_rank (d0 : 0 ≤ d) (sp : SinglePairs p N (U.H p) d a) :
    rk (r.block (year p) U a N d) = (r.tile U).rate * a.total N * d -
      t.mult * (year p).cost a N * U.load p := by
  induction N generalizing U a with
  | zero =>
    rw [Stride.cost,mul_zero,zero_mul,sub_zero]
    exact (r.tile U).rank (a.nn _) d0
  | succ N ih =>
    have sum := rk_sup_add_rk_inf ((r.tile U).rect (a.col 0) d)
      (r.block (year p) (U.forward (year p) (h e)) a.tail N d)
    rw [r.short_overlap U d0 sp,(r.tile U).rank (a.nn 0) d0,
        ih _ (by rw [U.H_forward]; exact sp.tail),
        U.load_forward,← (r.forward_share U (year p)).rate] at sum
    rw [block_succ,Ages.total,Stride.cost]
    linarith

lemma discrete (d0 : 0 ≤ d) (pay : U.H p * (year p).span N * a.total N ≤ d ∨
      SinglePairs p N (U.H p) d a) :
    r.Correct d (years p (h e) U.cell a N) := by
  have rk' : rk (r.block (year p) U a N d) = (r.tile U).rate * a.total N * d -
      t.mult * (year p).cost a N * U.load p :=
    pay.elim ((r.paid _ _).rank _ _) (r.short_rank U d0)
  unfold Correct
  rw [years_mass (r.tile_pitch U),years_contact (r.tile_pitch U)]
  change rk (r.block (year p) U a N d) = _
  rw [rk', show (r.tile U).rate = t.mult * U.cell.size from rfl]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
