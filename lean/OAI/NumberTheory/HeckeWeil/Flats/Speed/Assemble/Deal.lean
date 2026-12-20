module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Report
public import OAI.NumberTheory.HeckeWeil.Flats.Sort

/-!
# Dealing grids sorted by required room
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

/-- Column loads differ by at most an item weight bound. -/
lemma column_compare {m n M : ℕ} (v : Fin (m * n) → ℕ)
    (mono : Monotone v) (max : ∀ i, v i ≤ M) (a b : Fin n) :
    ∑ i : Fin m, v (finProdFinEquiv (i, a)) ≤
      (∑ i : Fin m, v (finProdFinEquiv (i, b))) + M := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (fun i : Fin (m + 1) => v (finProdFinEquiv (i, b)))]
    refine Nat.add_le_add ((Finset.sum_le_sum ?_).trans (Nat.le_add_left _ _)) (max _)
    intro i _
    apply mono
    simp [Fin.le_iff_val_le_val, mul_add]
    omega

lemma column_bound {m n M : ℕ} (v : Fin (m * n) → ℕ)
    (mono : Monotone v) (max : ∀ i, v i ≤ M) (a : Fin n) :
    n * (∑ i : Fin m, v (finProdFinEquiv (i, a))) ≤
      (∑ j, v j) + n * M := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ => column_compare v mono max a b
  rw [← finProdFinEquiv.sum_comp v, Fintype.sum_prod_type, Finset.sum_comm]
  simpa [Finset.sum_add_distrib] using h

@[oom_inline] abbrev Row (c : Scale) := Fin (fanout c)

namespace Stage

variable {c : Scale} (s : Stage c)

/-- Grid in a given deal position, sorting by room -/
def rank (a : s.Report) : s.Grid → s.Grid :=
  sortIdx (fun i => (aggregate (a i)).room)

/-- Dealing cyclically to columns (new blocks) -/
@[wire_rule] def deal (a : s.Report) (b : s.dst.Block) (i : Row c) : s.Grid :=
  s.rank a (finProdFinEquiv (i, b))

def dealEquiv (a : s.Report) : s.dst.Block × Row c ≃ s.Grid :=
  (Equiv.prodComm ..).trans <|
    finProdFinEquiv.trans (Tuple.sort (fun i => (aggregate (a i)).room))

@[wire_rule] lemma rank_gates : Gates s.rank (c.T ^ 32) := by
  wire [rank]; oom

/-- Under lightness, each column room load fits the next slot count. -/
lemma load (a : s.Report) (light : s.Light (s.total a)) (b : s.dst.Block) :
    ∑ i, (aggregate (a (s.deal a b i))).room.val ≤ s.dst.calls := by
  let value := fun i => (aggregate (a i)).room
  have mono : Monotone (fun i => (value (s.rank a i)).val) :=
    fun _ _ e => Tuple.monotone_sort value e
  let M := Nat.card s.Pos * s.cellP
  have bound :
      s.dst.count * (∑ i, (aggregate (a (s.deal a b i))).room.val) ≤
        (s.total a).room.val + s.dst.count * M := by
    have eq : (s.total a).room.val = ∑ i, (value (s.rank a i)).val :=
      (Equiv.sum_comp (Tuple.sort value) (fun i => (value i).val)).symm
    rw [eq]
    exact column_bound (m := fanout c) _ mono
      (fun i => Nat.le_of_lt_succ (value _).isLt) b
  unfold Light at light
  oom [bound, light]

end Stage
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
