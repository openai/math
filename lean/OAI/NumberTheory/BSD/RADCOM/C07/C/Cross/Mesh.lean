module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Pay
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Wire

/-!
# The fine tiles
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory Filter

/-- The four coarse neighborhoods. -/
def coarse (s : Fin 4 → ℍ) (r : ℝ) : Tile :=
  fun j => ⟨Metric.ball (s j) (r/2), Metric.isOpen_ball.measurableSet⟩

/-- Refine each of the four coarse masks into k pieces, all with rational
approximants still in the fit neighborhood. -/
structure Mesh (s : Fin 4 → ℍ) (r ε : ℝ) (k : ℕ) where
  pos : 0 < k
  piece : Fin 4 → Fin k → {m : Mask // MeasurableSet m}
  q : Fin 4 → Fin k → ℍ
  rat (j l) : q j l ∈ qRatH
  near (j l) : ∀ t ∈ (piece j l).1, dist (q j l) t ≤ ε
  small (j l) : dist (q j l) (s j) < r
  union (j) : ⋃ l, (piece j l).1 = (coarse s r j).1
  apart (j) : Pairwise fun l k => Disjoint (piece j l).1 (piece j k).1

namespace Mesh

variable {s : Fin 4 → ℍ} {r ε : ℝ} {k : ℕ}

private lemma centers (hr : 0 < r) (he : 0 < ε) :
    ∃ (k : ℕ) (_ : 0 < k) (f : Fin k → ℍ),
      (∀ l, dist (f l) 0 ≤ r / 2) ∧
      ∀ u t : ℍ, dist t u < r / 2 → ∃ l, dist t (f l + u) < ε / 2 := by
  obtain ⟨D,sub,fin,cov⟩ := (isCompact_closedBall (0 : ℍ) (r / 2)).finite_cover_balls (half_pos he)
  simp only [Set.subset_def, Set.mem_iUnion, Metric.mem_ball, Metric.mem_closedBall,
    exists_prop] at cov
  obtain ⟨x,hx,_⟩ := cov 0 (by simpa using (half_pos hr).le)
  let := fin.fintype
  let e := Fintype.equivFin D
  refine ⟨_, Fintype.card_pos_iff.mpr (by exact ⟨⟨x,hx⟩⟩), fun l => e.symm l,
    fun l => sub (e.symm l).property, ?_⟩
  intro u t ht
  have h : dist (t - u) 0 ≤ r / 2 := by simpa [dist_eq_norm_sub] using ht.le
  obtain ⟨x,hx,h⟩ := cov _ h
  refine ⟨e ⟨x,hx⟩, ?_⟩
  simpa using (dist_add_right (t-u) x u).trans_lt h

theorem refine (s) (hr : 0 < r) (he : 0 < ε) (her : ε ≤ r) :
    ∃ k, Nonempty (Mesh s r ε k) := by
  obtain ⟨k,hk,f,bnd,cov⟩ := centers hr he
  let P j l := (coarse s r j).1 ∩ Metric.ball (f l + s j) (ε/2)
  have pm j l : MeasurableSet (P j l) :=
    (coarse s r j).2.inter Metric.isOpen_ball.measurableSet
  have meas j l : MeasurableSet (disjointed (P j) l) :=
    disjointedRec (fun _ _ h => h.diff (pm _ _)) (pm j l)
  choose q rat near using fun j l => RankVar.approx (f l + s j) (half_pos he)
  refine ⟨k,⟨⟨hk, fun j l => ⟨_, meas j l⟩, q, rat, ?_, ?_, ?_, fun j => disjoint_disjointed _⟩⟩⟩
  · intro j l t ht
    have a : dist _ _ < _ := (disjointed_subset (P j) l ht).2
    exact (dist_triangle_right ..).trans
      ((add_lt_add (near j l) a).trans_eq (add_halves _)).le
  · intro j l
    have a : dist (f l + s j) (s j) ≤ r/2 := by simpa using bnd l
    exact (dist_triangle ..).trans_lt
      ((add_lt_add_of_lt_of_le (near j l) a).trans_le (by linarith))
  · intro j
    rw [iUnion_disjointed]
    apply Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_left)
    intro t ht
    obtain ⟨l,h⟩ := cov _ _ ht
    exact Set.mem_iUnion.mpr ⟨l,ht,h⟩

variable (m : Mesh s r ε k)

def fine (i : BoxIx k) : Tile := fun j => m.piece j (i.idx j)

theorem away {i i'} (hne : i ≠ i') : (m.fine i).Away (m.fine i') := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (BoxIx.idx_injective.ne hne)
  exact ⟨j,m.apart j hj⟩

def domain : Edge k → Set Tile
| none => Set.univ
| some (j,l) => {n | (n j).1 = (m.piece j l).1}

theorem accepts {i : BoxIx k} {e} (he : e ∈ starEdges i) : m.fine i ∈ m.domain e := by
  obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp he
  rcases j with _|j
  · trivial
  · rfl

variable (μ : Fin 4 → Measure ℍ) (K : Fin 4 → ℝ)

def fee : Edge k → ℝ
| none => 0
| some (j,l) => K j * (μ j).real (m.piece j l).1 * ε^2

theorem total [∀ j, IsFiniteMeasure (μ j)] :
    ∑ e, m.fee μ K e = (∑ j, K j * (μ j).real (coarse s r j).1) * ε^2 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [fee, zero_add]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← m.union j,
    measureReal_iUnion_fintype _ (fun l => (m.piece j l).2)]
  exact m.apart j

end Mesh
end OAI.NumberTheory.BSD.RADCOM.Braid
