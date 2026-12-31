module

public import OAI.NumberTheory.Langlands.EN.Batch
public import OAI.NumberTheory.Langlands.EN.EraseDefs
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
import OAI.NumberTheory.Langlands.EN.Erase
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Batch operations

Heating along a marked ray, and erasure.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter

variable {K : LabelKit} {I : Type*} {G : I → Geo K}
  {A B : Lab K} (P : Batch G)

lemma Batch.ray {e : ∀ i, Tits (State (G i) A)}
    (h : ∀ s, 0 ≤ s → P.mark (fun i => (e i).ray 0 s))
    {x : ∀ i, State (G i) A} (hx : P.mark x) (t : ℝ) :
    P.mark (fun i => (e i).ray (x i) t) := by
  rcases le_or_gt t 0 with ht|ht
  · simpa only [Tits.ray_nonpos _ _ ht]
  obtain ⟨M,b⟩ := P.bound hx
  refine P.closed fun ε he => ?_
  let s := max t (t * M / ε)
  have hs : t ≤ s := le_max_left ..
  have hp := ht.trans_le hs
  refine ⟨_, P.interp (t/s) hx (h s hp.le), fun i => ?_⟩
  rw [← (e i).interp_ray_div (x i) ht.le hs]
  have ht' := div_nonneg ht.le hp.le
  refine (dist_interp_interp_le _ _ _ _ ht' ((div_le_one hp).mpr hs)).trans ?_
  rw [dist_self, mul_zero, zero_add]
  refine (mul_le_mul_of_nonneg_left (((e i).ray_dist_le ..).trans (b i)) ht').trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  exact (div_le_iff₀' he).mp (le_max_right ..)

lemma Batch.anchor (A : Lab K) (t : ℝ) :
    P.mark (fun i => anchor (G i) A t) := P.warm t (P.zero _)

lemma Batch.readLine (p : Piece A B) (t : ℝ) :
    P.mark (fun i => readLine (G i) p t) := P.push _ (P.tens (P.anchor _ t) (P.zero _))

lemma Batch.iter {x : ∀ i, State (G i) (A.prod B)} (hx : P.mark x) (n : ℕ) :
    P.mark (fun i => Erase.iter (x i) n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have h := P.push (.assoc A _ (Erase.copies B n)) (P.tens ih (P.zero _))
    exact P.interp _ h (P.push _ h)

lemma Erase.dist_split_iter {H : Geo K} [Split H] (x : State H (A.prod B)) (n : ℕ) :
    dist (split (iter x n)).1 (erase x) ≤ 2 * ((9 / 10)^n * dist x 0) := by
  simpa using (dist_split_fst_le _ _).trans (Erase.error x n)

open scoped Topology

lemma Batch.erase [∀ i, Split (G i)] {x : ∀ i, State (G i) (A.prod B)} (hx : P.mark x) :
    P.mark (fun i => erase (x i)) := by
  obtain ⟨M,b⟩ := P.bound hx
  have h : Tendsto (fun n : ℕ => 2 * ((9 / 10)^n * M)) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => (9 / 10 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (t.mul_const M).const_mul 2
  refine P.closed fun ε he => ?_
  obtain ⟨n,hn⟩ := (h.eventually (ge_mem_nhds he)).exists
  exact ⟨_, (P.split (P.iter hx n)).1, fun i =>
    (dist_comm ..).le.trans ((Erase.dist_split_iter ..).trans (le_trans (by gcongr; exact b i) hn))⟩

end OAI.NumberTheory.Langlands.EN
