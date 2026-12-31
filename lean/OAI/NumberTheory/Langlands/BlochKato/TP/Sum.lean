module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Countably many fees and a tail criterion. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

theorem Point.Stone.cost_all {E : Point} {X : Type} [MulAction E.M X] (xs : E.Stone X)
    {ι : Type} (S : ι → Set X) (h : ∀ i, E.Compact (S i)) (x : X) :
    E.cost {m | ∀ i, m • x ∈ S i} ≤ ∑' i, E.cost {m | m • x ∈ S i} := by
  classical
  let T (s : Finset ι) := ⋂ i ∈ s, S i
  have tc s : E.Compact (T s) := xs.iInter fun _ => xs.iInter fun _ => h _
  have td : Directed (· ⊇ ·) T := by
    apply Antitone.directed_ge
    exact fun s t hs _ k => mem_iInter₂.mpr fun _ hi => mem_iInter₂.mp k _ (hs hi)
  calc
    _ ≤ E.cost {m | m • x ∈ ⋂ s, T s} :=
      E.valid.anti (fun _ k i =>
        mem_iInter₂.mp (mem_iInter.mp k {i}) i (by simp))
    _ ≤ _ := by
      rw [← E.h_orbit,xs.h_iInter td tc, ENNReal.tsum_eq_iSup_sum]
      refine iSup_mono fun s => ?_
      rw [E.h_orbit]
      induction s using Finset.induction_on with
      | empty => exact E.payFree (by simp [T])
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        refine E.payBoth le_rfl ih fun _ hi' hs => ?_
        exact mem_iInter₂.mpr fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact hi'
          · exact mem_iInter₂.mp hs j hj

namespace ACloud

variable {E : Point} {ι : Type} [Countable ι] {Y : ι → Type}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
  (B : ∀ i, ACloud E (Y i))

theorem pi_fee (x : ∀ i, Y i) (r) :
    (pi B).fee x r ≤ ∑' i, (B i).fee (x i) r :=
  (pi B).stone.cost_all (fun i => (fun x : ∀ i, Y i => x i) ⁻¹' (B i).ball r)
    (fun i => (pi B).stone.preimage (B i).stone (fun _ _ => rfl) ((B i).compact r)) x

theorem pi_tame_tail (x : ∀ i, Y i) (h : ∀ i, x i ∈ (B i).tame) {r}
    (c : ι → ℝ≥0∞) (fin : ∑' i, c i ≠ ∞)
    (tail : ∀ᶠ i in cofinite, (B i).fee (x i) r ≤ c i) :
    x ∈ (pi B).tame := by
  classical
  intro d hd
  have big : ∀ᶠ s : Finset ι in atTop, ∀ i ∉ s, (B i).fee (x i) r ≤ c i := by
    have e : Set.Finite {i | ¬ (B i).fee (x i) r ≤ c i} := tail
    filter_upwards [eventually_ge_atTop e.toFinset] with s hs i hi
    by_contra n
    exact hi (hs (e.mem_toFinset.mpr n))
  obtain ⟨s,b,f⟩ := (big.and
    ((ENNReal.tendsto_tsum_compl_atTop_zero fin).eventually
      (gt_mem_nhds (ENNReal.half_pos hd.ne')))).exists
  have v : E.cost {m | ∀ i : {i // i ∉ s}, m • x i ∈ (B i).ball r} ≤ d/2 :=
    (pi_fee (fun i : {i // i ∉ s} => B i) (fun i => x i) r).trans <|
      (ENNReal.tsum_le_tsum (fun i => b _ i.property)).trans f.le
  obtain ⟨t,k⟩ := pi_few B s x (fun _ _ => h _) _ (ENNReal.half_pos hd.ne')
  refine ⟨max r t,(E.payBoth v k ?_).trans (ENNReal.add_halves _).le⟩
  intro m hv hk i
  by_cases hi : i ∈ s
  · exact (B i).mono (le_max_right ..) (hk i hi)
  · exact (B i).mono (le_max_left ..) (hv ⟨i,hi⟩)

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
