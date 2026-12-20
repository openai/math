module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Stage
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Pasting
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Subdivision

/-!
# Grid subdivision for multiple pairs

Process one pair at a time; for processed pairs, use allocated labels
and depths, and pay horizontal cost minus vertical cost.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Stage
open OAI.NumberTheory.HeckeWeil.AR

variable {Λ L : Type*} [RankLat L] (S : Stage Λ L)

/-- Partially allocated, on processed pairs j. -/
structure Partial (U : ℕ → Finset Λ) (d : ℕ → ℝ) (s j : Finset ℕ) (P : Price)
    (r : Grant Λ) : Prop where
  valid : r.Valid S.B s
  alloc ⦃i⦄ : i ∈ j → r.g i ∈ U i ∧ r.y i = d i
  pay : ∀ x ∈ r.b.cell.closed, r.cost s x.1 ≤
    P.surplus x + 2 * Real.exp x.1 * ∑ i ∈ j, d i

variable {U : ℕ → Finset Λ} {d : ℕ → ℝ} {j : Finset ℕ}
  {i : ℕ} {t : Test} {r : Grant Λ} {Q : Price}

theorem Partial.allocated (hr : S.Partial U d t.s t.s t.price r) :
    Net.Allocated S.B t U d r := by
  refine ⟨hr.valid,fun _ hi => (hr.alloc hi).1, fun _ hi => (hr.alloc hi).2, ?_⟩
  intro x hx
  have p := hr.pay x hx
  rw [Grant.cost_eq, Finset.sum_congr rfl (fun _ hi => (hr.alloc hi).2)] at p
  linarith only [p]


variable [Infinite Λ] (ht : t.Valid S.B S.p.s) (bud : Net.Budget S.sh S.B S.p t U d)
include ht bud

theorem subdivide_one (hi : i ∈ t.s) (hq : Q.Valid S.B.band)
    (bound : ∀ x ∈ S.B.cell.closed, Q.surplus x + Real.exp x.1 * d i ≤ S.H i x.1 / 2) :
    S.span {i} (S.Partial U d {i} {i} Q) ≤ S.cone {i} Q := by
  have small (v : ℝ) (hv : v ∈ S.B.cc) : Real.exp v * d i ≤ S.H i v / 4 :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum bud.nonneg hi)
      (Real.exp_pos v).le).trans (bud.small _ hi v hv)
  rw [cone, Net.cone_singleton _ _ _ hq]
  refine (S.law.regular (ht.sub hi)).subdivide (S.law.single (ht.sub hi))
    le_rfl hq (s := U i) ?_ small ?_ ?_ ?_
  · intro v hv
    have h := mul_le_mul_of_nonneg_left (bud.cover _ hi v hv) (Real.exp_pos v).le
    rwa [mul_add, mul_div_cancel₀ _ (Real.exp_pos v).ne'] at h
  · intro x hx
    rw [Price.q, ← max_add_add_right]
    refine max_le (bound x hx) ?_
    rw [zero_add]
    exact (small _ hx.1).trans (by
      change S.H i x.1 / 4 ≤ S.H i x.1 / 2
      have hp : 0 < S.H i x.1 := S.law.cap_pos (ht.sub hi) _
      linarith)
  · exact le_top.trans S.hi.ge
  · intro g hg b hb z hz cost
    let q : Grant Λ := ⟨b,fun _ => g,d,fun _ => z⟩
    apply le_trans (b := S.rect {i} q) _ (Net.rect_frame.le)
    refine S.span_le ⟨⟨hb,fun i' hi' => ?_, fun _ _ => hz⟩, ?_, ?_⟩
    · obtain rfl := Finset.mem_singleton.mp hi'
      exact bud.nonneg _ hi
    · intro k hk
      obtain rfl := Finset.mem_singleton.mp hk
      exact ⟨hg,rfl⟩
    · rintro ⟨v,u⟩ hx
      rw [Grant.cost_singleton, Finset.sum_singleton]
      change Real.exp v * d i + z ≤ Q.surplus (v,u) + 2 * Real.exp v * d i
      have le : Q.surplus (v,b.h) ≤ Q.surplus (v,u) :=
        hq.anti (Band.cc_mono hb.1 hx.1) hx.2.2
      linarith only [le, cost v hx.1]

theorem subdivide_step (hi : i ∈ t.s) (hj : j ⊆ t.s) (hn : i ∉ j)
    (hr : S.Partial U d t.s j t.price r) :
    S.span t.s (S.Partial U d t.s (insert i j) t.price) ≤ S.rect t.s r := by
  let k := t.s.erase i
  have kt : k ⊆ t.s := Finset.erase_subset ..
  have it := Finset.singleton_subset_iff.mpr hi
  have jk : j ⊆ k := Finset.subset_erase.mpr ⟨hj,hn⟩
  have eq : k ∪ {i} = t.s := by simp [k, Finset.insert_erase hi]
  have hd : Disjoint k {i} := by simp [k]
  have vr := hr.valid.mono kt
  let Q := t.price.sub (fun v => r.cost k v - 2 * Real.exp v * ∑ p ∈ j, d p)
  have hq : Q.Valid S.B.band :=
    ht.price.sub ((r.continuous_cost k).sub (by fun_prop))
  have bound (x) (hx : x ∈ S.B.cell.closed) :
      Q.surplus x + Real.exp x.1 * d i ≤ S.H i x.1 / 2 := by
    have cost := vr.cost_subset jk x.1
    rw [Grant.cost_eq,
      Finset.sum_congr rfl (fun _ hi => (hr.alloc hi).2)] at cost
    have z := Finset.sum_nonneg (hr.valid.mono hj).z
    have le := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hi hj) (fun _ hp _ => bud.nonneg _ hp)
    rw [Finset.sum_insert hn] at le
    apply le_trans _ (bud.bound _ hi x hx)
    rw [Price.surplus_sub]
    linarith only [cost, z, mul_le_mul_of_nonneg_left le (Real.exp_pos x.1).le]
  have pay : Pays {i} Q r := by
    intro x hx
    have p := hr.pay x hx
    rw [← eq, Grant.cost_union hd] at p
    change r.cost {i} x.1 ≤ Q.surplus x
    rw [Price.surplus_sub]
    linarith only [p]
  have le := (S.subdivide_one ht bud hi hq bound).trans (S.cone_le (hr.valid.mono it) pay)
  apply le_trans _ ((congrArg (fun s => S.rect s r) eq).le)
  rw [S.rect_union]
  refine le_trans ?_ (sup_le_sup le_rfl le)
  refine (S.split_block (kt.trans ht.sub) vr).le_span S ?_
  intro v hv
  refine ⟨S.law.invariant_rect (kt.trans ht.sub) (it.trans ht.sub) hd.symm hv.valid,
    S.le_block_rect vr hv.valid hd ?_⟩
  rw [eq]
  intro w hw wr wv bv
  refine S.span_le ⟨hw, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with he | hj
    · have h := Finset.mem_singleton.mpr he
      rw [wv.g h,wv.y h]
      exact hv.alloc h
    · rw [wr.g (jk hj),wr.y (jk hj)]
      exact hr.alloc hj
  · intro x hx
    have p := hv.pay x (Cell.closed_mono (Box.le_cell.mpr bv) hx)
    rw [Price.surplus_sub, Finset.sum_singleton] at p
    rw [← eq, Grant.cost_union hd, wr.cost, wv.cost, Finset.sum_insert hn]
    linarith only [p]

public theorem subdivision :
    S.span t.s (Net.Allocated S.B t U d) ≤ S.n.cone S.B S.p t := by
  have aux (j : Finset ℕ) (hj : j ⊆ t.s) :
      S.span t.s (S.Partial U d t.s j t.price) ≤ S.n.cone S.B S.p t := by
    induction j using Finset.induction_on with
    | empty =>
      refine S.le_cone fun r hr hp => S.span_le ⟨hr,by simp,?_⟩
      intro x hx
      simpa using hp x hx
    | insert i j hn ih =>
      have jt := (Finset.subset_insert i j).trans hj
      exact le_trans (S.le_span (fun _ =>
        S.subdivide_step ht bud (hj (Finset.mem_insert_self ..)) jt hn)) (ih jt)
  exact le_trans (S.le_span (fun _ hr => S.span_le (Partial.allocated S hr))) (aux _ (by rfl))

end OAI.NumberTheory.BSD.RADCOM.Cones.Stage
