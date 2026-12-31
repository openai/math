module

public import OAI.NumberTheory.Langlands.AG.ECy.Top

/-! # Top étale cycles: pushforward and decomposition -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.ECy

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
variable [ChartDimAPI k] [ECyAPI k]
variable {X Y : Space k} {n : ℤ} {f : Y ⟶ X}

section
variable (hx : Charted X) (hy : Charted Y)
include hx hy

omit [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k] in
lemma exists_finset_fiber (hyd : DimLE Y n) (f : Y ⟶ X) (x : X.Pt) (hx' : HasDim x n) :
    ∃ s : Finset Y.Pt, ∀ y, y ∈ s ↔ ptMap f y = x := by
  have h : Set.Finite {y | ptMap f y = x} :=
    (hy.finite_hasDim hyd).subset fun y (e : ptMap f y = x) =>
      hy.lift_hasDim hx f hyd y (e.symm ▸ hx')
  exact ⟨h.toFinset, fun _ => h.mem_toFinset⟩

variable (hf : PQPProper f) (hd : DimLE X n) (hyd : DimLE Y n)
include hf hd hyd

/-- Push is given by a sum with **strictly positive** weights on the fiber. -/
lemma coeff_push (x : X.Pt) (hx' : HasDim x n)
    (s : Finset Y.Pt) (hs : ∀ y, y ∈ s ↔ ptMap f y = x) :
    ∃ r : Y.Pt → ℚ, (∀ y ∈ s, 0 < r y) ∧ ∀ z : ECy Y n,
      coeff x (push f z) = ∑ y ∈ s, r y * coeff y z := by
  classical
  obtain ⟨U, u, hu, sur⟩ := hx.atlas
  obtain ⟨p, rfl⟩ := sur x
  have hp := (hu.hasDim hx p).mp hx'
  let V := pb f u
  let v : V ⟶ Y := pb.fst ..
  let g : V ⟶ U := pb.snd ..
  have sq : IsPullback v g f u := pb.isPullback ..
  have hv := hu.base hf.rep sq
  have hud := hu.dimLE hx hd
  have hvd := hv.dimLE hy hyd
  obtain ⟨t, ht⟩ := exists_finset_fiber hu.charted hv.charted hvd g p hp
  have htd (q) (hq : q ∈ t) : HasDim q n :=
    hv.charted.lift_hasDim hu.charted g hvd q (by rwa [(ht q).mp hq])
  obtain ⟨a, ha, h₁⟩ := coeff_eval hx hd hu p hp
  obtain ⟨b, hb, h₂⟩ := topCoeff_push hv.domain hu.domain hvd hud (hf.base sq) p hp t ht
  choose! c hc h₃ using coeff_eval hy hyd hv
  have htv : ∀ q ∈ t, ptMap v q ∈ s := by
    intro q hq
    rw [hs, sq.pt_comm, (ht q).mp hq]
  refine ⟨fun y => ∑ q ∈ t with ptMap v q = y, a⁻¹ * (b q * c q), ?_, ?_⟩
  · intro y hy'
    apply Finset.sum_pos
    · intro q hq
      have hq := (Finset.mem_filter.mp hq).1
      exact mul_pos (inv_pos.mpr ha) (mul_pos (hb q hq) (hc q (htd q hq)))
    · obtain ⟨q, e₁, e₂⟩ := sq.exists_pt y p ((hs y).mp hy')
      exact ⟨q, Finset.mem_filter.mpr ⟨(ht q).mpr e₂, e₁⟩⟩
  · intro z
    calc
      _ = a⁻¹ * topCoeff _ p (eval u (push f z)) := by rw [h₁, inv_mul_cancel_left₀ ha.ne']
      _ = _ := by
        rw [eval_push hf hu sq, h₂ _ (eval_grade ..), Finset.mul_sum,
          ← Finset.sum_fiberwise_of_maps_to htv]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        obtain ⟨hq₁, rfl⟩ := Finset.mem_filter.mp hq
        rw [h₃ q (htd q hq₁)]
        simp only [mul_assoc]

lemma Effective.push {z : ECy Y n} (hz : Effective z) : Effective (push f z) := by
  intro x hx'
  obtain ⟨s, hs⟩ := exists_finset_fiber hx hy hyd f x hx'
  obtain ⟨r, hr, h⟩ := coeff_push hx hy hf hd hyd x hx' s hs
  rw [h]
  refine Finset.sum_nonneg fun y hy' => mul_nonneg (hr y hy').le (hz _ ?_)
  exact hy.lift_hasDim hx f hyd y (by rwa [(hs y).mp hy'])

lemma Positive.push (hsur : Hits f n) {z : ECy Y n} (hz : Positive z) :
    Positive (push f z) := by
  intro x hx'
  obtain ⟨s, hs⟩ := exists_finset_fiber hx hy hyd f x hx'
  obtain ⟨r, hr, h⟩ := coeff_push hx hy hf hd hyd x hx' s hs
  rw [h]
  apply Finset.sum_pos
  · intro y hy'
    refine mul_pos (hr y hy') (hz _ ?_)
    exact hy.lift_hasDim hx f hyd y (by rwa [(hs y).mp hy'])
  · obtain ⟨y, e⟩ := hsur hx'
    exact ⟨y, (hs y).mpr e⟩

lemma coeff_push_of_notMem {x : X.Pt} (hx' : HasDim x n)
    (h : x ∉ Set.range (ptMap f)) (z : ECy Y n) : coeff x (push f z) = 0 := by
  obtain ⟨_, _, e⟩ := coeff_push hx hy hf hd hyd x hx' ∅
    (fun y => by simpa using show ptMap f y ≠ x from fun e => h ⟨y, e⟩)
  rw [e, Finset.sum_empty]

end

section Closed

variable (hx : Charted X) (hy : Charted Y) (hf : ClosedImm f) (hd : DimLE X n)

include hx hy hf hd

lemma coeff_push_closed (y : Y.Pt) (hy' : HasDim y n) :
    ∃ r : ℚ, 0 < r ∧ ∀ z : ECy Y n, coeff (ptMap f y) (push f z) = r * coeff y z := by
  classical
  have hi := ChartDimAPI.closed_immersion hf
  have hyd := hy.dimLE_immersion hx hi hd
  have hx' := (hy.hasDim_immersion hx hi y).mpr hy'
  obtain ⟨r, hr, h⟩ := coeff_push hx hy (.of_closedImm hy hx hf) hd hyd _ hx' {y}
    (by simp [ (ChartDimAPI.injective_pt hi).eq_iff])
  exact ⟨r y, hr _ (Finset.mem_singleton_self _), by simpa using h⟩

lemma push_inj_on_range {z z' : ECy Y n}
    (h : ∀ x ∈ Set.range (ptMap f), HasDim x n →
      coeff x (push f z) = coeff x (push f z')) : z = z' := by
  have hi := ChartDimAPI.closed_immersion hf
  refine ext_coeff hy (hy.dimLE_immersion hx hi hd) fun y hy' => ?_
  obtain ⟨r, hr, e⟩ := coeff_push_closed hx hy hf hd y hy'
  apply mul_left_cancel₀ hr.ne'
  rw [← e, ← e]
  exact h _ ⟨y, rfl⟩ ((hy.hasDim_immersion hx hi _).mpr hy')

lemma push_injective : Function.Injective (push f (n := n)) :=
  fun _ _ e => push_inj_on_range hx hy hf hd (by rw [e]; intros; rfl)

/-- Part supported on a closed immersion.
Zero contribution from lower-dimensional components of the source. -/
noncomputable def part (g : Y ⟶ X) : ECy X n →ₗ[ℚ] ECy Y n :=
  byGraph fun z w =>
    ∀ x ∈ Set.range (ptMap g), HasDim x n → coeff x (push g w) = coeff x z

lemma push_part (z : ECy X n) :
    ∀ x ∈ Set.range (ptMap f), HasDim x n →
      coeff x (push f (part f z)) = coeff x z := by
  unfold part
  refine byGraph_spec (fun z (w : ECy Y n) => ∀ x ∈ Set.range (ptMap f),
    HasDim x n → coeff x (push f w) = coeff x z) ?_ ?_ ?_ z
  · intro z
    choose! r hr h using coeff_push_closed hx hy hf hd
    have hi := ChartDimAPI.closed_immersion hf
    obtain ⟨w, hw⟩ := exists_coeff hy (hy.dimLE_immersion hx hi hd)
      (fun y => coeff (ptMap f y) z / r y)
    have a : ∀ x ∈ Set.range (ptMap f), HasDim x n → coeff x (push f w) = coeff x z := by
      rintro x ⟨y, rfl⟩ hx'
      have hy' := (hy.hasDim_immersion hx hi y).mp hx'
      rw [h y hy', hw y hy', mul_div_cancel₀ _ (hr y hy').ne']
    exact ⟨w, a, fun _ b => push_inj_on_range hx hy hf hd
      (fun x hx' hh => (b x hx' hh).trans (a x hx' hh).symm)⟩
  · intro _ _ _ _ a b x hx' hh
    rw [map_add, map_add, map_add, a x hx' hh, b x hx' hh]
  · intro _ _ a _ x hx' hh
    rw [map_smul, map_smul, map_smul, a x hx' hh]

lemma part_push (w : ECy Y n) : part f (push f w) = w :=
  push_inj_on_range hx hy hf hd (push_part hx hy hf hd _)

lemma push_part_of_support {z : ECy X n}
    (hz : ∀ x ∉ Set.range (ptMap f), HasDim x n → coeff x z = 0) :
    push f (part f z) = z := by
  have hi := ChartDimAPI.closed_immersion hf
  refine ext_coeff hx hd fun x hx' => ?_
  by_cases h : x ∈ Set.range (ptMap f)
  · exact push_part hx hy hf hd z x h hx'
  · rw [hz x h hx']
    exact coeff_push_of_notMem hx hy (.of_closedImm hy hx hf) hd
      (hy.dimLE_immersion hx hi hd) hx' h _

lemma Effective.part {z : ECy X n} (hz : Effective z) : Effective (part f z) := by
  intro y hy'
  obtain ⟨r, hr, e⟩ := coeff_push_closed hx hy hf hd y hy'
  have hx' := (hy.hasDim_immersion hx (ChartDimAPI.closed_immersion hf) _).mpr hy'
  rw [← mul_nonneg_iff_of_pos_left hr, ← e, push_part hx hy hf hd z _ ⟨y, rfl⟩ hx']
  exact hz _ hx'

lemma Positive.part {z : ECy X n} (hz : Positive z) : Positive (part f z) := by
  intro y hy'
  obtain ⟨r, hr, e⟩ := coeff_push_closed hx hy hf hd y hy'
  have hx' := (hy.hasDim_immersion hx (ChartDimAPI.closed_immersion hf) _).mpr hy'
  rw [← mul_pos_iff_of_pos_left hr, ← e, push_part hx hy hf hd z _ ⟨y, rfl⟩ hx']
  exact hz _ hx'

end Closed

/-- Unique decomposition over a finite closed cover partitioning top components. -/
lemma sum_push_iff (hx : Charted X) (hd : DimLE X n)
    {ι : Type*} (s : Finset ι) {Y : ι → Space k} (hy : ∀ i ∈ s, Charted (Y i))
    {f : ∀ i, Y i ⟶ X} (hf : ∀ i ∈ s, ClosedImm (f i))
    (hp : ∀ x, HasDim x n → ∃! i, i ∈ s ∧ x ∈ Set.range (ptMap (f i)))
    (w : ∀ i, ECy (Y i) n) (z : ECy X n) :
    (∑ i ∈ s, push (f i) (w i)) = z ↔ ∀ i ∈ s, w i = part (f i) z := by
  have step (x) (hx' : HasDim x n) (i) (hi : i ∈ s)
      (he : x ∈ Set.range (ptMap (f i))) :
      coeff x (∑ i ∈ s, push (f i) (w i)) = coeff x (push (f i) (w i)) := by
    rw [map_sum]
    refine Finset.sum_eq_single_of_mem i hi fun j hj h => ?_
    exact coeff_push_of_notMem hx (hy j hj) (.of_closedImm (hy j hj) hx (hf j hj)) hd
      ((hy j hj).dimLE_immersion hx (ChartDimAPI.closed_immersion (hf j hj)) hd) hx'
      (fun hj' => h ((hp x hx').unique ⟨hj, hj'⟩ ⟨hi, he⟩)) _
  constructor
  · intro e i hi
    refine push_inj_on_range hx (hy i hi) (hf i hi) hd (fun x he hx' => ?_)
    rw [← step x hx' i hi he, e, push_part hx (hy i hi) (hf i hi) hd z x he hx']
  · intro h
    refine ext_coeff hx hd (fun x hx' => ?_)
    obtain ⟨i, ⟨hi, he⟩, -⟩ := hp x hx'
    rw [step x hx' i hi he, h i hi, push_part hx (hy i hi) (hf i hi) hd z x he hx']

end OAI.NumberTheory.Langlands.AG.ECy
