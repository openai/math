module
public import OAI.NumberTheory.Beal.ProbeCalculus.Partition
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeDisplacement
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeRestriction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Probe
open MeasureTheory Topology

private theorem separator_point (h : I.Split J K) (p q M ε : ℝ) (hε : 0 < ε) :
    ∃ a, (∀ r ∈ J, temp r a ≤ 0) ∧
      K.width (fun r => max (q - (p + temp r a)) 0) * M ≤ ε := by
  let a (n : ℕ) : Plane := (n : ℝ) • !₂[1,-K.lo]
  have ht n r : temp r (a n) = n * (r-K.lo) := by
    unfold a
    rw [temp_smul]
    simp [temp, sub_eq_add_neg]
  let f n r := max (q - (p + temp r (a n))) 0
  have hd : Tendsto (fun n => K.width (f n)) atTop (𝓝 0) := by
    unfold Sector.width
    rw [← integral_zero (G := ℝ) (μ := slopeVol.restrict K)]
    refine tendsto_integral_of_dominated_convergence (fun _ => max (q-p) 0)
      (fun n => (show Continuous (f n) by unfold f; fun_prop).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem K.measurableSet] with r hr
      unfold f
      rw [Real.norm_of_nonneg (le_max_right ..), ht]
      have hb : 0 ≤ (n:ℝ) * (r-K.lo) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr.1)
      exact max_le_max (by linarith) le_rfl
    · have he : ∀ᵐ r ∂slopeVol, r ≠ K.lo := by simp [ae_iff]
      filter_upwards [ae_restrict_mem K.measurableSet, ae_restrict_of_ae he] with r hr ne
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
        (sub_pos.mpr (lt_of_le_of_ne hr.1 ne.symm))).eventually (eventually_ge_atTop (q-p))]
        with n hn
      unfold f
      rw [ht, max_eq_right (by linarith)]
  obtain ⟨n,hn⟩ := ((hd.mul_const M).eventually
    (ge_mem_nhds (by simpa using hε))).exists
  refine ⟨a n, fun r hr => ?_,hn⟩
  rw [ht]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.mpr (hr.2.trans h.2.1.le))

variable [Costs]
variable {P Q : Probe L I X}

/-- A translation making a probe lower (on J) while nearly dominating
any other prescribed probe (on K). Choose it pointwise so that even
bounds of unbounded temperature and group size work. -/
theorem separator (P Q : Probe L I X) (h : I.Split J K) (ε : ℝ) (hε : 0 < ε) :
    ∃ s, ((P.res J).shiftSeq s ≤ P.res J) ∧
      (Q.res K).defect ((P.res K).shiftSeq s) ≤ Asymptotic.const u ε := by
  obtain ⟨p,hp⟩ := (P.res K).exists_tapSeq_le
  obtain ⟨q,hq⟩ := (Q.res K).exists_le_tapSeq
  choose s hs hd using fun i =>
    separator_point h (p i) (q i) (Real.log (Nat.card (X i))) ε hε
  refine ⟨s, ?_, (defect_mono hq (shiftSeq_le_shiftSeq_iff.mpr hp)).trans ?_⟩
  · apply le_trans _ (shiftSeq_zero _).le
    exact shiftSeq_mono _ (.of_forall fun i r hr => by simpa using hs i r hr)
  · rw [shiftSeq_tapSeq, defect_tapSeq, ← Asymptotic.mk_const]
    exact Asymptotic.monotone_mk fun i => by simpa using hd i

/-- Two stages of reading pay the original cost. Here P ≤ Q. -/
theorem defect_two_stage (hle : P ≤ Q) (s : ι → Plane) :
    Q.defect P = Q.defect (P.shiftSeq s ⊔ P) +
      (Q.shiftSeq s).defect (Q ⊔ P.shiftSeq s) := by
  have h : (Q.shiftSeq s).defect Q = (P.shiftSeq s).defect P :=
    le_antisymm (displacement_le ..) (displacement_le ..)
  rw [defect_of_ge hle]
  unfold defect at *
  rw [sup_left_comm Q, sup_eq_left.mpr hle, sup_left_comm (Q.shiftSeq s),
    sup_eq_left.mpr (shiftSeq_le_shiftSeq_iff.mpr hle),
    sup_comm (P.shiftSeq s) Q, sup_comm Q (Q.shiftSeq s)]
  linear_combination (norm := abel) -h

/-- Use the separator to charge the J-cost and K-cost to successive stages. -/
theorem add_defect_le (hle : P ≤ Q) (h : I.Split J K) :
    (Q.res J).defect (P.res J) + (Q.res K).defect (P.res K) ≤ Q.defect P := by
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  obtain ⟨s,hj,hk⟩ := separator P Q h ε hε
  rw [defect_two_stage hle s, add_assoc]
  refine add_le_add ?_ ?_
  · simpa only [res_sup _ _ h.left_le, res_shiftSeq _ _ h.left_le, sup_eq_right.mpr hj]
      using defect_res_le Q (P.shiftSeq s ⊔ P) h.left_le
  · refine le_trans ?_ (add_le_add (defect_res_le _ _ h.right_le) hk)
    rw [← defect_shiftSeq (Q.res K) (P.res K) s, res_sup _ _ h.right_le,
      res_shiftSeq _ _ h.right_le, res_shiftSeq _ _ h.right_le]
    apply le_trans (defect_triangle _ (Q.res K ⊔ (P.res K).shiftSeq s) _)
    rw [defect_of_ge le_sup_right]
    exact le_rfl

theorem len_split (P : Probe L I X) (h : I.Split J K) :
    P.len = (P.res J).len + (P.res K).len := by
  -- The putative discrepancy is monotone, and vanishes on all taps.
  let d (Q : Probe L I X) := Q.len - ((Q.res J).len + (Q.res K).len)
  have hm : Monotone d := by
    intro P Q hle
    unfold d
    have hadd := add_defect_le hle h
    rw [defect_of_ge hle, defect_of_ge (res_mono h.left_le hle),
      defect_of_ge (res_mono h.right_le hle)] at hadd
    linear_combination (norm := (abel_nf; exact le_rfl)) hadd
  have hz s : d (tapSeq s) = 0 := by
    unfold d
    rw [sub_eq_zero, res_tapSeq _ h.left_le, res_tapSeq _ h.right_le]
    simp only [len_tapSeq, ← Asymptotic.mk_add, h.dot, add_mul]
  obtain ⟨s,hs⟩ := P.exists_tapSeq_le
  obtain ⟨t,ht⟩ := P.exists_le_tapSeq
  exact sub_eq_zero.mp <| le_antisymm ((hm ht).trans (hz _).le) ((hz _).ge.trans (hm hs))

theorem len_bisect (P : Probe L I X) (h : I.Bisect J K) :
    P.len = (P.res J).len + (P.res K).len :=
  h.elim (len_split _) fun s => (len_split P s).trans (add_comm ..)

theorem len_partition (P : Probe L I X) {p : Finset Sector} (h : I.Partition p) :
    P.len = ∑ J ∈ p, (P.res J).len := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  exact (h.sum (fun I => (mk I P).len)
    (fun _ _ _ s => by rw [len_split _ s, ← mk_res _ s.left_le, ← mk_res _ s.right_le])).trans
      (Finset.sum_congr rfl fun _ hj => by rw [← mk_res _ (h.le hj)])

theorem defect_partition (P Q : Probe L I X) {p : Finset Sector} (h : I.Partition p) :
    P.defect Q = ∑ J ∈ p, (P.res J).defect (Q.res J) := by
  rw [defect, len_partition _ h, len_partition Q h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ hj => ?_
  rw [res_sup _ _ (h.le hj)]
  rfl

theorem le_partition {p : Finset Sector} (h : I.Partition p) :
    P ≤ Q ↔ ∀ J ∈ p, P.res J ≤ Q.res J := by
  simp only [← defect_eq_zero]
  rw [defect_partition _ _ h]
  exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => defect_nonneg _ _)

theorem le_bisect (h : I.Bisect J K) :
    P ≤ Q ↔ P.res J ≤ Q.res J ∧ P.res K ≤ Q.res K := by
  rw [le_partition h.pair]
  simp

theorem le_split (h : I.Split J K) :
    P ≤ Q ↔ P.res J ≤ Q.res J ∧ P.res K ≤ Q.res K :=
  le_bisect h.bisect

/-- If identical outside J, the defect is all in J. -/
theorem defect_local (h : J ≤ I) (hout : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P.defect Q = (P.res J).defect (Q.res J) := by
  induction h using Sector.subsector_induction with
  | self => simp
  | @split I I' K s h _ ih =>
    rw [defect_partition _ _ s.pair, Finset.sum_pair s.apart.ne,
      defect_eq_zero.mpr (hout K s.right_le (s.apart.mono h le_rfl)), add_zero, ih,
      res_res _ s.left_le h, res_res _ s.left_le h]
    intro U hu ha
    rw [res_res _ s.left_le hu, res_res _ s.left_le hu]
    exact hout U (hu.trans s.left_le) ha

/-- Test on a subsector and its exterior. -/
theorem le_of_res (h : J ≤ I) (h₁ : P.res J ≤ Q.res J)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K ≤ Q.res K) :
    P ≤ Q := by
  rwa [← defect_eq_zero, defect_local h h₂, defect_eq_zero]

theorem eq_of_res (h : J ≤ I) (h₁ : P.res J = Q.res J)
    (h₂ : ∀ K ≤ I, J.Apart K → P.res K = Q.res K) :
    P = Q :=
  le_antisymm
    (le_of_res h h₁.le (fun K k a => (h₂ K k a).le))
    (le_of_res h h₁.ge (fun K k a => (h₂ K k a).ge))

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
