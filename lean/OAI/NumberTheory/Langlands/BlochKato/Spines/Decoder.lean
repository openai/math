module

public import OAI.NumberTheory.Langlands.JPartition.Partition
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Panel

/-!
# Two consecutive contacts detect Frobenius

Given disjoint compacta L,R in the label group, a Jordan partition fine enough
can distinguish L/R for vertical Frobenius using a *pair* of relative pitches.
The number of pieces is fixed before we prescribe the accuracy of outer
neighborhoods.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open MeasureTheory.Langlands

open Set _root_.MeasureTheory TimeGroup Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

set_option backward.isDefEq.respectTransparency.types false in
/-- Label partition with decoder. -/
structure Decoder (L R : Set G) extends JPartition (haarProb G) univ where
  /-- Marked pairs predict membership in L. -/
  mark : Set (ι × ι)
  left {i j} {x y} : x ∈ cell i → y ∈ cell j → x⁻¹ * y ∈ L → (i,j) ∈ mark
  right {i j} {x y} : x ∈ cell i → y ∈ cell j → x⁻¹ * y ∈ R → (i,j) ∉ mark

namespace Decoder

open Analysis.Langlands Probability.Langlands

variable {L R : Set G}

theorem exists_decoder [T2Space G] (hl : IsCompact L) (hr : IsCompact R)
    (hd : Disjoint L R) : Nonempty (Decoder L R) := by
  let f (x : G × (G × G)) := x.2.1 * x.1 * x.2.2
  have hsub : L ×ˢ {(1,1)} ⊆ f ⁻¹' Rᶜ := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    change u = (1,1) at hu
    subst u
    have : x ∉ R := disjoint_left.mp hd hx
    simpa [f] using this
  have hf : IsOpen (f ⁻¹' Rᶜ) := hr.isClosed.isOpen_compl.preimage (by unfold f; fun_prop)
  obtain ⟨X,Y,_,hy,hx,hy1,hXY⟩ := generalized_tube_lemma hl isCompact_singleton hf hsub
  obtain ⟨U,hu,V,hv,huv⟩ := mem_nhds_prod_iff.mp (hy.mem_nhds (hy1 rfl))
  let P (s : Set G) := ∀ ⦃a b⦄, a ∈ s → b ∈ s → a⁻¹ * b ∈ U ∩ V
  obtain ⟨D,hD⟩ := JPartition.exists_mesh (μ := haarProb G) .univ P (by
    intro a _
    have hc : Continuous (fun y : G × G => y.1⁻¹ * y.2) := by fun_prop
    obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp ((hc.tendsto (a,a))
      (show U ∩ V ∈ _ by simpa using Filter.inter_mem hu hv))
    exact ⟨s ∩ t, Filter.inter_mem hs ht, fun _ hw _ _ h₁ h₂ =>
      h (mk_mem_prod (hw h₁).1 (hw h₂).2)⟩)
  refine ⟨⟨D, {p | ∃ x ∈ D.cell p.1, ∃ y ∈ D.cell p.2, x⁻¹ * y ∈ L}, ?_, ?_⟩⟩
  · exact fun h k hx => ⟨_,h,_,k,hx⟩
  · rintro i j a b ha hb hab ⟨x,hx',y,hy',hxy⟩
    have hY : (a⁻¹ * x, y⁻¹ * b) ∈ Y := huv
      ⟨(hD i (subset_closure ha) (subset_closure hx')).1,
        (hD j (subset_closure hy') (subset_closure hb)).2⟩
    have : a⁻¹ * x * (x⁻¹ * y) * (y⁻¹ * b) ∉ R :=
      hXY (mk_mem_prod (hx hxy) hY)
    exact this (by simpa [mul_assoc] using hab)

variable (D : Decoder L R)

theorem sum_area : ∑ i, (haarProb G).real (D.cell i) = 1 := by
  rw [← measureReal_iUnion_fintype D.disjoint_cell
    (fun i => (D.jordanSet_cell i).measurableSet), D.iUnion_cell]
  simp

theorem outer [T2Space G] (i : D.ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ JordanSet (haarProb G) U ∧ D.cell i ⊆ U ∧
      (haarProb G).real U ≤ (haarProb G).real (D.cell i) + ε := by
  obtain ⟨U,ho,hj,hsub,_,h⟩ := exists_isOpen_jordanSet_outer (μ := haarProb G)
    (D.jordanSet_cell i).isCompact_closure isOpen_univ (subset_univ _)
      (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨U,ho,hj, subset_closure.trans hsub, ?_⟩
  rw [measure_sdiff (hsub.trans subset_closure) isClosed_closure.measurableSet.nullMeasurableSet
    (measure_ne_top _ _), (D.jordanSet_cell i).measure_closure, hj.measure_closure] at h
  simpa [Measure.real, ENNReal.toReal_add, measure_ne_top, hε.le, add_comm] using
    ENNReal.toReal_mono (by finiteness) (tsub_le_iff_right.mp h.le)

theorem consecutive {p : Nat.Primes} (φ : G) (b : ℝ) (z : PhasePair G p) :
    ∃ (i j : D.ι) (n : ℤ),
      (phaseLeg φ n z).1.toAdd ∈ Ico b (b + logPrime p) ∧
      (phaseLeg φ n z).2 ∈ D.cell i ∧
      (phaseLeg φ (n+1) z).1.toAdd ∈ Ico (b + logPrime p) (b + logPrime p + logPrime p) ∧
      (phaseLeg φ (n+1) z).2 ∈ D.cell j ∧
      (phaseFrob φ z.2 ∈ L → (i,j) ∈ D.mark) ∧
      (phaseFrob φ z.2 ∈ R → (i,j) ∉ D.mark) := by
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico (logPrime_pos p)
    (z.1.val.1.toAdd - z.2.val.1.toAdd) b
  have ht : (phaseLeg φ n z).1.toAdd ∈ Ico b (b + logPrime p) := by
    simpa [phaseLeg_time, zsmul_eq_mul, sub_add_eq_add_sub] using hn
  have ht' : (phaseLeg φ (n+1) z).1.toAdd = (phaseLeg φ n z).1.toAdd + logPrime p := by
    simp only [phaseLeg_time, Int.cast_add, Int.cast_one, add_mul, one_mul]
    abel
  have h (g : G) : ∃ i, g ∈ D.cell i :=
    mem_iUnion.mp (D.iUnion_cell.symm ▸ mem_univ g)
  obtain ⟨i,hi⟩ := h (phaseLeg φ n z).2
  obtain ⟨j,hj⟩ := h (phaseLeg φ (n+1) z).2
  have eq : (phaseLeg φ n z).2⁻¹ * (phaseLeg φ (n+1) z).2 = phaseFrob φ z.2 := by
    simp [phaseLeg, phaseFrob, phaseStep, zpow_add, mul_assoc]
  refine ⟨i,j,n,ht,hi,?_,hj,fun hl => D.left hi hj (eq.symm ▸ hl),
    fun hr => D.right hi hj (eq.symm ▸ hr)⟩
  rwa [ht', mem_Ico, add_le_add_iff_right, add_lt_add_iff_right]


variable [T2Space G] {p : Nat.Primes} {φ : G} {a b : ℝ}

/-- Pair of arrays of profiles realizing the decoder by strict tests. -/
structure Arrays (p : Nat.Primes) (φ : G) (a b η : ℝ) where
  row : D.ι → Profile G
  col : D.ι → Profile G
  jordan_row (i) : (row i).Jordan
  jordan_col (i) : (col i).Jordan
  row_le : ∑ i, (row i).mass ≤ a * logPrime p + η
  col_le : ∑ i, (col i).mass ≤ a * logPrime p + η
  zone (x y : Phase G p) :
    ∃ i j, (phaseFrob φ y ∈ L → (i,j) ∈ D.mark) ∧
      (phaseFrob φ y ∈ R → (i,j) ∉ D.mark) ∧
      ∃ s ∈ 𝓝 x, ∃ t ∈ 𝓝 y, ∀ {K H}, K ⊆ s → H ⊆ t →
        IsCompact K → IsCompact H →
        ContactZone φ (row i) K H a b ∧ ContactZone φ (col j) K H a b

lemma arrays_exists {η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    Nonempty (Arrays D p φ a b η) := by
  let P := logPrime p
  have hp : 0 < P := logPrime_pos p
  let n : ℝ := Fintype.card D.ι
  let cost := fun δ => ((P + 2 * δ) * (1 + n * δ)) * (a + δ + δ)
  have c0 : cost 0 < a * P + η := by simp [cost, mul_comm P, hη]
  have ci : Continuous cost := by unfold cost; fun_prop
  obtain ⟨δ, hδ, cδ⟩ : ∃ δ, 0 < δ ∧ cost δ < a * P + η :=
    (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.and
      ((ci.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (gt_mem_nhds c0))).exists
  choose U ho hj hcell hu using fun i => D.outer i hδ
  let I := fun r => Ioo (r - δ) (r + P + δ)
  let V := fun (r : ℝ) i => (Multiplicative.toAdd ⁻¹' I r) ×ˢ U i
  have oV (r i) : IsOpen (V r i) :=
    (isOpen_Ioo.preimage (by fun_prop)).prod (ho _)
  have jV (r i) : JordanSet (kappa G) (V r i) :=
    jordanSet_toAdd_Ioo.time_prod (hj _)
  let f := fun r i => Profile.strip (jV r i).measurableSet
    (jV r i).isCompact_closure (a + δ + δ).toNNReal
  have mj (r i) : (f r i).Jordan := Profile.jordan_strip (jV r i) _
  have vol (r : ℝ) : volume.real (Multiplicative.toAdd ⁻¹' I r) = P + 2*δ := by
    change volume.real (I r) = _
    rw [measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have area (r i) : (kappa G).real (V r i) =
      (P + 2*δ) * (haarProb G).real (U i) := by
    rw [← vol r]
    simp [measureReal_def,V,kappa]
  have total : ∑ i, (haarProb G).real (U i) ≤ 1 + n*δ := by
    refine (Finset.sum_le_sum fun i _ => hu i).trans ?_
    rw [Finset.sum_add_distrib, D.sum_area, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have bound (r) : ∑ i, (f r i).mass ≤ a * P + η := by
    apply le_trans _ cδ.le
    simp_rw [f, Profile.mass_strip, Real.coe_toNNReal _ (by positivity :
      0 ≤ a + δ + δ), area]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    unfold cost
    gcongr
  obtain ⟨d, hd⟩ := (Real.tendsto_exp_atTop.eventually (Filter.eventually_ge_atTop (b/δ))).exists
  let r := d + δ
  have test {s} (hs : r ≤ s) (i z) (hz : z ∈ V s i) :
      a + b / Age.u z + δ ≤ f s i z := by
    have hz' : s - δ < z.1.toAdd := hz.1.1
    have hdz : d ≤ z.1.toAdd := (le_sub_iff_add_le.mpr hs).trans hz'.le
    have hle : b / Age.u z ≤ δ := by
      rw [div_le_iff₀ (Age.u_pos _), mul_comm, ← div_le_iff₀ hδ]
      exact hd.trans (Real.exp_le_exp.mpr hdz)
    rw [show f s i z = a + δ + δ by
      simp [f, hz, (show 0 ≤ a + δ + δ by positivity)]]
    gcongr
  refine ⟨⟨f r, f (r + P), mj _, mj _, bound _, bound _, ?_⟩⟩
  intro x y
  obtain ⟨i,j,k,h₁,h₂,h₃,h₄,hl,hr⟩ := D.consecutive φ r (x,y)
  have sub (s) : Ico s (s + P) ⊆ I s :=
    fun _ h => ⟨lt_of_lt_of_le (sub_lt_self _ hδ) h.1, h.2.trans (lt_add_of_pos_right _ hδ)⟩
  have hv : phaseLeg φ k (x,y) ∈ V r i := ⟨sub _ h₁, hcell _ h₂⟩
  have hw : phaseLeg φ (k+1) (x,y) ∈ V (r+P) j := ⟨sub _ h₃, hcell _ h₄⟩
  obtain ⟨u, hu', v, hv', w⟩ := mem_nhds_prod_iff.mp (Filter.inter_mem
    ((continuous_phaseLeg φ k).continuousAt.preimage_mem_nhds ((oV ..).mem_nhds hv))
    ((continuous_phaseLeg φ _).continuousAt.preimage_mem_nhds ((oV ..).mem_nhds hw)))
  exact ⟨i,j,hl,hr,u,hu',v,hv',fun hk hh ks kt =>
    ⟨⟨ks,kt,k,_,δ,oV _ _, hδ, fun z hz => (w ⟨hk hz.1, hh hz.2⟩).1, test le_rfl i⟩,
     ⟨ks,kt,k+1,_,δ,oV _ _, hδ, fun z hz => (w ⟨hk hz.1, hh hz.2⟩).2,
        test (le_add_of_nonneg_right hp.le) j⟩⟩⟩

end Decoder
end OAI.NumberTheory.Langlands.BlochKato.Spines
