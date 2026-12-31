module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsARun
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Measure.Support

/-!
# Local transfer by coupling
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option autoImplicit false

/-!
## Fill

An extension principle for measure couplings: if every pair of
nonzero submarginals admits a nonzero partial coupling, there's a full
coupling.
-/

section

namespace Filling
open Set

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

lemma sup_measure {ι : Type} (m : ι → Measure α) (h : Directed (· ≤ ·) m) :
    ∃ ρ : Measure α, ∀ S, MeasurableSet S → ρ S = ⨆ i, m i S := by
  let o := ⨆ i, (m i).toOuterMeasure
  have e S : o S = ⨆ i, m i S := OuterMeasure.iSup_apply _ _
  have ho : ‹MeasurableSpace α› ≤ o.caratheodory := by
    intro S mS
    refine (o.isCaratheodory_iff).mpr fun T => ?_
    rw [e, e, e, ENNReal.iSup_add_iSup]
    · simp_rw [measure_inter_add_sdiff _ mS]
    · intro i j
      obtain ⟨k, hi, hj⟩ := h i j
      exact ⟨k, add_le_add (hi _) (hj _)⟩
  exact ⟨o.toMeasure ho, fun S mS => (toMeasure_apply _ _ mS).trans (e S)⟩

lemma sup_ae {ι : Type} [Nonempty ι] {m : ι → Measure α} {ρ : Measure α}
    [IsFiniteMeasure ρ] (le : ∀ i, m i ≤ ρ) (eq : ρ univ = ⨆ i, m i univ)
    {P : α → Prop} (hp : ∀ i, ∀ᵐ x ∂(m i), P x) :
    ∀ᵐ x ∂ρ, P x := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  apply (ENNReal.add_le_add_iff_right (measure_ne_top ρ univ)).mp
  rw [zero_add]
  nth_rw 1 [eq]
  rw [ENNReal.add_iSup]
  apply iSup_le
  intro i
  have : IsFiniteMeasure (m i) := isFiniteMeasure_of_le ρ (le i)
  rw [← Measure.sub_add_cancel_of_le (le i), Measure.add_apply, Measure.add_apply,
    ae_iff.mp (hp i), add_zero]
  exact add_le_add_left (measure_mono (subset_univ _)) _

def Partial (R : α × β → Prop) (μ : Measure α) (ν : Measure β)
    (ρ : Measure (α × β)) : Prop :=
  ρ.fst ≤ μ ∧ ρ.snd ≤ ν ∧ ∀ᵐ z ∂ρ, R z

variable {μ : Measure α} {ν : Measure β} {R : α × β → Prop}

lemma max [IsFiniteMeasure μ] (ν : Measure β) (R : α × β → Prop) :
    ∃ ρ, Maximal (Partial R μ ν) ρ := by
  have h0 : Partial R μ ν 0 := by simp [Partial]; exact ⟨bot_le, bot_le⟩
  refine (zorn_le_nonempty₀ {ρ | Partial R μ ν ρ} ?_ 0 h0).imp fun _ h => h.2
  intro c hc chain y hy
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have hd : Directed (· ≤ ·) (fun i : c => i.val) :=
    IsChain.directed (f := id) chain
  obtain ⟨ρ, e⟩ := sup_measure _ hd
  have hp (i : c) : Partial R μ ν i.val := hc i.property
  have le (i : c) : i.val ≤ ρ := Measure.le_iff.mpr fun S mS =>
    (le_iSup (fun i : c => i.val S) i).trans_eq (e S mS).symm
  have h₁ : ρ.fst ≤ μ := by
    refine Measure.le_iff.mpr fun S mS => ?_
    rw [Measure.fst_apply mS, e _ (measurable_fst mS)]
    exact iSup_le fun i => by rw [← Measure.fst_apply mS]; exact (hp i).1 S
  have h₂ : ρ.snd ≤ ν := by
    refine Measure.le_iff.mpr fun S mS => ?_
    rw [Measure.snd_apply mS, e _ (measurable_snd mS)]
    exact iSup_le fun i => by rw [← Measure.snd_apply mS]; exact (hp i).2.1 S
  have : IsFiniteMeasure ρ :=
    ⟨Measure.fst_univ.symm.trans_lt ((h₁ _).trans_lt (measure_lt_top ..))⟩
  exact ⟨ρ, ⟨h₁, h₂, sup_ae le (e _ MeasurableSet.univ) fun i => (hp i).2.2⟩, fun z hz => le ⟨z,hz⟩⟩

public theorem fill [IsFiniteMeasure μ] (e : μ univ = ν univ)
    (extend : ∀ (a : Measure α) (b : Measure β), a ≤ μ → b ≤ ν →
      a univ ≠ 0 → b univ ≠ 0 →
      ∃ δ : Measure (α × β), δ univ ≠ 0 ∧ δ.fst ≤ a ∧ δ.snd ≤ b ∧ ∀ᵐ z ∂δ, R z) :
    ∃ ρ : Measure (α × β), ρ.fst = μ ∧ ρ.snd = ν ∧ ∀ᵐ z ∂ρ, R z := by
  obtain ⟨ρ, ⟨h₁, h₂, hr⟩, maximal⟩ := max (μ := μ) ν R
  have fin : ρ univ ≠ ∞ :=
    (Measure.fst_univ.symm.trans_lt ((h₁ _).trans_lt (measure_lt_top ..))).ne
  have : IsFiniteMeasure ρ := ⟨fin.lt_top⟩
  suffices hm : ρ univ = μ univ from
    ⟨ρ, Measure.eq_of_le_of_measure_univ_eq h₁ (Measure.fst_univ.trans hm),
      Measure.eq_of_le_of_measure_univ_eq h₂ (Measure.snd_univ.trans (hm.trans e)), hr⟩
  have e₁ := Measure.sub_add_cancel_of_le h₁
  have e₂ := Measure.sub_add_cancel_of_le h₂
  by_contra hm
  have n₁ : (μ - ρ.fst) univ ≠ 0 := by
    intro h
    apply hm
    rw [← e₁, Measure.add_apply, h, zero_add, Measure.fst_univ]
  have n₂ : (ν - ρ.snd) univ ≠ 0 := by
    intro h
    apply hm
    rw [e, ← e₂, Measure.add_apply, h, zero_add, Measure.snd_univ]

  obtain ⟨δ, pos, d₁, d₂, hd⟩ := extend _ _ Measure.sub_le Measure.sub_le n₁ n₂
  have part : Partial R μ ν (δ + ρ) :=
    ⟨Measure.fst_add.trans_le ((add_le_add_left d₁ _).trans_eq e₁),
     Measure.snd_add.trans_le ((add_le_add_left d₂ _).trans_eq e₂),
     ae_add_measure_iff.mpr ⟨hd, hr⟩⟩
  have le := maximal part (le_add_of_nonneg_left bot_le) univ
  rw [Measure.add_apply] at le
  exact pos (nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right fin).mp (by simpa)))

end Filling

end

/-!
## Overlap

A positive submass absolutely continuous on paths may be shifted, at
deterministic integer times, to overlap any target submass.
-/

section

namespace Wiener
open WPath Set

lemma stop_limit (w : WPath) : Tendsto (fun n : ℕ => stop n w) atTop (𝓝 w) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K ck U hU
  obtain ⟨t, ht⟩ := ck.bddAbove
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
  intro s hs
  simp only [stop, ContinuousMap.coe_mk, min_eq_right ((ht hs).trans hn)]
  exact refl_mem_uniformity hU

lemma tail_trivial {A : Set WPath} (mA : MeasurableSet A)
    (inv : ∀ n : ℕ, shift n ⁻¹' A ⊆ A) (pos : 0 < W A) :
    W Aᶜ = 0 := by
  have inv' (n : ℕ) : W.restrict (shift n ⁻¹' A) = W.restrict A := by
    apply Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono (inv n) le_rfl)
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      ← Measure.map_apply (measurable_shift _) mA, isW.map_shift]
  have he (n : ℕ) :
      (W.restrict A).map (stop n) = (W A • W).map (stop n) := by
    rw [← inv' n, Measure.map_smul]
    case hf => exact (measurable_stop n).aemeasurable
    ext B mB
    rw [Measure.map_apply (measurable_stop _) mB,
      Measure.restrict_apply (measurable_stop _ mB), (fresh n).rect mB mA,
      Measure.smul_apply, Measure.map_apply (measurable_stop _) mB, smul_eq_mul, mul_comm]

  have : IsFiniteMeasure (W A • W) :=
    ⟨by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact measure_lt_top ..⟩
  have e := map_eq_limit measurable_id measurable_id
    (fun n : ℕ => measurable_stop n) (fun n : ℕ => measurable_stop n)
    (Eventually.of_forall stop_limit) (Eventually.of_forall stop_limit) he
  rw [Measure.map_id, Measure.map_id] at e
  have h : (W A • W) Aᶜ = 0 := by rw [← e, Measure.restrict_apply mA.compl]; simp
  rw [Measure.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left pos.ne'

lemma hit {B : Set WPath} (mB : MeasurableSet B) (pos : 0 < W B)
    {a : Measure WPath} (ac : a ≪ W) (nz : a univ ≠ 0) :
    ∃ n : ℕ, a.map (shift n) B ≠ 0 := by
  let A := ⋃ n : ℕ, shift n ⁻¹' B
  have mA : MeasurableSet A := MeasurableSet.iUnion fun n => measurable_shift n mB
  have posA : 0 < W A := by
    rw [← isW.map_shift ((0:ℕ):ℝ≥0),
      Measure.map_apply (measurable_shift _) mB] at pos
    exact pos.trans_le (measure_mono (subset_iUnion (fun n : ℕ => shift n ⁻¹' B) 0))
  have inv (n : ℕ) : shift n ⁻¹' A ⊆ A := by
    intro w hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp (show shift n w ∈ A from hw)
    apply mem_iUnion.mpr
    exact ⟨n+k, by rw [mem_preimage, Nat.cast_add, shift_add]; exact hk⟩
  by_contra! bad
  have nullA : a A = 0 := measure_iUnion_null fun n => by
    rw [← Measure.map_apply (measurable_shift _) mB, bad]
  apply nz
  rw [← measure_add_measure_compl mA, nullA, ac (tail_trivial mA inv posA), zero_add]

-- For each shift n, Hahn decomposition of target b vs cₙ • shifted a
-- gives a set Bₙ where b dominates and b(Bₙᶜ) ≤ cₙ. Choose cₙ with
-- sum < b(univ). Thus b and hence W give positive mass to the
-- intersection, so some shifted a charges the intersection.

lemma overlap {a b : Measure WPath} (ac : a ≪ W) (small : a univ ≤ 1)
    (nz : a univ ≠ 0) (ble : b ≤ W) (bn : b univ ≠ 0) :
    ∃ (n : ℕ) (B : Set WPath) (c : ℝ≥0), MeasurableSet B ∧
      0 < c ∧ c ≤ 1 ∧ a.map (shift n) B ≠ 0 ∧ c • (a.map (shift n)).restrict B ≤ b := by
  have : IsFiniteMeasure a := ⟨small.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure b := isFiniteMeasure_of_le W ble
  obtain ⟨c, pos, sum⟩ := ENNReal.exists_pos_sum_of_countable bn ℕ
  choose B hB using fun n : ℕ => exists_isHahnDecomposition (c n • a.map (shift n)) b
  let E := ⋂ n, B n
  have mE : MeasurableSet E := MeasurableSet.iInter fun n => (hB n).measurableSet
  have lt : b Eᶜ < b univ := by
    rw [show Eᶜ = ⋃ n, (B n)ᶜ from compl_iInter _]
    apply (measure_iUnion_le _).trans_lt
    refine (ENNReal.tsum_le_tsum ?_).trans_lt sum
    intro n
    have h := (hB n).ge_on_compl univ
    rw [Measure.restrict_apply_univ] at h
    refine h.trans ((Measure.restrict_le_self univ).trans ?_)
    rw [Measure.smul_apply, Measure.map_apply (measurable_shift _) MeasurableSet.univ,
      preimage_univ]
    exact mul_le_of_le_one_right zero_le small
  have ep : 0 < b E := by
    rw [← measure_add_measure_compl mE] at lt
    exact pos_iff_ne_zero.mpr (by intro h; rw [h, zero_add] at lt; exact (lt_irrefl _ lt))
  obtain ⟨n, hn⟩ := hit mE (ep.trans_le (ble E)) ac nz
  refine ⟨n, B n, c n, (hB n).measurableSet, pos n, ?_,
    fun z => hn (measure_mono_null (iInter_subset B n) z), ?_⟩
  · have hc : (c n : ℝ≥0∞) ≤ 1 :=
      (ENNReal.le_tsum n (f := fun k => (c k : ℝ≥0∞))).trans
        (sum.le.trans ((ble univ).trans measure_univ.le))
    exact_mod_cast hc
  · rw [← Measure.restrict_smul]
    exact (hB n).le_on.trans Measure.restrict_le_self

public lemma overlap_joint {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {ρ : Measure (X × WPath)} {b : Measure WPath} {R : X × WPath → Prop}
    (small : ρ univ ≤ 1) (nz : ρ univ ≠ 0) (ac : ρ.snd ≪ W)
    (ble : b ≤ W) (bn : b univ ≠ 0)
    (h : ∀ n : ℕ, ∀ᵐ z ∂ρ, R (z.1, shift n z.2)) :
    ∃ δ : Measure (X × WPath), δ univ ≠ 0 ∧ δ.fst ≤ ρ.fst ∧ δ.snd ≤ b ∧ ∀ᵐ z ∂δ, R z := by
  have : IsFiniteMeasure ρ := ⟨small.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨n, B, c, mB, cp, c1, nb, le⟩ :=
    overlap ac (by rwa [Measure.snd_univ]) (by rwa [Measure.snd_univ]) ble bn
  let f (z : X × WPath) := (z.1, shift n z.2)
  have mf : Measurable f := measurable_fst.prodMk ((measurable_shift _).comp measurable_snd)
  have fst : (ρ.map f).fst = ρ.fst := Measure.map_map measurable_fst mf
  have snd : (ρ.map f).snd = ρ.snd.map (shift n) :=
    (Measure.map_map measurable_snd mf).trans
      (Measure.map_map (measurable_shift n) measurable_snd).symm
  let δ := c • (ρ.map f).restrict (Prod.snd ⁻¹' B)
  have upper : δ ≤ ρ.map f := by
    refine le_trans ?_ (Measure.restrict_le_self (s := Prod.snd ⁻¹' B))
    intro S
    unfold δ
    rw [Measure.smul_apply]
    exact mul_le_of_le_one_left zero_le (by exact_mod_cast c1 : (c:ℝ≥0∞) ≤ 1)
  have eq : δ.snd = c • (ρ.snd.map (shift n)).restrict B := by
    rw [← snd]
    unfold δ Measure.snd
    rw [Measure.map_smul (hf := measurable_snd.aemeasurable),
      Measure.restrict_map measurable_snd mB]
  refine ⟨δ, ?_, (Measure.fst_mono upper).trans_eq fst, eq.trans_le le, ?_⟩
  · rw [← Measure.snd_univ, eq, Measure.smul_apply, Measure.restrict_apply_univ]
    exact mul_ne_zero (by exact_mod_cast cp.ne' : (c:ℝ≥0∞) ≠ 0) nb
  · exact (ae_forward mf (p := R) (h n)).filter_mono (ae_mono upper)

end Wiener
end

/-!
## Transfer

Transfer from the reference coupling to locally AC data. Absolute
continuity suffices: by shifting the path after local reweighting we
can ultimately attain exactly the Wiener marginal.
-/

open Wiener Set

variable {X : Type} [MeasurableSpace X]

lemma pull {marg : Measure ℝ} {G : ℝ → WPath → Prop} (g : Coupling marg G)
    {a : Measure X} [IsFiniteMeasure a] {f : X → ℝ} (mf : Measurable f)
    (ac : a.map f ≪ marg) :
    ∃ ρ : Measure (X × WPath), ρ.fst = a ∧ ρ.snd ≪ W ∧ ∀ᵐ z ∂ρ, G (f z.1) z.2 := by
  obtain ⟨ν, rfl, hw, hg⟩ := g
  have : IsProbabilityMeasure ν := ⟨Measure.snd_univ.symm.trans hw.prob.measure_univ⟩
  let κ := ν.condKernel
  let ρ := a ⊗ₘ κ.comap f mf
  let pr (z : X × WPath) := (f z.1, z.2)
  have mp : Measurable pr := (mf.comp measurable_fst).prodMk measurable_snd
  have law : ρ.map pr = (a.map f) ⊗ₘ κ := by
    unfold ρ
    ext S mS
    rw [Measure.map_apply mp mS, Measure.compProd_apply (mp mS), Measure.compProd_apply mS,
      lintegral_map (Kernel.measurable_kernel_prodMk_left mS) mf]
    rfl
  have ac' : ρ.map pr ≪ ν :=
    law.symm ▸ (ν.disintegrate κ ▸ ac.compProd_left κ)
  refine ⟨ρ, Measure.fst_compProd .., ?_, ae_of_ae_map mp.aemeasurable
    (hg.filter_mono ac'.ae_le)⟩
  have := ac'.map measurable_snd
  rw [Measure.map_map measurable_snd mp, ← Measure.snd, hw.unique isW] at this
  exact this

lemma window {w : WPath} (hw : PathGood w) (t : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, |w n - WPath.shift t w n| ≤ |w t| + (n:ℝ)^(0.47:ℝ) := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.9)).eventually
    (eventually_ge_atTop (t:ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hw.modulus,
    tendsto_natCast_atTop_atTop.eventually grow] with n hm hn
  have h : |w (t+n) - w n| ≤ (n:ℝ)^(0.47:ℝ) := by
    rw [← WPath.val_coe, ← WPath.val_coe w (n:ℝ≥0), NNReal.coe_natCast]
    apply hm
    simpa
  change |w n - (w (t+n) - w t)| ≤ _
  rw [show w n - (w (t+n) - w t) = w t - (w (t+n) - w n) by ring]
  exact (abs_sub ..).trans (add_le_add_right h _)

lemma stable {d σ : ℝ} {u v : ℕ → ℝ} {w : WPath}
    (hu : ApproxPath d σ u w) (hw : PathGood w)
    (b : ∃ C, ∀ n, |v n - u n| ≤ C) (t : ℝ≥0) :
    ApproxPath d σ v (WPath.shift t w) := by
  obtain ⟨C,hC⟩ := b
  unfold ApproxPath at *
  let f (n : ℕ) := (v n - u n) + σ * (w n - WPath.shift t w n)

  have h : ∀ᶠ n in atTop, |f n| ≤ C + |σ| * |w t| + |σ| * (n:ℝ)^(0.47:ℝ) := by
    filter_upwards [window hw t] with n hn
    apply (abs_add_le ..).trans
    rw [abs_mul, add_assoc, ← mul_add]
    exact add_le_add (hC n) (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
  have e : (fun n : ℕ => v n - d*n - σ*WPath.shift t w n) =
      (fun n => u n - d*n - σ*w n + f n) := by ext; unfold f; ring
  rw [e]
  exact hu.add (Scenario.negligible _ _ h)

public theorem tree_api : TreeAPI where
  couple := by
    intro α Y tp sc ms bs std step read score corr d σ μ prob total tree localData
    let R (z : Y × WPath) := ApproxPath d σ (fun n => total n z.1) z.2
    have e : μ univ = W univ := by simp
    refine (Filling.fill (R := R) e ?_).imp fun _ h =>
      ⟨h.1, by rw [h.2.1]; exact isW, h.2.2⟩
    intro a b ha hb na nb

    have : NeZero a := ⟨fun h => na (Measure.measure_univ_eq_zero.mpr h)⟩
    have : IsFiniteMeasure a := isFiniteMeasure_of_le μ ha
    have supp : ∀ᵐ x ∂a, x ∈ a.support := Measure.support_mem_ae
    obtain ⟨x, xs, O, xo, ξ, k, mO, cont, ac, maps, close⟩ :=
      (supp.and (localData.filter_mono (ae_mono ha))).exists
    have pos := (Measure.mem_support_iff_forall x).mp xs O xo

    -- Choose a Borel version; its law both on this patch and on
    -- submeasures of this patch is AC w.r.t. the uniform law.
    have meas : AEMeasurable ξ (μ.restrict O) := cont.aemeasurable mO
    let f := meas.mk _
    have mf : Measurable f := meas.measurable_mk
    have ae : ξ =ᵐ[μ.restrict O] f := meas.ae_eq_mk
    have ac' : (μ.restrict O).map f ≪ Tape.U := by
      rw [Measure.map_congr ae] at ac

      have mem : ∀ᵐ t ∂(μ.restrict O).map f, t ∈ Icc 0 1 :=
        (mem_ae_map_iff mf.aemeasurable measurableSet_Icc).mpr (by
          filter_upwards [ae, ae_restrict_mem mO] with y ey oy
          rw [mem_preimage, ← ey]
          exact maps oy)
      rw [Tape.U, Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← Measure.restrict_eq_self_of_ae_mem mem]
      exact ac.restrict _
    have sub : a.restrict O ≤ μ.restrict O := Measure.restrict_mono subset_rfl ha
    obtain ⟨ρ, fst, path_ac, approx⟩ := pull (tree.couple k) mf
      ((Measure.absolutelyContinuous_of_le (Measure.map_mono sub mf)).trans ac')
    have mass : ρ univ = a O := by
      rw [← Measure.fst_univ, fst, Measure.restrict_apply_univ]
    have bound : ρ univ ≤ 1 :=
      mass.trans_le ((ha O).trans ((measure_mono (subset_univ _)).trans measure_univ.le))
    have sh (n : ℕ) : ∀ᵐ z ∂ρ, R (z.1, WPath.shift n z.2) := by
      have h : ∀ᵐ y ∂ρ.fst, ξ y = f y ∧ y ∈ O :=
        fst.symm ▸ (ae.filter_mono (ae_mono sub)).and (ae_restrict_mem mO)
      filter_upwards [approx, ae_of_ae_map measurable_fst.aemeasurable h,
        ae_of_ae_map measurable_snd.aemeasurable (isW.good.filter_mono path_ac.ae_le)]
        with z hz zy zw
      rw [← zy.1] at hz
      exact stable hz zw (close _ zy.2) _
    obtain ⟨δ,nz,left,right,h⟩ := overlap_joint bound (mass ▸ pos.ne') path_ac hb nb sh
    exact ⟨δ,nz,left.trans (fst.trans_le Measure.restrict_le_self),right,h⟩

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
