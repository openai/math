module

public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Deficit
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Orthogonal
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Pair
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Monotone
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Tame
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.API
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.Region.Tangent

/-!
# Deficit comparisons give fullness and cofinality
-/

noncomputable section
open Filter MeasureTheory OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology Set
open scoped ENNReal
open OAI.NumberTheory.BSD.RADCOM.HMat
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw

variable {k : Kinds} {p : Pairs} {n : ℕ} {M : ℕ → ℝ} {β : ℝ} {s : Finset ℕ} {C : HMat ℕ}
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X}
  {ν : Measure Y}
  {g : X → HMat ℕ} {h : Y → HMat ℕ}

variable {pool : Set ℕ} {δ : Y → HMat ℕ → ℝ}

local notation "I" => diagId s

theorem monoId {a b : ℝ} (h : a ≤ b) : a • I ≤ b • I := by
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr h) (diagId_nonneg _)

theorem eventually_le {A E : HMat ℕ} (ha : k.Valid s true A) (he : k.Valid s true E) :
    ∀ᶠ t : ℝ in atTop, A ≤ t • I + E := by
  filter_upwards [eventually_ge_atTop ‖A-E‖] with t ht
  rw [← sub_le_iff_le_add]
  exact (ha.sub he).on.le_norm_smul_diagId.trans (monoId ht)

theorem Comparison.majorant (D : Comparison k s C μ ν g h δ)
    (L : Law k p n β M μ ν g h) (hs : p.axes n ⊆ s)
    {b : ℝ} (hd : Tendsto (fun t : ℝ ↦ delta μ ν g h I C (t • I)) atTop (𝓝 b)) :
    ∃ H : Y → ℝ, Integrable H ν ∧ avg ν H ≤ b ∧
      ∀ᵐ y ∂ν, ∀ A, k.Valid s true A → δ y A ≤ H y := by
  have hv (t : ℝ) : k.Valid s true (t • I) := Kinds.Valid.diagId.real_smul t
  have hy y := (L.step.valid y).mono hs
  have hvy t y := (hv t).add (hy y)
  let f (t : ℝ) y := δ y (t • I + h y)
  have hm : Monotone f := fun a b h y ↦
    D.mono y (hvy ..) (hvy ..) (add_le_add (monoId h) le_rfl)
  have hi t : Integrable (f t) ν := D.integrable (hv _)
  have hb t : ∫ y, f t y ∂ν ≤ b := by
    apply ge_of_tendsto hd
    filter_upwards [eventually_ge_atTop t] with t' h
    refine (integral_mono (hi t) (hi t') (hm h)).trans ?_
    rw [← avg_eq (hi t')]
    exact D.bound (hv t')
  obtain ⟨H,hI,hB,hH⟩ := integrable_majorant (fun n ↦ f n)
    (fun _ y ↦ D.nonneg y (hvy ..)) (fun _ _ h ↦ hm (Nat.cast_le.mpr h))
    (fun _ ↦ hi _) (fun _ ↦ hb _)
  refine ⟨H,hI,by rwa [avg_eq hI],?_⟩
  filter_upwards [hH] with y hH A hA
  obtain ⟨n,hn⟩ := (tendsto_natCast_atTop_atTop.eventually (eventually_le hA (hy y))).exists
  exact (D.mono y hA (hvy _ _) hn).trans (hH n)

theorem part_orth (hp : p.Valid k pool) (hs : p.axes n ⊆ s) (c : Bool) :
    (diagId (k.part c s)).TEq (p.form n) 0 := by
  have sub : p.axisSet c n ⊆ k.part c s := by
    rw [← hp.part_axes]
    exact k.part_mono c hs
  intro x hx
  let P := p.pairing n
  have : P * x = 0 ∨ P.adj * x = 0 := by
    cases c
    · right
      exact (QMat.rowLE_diagId.mpr ((p.rows_pairing n).mono sub).adj).mul_eq_zero hx
    · left
      exact (QMat.rowLE_diagId.mpr ((p.cols_pairing n).mono sub)).mul_eq_zero hx
  rw [zero_quad, quad, Pairs.mat_form, QMat.mul_add, QMat.add_mul]
  change (x.adj * P * x + x.adj * P.adj * x).tr = 0
  rcases this with h|h
  · rw [QMat.mul_assoc _ P, h, ← QMat.adj_mul, h]
    simp
  · have e : x.adj * P = 0 := by simpa using congrArg QMat.adj h
    rw [e,QMat.mul_assoc _ P.adj,h]
    simp

variable [reg : RegionTheory]

theorem cap_lim (hc : (I).IsCost C) (A : HMat ℕ) :
    Tendsto (fun t : ℝ ↦ (I).capacity 0 (A + t • C) / t ^ C.mat.rank)
      atTop (𝓝 ((I).capacity C A)) := by
  simp only [capacity_zero_cost]
  exact hc.tendsto_capacity A

theorem IsShift.avg_lim (hg : IsShift k p n M μ g) (hs : p.axes n ⊆ s)
    (hc : (I).IsCost C) {A : HMat ℕ} (ha : k.Valid s true A) :
    Tendsto (fun t : ℝ ↦ avg μ (fun x ↦ (I).capacity 0 (A + t • C + g x)) / t ^ C.mat.rank)
      atTop (𝓝 (avg μ (fun x ↦ (I).capacity C (A + g x)))) := by
  have h0 := isCost_zero hc.ref_nonneg
  let d := (I).mat.rank - (0 : HMat ℕ).mat.rank
  obtain ⟨B,hb⟩ := (cap_lim hc (I)).isBoundedUnder_le
  rw [eventually_map] at hb
  let z x := A + g x
  have hz : HasMom μ z := hg.hasMom.comp (by fun_prop)
  simp only [← avg_div, add_right_comm A _ (g _)]
  have hi t : Integrable (fun x ↦ (I).capacity 0 (A + g x + t • C) / t ^ C.mat.rank) μ :=
    (hz.comp (h0.pleasant_capacity.comp (show Pleasant (fun D ↦ D + t • C) from by fun_prop))).integrable.div_const _
  simp only [avg_eq (hi _)]
  rw [avg_eq (hz.comp hc.pleasant_capacity).integrable]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun t ↦ (hi t).aestronglyMeasurable) ?_
    ((hz.moments d).mul_const B) (Eventually.of_forall fun x ↦ cap_lim hc _)
  filter_upwards [hb,eventually_gt_atTop 0] with t hb ht
  filter_upwards with x
  rw [Real.norm_of_nonneg (div_nonneg (h0.capacity_nonneg _) (by positivity)), dist_zero_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [← mul_div_assoc, ← h0.capacity_smul _ (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply h0.capacity_mono
  rw [smul_add]
  apply add_le_add
  · exact (ha.add ((hg.valid _).mono hs)).on.le_norm_smul_diagId.trans
      (monoId (le_add_of_nonneg_left zero_le_one))
  · rw [add_smul,one_smul]
    exact le_add_of_nonneg_right (smul_nonneg (norm_nonneg _) (smul_nonneg ht.le hc.nonneg))

omit [RegionTheory] in
theorem subseq {f : ℕ → X → ℝ} (hi : ∀ i, Integrable (f i) μ) (hn : ∀ i x, 0 ≤ f i x)
    (h : Tendsto (fun i ↦ avg μ (f i)) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ x ∂μ, Tendsto (fun i ↦ f (u i) x) atTop (𝓝 0) := by
  apply TendstoInMeasure.exists_seq_tendsto_ae (g := 0)
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  rw [← ENNReal.ofReal_zero]
  refine (ENNReal.tendsto_ofReal h).congr fun i ↦ ?_
  rw [avg_eq (hi i), ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hn i)),
    sub_zero, eLpNorm_one_eq_lintegral_enorm (hi i).aestronglyMeasurable]
  simp only [← ofReal_norm, Real.norm_of_nonneg (hn i _)]

theorem Comparison.cofinal (D : Comparison k s 0 μ ν g h δ)
    (L : Law k p n β M μ ν g h) (hs : p.axes n ⊆ s)
    (hc : (I).IsCost C) (hv : k.Valid s true C)
    (hd : Tendsto (fun r : ℝ ↦ delta μ ν g h I C (r • I)) atTop (𝓝 0)) :
    ∀ᵐ y ∂ν, ∀ A, k.Valid s true A → (I).Strict A →
      ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, 0 < t ∧
        δ y (A + (t : ℝ) • C) ≤ ε * (I).capacity 0 (A + (t : ℝ) • C) := by
  let R (i : ℕ) := (i : ℝ) • I
  have vr i : k.Valid s true (R i) := Kinds.Valid.diagId.real_smul _
  let d i := delta μ ν g h I C (R i)
  let w (t : ℕ) := (t : ℝ) ^ C.mat.rank
  have choose_t i : ∃ t > i,
      delta μ ν g h I 0 (R i + (t : ℝ) • C) / w t ≤ d i + 1/(i+1 : ℝ) := by
    have lim := (L.step.avg_lim hs hc (vr i)).sub (L.lane.avg_lim hs hc (vr i))
    simp only [← sub_div] at lim
    exact ((eventually_gt_atTop i).and
      ((lim.comp tendsto_natCast_atTop_atTop).eventually
        (ge_mem_nhds (lt_add_of_pos_right _ (by positivity))))).exists
  choose t gt hb using choose_t
  have pos i := (Nat.zero_le _).trans_lt (gt i)
  have wp i : 0 < w (t i) := pow_pos (Nat.cast_pos.mpr (pos i)) _
  let S i := R i + (t i : ℝ) • C
  have vs i : k.Valid s true (S i) := (vr i).add (hv.real_smul _)
  have vy y := (L.step.valid y).mono hs
  let f i y := δ y (S i + h y) / w (t i)
  have hi i : Integrable (f i) ν := (D.integrable (vs i)).div_const _
  have hn i y : 0 ≤ f i y :=
    div_nonneg (D.nonneg y ((vs i).add (vy y))) (wp i).le
  have lim : Tendsto (fun i ↦ avg ν (f i)) atTop (𝓝 0) := by
    have hiD := (hd.comp tendsto_natCast_atTop_atTop).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hiD
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hiD
      (fun i ↦ by rw [avg_eq (hi i)]; exact integral_nonneg (hn i)) (fun i ↦ ?_)
    unfold f
    rw [avg_div]
    exact le_trans (div_le_div_of_nonneg_right (D.bound (vs i)) (wp i).le) (hb i)
  obtain ⟨u,hu,hf⟩ := subseq hi hn lim
  filter_upwards [hf] with y hf A ha hp ε he
  have ht : Tendsto (fun i ↦ (t (u i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun i ↦ (gt (u i)).le) hu.tendsto_atTop)
  have lt := hf.eventually_lt (((cap_lim hc A).comp ht).const_mul ε)
    (mul_pos he (hc.capacity_pos_of_tstrict (hp.tstrict C)))
  obtain ⟨i,lt,hle⟩ := (lt.and
    ((tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop).eventually
      (eventually_le ha (vy y)))).exists
  refine ⟨_, pos (u i), le_trans (D.mono y (ha.add (hv.real_smul _))
    ((vs (u i)).add (vy y)) ?_) ?_⟩
  · unfold S
    rw [add_right_comm]
    exact add_le_add hle le_rfl
  · rw [Function.comp_apply, ← mul_div_assoc] at lt
    exact (div_le_div_iff_of_pos_right (wp _)).mp lt.le

include reg in
public theorem deficit_service : DeficitService where
  result := by
    intro k p n β M s pool X Y _ _ μ _ ν _ g h C δ L hp hs D
    constructor
    · intro ho
      obtain ⟨H,hi,hb,h⟩ := D.majorant L hs
        (L.delta_limit_orth hp hs D.cost D.psd ho)
      have hn : 0 ≤ᵐ[ν] H := by
        filter_upwards [h] with y hy using (D.nonneg y D.cost).trans (hy _ D.cost)
      rw [avg_eq hi] at hb
      have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
        (hb.antisymm (integral_nonneg_of_ae hn))
      filter_upwards [h,he] with y hy e A ha
      exact ((hy A ha).trans_eq e).antisymm (D.nonneg y ha)
    · rintro rfl
      rw [ae_all_iff]
      intro c
      have hv : k.Valid s true (diagId (k.part c s)) :=
        Kinds.Valid.diagId.mono (k.part_subset c s)
      have hc := valid_cost hv (diagId_nonneg _)
      exact D.cofinal L hs hc hv (L.delta_limit_orth hp hs hv hc.nonneg (part_orth hp hs c))
    · intro hn he
      exact D.majorant L hs (L.delta_limit_pair hp hs (valid_cost D.cost D.psd) hn he)

end OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
