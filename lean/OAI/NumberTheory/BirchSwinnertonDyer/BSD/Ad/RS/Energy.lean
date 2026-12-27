module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.JCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Energy J on regular fields

Derived by cutoff approximation from closed-surface inequalities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

lemma index_pos {Γ : Type} [Group Γ] (K : Subgroup Γ) [K.FiniteIndex] :
    (0:ℝ) < K.index :=
  Nat.cast_pos.mpr Nat.card_pos

namespace Arena

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  [T2Space R] [ConnectedSpace R] [Countable Γ]
  {a : Arena R Γ} {K : Subgroup Γ} [K.Normal] [K.FiniteIndex]

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
  {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
  {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]
  {f g : R → X}

omit [ConnectedSpace R] in
private lemma Filling.Approx.tendsto_primitive {c : a.Filling K} {F : ℕ → c.X → X}
    (hf : c.Approx f F) (e : Primitive X) :
    Tendsto (fun n ↦ W.energy (F n)) atTop (𝓝 (a.energy e.toCharge f * K.index)) :=
  (hf.tendsto_energy e.toCharge (C:=2) (by simp) (fun _ ↦ e.bound)).congr
    (fun n ↦ e.total (hf.nice n))


lemma Reg.J_eq (hf : a.Reg f) (e : Primitive X) : a.J f = a.energy e.toCharge f := by
  obtain ⟨d,F,hF⟩ := hf.approx
  have hex : ∃ v, ∀ e : Primitive X, v = a.energy e.toCharge f :=
    ⟨_,fun e' ↦ mul_right_cancel₀ (index_pos d.K).ne' (tendsto_nhds_unique
      (hF.tendsto_primitive e) (hF.tendsto_primitive e'))⟩
  exact Classical.epsilon_spec hex e

lemma Filling.Approx.tendsto_J {c : a.Filling K} {F : ℕ → c.X → X}
    (hf : c.Approx f F) :
    Tendsto (fun n ↦ W.energy (F n)) atTop (𝓝 (a.J f * K.index)) := by
  rw [hf.reg.J_eq (W.radial (f (Classical.arbitrary R)))]
  exact hf.tendsto_primitive _

@[simp] lemma J_const (a : Arena R Γ) (o : X) : a.J (fun _ ↦ o) = 0 := by
  rw [(Reg.const o).J_eq (W.radial o),energy, Primitive.mass_const, total_zero, ENNReal.toReal_zero]

namespace Reg

lemma J_nonneg (hf : a.Reg f) : 0 ≤ a.J f := by
  rw [hf.J_eq (W.radial (f (Classical.arbitrary R)))]
  exact energy_nonneg ..

lemma J_pre_smul (hf : a.Reg f) (γ : Γ) :
    a.J (f ∘ (γ • ·)) = a.J f := by
  let e := W.radial (f (Classical.arbitrary R))
  rw [(hf.pre_smul γ).J_eq e, hf.J_eq e, a.energy_pre_smul _ hf.per]

lemma J_contracts (hf : a.Reg f) {p : X → Y} (hp : W.Contracts p) :
    a.J (p ∘ f) ≤ a.J f := by
  obtain ⟨d,F,hF⟩ := hf.approx
  exact le_of_mul_le_mul_right (le_of_tendsto_of_tendsto'
    (hF.post hp.lip).tendsto_J hF.tendsto_J (fun n ↦ hp.energy_le (hF.nice n)))
    (index_pos d.K)

lemma J_isometry (hf : a.Reg f) {p : X → Y} (hp : W.Preserves p) (hd : Isometry p) :
    a.J (p ∘ f) = a.J f := by
  obtain ⟨d,F,hF⟩ := hf.approx
  exact mul_right_cancel₀ (index_pos d.K).ne' (tendsto_nhds_unique_of_eventuallyEq
    (hF.post hd.lipschitzWith).tendsto_J hF.tendsto_J (.of_forall fun n ↦ hp.energy_eq hd (hF.nice n)))

lemma J_tensor (hf : a.Reg f) {g : R → Y} (hg : a.Reg g) {p : X → Y → Z} (hp : W.Preserves₂ p)
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2) :
    a.J (fun x ↦ p (f x) (g x)) = a.J f + a.J g := by
  obtain ⟨d,F,G,hF,hG⟩ := hf.approx₂ hg
  apply mul_right_cancel₀ (index_pos d.K).ne'
  rw [add_mul]
  exact tendsto_nhds_unique_of_eventuallyEq ((hF.prodMk hG).post (W.tensor_lip hd)).tendsto_J
    (hF.tendsto_J.add hG.tendsto_J)
    (.of_forall fun n ↦ hp.energy_eq hd (hF.nice n) (hG.nice n))

lemma J_mix (hf : a.Reg f) (hg : a.Reg g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    a.J (fun x ↦ mix t (f x) (g x)) ≤ (1-t) * a.J f + t * a.J g := by
  obtain ⟨d,F,G,hF,hG⟩ := hf.approx₂ hg
  rw [← mul_le_mul_iff_left₀ (index_pos d.K),add_mul,mul_assoc,mul_assoc]
  exact le_of_tendsto_of_tendsto' (hF.mix hG (.const t)).tendsto_J
    ((hF.tendsto_J.const_mul _).add (hG.tendsto_J.const_mul _))
    (fun n ↦ W.energy_mix ht (hF.nice n) (hG.nice n))

lemma dir_dist_le_J (hf : a.Reg f) (o : X) :
    a.energy (dir ℝ) (fun x ↦ dist (f x) o) ≤ a.J f := by
  obtain ⟨d,F,hF⟩ := hf.approx
  rw [← mul_le_mul_iff_left₀ (index_pos d.K)]
  exact le_of_tendsto_of_tendsto' (hF.dist (.const o)).tendsto_dir hF.tendsto_J
    (fun n ↦ W.dir_dist_le_energy (hF.nice n) o)

lemma J_le_radial (hf : a.Reg f) (o : X) :
    a.J f ≤ 2 * a.energy (dir X) f - a.energy (dir ℝ) (fun x ↦ dist (f x) o) := by
  obtain ⟨d,F,hF⟩ := hf.approx
  rw [← mul_le_mul_iff_left₀ (index_pos d.K),sub_mul,mul_assoc]
  exact le_of_tendsto_of_tendsto' hF.tendsto_J
    ((hF.tendsto_dir.const_mul _).sub (hF.dist (.const o)).tendsto_dir)
    (fun n ↦ W.energy_le_radial (hF.nice n) o)

lemma J_pair (hf : a.Reg f) (hg : a.Reg g)
    {t : R → ℝ} (ht : a.Reg t) (ht' : ∀ x, t x ∈ Icc (0:ℝ) 1) :
    a.J (fun x ↦ mix (t x) (f x) (g x)) + a.J (fun x ↦ mix (t x) (g x) (f x)) ≤
      a.J f + a.J g +
        (a.energy (dir ℝ) (fun x ↦ (1 - 2 * t x) * dist (f x) (g x)) -
          a.energy (dir ℝ) (fun x ↦ dist (f x) (g x))) / 2 := by
  obtain ⟨d,F,G,T,hF,hG,hT⟩ := hf.approx₃ hg ht
  have hT' := hT.post lipschitz_clip
  rw [show clip ∘ t = t from funext fun x ↦ clip_eq (ht' x)] at hT'
  have hd := hF.dist hG
  have hp : LipBdd (fun p : ℝ × ℝ ↦ (1 - 2 * p.1) * p.2) :=
    lipBdd_proper fun p ↦ (lipAt_const.sub
      (lipAt_const.mul LipschitzWith.prod_fst.lipAt)).mul LipschitzWith.prod_snd.lipAt
  rw [← mul_le_mul_iff_left₀ (index_pos d.K),add_mul,add_mul,add_mul,div_mul_eq_mul_div,sub_mul]
  exact le_of_tendsto_of_tendsto' ((hF.mix hG hT').tendsto_J.add (hG.mix hF hT').tendsto_J)
    ((hF.tendsto_J.add hG.tendsto_J).add ((((hT'.prodMk hd).post_bdd hp).tendsto_dir.sub
      hd.tendsto_dir).div_const 2))
    (fun n ↦ W.energy_pair (hF.nice n) (hG.nice n) (hT'.nice n) (fun _ ↦ clip_mem _))

lemma dir_dist_pair_le (hf : a.Reg f) (hg : a.Reg g) :
    a.energy (dir ℝ) (fun x ↦ dist (f x) (g x)) ≤ 2 * (a.J f + a.J g) := by
  have h := hf.J_pair hg (.const (1/2)) (fun _ ↦ by constructor <;> norm_num)
  have hz : a.energy (dir ℝ) (fun _ ↦ 0) = 0 := by
    rw [energy, dir_const, total_zero, ENNReal.toReal_zero]
  simp only [show (1:ℝ) - 2 * (1/2) = 0 by norm_num,zero_mul,hz] at h
  linarith [(hf.mix hg (.const (1/2))).J_nonneg,(hg.mix hf (.const (1/2))).J_nonneg]

section

variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Nonempty ι] {f : ι → R → X}

private lemma lip_solve [Fintype ι] (P : Config S ι) (z : S) :
    LipschitzWith 1 (fun u : ι → X ↦ W.solve P u z) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ W.solve_close P (fun i ↦
    by simpa using dist_le_pi_dist _ _ i) z

variable [Finite ι]

lemma solve (hf : ∀ i, a.Reg (f i)) (P : Config S ι) (z : S) :
    a.Reg (fun x ↦ W.solve P (fun i ↦ f i x) z) := by
  let := Fintype.ofFinite ι
  exact (Reg.pi hf).post (lip_solve P z)

lemma J_solve_le (hf : ∀ i, a.Reg (f i)) (P : Config S ι) (z : S)
    {b : ℝ} (hb : ∀ i, a.J (f i) ≤ b) :
    a.J (fun x ↦ W.solve P (fun i ↦ f i x) z) ≤ b := by
  let := Fintype.ofFinite ι
  obtain ⟨d,F,hF⟩ := approx_pi hf
  rw [← mul_le_mul_iff_left₀ (index_pos d.K)]
  apply le_of_forall_gt_imp_ge_of_dense
  intro u hu
  apply le_of_tendsto (((Filling.Approx.pi hF).post (lip_solve P z)).tendsto_J)
  have h : ∀ᶠ n in atTop, ∀ i, W.energy (F i n) ≤ u :=
    eventually_all.mpr fun i ↦ (hF i).tendsto_J.eventually (ge_mem_nhds
      ((mul_le_mul_of_nonneg_right (hb i) (index_pos d.K).le).trans_lt hu))
  filter_upwards [h] with n hn using W.energy_solve_le P (fun i ↦ (hF i).nice n) hn z

end
omit [ConnectedSpace R] in
lemma finite_primitive (hf : a.Reg f) (e : Primitive X) : a.total (e.mass f) < ∞ := by
  obtain ⟨K,_,_,hK⟩ := hf.per
  rw [a.total_lt_top (hK.mass a e.toCharge)]
  exact (e.bound ..).trans_lt (ENNReal.mul_lt_top (by simp) (hf.finite_fundK hK))

lemma J_lsc (hf : a.Reg f) (hK : IsPeriod K f)
    {ι : Type*} {l : Filter ι} {F : ι → R → X}
    (hF : ∀ᶠ i in l, a.Reg (F i) ∧ IsPeriod K (F i))
    (ht : TendstoLocallyUniformly F f l) {b} (hb : b < a.J f) :
    ∀ᶠ i in l, b < a.J (F i) := by
  let e := W.radial (f (Classical.arbitrary R))
  have h := a.total_lsc (hK.mass a e.toCharge)
    (hF.mono fun i hi ↦ hi.2.mass a e.toCharge) (fun u hu ↦
      e.lsc hu (hF.mono fun i hi x _ ↦ hi.1.nice x) (fun x _ ↦ hf.nice x) ht.tendstoLocallyUniformlyOn)
  rcases lt_or_ge b 0 with hb0|hb0
  · exact hF.mono fun i hi ↦ hb0.trans_le hi.1.J_nonneg
  rw [hf.J_eq e, energy, ← ENNReal.ofReal_lt_iff_lt_toReal hb0 (hf.finite_primitive e).ne] at hb
  filter_upwards [hF,eventually_lt_of_lt_liminf (hb.trans_le h)] with i hi hi'
  rwa [hi.1.J_eq e, energy, ← ENNReal.ofReal_lt_iff_lt_toReal hb0 (hi.1.finite_primitive e).ne]

end Reg


/-- Hole cost of the lifted kit. Sampled values are those of the field at
the lifted centers. -/
lemma Filling.j_config_le {ι : Type} [Finite ι] [Nonempty ι] (c : a.Filling K)
    (kit : Kit R Γ ι) (hf : a.Reg f) (hK : IsPeriod K f)
    {L σ : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i (g : Γ) z, ‖z‖ ≤ 1/2 →
      dist (f (g • kit.map i z)) (f (g • kit.map i 0)) ≤ L * ‖z‖)
    (hσ : σ ∈ Ioo 0 1) (hs : σ ≤ 1/4) :
    W.j (c.config kit hσ) (fun i ↦ f (i.2.out • kit.map i.1 0)) / K.index ≤
      a.J f + 500 * Nat.card ι * (L * σ) ^ 2 := by
  obtain ⟨F,hF⟩ := c.exists_approx hf hK
  have e : Real.exp (2 * (1/4)) ≤ 2 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  have ht : ∀ᶠ n in atTop, ∀ i z, ‖z‖ ≤ 1/2 → kit.map i z ∉ a.T n := by
    refine eventually_all.mpr fun i ↦ ?_
    have hc := ((kit.ét i).holOn.continuousOn).mono
      (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1))
    filter_upwards [a.tendsto_H.eventually (a.tail_escape
      ((isCompact_closedBall ..).image_of_continuousOn hc))]
      with n hn z hz using disjoint_left.mp hn ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩
  rw [div_le_iff₀ (index_pos K),add_mul,← sub_le_iff_le_add]
  apply ge_of_tendsto hF.tendsto_J
  filter_upwards [ht] with n hn
  refine le_trans (sub_le_sub_left ?_ _) (W.Certifies.le (.hole _ _ (1/4) (by norm_num)
    (c.config_room kit hσ (by nlinarith [hσ.1])) (fun _ ↦ L * (σ * 2)) ?_) (hF.nice n))
  · let := Fintype.ofFinite ι
    let := Fintype.ofFinite (Γ ⧸ K)
    rw [finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Nat.card_eq_fintype_card,Nat.card_prod, ← Subgroup.index, Nat.cast_mul]
    calc
      _ = (32 * π) * Nat.card ι * (L * σ) ^ 2 * K.index := by ring
      _ ≤ _ := by gcongr; linarith [Real.pi_le_four]
  · rintro ⟨i,q⟩ z hz
    have hb : ‖(σ:ℂ) * z‖ ≤ σ * 2 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hσ.1.le]
      exact mul_le_mul_of_nonneg_left (hz.trans e) hσ.1.le
    have hw := hb.trans (show σ * 2 ≤ 1/2 by linarith)
    rw [c.config_apply, ← Function.comp_apply (f:=F n),
      (hF.agree n _ (fun h ↦ hn i _ hw ((a.smul_mem_tail _).mp h))).eq_of_nhds]
    exact (hlip _ _ _ hw).trans (mul_le_mul_of_nonneg_left hb hL)


/-! ### Swap estimate -/

private lemma cos_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) :
    dist (Real.cos u * a) (Real.cos v * b) ^ 2 ≤
      dist a b ^ 2 + (a*b) * dist u v ^ 2 := by
  simp only [Real.dist_eq,sq_abs]
  have h : 1 - (u-v)^2/2 ≤ Real.cos (u-v) := Real.one_sub_sq_div_two_le_cos
  rw [Real.cos_sub] at h
  linear_combination 2 * a * b * h + a^2 * Real.sin_sq_add_cos_sq u +
    b^2 * Real.sin_sq_add_cos_sq v + (sq_nonneg (Real.sin u * a - Real.sin v * b))


omit [ConnectedSpace R] in
private lemma cos_energy {u θ : R → ℝ}
    (hu : a.Reg u) (hu' : ∀ x, 0 ≤ u x) (hθ : a.Reg θ)
    {D : ℝ} (h : ∀ x, D < u x → ∀ᶠ y in 𝓝 x, θ y = θ x) :
    a.energy (dir ℝ) (fun x ↦ Real.cos (θ x) * u x) ≤
      a.energy (dir ℝ) u + D^2 * a.energy (dir ℝ) θ := by
  let w := fun x ↦ Real.cos (θ x) * u x
  have hw x : NiceAt w x := (Real.lipschitzWith_cos.lipAt.comp_nice (hθ.nice x)).mul (hu.nice x)
  let k : ℝ≥0 := ⟨D^2,sq_nonneg _⟩
  have hb {s : Set R} (hs : MeasurableSet s)
      (hs' : s ⊆ {x | u x ≤ D} ∨ s ⊆ {x | u x ≤ D}ᶜ) :
      (cost w).mass s ≤ (cost u + k • cost θ).mass s := by
    refine (Cost.attained_cost (fun x _ ↦ hw x)).le_local
      ((Cost.ready_cost (fun x _ ↦ hu.nice x)).add
        ((Cost.ready_cost (fun x _ ↦ hθ.nice x)).smul k)) hs ?_
    intro x hx
    simp only [cost_dsq,Cost.add_dsq,Cost.smul_dsq]
    rcases hs' with h'|h'
    · filter_upwards [self_mem_nhdsWithin] with y hy
      apply (cos_sq (hu' y) (hu' x) _ _).trans
      have hx' : u x ≤ D := h' hx
      have hy' : u y ≤ D := h' hy
      change _ ≤ _ + D^2 * _
      rw [sq D]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul hy' hx' (hu' x) ((hu' x).trans hx')) (sq_nonneg _))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (h x (lt_of_not_ge (h' hx)))] with y hy
      apply (cos_sq (hu' y) (hu' x) _ _).trans
      simp [hy]
  have hμ : (cost w).mass ≤ (cost u + k • cost θ).mass := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    have ht := (isClosed_le (continuous_of_nice hu.nice) continuous_const (g:=fun _ ↦ D)).measurableSet
    rw [← measure_inter_add_sdiff _ ht, ← measure_inter_add_sdiff (μ:=(cost u + k • cost θ).mass) _ ht]
    exact add_le_add (hb (hs.inter ht) (.inl inter_subset_right)) (hb (hs.diff ht) (.inr inter_subset_right))
  rw [cost_mass, Cost.add_mass,cost_mass,Cost.smul_mass,cost_mass] at hμ
  have huM := hu.per.mass a (dir ℝ)
  have hθM := hθ.per.mass a (dir ℝ)
  have hw' : FinPeriod Γ w := (hθ.per.prodMk hu.per).comp (fun p ↦ Real.cos p.1 * p.2)
  have hb' := a.total_mono (hw'.mass a _) (huM.add a (hθM.smul k)) hμ
  rw [a.total_add huM (hθM.smul k), a.total_smul hθM] at hb'
  have ht := ENNReal.mul_lt_top (by simp : (k : ℝ≥0∞) < ∞) hθ.finite
  have hs := ENNReal.toReal_mono ((ENNReal.add_lt_top.mpr ⟨hu.finite,ht⟩).ne) hb'
  rw [ENNReal.toReal_add hu.finite.ne ht.ne, ENNReal.toReal_mul, ENNReal.coe_toReal] at hs
  exact hs

lemma Reg.J_swap (hf : a.Reg f) (hg : a.Reg g) {θ : R → ℝ} (hθ : a.Reg θ)
    {D : ℝ} (h : ∀ x, D < dist (f x) (g x) → ∀ᶠ y in 𝓝 x, θ y = θ x) :
    a.J (fun x ↦ mix ((1 - Real.cos (θ x)) / 2) (f x) (g x)) +
      a.J (fun x ↦ mix ((1 - Real.cos (θ x)) / 2) (g x) (f x)) ≤
        a.J f + a.J g + D^2 * a.energy (dir ℝ) θ / 2 := by
  have ht : LipBdd (fun x ↦ (1 - Real.cos x)/2) := by
    simp only [div_eq_mul_inv]
    exact lipBdd_proper fun _ ↦ (lipAt_const.sub Real.lipschitzWith_cos.lipAt).mul lipAt_const
  apply (hf.J_pair hg (hθ.post_bdd ht) (fun x ↦ by
    rw [Function.comp_apply]
    constructor <;> linarith [(abs_le.mp (Real.abs_cos_le_one (θ x)))] )).trans
  simp only [Function.comp_apply, show ∀ t : ℝ, 1 - 2 * ((1-t)/2) = t by intros; ring]
  linarith [cos_energy (hf.dist hg) (fun _ ↦ dist_nonneg) hθ h]

end Arena

namespace Arena

/-! ### Gauge locality -/

variable {R : Type} [MetricSpace R] [Surface R]
  {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
  {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]

private lemma gauge_patch {S : Type} [MetricSpace S] [Surface S]
    {g : R → X → Y} {v : Set R} (hg : W.GaugeOn g v)
    (p : Patch S R) {u : Set S} (hu : u ⊆ p.source) (hp : MapsTo p u v)
    {L} (hl : LipschitzOnWith L p u) :
    W.GaugeOn (g ∘ p) u where
  isometry x hx := hg.isometry _ (hp hx)
  preserves x hx := hg.preserves _ (hp hx)
  lip := by
    obtain ⟨_,h⟩ := hg.lip
    exact ⟨_,fun x ↦ (h x).comp hl hp⟩
  sends x hx f hf := by
    have h' := hu hx
    have hf' : W.At (f ∘ p.symm) (p x) := by
      apply W.At.comp _ (p.symm.holAt (p.map_source h'))
      rwa [p.left_inv h']
    apply ((hg.sends _ (hp hx) _ hf').comp (p.holAt h')).congr
    filter_upwards [p.left_eventually h'] with y hy
    exact congrArg (g (p y)) (congrArg f hy)

variable [GoodMetric R]
  {Γ : Type} [Group Γ] [MulAction Γ R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  [Countable Γ] [ConnectedSpace R] {a : Arena R Γ}


omit [GoodMetric R] [Countable Γ] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R] in
private lemma Filling.off_eq {K : Subgroup Γ} [K.Normal] [K.FiniteIndex] (c : a.Filling K)
    {M : Type*} [MetricSpace M] {f g : c.X → M}
    (hf : ∀ y, NiceAt f y) (hg : ∀ y, NiceAt g y)
    {s : Set R} (hs : IsClosed (c.proj '' s)) (he : EqOn (f ∘ c.proj) (g ∘ c.proj) sᶜ) :
    EqOn f g (c.proj '' s)ᶜ := by
  have hu := (isClosed_eq (continuous_of_nice hf) (continuous_of_nice hg)).union hs
  have h : range c.proj ⊆ {y | f y = g y} ∪ c.proj '' s := by
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ s
    · exact .inr ⟨x,hx,rfl⟩
    · exact .inl (he hx)
  exact fun y hy ↦ (closure_minimal h hu (c.dense_proj y)).resolve_right hy

lemma Reg.J_gauge {f₀ f₁ : R → X} {g₀ g₁ : R → Y}
    (hf₀ : a.Reg f₀) (hf₁ : a.Reg f₁) (hg₀ : a.Reg g₀) (hg₁ : a.Reg g₁)
    {h : ℝ} (hh : a.bottom ≤ h)
    (hf : EqOn f₀ f₁ (a.tail h)) (hg : EqOn g₀ g₁ (a.tail h))
    (hm : ∀ x, x ∉ a.tail h → ∃ u ∈ 𝓝 x, ∃ p, W.GaugeOn p u ∧
      (∀ y ∈ u, p y (f₀ y) = g₀ y) ∧ (∀ y ∈ u, p y (f₁ y) = g₁ y)) :
    a.J f₁ - a.J f₀ = a.J g₁ - a.J g₀ := by
  obtain ⟨d,hd⟩ := a.exists_level ((hf₀.per.prodMk hf₁.per).prodMk (hg₀.per.prodMk hg₁.per))
  let x₀ := Classical.arbitrary R
  obtain ⟨F₀,hF₀,e₀⟩ := d.c.exists_approx_cut hf₀ (hd.comp (·.1.1)) (f₀ x₀)
  obtain ⟨F₁,hF₁,e₁⟩ := d.c.exists_approx_cut hf₁ (hd.comp (·.1.2)) (f₀ x₀)
  obtain ⟨G₀,hG₀,e₂⟩ := d.c.exists_approx_cut hg₀ (hd.comp (·.2.1)) (g₀ x₀)
  obtain ⟨G₁,hG₁,e₃⟩ := d.c.exists_approx_cut hg₁ (hd.comp (·.2.2)) (g₀ x₀)
  apply mul_right_cancel₀ (index_pos d.K).ne'
  rw [sub_mul,sub_mul]
  apply tendsto_nhds_unique_of_eventuallyEq (hF₁.tendsto_J.sub hF₀.tendsto_J)
    (hG₁.tendsto_J.sub hG₀.tendsto_J)
  filter_upwards [a.tendsto_H.eventually (eventually_ge_atTop h)] with n hn
  have hc := (d.c.compact_low hh).isClosed
  apply W.energy_gauge (hF₀.nice n) (hF₁.nice n) (hG₀.nice n) (hG₁.nice n) hc
  · apply d.c.off_eq (hF₀.nice n) (hF₁.nice n) hc
    rw [compl_compl]
    intro y hy
    rw [Function.comp_apply,Function.comp_apply,e₀,e₁,hf hy]
  · apply d.c.off_eq (hG₀.nice n) (hG₁.nice n) hc
    rw [compl_compl]
    intro y hy
    rw [Function.comp_apply,Function.comp_apply,e₂,e₃,hg hy]
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,p,hp,h₀,h₁⟩ := hm x hx
    obtain ⟨b,hb,eb⟩ := d.c.ét_proj x
    rw [← eb]
    have hbx := b.map_source hb
    obtain ⟨L,v,hv,hL⟩ := (b.symm.holAt hbx).niceAt.lipAt
    have ht : Tendsto b.symm (𝓝 (b x)) (𝓝 x) := by
      simpa [b.left_inv hb] using (b.symm.continuousAt hbx).tendsto
    have hx' : x ∉ a.T n := fun h ↦ hx (a.antitone_tail hn h)
    let w := v ∩ (b.target ∩ b.symm ⁻¹' (u ∩ {z | a.cutoff n z = 0}))
    have e y (hy : y ∈ w) : d.c.proj (b.symm y) = y := by
      rw [← eb,b.right_inv hy.2.1]
    refine ⟨w,inter_mem hv (inter_mem (b.target_mem_nhds hbx)
      (ht (inter_mem hu (a.cutoff_zero hx')))),_,
      gauge_patch hp b.symm (fun _ hy ↦ hy.2.1) (fun _ hy ↦ hy.2.2.1)
        (hL.mono inter_subset_left), ?_,?_⟩
    · intro y hy
      have hz : a.cutoff n (b.symm y) = 0 := hy.2.2.2
      have ex := e₀ n (b.symm y)
      have ey := e₂ n (b.symm y)
      rw [e y hy,hz,mix_zero] at ex ey
      rw [ex,ey]
      exact h₀ _ hy.2.2.1
    · intro y hy
      have hz : a.cutoff n (b.symm y) = 0 := hy.2.2.2
      have ex := e₁ n (b.symm y)
      have ey := e₃ n (b.symm y)
      rw [e y hy,hz,mix_zero] at ex ey
      rw [ex,ey]
      exact h₁ _ hy.2.2.1

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
