module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Heat.Trial

/-! # Surgery

Local comparison on small cells for a near-minimizing periodic field:
paste the variation on disjoint translates; identify both energy changes
by orbit-slice formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular.Heat
open scoped UpperHalfPlane MatrixGroups

variable {r : ℝ} {p : ℍ} {k : Set ℂ}

lemma jac_cont : ContinuousOn (jac r) (paneDom r) := by
  unfold jac
  refine continuousOn_const.div ((continuousOn_const.sub
    (((continuousOn_const.mul continuousOn_id).norm).pow 2)).pow 2) (fun z hz ↦ ?_)
  change ‖(r:ℂ)*z‖ < 1 at hz
  exact pow_ne_zero _ (sub_ne_zero.mpr (by nlinarith [norm_nonneg ((r:ℂ)*z)]))

lemma pane_null_meas (hr : Tiny r) (p : ℍ) (hm : MeasurableSet k) (hk : k ⊆ paneDom r) :
    volume (pane r p '' k) = 0 ↔ volume k = 0 := by
  have h := lintegral_pane hr p hm hk (fun _ ↦ 1)
  simp only [setLIntegral_const,one_mul,mul_one] at h
  rw [h, lintegral_eq_zero_iff' ((jac_cont.mono hk).aemeasurable hm).ennreal_ofReal,
    EventuallyEq, ae_restrict_iff' hm, ← compl_mem_ae_iff]
  exact ⟨fun hh ↦ hh.mono fun _ ha hz ↦
    (ENNReal.ofReal_pos.mpr (jac_pos hr (hk hz))).ne' (ha hz),
    fun hh ↦ mem_of_superset hh (fun _ ha hz ↦ (ha hz).elim)⟩

lemma pane_null (hr : Tiny r) (p : ℍ) (hk : k ⊆ paneDom r) :
    volume (pane r p '' k) = 0 ↔ volume k = 0 := by
  constructor <;> intro h <;> obtain ⟨s,hsub,hm,h0⟩ := exists_measurable_superset_of_null h
  · have hc : ContinuousOn (pane r p) (paneDom r) := (hr.patch p).continuousOn
    exact measure_mono_null (subset_inter hk (image_subset_iff.mp hsub))
      ((pane_null_meas hr p (measurable_inter_preimage hc open_paneDom.measurableSet hm)
        inter_subset_left).mp (measure_mono_null (image_subset_iff.mpr inter_subset_right) h0))
  · exact measure_mono_null (image_mono (subset_inter hsub hk))
      ((pane_null_meas hr p (hm.inter open_paneDom.measurableSet)
        inter_subset_right).mpr (measure_mono_null inter_subset_left h0))

lemma pane_ae (hr : Tiny r) (p : ℍ) (hk : k ⊆ paneDom r) (P : ℍ → Prop) :
    (∀ᵐ z, z ∈ pane r p '' k → P z) ↔ (∀ᵐ w, w ∈ k → P (pane r p w)) := by
  have he : {z | ¬(z ∈ pane r p '' k → P z)} = pane r p '' {w | ¬(w ∈ k → P (pane r p w))} := by
    simp only [Classical.not_imp]
    ext z
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,hz⟩
      exact ⟨w,⟨hw,hz⟩,rfl⟩
    · rintro ⟨w,⟨hw,hz⟩,rfl⟩
      exact ⟨⟨w,hw,rfl⟩,hz⟩
  rw [ae_iff,ae_iff,he]
  exact pane_null hr p (fun _ hw ↦ hk (Classical.not_imp.mp hw).1)

/-- Any sufficiently small compact subset of the open disk in pane coordinates. -/
structure Cell (r : ℝ) (p : ℍ) (k : Set ℂ) : Prop where
  tiny : Tiny r
  compact : IsCompact k
  inner : k ⊆ W.inner
  larger : ∃ s, k ⊆ s ∧ IsOpen s ∧ s ⊆ paneDom r ∧ Slice group (pane r p '' s)

lemma exists_cell (hr : Tiny r) (p : ℍ) {z} (hz : z ∈ W.inner) :
    ∃ k, Cell r p k ∧ z ∈ interior k := by
  obtain ⟨v,hv,hs⟩ := arena.exists_slice (pane r p z)
  have hd : W.inner ⊆ paneDom r := ball_subset_closedBall.trans hr.dom
  have hv' : pane r p ⁻¹' v ∈ 𝓝 z := (hr.patch p).continuousAt (hd hz) hv
  obtain ⟨s,hsub,ho,hz'⟩ := _root_.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds hz) hv')
  have h' := hsub.trans inter_subset_left
  obtain ⟨k,hk,hz'',hks⟩ := exists_compact_subset ho hz'
  exact ⟨_,⟨hr,hk,hks.trans h',s,hks,ho,h'.trans hd,
    hs.mono (image_subset_iff.mpr (hsub.trans inter_subset_right))⟩,hz''⟩

lemma dist_on {X : Type*} [MetricSpace X] {a b : ℂ → X}
    (ha : ContinuousOn a k) (hb : ContinuousOn b k) :
    ContinuousOn (fun z ↦ dist (a z) (b z)) k :=
  continuous_dist.comp_continuousOn (ha.prodMk hb)

namespace Cell

lemma meas (h : Cell r p k) : MeasurableSet k := h.compact.measurableSet
lemma disk (h : Cell r p k) : k ⊆ W.disk := h.inner.trans ball_subset_closedBall
lemma dom (h : Cell r p k) : k ⊆ paneDom r := h.disk.trans h.tiny.dom

lemma hol (h : Cell r p k) : HolOn (pane r p) k :=
  fun _ hz ↦ h.tiny.hol p _ (h.disk hz)

lemma compact_image (h : Cell r p k) : IsCompact (pane r p '' k) :=
  h.compact.image_of_continuousOn h.hol.continuousOn

variable {K : Subgroup group} [K.Normal] [K.FiniteIndex]

lemma closed_sat (h : Cell r p k) : IsClosed (saturate K (pane r p '' k)) := by
  obtain ⟨c⟩ := arena.exists_filling K
  rw [← c.preimage_image]
  exact (h.compact_image.image c.continuous_proj).isClosed.preimage c.continuous_proj

lemma measure_split (h : Cell r p k) {μ : Measure ℍ} (hμ : IsPeriodM K μ) :
    μ (arena.fundK K) = μ (pane r p '' k) +
      μ (arena.fundK K \ saturate K (pane r p '' k)) := by
  obtain ⟨s,hsub,_,_,hs⟩ := h.larger
  nth_rw 1 [← (arena.tiles_fundK K).measure_inter_saturate
    ((hs.mono (image_mono hsub)).subgroup K) (arena.measurable_fundK K)
    h.compact_image.measurableSet (hμ.preserving arena)]
  exact (measure_inter_add_sdiff _ h.closed_sat.measurableSet).symm

lemma total_gap (h : Cell r p k) {μ ν : Measure ℍ}
    (hμ : IsPeriodM K μ) (hν : IsPeriodM K ν)
    (hμ' : arena.total μ < ∞) (hν' : arena.total ν < ∞)
    (he : μ (arena.fundK K \ saturate K (pane r p '' k)) =
      ν (arena.fundK K \ saturate K (pane r p '' k))) :
    ((arena.total μ).toReal - (arena.total ν).toReal) * K.index =
      μ.real (pane r p '' k) - ν.real (pane r p '' k) := by
  rw [arena.total_lt_top hμ,h.measure_split hμ,ENNReal.add_lt_top] at hμ'
  rw [arena.total_lt_top hν,h.measure_split hν,ENNReal.add_lt_top] at hν'
  rw [arena.toReal_total hμ,arena.toReal_total hν,← sub_div, div_mul_cancel₀ _ (index_pos K).ne']
  simp only [measureReal_def]
  rw [h.measure_split hμ,h.measure_split hν, ENNReal.toReal_add hμ'.1.ne hμ'.2.ne,
    ENNReal.toReal_add hν'.1.ne hν'.2.ne,he,add_sub_add_right_eq_sub]

variable {X : Type*} [MetricSpace X]
  {u : Box X} {x y : ℍ → X} {g : ℂ → X}

private lemma eligible_local (h : Cell r p k) (hx : Eligible u x)
    (hp : IsPeriod u.K y)
    (he : ∀ q ∉ saturate u.K (pane r p '' k), y =ᶠ[𝓝 q] x)
    (hy : ∀ q ∈ pane r p '' k, NiceAt y q ∧ dist (y q) u.o ≤ u.B) :
    Eligible u y := by
  have hn q : NiceAt y q ∧ dist (y q) u.o ≤ u.B := by
    by_cases hq : q ∈ saturate u.K (pane r p '' k)
    · obtain ⟨a,ha⟩ := hq
      have eq : y ∘ (a.val • ·) = y := funext (hp _ a.property)
      rw [← eq]
      exact ⟨(hy _ ha).1.comp (arena.hol _ q), (hy _ ha).2⟩
    · exact ⟨(hx.reg.nice q).congr (he q hq).symm, by rw [(he q hq).eq_of_nhds]; exact hx.bound q⟩
  refine ⟨⟨fun q ↦ (hn q).1,isBounded_closedBall.subset (range_subset_iff.mpr (fun q ↦ (hn q).2)),
    hp.finPeriod,?_⟩,hp,fun q ↦ (hn q).2⟩
  have hm := hp.mass arena (dir X)
  rw [arena.total_lt_top hm, h.measure_split hm, ENNReal.add_lt_top,
    (dir X).congr ((arena.measurable_fundK _).diff h.closed_sat.measurableSet)
      (fun q hq ↦ he q hq.2)]
  exact ⟨dir_mass_lt_top h.compact_image (fun q _ ↦ (hn q).1),
    (measure_mono sdiff_subset).trans_lt (hx.reg.finite_fundK hx.period)⟩

lemma paste (h : Cell r p k) (hx : Eligible u x)
    (hg : ∀ z ∈ k, NiceAt g z)
    (hb : ∀ z ∈ k, dist (g z) u.o ≤ u.B)
    (he : EqOn g (x ∘ pane r p) kᶜ) :
    ∃ y, Eligible u y ∧
      (∀ q ∉ saturate u.K (pane r p '' k), y =ᶠ[𝓝 q] x) ∧
      ∀ z ∈ k, y ∘ pane r p =ᶠ[𝓝 z] g := by
  obtain ⟨s,hsub,ho,hd,hs⟩ := h.larger
  have hex q : ∃ a : X,
      (∀ γ : u.K, ∀ z ∈ s, pane r p z = γ • q → a = g z) ∧
      (q ∉ saturate u.K (pane r p '' k) → a = x q) := by
    by_cases hq : q ∈ saturate u.K (pane r p '' k)
    · obtain ⟨γ,z,hz,hz'⟩ := hq
      refine ⟨g z, ?_, fun hn ↦ (hn ⟨γ,z,hz,hz'⟩).elim⟩
      intro γ' w hw hw'
      obtain rfl : γ = γ' := (hs.subgroup u.K).unique ⟨z,hsub hz,hz'⟩ ⟨w,hw,hw'⟩
      exact congrArg g ((h.tiny.patch p).injOn (h.dom hz) (hd hw) (hz'.trans hw'.symm))
    · refine ⟨x q, ?_, fun _ ↦ rfl⟩
      intro γ z hz hz'
      rw [he (fun hk ↦ hq ⟨γ,z,hk,hz'⟩),Function.comp_apply,hz']
      exact (hx.period γ.val γ.property q).symm
  choose y h₁ h₂ using hex
  have hp (γ : u.K) q : y (γ • q) = y q := by
    by_cases hq : q ∈ saturate u.K (pane r p '' k)
    · obtain ⟨δ,z,hz,hz'⟩ := hq
      rw [h₁ _ (δ*γ⁻¹) z (hsub hz) (by rw [mul_smul,inv_smul_smul,hz']),
        h₁ q δ z (hsub hz) hz']
    · rw [h₂ _ (mt (smul_mem_saturate ..).mp hq),h₂ q hq]
      exact hx.period γ.val γ.property q
  have he' q (hq : q ∉ saturate u.K (pane r p '' k)) : y =ᶠ[𝓝 q] x := by
    filter_upwards [h.closed_sat.isOpen_compl.mem_nhds hq] with q' hq' using h₂ q' hq'
  have hy z (hz : z ∈ k) : y ∘ pane r p =ᶠ[𝓝 z] g := by
    filter_upwards [ho.mem_nhds (hsub hz)] with w hw using h₁ _ 1 w hw (one_smul _ _).symm
  refine ⟨_,h.eligible_local hx (fun γ hγ ↦ hp ⟨γ,hγ⟩) he' ?_,he',hy⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨((h.tiny.patch p).étAt (h.dom hz)).niceAt_comp_iff.mp
    ((hg z hz).congr (hy z hz).symm),
    show dist ((y ∘ pane r p) z) _ ≤ _ by rw [(hy z hz).eq_of_nhds]; exact hb z hz⟩

lemma cont (h : Cell r p k) (hx : Eligible u x) :
    ContinuousOn (x ∘ pane r p) k :=
  (continuous_of_nice hx.reg.nice).comp_continuousOn h.hol.continuousOn

lemma nice (h : Cell r p k) (hx : Eligible u x) :
    ∀ z ∈ k, NiceAt (x ∘ pane r p) z :=
  fun _ hz ↦ (hx.reg.nice _).comp (h.hol _ hz)

lemma d_sq_cont (h : Cell r p k) (hx : Eligible u x) :
    ContinuousOn (fun z ↦ jac r z * dist (u.f (pane r p z)) (x (pane r p z))^2) k :=
  (jac_cont.mono h.dom).mul ((dist_on (h.cont u.ok) (h.cont hx)).pow 2)

lemma d2_pane (h : Cell r p k) (hx : Eligible u x) :
    (d2measure u.f x).real (pane r p '' k) =
      ∫ z in k, jac r z * dist (u.f (pane r p z)) (x (pane r p z))^2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦
    mul_nonneg (jac_nonneg ..) (sq_nonneg _))
    ((h.d_sq_cont hx).aestronglyMeasurable h.meas),
    measureReal_def, d2measure_apply, lintegral_pane h.tiny p h.meas h.dom]
  simp_rw [ENNReal.ofReal_mul (jac_nonneg ..)]

lemma d2_gap (h : Cell r p k) (hx : Eligible u x) (hy : Eligible u y)
    (he : ∀ q ∉ saturate u.K (pane r p '' k), y =ᶠ[𝓝 q] x)
    (he' : ∀ z ∈ k, y ∘ pane r p =ᶠ[𝓝 z] g) :
    (d2sq u.f x - d2sq u.f y) * u.K.index =
      ∫ z in k, jac r z * (dist (u.f (pane r p z)) (x (pane r p z))^2 -
        dist (u.f (pane r p z)) (g z)^2) := by
  rw [d2sq,d2sq, h.total_gap (period_d2measure (period_dist u.period hx.period))
      (period_d2measure (period_dist u.period hy.period)) (near u.reg hx.reg).finite
      (near u.reg hy.reg).finite, h.d2_pane hx, h.d2_pane hy,
      ← integral_sub ((h.d_sq_cont hx).integrableOn_compact h.compact)
        ((h.d_sq_cont hy).integrableOn_compact h.compact)]
  · refine setIntegral_congr_fun h.meas (fun z hz ↦ ?_)
    rw [← (he' z hz).eq_of_nhds, mul_sub,Function.comp_apply]
  · rw [d2measure_apply,d2measure_apply]
    exact setLIntegral_congr_fun ((arena.measurable_fundK _).diff h.closed_sat.measurableSet)
      (fun q hq ↦ by rw [(he q hq.2).eq_of_nhds])

variable [CAT0 X] [CompleteSpace X] [WSpace X]

lemma J_gap (h : Cell r p k) (hx : Eligible u x) (hy : Eligible u y)
    (he : ∀ q ∉ saturate u.K (pane r p '' k), y =ᶠ[𝓝 q] x)
    (he' : ∀ z ∈ k, y ∘ pane r p =ᶠ[𝓝 z] g) (e : Primitive X) :
    (arena.J x - arena.J y) * u.K.index =
      (e.mass (x ∘ pane r p)).real k - (e.mass g).real k := by
  rw [hx.reg.J_eq e,hy.reg.J_eq e, Arena.energy,Arena.energy,
    h.total_gap (hx.period.mass arena e.toCharge) (hy.period.mass arena e.toCharge)
      (hx.reg.finite_primitive e) (hy.reg.finite_primitive e)]
  · simp only [measureReal_def]
    rw [← e.congr h.meas he', ← h.tiny.patch_fun,
      e.patch (h.tiny.patch p) _ h.meas h.dom,e.patch (h.tiny.patch p) _ h.meas h.dom]
  · exact (e.congr ((arena.measurable_fundK _).diff h.closed_sat.measurableSet)
      (fun q hq ↦ he q hq.2)).symm

lemma minimality (h : Cell r p k) (t : Trial u) (n : ℕ)
    (hg : ∀ z ∈ k, NiceAt g z)
    (hb : ∀ z ∈ k, dist (g z) u.o ≤ u.B)
    (he : EqOn g (t.seq n ∘ pane r p) kᶜ)
    (e : Primitive X) :
    (∫ z in k, jac r z * (dist (u.f (pane r p z)) (t.seq n (pane r p z))^2 -
        dist (u.f (pane r p z)) (g z)^2)) ≤
      coeff * ((e.mass g).real k - (e.mass (t.seq n ∘ pane r p)).real k) + slack n * u.K.index := by
  obtain ⟨y,hy,h₁,h₂⟩ := h.paste (t.ok n) hg hb he
  rw [← h.d2_gap (t.ok n) hy h₁ h₂, ← neg_sub ((e.mass _).real _),
    ← h.J_gap (t.ok n) hy h₁ h₂ e]
  have hn := t.near n y hy
  unfold cost at hn
  linear_combination (u.K.index:ℝ) * hn

end Cell
end Modular.Heat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
