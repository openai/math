module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic

/-!
# Potentials

For compact profiles, away from the closed support.
The archimedean integral gives exactly the chart test at the point,
and at a finite place one simply sums over the deck orbit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Set Displacement Guard
open scoped ENNReal

variable {F : Level}

open Filter Topology
open scoped Pointwise

variable {p : Profile} {x : F.Time}

private lemma potential_dominated (w : Place F)
    (hp : p.Compact) (hx : x ∉ tsupport (p.down F)) :
    ∃ g, Integrable g (gamma F w) ∧
      ∀ᶠ a in 𝓝 x, ∀ᵐ y ∂gamma F w, ‖p.down F (a*y)‖ ≤ g y := by
  obtain ⟨C,hC⟩ := p.bounded
  let s := tsupport (p.down F)
  have hs : IsCompact s := hp.hasCompactSupport_down F
  obtain ⟨K,hK,hxK,hKs⟩ := exists_compact_subset hs.isClosed.isOpen_compl hx
  have hj := hK.inv.mul hs
  have h1 : 1 ∉ K⁻¹ * s := by
    rintro ⟨a,ha,b,hb,e⟩
    exact hKs (show a⁻¹ ∈ K from ha) (by rwa [inv_eq_of_mul_eq_one_right e])
  refine ⟨(K⁻¹ * s).indicator fun _ => C,
    (integrable_indicator_iff hj.measurableSet).mpr (integrableOn_const (gamma_lt_top F w hj h1).ne), ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hxK] with a ha
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs]
  by_cases hy : y ∈ K⁻¹ * s
  · rw [indicator_of_mem hy]
    exact hC _
  have he : p.down F (a*y) = 0 := by
    by_contra h
    exact hy ⟨a⁻¹, by simpa, a*y, subset_tsupport _ h, inv_mul_cancel_left ..⟩
  simp [he, hy]

lemma integrable_potential_inner (w : Place F)
    (hp : p.Compact) (hx : x ∉ tsupport (p.down F)) :
    Integrable (fun y ↦ p.down F (x*y)) (gamma F w) := by
  obtain ⟨g,hg,h⟩ := potential_dominated w hp hx
  exact hg.mono' ((p.measurable_down F).comp (by fun_prop)).aestronglyMeasurable h.self_of_nhds

lemma continuousAt_potential (w : Place F)
    (hp : p.Compact) (hc : Continuous p)
    (hx : x ∉ tsupport (p.down F)) : ContinuousAt (potential F w p) x := by
  obtain ⟨g,hg,h⟩ := potential_dominated w hp hx
  have hc' : Continuous (p.down F) := hc.comp F.continuous_liftTime
  unfold potential
  refine ContinuousAt.mul (by fun_prop) (continuousAt_of_dominated ?_ h hg ?_)
  · exact Eventually.of_forall fun x =>
      (hc'.comp (by fun_prop)).aestronglyMeasurable
  · exact ae_of_all _ fun y => (hc'.comp (by fun_prop)).continuousAt

lemma notMem_tsupport_down_of_lt {b : ℝ} (hb : ∀ z, p z ≠ 0 → b ≤ z.t) (hx : x.t < b) :
    x ∉ tsupport (p.down F) :=
  fun h => hx.not_ge (show x ∈ {x : F.Time | b ≤ x.t} from
    closure_minimal (t := {x : F.Time | b ≤ x.t}) (s := Function.support (p.down F))
      (fun _ h => hb _ h) (isClosed_le continuous_const (by fun_prop)) h)

lemma integrable_potential_lip (w : Place F)
    (hp : p.Compact) {D : ℝ}
    (h : ∀ t, |p.down F (x * ⟨t,1⟩)| ≤ D * |t|) :
    Integrable (fun y ↦ p.down F (x*y)) (gamma F w) := by
  obtain ⟨C,hC⟩ := p.bounded
  exact integrable_gamma F w ((p.measurable_down F).comp (by fun_prop))
    ((hp.hasCompactSupport_down F).comp_homeomorph (.mulLeft x))
    (fun y => hC _) h

lemma ofReal_potential (w : Place F) (hp : 0 ≤ p)
    (hi : Integrable (fun y ↦ p.down F (x*y)) (gamma F w)) :
    ENNReal.ofReal (potential F w p x) =
      ENNReal.ofReal x.R * ∫⁻ y, ENNReal.ofReal (p.down F (x*y)) ∂gamma F w := by
  rw [potential, ENNReal.ofReal_mul x.R_pos.le,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hp _)]

lemma ofReal_potential_finite (w : FPlace F) (hp : 0 ≤ p)
    (hk : p.Compact) (hx : p.down F x = 0) :
    ENNReal.ofReal (potential F (.finite w) p x) =
      ∑' y : orbit w x, ENNReal.ofReal (p.down F y) * M w (some x) (some y) := by
  have hi : Integrable (fun y ↦ p.down F (x*y)) (gamma F (.finite w)) := by
    obtain ⟨C,hC⟩ := p.bounded
    have hm := (p.measurable_down F).comp (measurable_const (a := x) |>.mul measurable_id)
    apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
    have hc := (hk.hasCompactSupport_down F).comp_homeomorph (.mulLeft x)
    refine (integrableOn_const (C := C) (gamma_finite_lt_top w hc).ne).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hC _
  rw [ofReal_potential _ hp hi]
  exact lintegral_gamma_finite_orbit w x (f := fun y => ENNReal.ofReal (p.down F y)) (by simp [hx])

private lemma ray_change (x : F.Time) (f : F.Time → ℝ≥0∞) (g : F.G)
    (D K : ℝ → ℝ) (h : ∀ t ≠ 0, 0 < K (x.t+t) ∧ x.R * D t = (1 / K (x.t+t)) / 2) :
    ENNReal.ofReal x.R * (∫⁻ t, ENNReal.ofReal (D t) * f (x * ⟨t,g⟩)) =
      (∫⁻ t, f ⟨t,x.g*g⟩ / ENNReal.ofReal (K t)) / 2 := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_eq_mul_inv]
  conv_rhs =>
    rw [← lintegral_add_left_eq_self _ x.t, ← lintegral_mul_const' _ _ (by simp)]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne 0] with t ht
  rw [← mul_assoc, ← ENNReal.ofReal_mul x.R_pos.le, (h t ht).2,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (h t ht).1,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [show x * (⟨t,g⟩ : F.Time) = ⟨x.t+t,x.g*g⟩ from rfl]
  simp only [div_eq_mul_inv, one_mul]
  ac_rfl

lemma lintegral_arch_potential (w : IPlace F) (x : F.Time)
    {f : F.Time → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal x.R * (∫⁻ y, f (x*y) ∂gamma F (.infinite w)) =
      ((∫⁻ t, f ⟨t,x.g⟩ / ENNReal.ofReal |Real.exp (-t) - Real.exp (-x.t)|) +
       (∫⁻ t, f ⟨t,x.g*w.conjOver ℚ⟩ / ENNReal.ofReal |Real.exp (-t) - -Real.exp (-x.t)|)) / 2 := by
  rw [lintegral_gamma_infinite _ (by fun_prop), mul_add, ENNReal.add_div]
  congr 1
  · rw [ray_change x f 1 idDensity (fun t => |Real.exp (-t) - Real.exp (-x.t)|), mul_one]
    intro t ht
    have h : 0 < |1 - Real.exp (-t)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (by simpa using ht)))
    rw [neg_add, Real.exp_add, abs_sub_comm, ← mul_one_sub, abs_mul,
      abs_of_pos (Real.exp_pos _), Real.exp_neg]
    exact ⟨by positivity, by unfold TimeType.R idDensity; field_simp⟩
  · rw [ray_change x f _ conjDensity (fun t => |Real.exp (-t) - -Real.exp (-x.t)|)]
    intro t _
    rw [neg_add, Real.exp_add, sub_neg_eq_add, add_comm, ← mul_one_add, abs_of_pos (by positivity),
      Real.exp_neg]
    exact ⟨by positivity, by unfold TimeType.R conjDensity; field_simp⟩

lemma ofReal_potential_infinite (w : IPlace F) (hp : 0 ≤ p)
    (hi : Integrable (fun y ↦ p.down F (x*y)) (gamma F (.infinite w))) :
    ENNReal.ofReal (potential F (.infinite w) p x) =
      ((∫⁻ t, ENNReal.ofReal (p.down F ⟨t,x.g⟩) /
          ENNReal.ofReal |Real.exp (-t) - Real.exp (-x.t)|) +
       (∫⁻ t, ENNReal.ofReal (p.down F ⟨t,x.g*w.conjOver ℚ⟩) /
          ENNReal.ofReal |Real.exp (-t) - -Real.exp (-x.t)|)) / 2 := by
  rw [ofReal_potential _ hp hi]
  exact lintegral_arch_potential w x ((p.measurable_down F).ennreal_ofReal)

lemma potential_eq_zero_of_color (w : Place F)
    (h : ∀ y : F.Time, y.g • w = x.g • w → p.down F y = 0) :
    potential F w p x = 0 := by
  have e : (fun y ↦ p.down F (x*y)) =ᵐ[gamma F w] 0 := by
    filter_upwards [ae_gamma_smul F w] with y hy
    apply h
    change (x.g*y.g) • w = _
    rw [mul_smul, hy]
  rw [potential, integral_congr_ae e]
  simp

lemma potential_eq_zero_finite (w : FPlace F)
    (h : ∀ y ∈ orbit w x, p.down F y = 0) :
    potential F (.finite w) p x = 0 := by
  have e : (fun y ↦ p.down F (x*y)) =ᵐ[gamma F (.finite w)] 0 := by
    filter_upwards [ae_gamma_mem_deck w] with y hy
    exact h _ (by simpa [orbit, SameOrbit])
  rw [potential, integral_congr_ae e]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
