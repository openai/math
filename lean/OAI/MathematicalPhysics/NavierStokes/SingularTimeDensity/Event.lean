module

public import OAI.MathematicalPhysics.NavierStokes.SingularTimeDensity.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Statement
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Curl
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Holder
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Unforced
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Limit
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Place
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Scale


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.LorentzSpace
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace SingularTimeDensity

open Set Filter _root_.MeasureTheory
open scoped FastVector FastLp FastSob ContDiff Topology
open LerayHopf

@[expose] public section

/-- Normalization at scale r and viscosity ν. -/
abbrev zoom (ν r : ℝ) {k : ℕ} := SobolevSolution.rescale (k := k) (r / ν) r 0

/-- Low-high decomposition, paying homogeneous H¹ on the low part. -/
def Cheap (f : H0) (ε : ℝ) : Prop :=
  ∃ l : H1, gradNorm l ≤ ε ∧ ‖f - toH0 l‖ ≤ ε

/-- Template pass criterion. -/
def Wins (f : Sobolev 3 R3) (T ε C : ℝ) : Prop :=
  ∀ {g : H0} {δ}, δ ≤ ε →
    ∀ {ν r}, 0 < ν → 0 < r → Cheap (zoom ν r g - toH0 f) ε →
      ∀ {O}, Metric.closedBall 0 (C * r) ⊆ O → ∀ {n},
        r ^ 2 / ν * T * 2 ^ n ∈ Icc 1.4 1.6 → n ∈ compulsory g δ O ν

/-- Scale a seed or strong solution snapshot out. -/
abbrev pulse (a r : ℝ) : H3 →L[ℝ] H3 :=
  SobolevSolution.rescale (k := 3) (a / r) r⁻¹ 0

lemma zoom_toH0 (ν : ℝ) {r : ℝ} (hr : 0 < r) {k} (f : Sobolev k R3) :
    toH0 (zoom ν r f) = zoom ν r (toH0 f) := by
  unfold zoom
  rw [rescale_def, rescale_def, map_smul, toH0_dilate hr]

lemma norm_zoom {ν r : ℝ} (hv : 0 < ν) (hr : 0 < r) (g : H0) :
    ‖g‖ = Real.sqrt r * (ν * ‖zoom ν r g‖) := by
  rw [zoom, rescale_def, norm_smul, Real.norm_of_nonneg (by positivity), norm_dilate hr]
  field_simp

lemma zoom_pulse {r : ℝ} (hr : 0 < r) (ν a : ℝ) (f : H3) :
    zoom ν r (toH0 (pulse a r f)) = (a / ν) • toH0 f := by
  rw [← zoom_toH0 _ hr, zoom, pulse,
    SobolevSolution.rescale_comp (by decide) _ _ (inv_pos.mpr hr) hr,
    inv_mul_cancel₀ hr.ne', smul_zero, add_zero, SobolevSolution.rescale_one (by decide),
    map_smul, show r / ν * (a / r) = a / ν by field_simp]

end

namespace Windows

open ViscosityControl Events

/-! ## Existence and restart -/

variable {ν r δ : ℝ} {n : ℕ} {g : H0} {u : ℝ → H0}

lemma not_regular {O} (h : EventIn ν n O u) : ¬ Regular n u := by
  obtain ⟨s, -, f, -, e, _, first, hw, -, follow⟩ := h
  rintro ⟨I, hI, hsub, v, hv, hae⟩
  let p : ℝ × R3 := (s + e.1, e.2)
  let B := ‖v p.1 p.2‖ + 1
  have mem : I ×ˢ (univ : Set R3) ∈ 𝓝 p :=
    (hI.prod isOpen_univ).mem_nhds ⟨hsub (interior_subset hw), trivial⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem mem <|
    (hv.continuousOn.continuousAt mem).norm.eventually <|
      gt_mem_nhds (show ‖v p.1 p.2‖ < B from lt_add_one _))
  obtain ⟨t, ht, tr, x, xr, big⟩ := (first.singular_iff e.2).mpr rfl r hr B
  have ball : (s + t, x) ∈ Metric.ball p r := by
    change max (dist (s + t) (s + e.1)) (dist x e.2) < r
    rwa [dist_add_left, dist_comm t, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.2),
      dist_eq_norm, max_lt_iff, and_iff_right tr]
  have hi : s + t ∈ I := (hb ball).1.1
  have cont : Continuous (v (s + t)) :=
    hv.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hi, trivial⟩)
  have ha := hae _ hi
  rw [follow _ ⟨ht.1.le, ht.2⟩, toH0_coe] at ha
  have eq := HartleySpace.coe_eq cont ha.symm
  beta_reduce at big
  rw [eq] at big
  exact lt_asymm big (hb ball).2

public lemma compulsory_possible
    (hg : Solenoidal g) (hd : 0 ≤ δ) (hv : 0 < ν) :
    compulsory g δ univ ν ⊆ possible g δ ν := by
  obtain ⟨u, hu⟩ := exists_solution hv hg
  have pert : Perturbed ν δ g u := by
    refine ⟨toH0 (0 : H3), ?_⟩
    rw [toH0_coe, funext (HartleySpace.zero_apply order3), map_zero, add_zero]
    exact ⟨Solenoidal.zero, ⟨mul_nonneg hd hv.le, fun t ht => by simp [not_lt.mpr ht.le]⟩, hu⟩
  exact fun _ h => ⟨u, pert, not_regular (h u pert)⟩

/-- Weak-$L^3$ perturbations of size $δν$ normalize to size $δ$. -/
lemma weak_zoom (hv : 0 < ν) (hr : 0 < r) (h : WeakThree g (δ * ν)) :
    WeakThree (zoom ν r g) δ := by
  have w := (h.zoom hr 0).smul (inv_pos.mpr hv)
  rw [mul_comm δ, inv_mul_cancel_left₀ hv.ne'] at w
  apply w.congr
  rw [zoom, rescale_def]
  filter_upwards [LerayHopf.smul_ae (r / ν)
    (HartleySpace.dilate r g), HartleySpace.dilate_ae hr g] with x hx hy
  rw [hx, hy, zero_add, smul_smul, mul_comm, div_eq_mul_inv]

/-- At time `s` the weak solution admits an H³ restart that it follows strongly. -/
structure Follows (u : ℝ → H0) (ν s : ℝ) (w : H3) : Prop where
  solenoidal : Solenoidal w
  follows {t : ℝ} : 0 ≤ t → t < SobolevSolution.lifespan ν 1 w →
    u (s + t) = toH0 (SobolevSolution.solution ν 1 w t)

variable {w : H3} {a b s : ℝ}

/-- Viscosity matching condition for `push`. -/
lemma match_visc : ν * (r⁻¹) ^ 2 = (ν / r ^ 2) * 1 := by rw [mul_one, div_eq_mul_inv, inv_pow]

lemma unzoom (hv : 0 < ν) (hr : 0 < r)
    (h : Follows (fun t => zoom ν r (u (r ^ 2 / ν * t))) 1 s w) :
    Follows u ν (s / (ν / r ^ 2)) (push (ν / r ^ 2) r⁻¹ 0 w) := by
  have inj : Function.Injective (zoom ν r (k := 0)) := by
    refine (injective_iff_map_eq_zero _).mpr (fun g hg => ?_)
    rw [← norm_eq_zero, norm_zoom hv hr g, hg, norm_zero, mul_zero, mul_zero]
  have i := inv_pos.mpr hr
  have b : 0 < ν / r ^ 2 := by positivity
  refine ⟨SobolevSolution.solenoidal_rescale _ i _ h.solenoidal, ?_⟩
  intro t ht hl
  have rz := resize one_pos b i match_visc
  rw [push, rz.lifespan_iff three] at hl
  apply inj
  rw [push, rz.solution_eq three _ ht hl, show ν / r ^ 2 / r⁻¹ = ν / r by field_simp,
    ← pulse, zoom_pulse hr, div_self hv.ne', one_smul, ← h.follows (by positivity) hl]
  rw [show r ^ 2 / ν * (s + ν / r ^ 2 * t) = s / (ν / r ^ 2) + t by field_simp]

/-- A restart of the weak solution is close to the template in sup norm,
after zooming. The new lifespan and state in original coordinates are
handled by strong solution scaling (`Resize.lifespan_iff`, `Resize.solution_eq`). -/
lemma test_restart
    {f : H3} (hf : Solenoidal f) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ {ν r δ g u}, δ ≤ ε → 0 < ν → 0 < r →
      Cheap (zoom ν r g - toH0 f) ε → Perturbed ν δ g u →
      ∃ s ∈ Ioc 0 η, ∃ w : H3, Solenoidal w ∧ ‖toSup (w - f)‖ ≤ η ∧
        Follows u ν (s / (ν / r ^ 2)) (push (ν / r ^ 2) r⁻¹ 0 w) := by
  obtain ⟨ε, he, restart⟩ := place hf hη
  refine ⟨ε, he, ?_⟩
  rintro ν r δ g u hd hv hr ⟨l, hl, hi⟩ ⟨h, -, weak, hu⟩
  have near : Near (zoom ν r (g + h) - toH0 f) ε := by
    refine ⟨l, zoom ν r g - toH0 f - toH0 l, zoom ν r h, ?_, hl, hi,
      (weak_zoom hv hr weak).mono hd⟩
    rw [map_add]
    abel
  obtain ⟨s, hs, w, hw, hnorm, agree⟩ := restart near (LerayHopf.normalize hu hr)
  exact ⟨s, hs, w, hw, hnorm, unzoom hv hr ⟨hw, agree⟩⟩

/-! ## Regular window test -/

lemma Follows.regular (h : Follows u ν s w)
    (hv : 0 < ν) (ha : 0 < a) (ab : a < b) (hl : b < SobolevSolution.lifespan ν 1 w)
    (hw : window n ⊆ {t | t - s ∈ Ioo a b}) :
    Regular n u := by
  refine ⟨_, isOpen_Ioo.preimage (continuous_id.sub continuous_const), hw,
    fun t => SobolevSolution.solution ν 1 w (t - s), ?_, ?_⟩
  · have m := SobolevSolution.unforced_bridge le_rfl hv 1 h.solenoidal
    let F : ℝ × R3 → ℝ × R3 := fun p => (p.1 - s, p.2)
    have hF : MapsTo F ({t | t - s ∈ Ioo a b} ×ˢ univ) (Icc a b ×ˢ univ) :=
      fun _ hp => ⟨Ioo_subset_Icc_self hp.1, trivial⟩
    have comp := (m.classical ha.le ab hl (.inl ha)).smooth.comp
      (show ContDiff ℝ ∞ F by unfold F; fun_prop).contDiffOn hF
    exact comp
  · intro t ht
    change t - s ∈ Ioo a b at ht
    have eq := h.follows (ha.trans ht.1).le ((EReal.coe_lt_coe ht.2).trans hl)
    rw [add_sub_cancel] at eq
    rw [eq, toH0_coe]

lemma regular_window (hb : 0 < b) (hs : s ∈ Ioc 0 0.25)
    (hw : b * (2 ^ n)⁻¹ ∈ Icc 0.5 2) :
    window n ⊆ {t | t - s / b ∈ Ioo (0.125 / b) (9 / b)} := by
  intro t ht
  rw [mem_ofPred, mem_Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add, ← add_div, ← add_div,
    div_lt_iff₀' hb, lt_div_iff₀' hb]
  constructor
  · linear_combination hs.2 + hw.1 + b * ht.1
  · linear_combination hs.1 + 2 * hw.2 + b * ht.2

/-- No possible window where the normalized datum itself is cheap. -/
public lemma miss :
    ∃ ε > 0, ∀ {g : H0} {δ}, δ ≤ ε →
      ∀ {ν r}, 0 < ν → 0 < r → Cheap (zoom ν r g) ε →
        ∀ {n}, ν / r ^ 2 * (2 ^ n)⁻¹ ∈ Icc 0.5 2 → n ∉ possible g δ ν := by
  -- If the restart is small, it stays regular through time 9 past
  -- the restart in unit-viscosity coordinates, covering the window.
  obtain ⟨a, ha, short⟩ := BoundedMild.short one_pos
  obtain ⟨ε, he, restart⟩ := test_restart
    (show Solenoidal (0 : H3) by rw [funext (HartleySpace.zero_apply order3)]; exact .zero)
    (show 0 < min 0.25 (a / Real.sqrt 9) by positivity)
  refine ⟨ε, he, ?_⟩
  rintro g δ hd ν r hv hr cheap n hw ⟨u, hu, bad⟩
  obtain ⟨s, hs, w, -, wn, follow⟩ :=
    restart hd hv hr (by simpa only [map_zero, sub_zero] using cheap) hu
  rw [sub_zero] at wn
  have b : 0 < ν / r ^ 2 := by positivity
  -- We actually have strong evolution through the window; deduce smoothness.
  apply bad
  refine follow.regular hv ?_ ?_ ?_ (regular_window b ⟨hs.1, (le_min_iff.mp hs.2).1⟩ hw)
  · positivity
  · gcongr; norm_num
  · rw [push, (resize one_pos b (inv_pos.mpr hr) match_visc).lifespan_iff three,
      mul_div_cancel₀ _ b.ne', ← BoundedMild.lifespan_toLp
        (SobolevSolution.good_polynomial three) one_pos]
    have small : Real.sqrt 9 * ‖toSup w‖ ≤ a :=
      (le_div_iff₀' (by positivity)).mp (le_min_iff.mp wn).2
    exact (short _ (by norm_num) small).1

/-! ## Singular window test -/

lemma hit_window {T t : ℝ} (hb : 0 < b) (hs : s ∈ Ioc 0 (T / 10)) (ht : |t - T| ≤ T / 10)
    (hw : b⁻¹ * T * 2 ^ n ∈ Icc 1.4 1.6) :
    s / b + t / b ∈ interior (window n) := by
  have hr : 0 < (2 : ℝ) ^ n := by positivity
  rw [window, interior_Icc, mem_Ioo, ← one_div, div_lt_iff₀ hr, ← mul_div_assoc, mul_one,
    lt_div_iff₀ hr]
  obtain ⟨lo, hi⟩ := abs_le.mp ht
  constructor
  · linear_combination (b⁻¹ * 2 ^ n) * (hs.1 + lo) + 0.9 * hw.1
  · linear_combination (b⁻¹ * 2 ^ n) * (hs.2 + hi) + 1.2 * hw.2

variable {C : ℝ}

lemma strong_hits {e : Event}
    (h : StableCascade.FirstSingularity C (BoundedMild.lifespan 1 (toSup w))
      (BoundedMild.velocity 1 (toSup w)) e) :
    Hits C 1 w e := by
  have life := (BoundedMild.lifespan_toLp
    (SobolevSolution.good_polynomial three) one_pos w).symm.trans h.lifespan
  refine ⟨h.envelope.congr ?_, life⟩
  intro t ht
  have hl : t < SobolevSolution.lifespan 1 1 w := by rw [life]; exact EReal.coe_lt_coe ht.2
  exact BoundedMild.velocity_toLp (SobolevSolution.good_polynomial three) one_pos ht.1.le hl

/-- Tiny sup perturbations hit very near the reference event time. -/
lemma basin {f : H3} (hf : Solenoidal f) (h : StableCascade.StableInSup 1 C (toSup f)) :
    ∃ T > 0, ∃ d > 0, ∀ {w : H3}, Solenoidal w → ‖toSup (w - f)‖ ≤ d →
      ∃ e, Hits C 1 w e ∧ |e.1 - T| ≤ T / 10 := by
  obtain ⟨r, hr, e, hit, α, ha, K, _, bound⟩ := h
  have sol {w : H3} (hw : Solenoidal w) : Solenoidal (toSup w) :=
    hw.congr (HartleySpace.toLp_ae order3 le_top w).symm
  have self : ‖toSup f - toSup f‖ < r := by rwa [sub_self, norm_zero]
  let T := (e (toSup f)).1
  have pos : 0 < T := (hit _ (sol hf) self).envelope.time_pos
  have hc : Continuous (fun x : ℝ => K * x ^ α) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => .inr ha.le))
  have sm : K * (0 : ℝ) ^ α < T / 10 := by rw [Real.zero_rpow ha.ne', mul_zero]; positivity
  obtain ⟨d, hd, hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (gt_mem_nhds hr) (hc.continuousAt.eventually (gt_mem_nhds sm)))
  refine ⟨T, pos, d, hd, ?_⟩
  intro w hw wn
  rw [map_sub] at wn
  have mem : ‖toSup w - toSup f‖ ∈ Metric.closedBall 0 d := by
    rwa [Metric.mem_closedBall, dist_zero_right, norm_norm]
  obtain ⟨small, error⟩ := hd' mem
  refine ⟨_, strong_hits (hit _ (sol hw) small), ?_⟩
  rw [← Real.dist_eq]
  exact le_trans (le_max_left _ _)
    ((bound _ _ (sol hw) (sol hf) small self).trans error.le)

/-- A compact seed whose copies force singular windows
if the error after zoom is cheap. -/
public lemma template [StableCascade.EventTheory] [StableCascade.StableSingularityTheorem] (m : ℕ) :
    ∃ f, TestCenter f ∧ HasVanishingMoments m f ∧
      ∃ T > 0, ∃ ε > 0, ∃ C > 0, Wins f T ε C := by
  obtain ⟨f, f', _, sol, smooth, compact, moment, eq, -, C, hc, -, sup, -⟩ :=
    StableSingularityTheorem.result 1 one_pos m
  have eq' : f' = toSup f := Lp.ext (eq.trans (HartleySpace.toLp_ae order3 le_top f).symm)
  obtain ⟨T, pos, d, hd, basin'⟩ := basin sol (eq' ▸ sup)
  obtain ⟨ε, he, restart⟩ := test_restart sol (show 0 < min (T / 10) d by positivity)
  refine ⟨f, ⟨sol, smooth, compact⟩, moment, T, pos, ε, he, C, hc, ?_⟩
  intro g δ hδ ν r hv hr cheap O hO n window u hu
  obtain ⟨s, hs, w, hw, wn, follow⟩ := restart hδ hv hr cheap hu
  obtain ⟨e, hits, near⟩ := basin' hw (le_min_iff.mp wn).2
  have b : 0 < ν / r ^ 2 := by positivity
  have pushes := hits_push one_pos b (inv_pos.mpr hr) match_visc 0 le_rfl hits
  refine ⟨_, (div_pos hs.1 b).le, _, follow.solenoidal, _, _, pushes.first hv, ?_, ?_, ?_⟩
  · exact hit_window b ⟨hs.1, (le_min_iff.mp hs.2).1⟩ near (by rwa [inv_div])
  · apply hO
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖r⁻¹⁻¹ • (e.2 - 0)‖ ≤ _
    rw [inv_inv, sub_zero, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hits.loc hr.le
  · exact fun t ht => follow.follows ht.1 (by rw [pushes.life]; exact EReal.coe_lt_coe ht.2)

end Windows

end SingularTimeDensity

end

end OAI.MathematicalPhysics.NavierStokes
