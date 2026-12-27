module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Endpoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Sector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankApproxSector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Stretched
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Real Filter
open scoped Topology ENNReal

namespace BSD.P3.Vol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]

/-- Soft weights already give stretched-exponential cost decay:

* target an error like `exp (-h)`, where `h` could be a small
  positive power of minus the weight;
* if `t` is sufficiently large, absorb the polynomial cost bound
  into an `exp (t/4)` loss;
* otherwise the targeted cost precision is available just from
  the weight condition.
-/
theorem Soft.stretched {I : Type*} {u w t : I → ℝ}
    {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (hf : Soft u (fun i => -w i) f) (ht : ∀ i, 0 ≤ t i) :
    Stretched u w (fun i => ocost (f i) (-t i) * ENNReal.ofReal (exp (-(t i / 4)))) := by
  obtain ⟨P, hP⟩ := weight_iff.mp hf.weight
  obtain ⟨Q, hQ⟩ := hf.bound
  have q : Poly id (fun x : ℝ => Q (x+x)) := ((Poly.refl id).add (.refl _)).growth Q
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    q.eventually_lt_exp_mul tendsto_id (ε := 1/8) (by norm_num)
  refine ⟨2 * (P.comp (Growth.id + Growth.id) + Growth.const T + 8 * Growth.id),
    fun i h hh hu hw => ?_⟩
  have hw₀ : 0 ≤ w i := (Growth.nonneg _ _).trans hw
  rw [Growth.mul_apply, Growth.two_apply, Growth.add_apply, Growth.add_apply, Growth.comp_apply, Growth.add_apply,
    Growth.mul_apply, Growth.ofNat_apply, Growth.const_apply, Growth.id_apply,
    max_eq_right (zero_le_one.trans hh)] at hw
  rcases le_total (t i) (w i / 2) with le | le
  · have p : -w i + P (|u i| + h) ≤ -t i := by
      linarith only [le, hw, P.mono (add_le_add_left hu h), abs_nonneg T, hh]
    exact (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
      (exp_le_one_iff.mpr (by linarith only [ht i])))).trans <|
        (ocost_mono _ p).trans (hP i h hh)
  · have le : |T| + 8*h ≤ t i := by linarith only [hw, le, P.nonneg (h+h)]
    have q' : ocost (f i) (-t i) ≤ ENNReal.ofReal (exp (1/8 * t i)) :=
      (ocost_mono _ (show -w i - t i ≤ -t i by linarith only [hw₀])).trans <|
        (hQ i _ (ht i)).trans <| ENNReal.ofReal_le_ofReal <|
          (Q.mono (add_le_add_left (show |u i| ≤ t i by
            linarith only [hu, hh, le, abs_nonneg T]) _)).trans <|
              (le_abs_self _).trans (hT _ (by linarith only [le, hh, le_abs_self T])).le
    refine (mul_le_mul_left q' _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [le, abs_nonneg T]))

theorem Soft.stretched_int {I : Type*} {u w t : I → ℝ}
    {X Y : ℤ × I → C} {f : ∀ i, X i ⟶ Y i}
    (hf : Soft (fun i => u i.2) (fun i => -(w i.2 + |(i.1 : ℝ)|)) f)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) :
    Stretched u w (fun i =>
      (∑' n, ocost (f (n,i)) (-t i)) * ENNReal.ofReal (exp (-(t i / 4)))) := by
  have p : Poly (fun i : ℤ × I => |u i.2| + abs (w i.2 + |(i.1 : ℝ)|)) (fun i => (i.1 : ℝ)) :=
    (Poly.refl _).of_le' fun i => by
      rw [abs_of_nonneg (add_nonneg (hw _) (abs_nonneg _))]
      exact (le_add_of_nonneg_left (hw _)).trans (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨Q,hQ⟩ := (hf.stretched (fun i => ht i.2)).mul_poly (p.abs.growth intFee)
  refine ⟨Q, fun i h hh hu hw' => ?_⟩
  beta_reduce
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_of_intFee fun n =>
    hQ (n,i) h hh hu (hw'.trans (le_add_of_nonneg_right (abs_nonneg _)))

private theorem unscale {I : Type*} {w u : I → ℝ} {f : I → ℝ≥0∞}
    {b : ℝ} (hb : 0 < b)
    (hf : Stretched u (fun i => b * w i) f) : Stretched u w f := by
  refine hf.lower_poly (Growth.const b⁻¹ * Growth.id) (fun i => ?_)
  rw [Growth.mul_apply, Growth.const_apply, abs_of_pos (inv_pos.mpr hb), le_inv_mul_iff₀ hb]
  exact (le_max_right ..).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_max_right ..))

variable {X Y : ℤ × ℂ → C} {f : ∀ i, X i ⟶ Y i} {b : ℝ}

theorem Soft.course_sharp (hb : 0 < b)
    (hf : Soft (fun i => ell ‖i.2‖) (fun i => Course b i.2 - |(i.1 : ℝ)|) f) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Q : Growth, ∀ z : ℂ, Q (ell ‖z‖) ≤ z.re → ∀ t : ℝ, 0 ≤ t →
      (∑' n, ocost (f (n,z)) (-t)) ≤
        ENNReal.ofReal (exp (-(z.re ^ δ)) * exp (t/4) / (1+‖z‖)^2) := by
  let I := {z : ℂ // 0 ≤ z.re} × {t : ℝ // 0 ≤ t}
  let r (i : ℤ × I) := (i.1, i.2.1.val)
  let u (i : I) := ell ‖i.1.val‖
  let w (i : I) := i.1.val.re
  have g : Soft (fun i => u i.2) (fun i => -(b * w i.2 + |(i.1 : ℝ)|)) (fun i => f (r i)) :=
    (hf.reindex r).of_le (fun i => by
      dsimp [r, w]
      rw [Course.right b i.2.1.property, neg_mul, neg_add, sub_eq_add_neg])
  have s := unscale hb <| g.stretched_int (fun i => mul_nonneg hb.le i.1.property)
    (t := fun i => i.2.val) (fun i => i.2.property)
  have p : Moderate u (fun i ↦ ‖i.1.val‖) := Poly.refl u
  obtain ⟨δ,hδ,Q,hQ⟩ := stretched_iff.mp <|
    s.mul_base (((Moderate.const _ 1).add p).pow 2)
  refine ⟨δ,hδ,Q,fun z hz t ht => ?_⟩
  have hz₀ : 0 ≤ z.re := (Q.nonneg _).trans hz
  rw [← div_div_eq_mul_div, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top),
    div_eq_inv_mul, ← exp_neg, ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc]
  exact hQ (⟨z,hz₀⟩,⟨t,ht⟩) (by simpa only [u, abs_of_nonneg (ell_nonneg _)] using hz)

private theorem slower {ξ δ a : ℝ} (h : ξ < δ) (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, 2 * R ^ ξ ≤ (R*a) ^ δ := by
  have t := (tendsto_rpow_atTop (sub_pos.mpr h)).atTop_mul_const
    (show 0 < a ^ δ by positivity)
  filter_upwards [t.eventually (eventually_ge_atTop 2), eventually_gt_atTop 0] with R ht hR
  rw [rpow_sub hR, div_mul_eq_mul_div, ← mul_rpow hR.le ha.le] at ht
  exact (le_div_iff₀ (by positivity)).mp ht

end BSD.P3.Vol

open MeasureTheory Metric Set BSDSpec Ports

namespace BSD.P4.Fold

open P3 Vol Jensen Wedge _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Depth

variable {P : Probe} [P.Saturated]
  {X : ℤ → Entire (Ban ℂ P)} {f : ∀ i, X i ⟶ X i}

@[expose] public section

/-- Test family in the uniform estimates. -/
structure Under (f : ∀ i, X i ⟶ X i) {Y : ℤ → Entire (Ban ℂ P)}
    (g : ∀ i, Y i ⟶ Y i) : Prop where
  nuc : ∀ i, NSeries (g i - 𝟙 _)
  cost : ∀ z t, 0 ≤ t → jointCost g z t ≤ jointCost f z (t+1)

structure UniformTaper (f : ∀ i, X i ⟶ X i) : Prop where
  tapered : ∃ ξ ∈ Ioo (0:ℝ) 1, ∀ β ∈ Ioo (0:ℝ) 1, ∀ᶠ R : ℝ in atTop,
    ∀ {Y : ℤ → Entire (Ban ℂ P)} (g : ∀ i, Y i ⟶ Y i), Under f g →
    (∫⁻ z in closedBall (R:ℂ) (β * R), absSum g z) ≤ ENNReal.ofReal (exp (-(R ^ ξ)))
  growth : ∃ m : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ {Y : ℤ → Entire (Ban ℂ P)} (g : ∀ i, Y i ⟶ Y i), Under f g →
    (∫⁻ z in closedBall 0 R, absSum g z) ≤ ENNReal.ofReal (R^m)

lemma Under.self (hn : ∀ i, NSeries (f i - 𝟙 _)) : Under f f :=
  ⟨hn, fun _ _ _ ↦ ENNReal.tsum_le_tsum (fun _ ↦ ocost_mono _ (by linarith))⟩

lemma Under.sector {Y : ℤ → Entire (Ban ℂ P)} {g : ∀ i, Y i ⟶ Y i}
    (hu : Under f g) (h : Sector f) : Sector g where
  nuc := hu.nuc
  growth := by
    obtain ⟨p,hp⟩ := h.growth
    refine ⟨p.comp (Growth.id + 1), fun z t ht => (hu.cost z t ht).trans ?_⟩
    have hs : 0 ≤ ‖z‖ + t := by positivity
    simpa [hs,← add_assoc] using hp z (t+1) (by positivity)
  decay := by
    obtain ⟨x,K,hK,h⟩ := h.decay
    refine ⟨x,K*Real.exp (1/4),by positivity,fun z hz t ht => (hu.cost _ _ ht).trans ?_⟩
    refine (h z hz (t+1) (by positivity)).trans_eq ?_
    rw [add_div,exp_add,mul_comm (exp (t/4)),mul_assoc]

lemma UniformTaper.self (ht : UniformTaper f) (hn : ∀ i, NSeries (f i - 𝟙 _)) :
    Pair.Tapered (absSum f) :=
  let ⟨ξ,hξ,h⟩ := ht.tapered
  ⟨ξ,hξ,fun β hβ ↦ (h β hβ).mono (fun _ h ↦ h f (.self hn))⟩

end

/-- Weight bound for every test family from a joint cost bound. -/
private lemma Under.weight {Y : ℤ → Entire (Ban ℂ P)} {g : ∀ i, Y i ⟶ Y i}
    (hu : Under f g) {z : ℂ} {M : ℝ}
    (h : ∀ t, 0 ≤ t → jointCost f z t ≤ ENNReal.ofReal (M * exp (t/4))) :
    weight (seriesCurve g) z ≤ ENNReal.ofReal (7 * Real.exp (1/4) * M) := by
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  refine weight_le fun t ht ↦ (hu.cost z t ht).trans ((h _ (by positivity)).trans_eq ?_)
  rw [add_div, exp_add]
  congr 1
  ring

private def c := 7 * Real.exp (1/4)

private lemma cp : 0 < c := by unfold c; positivity

private def EastEstimate (f : ∀ i, X i ⟶ X i) :=
  ∃ ξ ∈ Ioo (0:ℝ) 1, ∀ β ∈ Ioo (0:ℝ) 1, ∀ᶠ R : ℝ in atTop,
    ∀ {Y : ℤ → Entire (Ban ℂ P)} (g : ∀ i, Y i ⟶ Y i), Under f g →
    (∫⁻ z in closedBall (R:ℂ) (β * R), absSum g z) ≤ ENNReal.ofReal (exp (-(R ^ ξ))) ∧
    avg (seriesCurve g) 0 β R ≤ ENNReal.ofReal (exp (-(R ^ ξ)))

private lemma uniform (he : EastEstimate f)
    (hg : ∃ p : Growth, ∀ z t, 0 ≤ t → jointCost f z t ≤ ENNReal.ofReal (p (‖z‖+t))) :
    UniformTaper f := by
  obtain ⟨ξ,hξ,he⟩ := he
  refine ⟨⟨ξ,hξ,fun β hb ↦ (he β hb).mono (fun _ h _ g hu ↦ (h g hu).1)⟩, ?_⟩
  obtain ⟨p,hp⟩ := hg
  let q : Growth := Growth.const Curve.diskC *
    (1 + Growth.const c * (Det.smooth p).comp (Growth.const 6 * Growth.id)) * Growth.id ^ 2
  obtain ⟨m,hm⟩ := ((Poly.refl id).growth q).eventually_lt_pow tendsto_id
  have hb : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  refine ⟨m, ?_⟩
  filter_upwards [he _ hb, hm, eventually_gt_atTop 0] with R he hm hR Y g hu
  have ha := (he g hu).2.trans (ENNReal.ofReal_le_one.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hw : ∀ w ∈ ball 0 (6*R), weight (seriesCurve g) w ≤
      ENNReal.ofReal (c * Det.smooth p (6*R)) := by
    intro w hw
    have hn : ‖w‖ < 6*R := by simpa using hw
    refine hu.weight (fun t ht ↦ (hp w t ht).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_comm]
    exact (p.mono (by gcongr)).trans (Det.smooth_spec p (by positivity) ht)
  have hd := (isCurve hu.nuc).disk 0 hb hR hw
  have h := (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).mp (le_trans le_self_add hd)
  refine h.trans (le_trans (mul_le_mul_left (mul_le_mul_right (add_le_add ha le_rfl) _) _) ?_)
  have := cp
  have := Curve.diskCp
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa [q,hR.le,abs_of_pos cp,abs_of_pos Curve.diskCp] using
    (le_abs_self (q R)).trans hm.le

private lemma east_of {δ : ℝ} (hd : 0 < δ) (Q : Growth)
    (h : ∀ z : ℂ, Q (ell ‖z‖) ≤ z.re → ∀ t : ℝ, 0 ≤ t →
      jointCost f z t ≤ ENNReal.ofReal (exp (-(z.re ^ δ)) * exp (t/4) / (1+‖z‖)^2)) :
    EastEstimate f := by
  obtain ⟨ξ,hξ,hmin⟩ := exists_between (lt_min hd zero_lt_one)
  obtain ⟨hδ,hξ'⟩ := lt_min_iff.mp hmin
  refine ⟨ξ,⟨hξ,hξ'⟩,fun β hβ ↦ ?_⟩
  obtain ⟨α,ha,hs,ε,hε,hm⟩ := sector_margin hβ
  obtain ⟨N,hN⟩ := eventually_atTop.mp <|
    ((Poly.refl ell).growth Q).eventually_lt_mul tendsto_id hε
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_id.const_mul_atTop hs.cp).eventually (eventually_ge_atTop N),
    slower hδ (mul_pos hε hs.cp),
    (tendsto_exp_atTop.comp (tendsto_rpow_atTop hξ)).eventually
      (eventually_ge_atTop (hs.areaC 2 * c))]
    with R hR hN' slow large Y g hu
  let L := c * exp (-(2 * R ^ ξ))
  have hL : 0 ≤ L := mul_nonneg cp.le (exp_pos _).le
  have hA : hs.areaC 2 * L ≤ exp (-(R ^ ξ)) := by
    unfold L
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show _ ≤ exp (R ^ ξ) from large) (exp_pos _).le).trans_eq
      (by rw [← exp_add]; congr 1; ring)
  have hdec (z : ℂ) (hz : hs.c * R ≤ ‖z‖) (harg : |z.arg| < π / (2*α)) :
      weight (seriesCurve g) (0+z) ≤ ENNReal.ofReal (L * ‖z‖ ^ (-(2:ℝ))) := by
    have hn := hm z harg
    have hp := zero_lt_one.trans_le hR
    have : 0 < ‖z‖ := (mul_pos hs.cp hp).trans_le hz
    have qz := (le_abs_self _).trans ((hN _ (hN'.trans hz)).le.trans hn)
    have hz' : R * (ε * hs.c) ≤ z.re := by
      rw [mul_comm, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hz hε.le).trans hn
    have dz := slow.trans (rpow_le_rpow (mul_pos hp (mul_pos hε hs.cp)).le hz' hd.le)
    rw [zero_add, show L * _ = c * (exp (-(2 * R ^ ξ)) / ‖z‖^2) by
      rw [rpow_neg (by positivity), rpow_two, div_eq_mul_inv, ← mul_assoc]]
    refine hu.weight (fun t ht ↦ (h z qz t ht).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_mul_eq_mul_div]
    gcongr
    linarith
  obtain ⟨hi,havg⟩ := hs.area (isCurve hu.nuc) hR ha le_rfl hL hdec
  rw [zero_add] at hi
  exact ⟨hi.trans (ENNReal.ofReal_le_ofReal hA), havg.trans (ENNReal.ofReal_le_ofReal hA)⟩

public section

theorem uniformTaper_of_soft {b : ℝ} (hb : 0 < b)
    (hf : Soft (fun i : ℤ × ℂ => ell ‖i.2‖) (fun i => Course b i.2 - |(i.1:ℝ)|)
      (fun i => (Entire.eval i.2).map (f i.1) - 𝟙 _)) :
    UniformTaper f := by
  obtain ⟨δ,hd,Q,h⟩ := hf.course_sharp hb
  exact uniform (east_of hd Q h) (hf.course_growth hb.le)

theorem RapidBounds.uniformTaper {A : Paired.Pair (Entire (Ban ℂ P)) ℤ}
    (h : RapidBounds A) : UniformTaper A.blocks.p :=
  let ⟨_,hb,hw⟩ := h.pivot_soft
  uniformTaper_of_soft hb hw

theorem Strict.uniformTaper {Q : Paired.Pair (EntCat (Ban ℂ P)) ℤ}
    (h : Strict Ban.rank Q) (s : Speed) :
    UniformTaper (realize Q s).blocks.p :=
  (h.rapidBounds s).uniformTaper

/-- Stretched-exponential bound for right disk integrals. -/
theorem Strict.tapered {Q : Paired.Pair (EntCat (Ban ℂ P)) ℤ}
    (h : Strict Ban.rank Q) (s : Speed) :
    Pair.Tapered (absSum (realize Q s).blocks.p) :=
  (h.uniformTaper s).self (h.sector s).nuc

end
end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer
