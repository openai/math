module

public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.MovingLoop
import OAI.Analysis.Harmonic.SolidHarmonic.Hermite
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

namespace HarmonicTransfer.TwoRegionControl

open Program Analysis.AsymptoticField VJet Assembly
open scoped FastNormed FastVector FastRealJet FastCol FastVJet

noncomputable section

variable [Scale]

lemma cpair [HarmTheory] [HarmColShift] (m k : ℕ) (hk : 2 * (m + m) + 4 ≤ k) :
    ∃ L : (Coef m × Coef m) →L[𝓡] Coef k,
      ‖L‖ ≤ 1 ∧ ∀ j, (ccut m (L j), ccut m (ctranslate (asymptoticUnitVec 2) (L j))) = j := by
  let p : R3 := WithLp.toLp _ (Pi.single 2 1)
  let f : VJet k →ₗ[ℝ] VJet m × VJet m :=
    ((cut m).prod ((cut m).comp (translate p))).toLinearMap
  have hf : Function.Surjective f :=
    pair_cut_surjective (p := p) hk (by simp [p]) (by simp [p])
  obtain ⟨l, hl⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨actCLM _ _ (fixed l.toContinuousLinearMap), ?_, fun j => ?_⟩
  · rw [norm_actCLM]
    exact norm_fixed_le _
  have hp : Represents (fun _ => p.ofLp) (asymptoticUnitVec 2 : AsymptoticVector3) := vrep_unitVec _
  have h := represents_reprSeq j
  have e := (represents_fixed l.toContinuousLinearMap).actCLM (Coef k) h
  exact ((represents_ccut _ e).prod
    (represents_ccut _ (represents_ctranslate (p' := fun _ => p) hp e))).eq_of_eq h
    (.of_forall fun i => LinearMap.congr_fun hl (reprSeq j i))

/-! ## Orders of interpolation and losses at the radii of interest -/

variable [p : Params]

structure Orders (m k : ℕ) : Prop where
  two : 2 ≤ k
  pair : 2 * (m + m) + 4 ≤ k
  fits : k ≤ p.K 1040
  cost : ‖Rc / rSide‖ ^ k * ‖rSide‖ ^ 2 ≤ Real.exp (p.S 179)
  main : ‖mainRadius / rSide‖ ^ (m + 1) * ‖rSide‖ ^ 2 ≤ Real.exp (-p.B 1035)
  leak : wi 0.005 ^ (m + 1) * ‖rSide‖ ^ 2 ≤ Real.exp (-p.S 181)

lemma orders [FarApart] : ∃ m k, Orders m k := by
  let h := p.S 180 / p.S 1040
  let m := ⌈h⌉₊
  let k := 4 * m + 4
  have hu : (k : ℝ) ≤ 4 * (h + 1) + 4 := by
    unfold k
    push_cast
    gcongr
    exact (Nat.ceil_lt_add_one (by separate : 0 ≤ h)).le
  have hl : h ≤ (↑(m + 1 : ℕ) : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_succ _))
  refine ⟨m, k, by unfold k; omega, by unfold k; omega, ?_, ?_, ?_, ?_⟩
  · exact Nat.cast_le (α := ℝ) |>.mp (hu.trans (by separate))
  all_goals
    simp only [wi, scalePowerNorm, norm_div, norm_cpowN, ← Real.exp_sub, ← Real.exp_nat_mul,
      ← Real.exp_add, Real.exp_le_exp]
  · exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hu (by separate)) _) (by separate)
  all_goals
    exact le_trans (add_le_add_left (mul_le_mul_of_nonpos_right hl (by separate)) _) (by separate)

/-! ## Combining jets in side units -/

variable {m k : ℕ}

abbrev Inp := Coef 2 × Coef 2

/-! The two inputs as jets in the working coordinates (position measured
locally with scale `rSide`, velocity amplitude in slot units). -/
def want (k : ℕ) : Inp →L[𝓡] Coef k :=
  (ccut k).comp ((cscale rSide).comp (ContinuousLinearMap.fst ..))

def wantSide (k : ℕ) : Inp →L[𝓡] Coef k :=
  rSide • ((ccut k).comp (ContinuousLinearMap.snd ..))

section
variable [HarmColShift]

lemma want_cost [FarApart] (k j) : ‖want k j‖ ≤ ‖rSide‖ ^ 2 * ‖j‖ := by
  change ‖ccut k (cscale rSide j.1)‖ ≤ _
  trop [norm_ccut_le 2 k, norm_cscale_le 2 rSide, norm_fst_le j]

lemma wantSide_cost [FarApart] (k j) : ‖wantSide k j‖ ≤ ‖rSide‖ ^ 2 * ‖j‖ := by
  change ‖rSide • ccut k j.2‖ ≤ _
  trop [norm_ccut_le 2 k, norm_snd_le j]

omit p in
lemma translate_cost (j : Coef k) : ‖ctranslate (asymptoticUnitVec 2) j‖ ≤ ‖j‖ := by
  simpa using (cjet_ctranslate (p := asymptoticUnitVec 2) (R := 1)
    (j := j) (by simp [norm_asymptoticUnitVec]) le_rfl).norm

end

structure Center (m k : ℕ) where
  J : Inp →L[𝓡] Coef k
  cost (j) : ‖J j‖ ≤ ‖rSide‖ ^ 2 * ‖j‖
  main (j) : ccut m (J j) = ccut m (want k j)
  side (j) : ccut m (ctranslate (asymptoticUnitVec 2) (J j)) = ccut m (wantSide k j)

lemma center [FarApart] [HarmTheory] [HarmColShift] (h : Orders m k) :
    Nonempty (Center m k) := by
  obtain ⟨L, hc, hL⟩ := cpair m k h.pair
  let G := ((ccut m).comp (want k)).prod ((ccut m).comp (wantSide k))
  refine ⟨⟨L.comp G, fun j => ?_, fun j => congrArg Prod.fst (hL (G j)),
    fun j => congrArg Prod.snd (hL (G j))⟩⟩
  change ‖L (ccut m (want k j), ccut m (wantSide k j))‖ ≤ _
  trop [norm_ccut_le k m, hc, want_cost k j, wantSide_cost k j]

/-! ## Scaling down: the gains -/

variable [Capacity]

variable (c : Center m k)

/-- Scale to slot command radius, then pad to final degree. -/
def blend : Inp →L[𝓡] Coef degree :=
  (ccut degree).comp ((cscale (Rc / rSide)).comp c.J)

/-- Difference from side pulse in smaller coordinates. -/
def leak (r : 𝓡) : Inp →L[𝓡] Coef degree :=
  rSide⁻¹ • (ccut degree).comp
    ((cscale r).comp ((ctranslate (asymptoticUnitVec 2)).comp c.J - wantSide k))

omit [Capacity] in
lemma rc_ne : Rc ≠ 0 := (cpowN_pos _).ne'

variable [HarmColShift]

lemma blend_cost [FarApart] (h : Orders m k) :
    ‖blend c‖ ≤ Real.exp (p.S 179) := by
  refine (blend c).opNorm_le_bound (Real.exp_pos _).le (fun j => ?_)
  have hsc : ‖cscale (d := k) (Rc / rSide)‖ ≤ ‖Rc / rSide‖ ^ k := by
    simpa only [max_eq_right (by trop [] : 1 ≤ ‖Rc / rSide‖)] using norm_cscale_le k (Rc / rSide)
  change ‖ccut _ (cscale _ (c.J j))‖ ≤ _
  trop [norm_ccut_le k degree, hsc, c.cost j, h.cost]

/-- Both errors gain in the same way. -/
lemma shrink {j : Inp} {x y : Coef k} {r : 𝓡} {a : ℝ}
    (hr : ‖r‖ ≤ 1) (ha : ‖r‖ ^ (m + 1) * ‖rSide‖ ^ 2 ≤ a)
    (hx : ‖x‖ ≤ ‖rSide‖ ^ 2 * ‖j‖)
    (hy : ‖y‖ ≤ ‖rSide‖ ^ 2 * ‖j‖) (h : ccut m x = ccut m y) :
    ‖ccut degree (cscale r (x - y))‖ ≤ a * ‖j‖ := by
  have h0 : ccut m (x - y) = 0 := by rw [ContinuousLinearMap.map_sub, h, sub_self]
  trop [norm_ccut_le k degree, hx, hy, ha, norm_cscale_small h0 hr,
    pow_nonneg (norm_nonneg r) (m + 1)]

lemma scale_want (j) (r : 𝓡) (hk : 2 ≤ k) :
    ccut degree (cscale r (want k j)) =
      ccut degree (cscale (rSide * r) j.1) := by
  change ccut _ (cscale r (ccut _ (cscale rSide j.1))) = _
  rw [← ccut_cscale, ccut_ccut _ ((min_le_left _ _).trans hk), cscale_cscale]

lemma main_cost [FarApart] (h : Orders m k) (j) :
    ‖cscale (mainRadius / Rc) (blend c j) - ccut degree (cscale mainRadius j.1)‖ ≤
      Real.exp (-p.B 1035) * ‖j‖ := by
  change ‖cscale _ (ccut degree (cscale _ (c.J j))) - _‖ ≤ _
  rw [← ccut_cscale, cscale_cscale, mul_comm (Rc / rSide), div_mul_div_cancel₀ rc_ne]
  nth_rw 2 [← mul_div_cancel₀ mainRadius rSide_ne]
  rw [← scale_want j _ h.two, ← map_sub, ← map_sub]
  exact shrink (by trop []) h.main (c.cost j) (want_cost k j) (c.main j)

lemma leak_cost [FarApart] (h : Orders m k) {r} (hr : ‖r‖ ≤ wi 0.005) :
    ‖leak c r‖ ≤ Real.exp (-p.S 181) := by
  have ha : ‖r‖ ^ (m + 1) * ‖rSide‖ ^ 2 ≤ Real.exp (-p.S 181) :=
    le_trans (by gcongr) h.leak
  refine (leak c r).opNorm_le_bound (Real.exp_pos _).le (fun j => ?_)
  change ‖rSide⁻¹ • ccut degree (cscale r _)‖ ≤ _
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by trop [])).trans
    (shrink (by trop [hr]) ha ((translate_cost _).trans (c.cost j)) (wantSide_cost k j) (c.side j))

omit [Capacity] [HarmColShift] in
lemma coords (x : AsymptoticVector3) :
    (Rc / rSide) • Rc⁻¹ • ofSide x = asymptoticUnitVec 2 + x := by
  rw [ofSide_abs, smul_smul, smul_smul,
    show Rc / rSide * Rc⁻¹ * rSide = 1 by field_simp [rc_ne, rSide_ne], one_smul]

lemma side [HarmCol] (h : Orders m k) (cap : p.K 1040 ≤ degree) (r : 𝓡) (j x) :
    sideVel (blend c j) (r • x) =
      ceval j.2 (r • x) + ceval (leak c r j) x := by
  unfold sideVel
  change rSide⁻¹ • ceval (ccut degree (cscale (Rc / rSide) (c.J j))) _ =
    _ + ceval (rSide⁻¹ • ccut degree
      (cscale r (ctranslate (asymptoticUnitVec 2) (c.J j) - rSide • ccut k j.2))) x
  have hfits := h.fits.trans cap
  rw [ceval_ccut _ hfits, ceval_cscale, coords, ceval_smul, ceval_ccut _ hfits, ceval_cscale]
  rw [← ceval_ctranslate, ceval_sub, ceval_smul, ceval_ccut _ h.two, smul_sub,
    inv_smul_smul₀ rSide_ne, add_sub_cancel]

end

public theorem interpolate [Scale] [p : Params] [FarApart] [Capacity]
    [HarmTheory] [HarmCol] [HarmColShift] (cap : p.K 1040 ≤ degree) : Nonempty Interp := by
  obtain ⟨m, k, h⟩ := orders
  obtain ⟨c⟩ := center h
  exact ⟨{
    blend := blend c
    cost := blend_cost c h
    main := main_cost c h
    leak := leak c
    leak_cost := fun hr => leak_cost c h hr
    side := side c h cap
  }⟩

end HarmonicTransfer.TwoRegionControl

end OAI.MathematicalPhysics.NavierStokes
