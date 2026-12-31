module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos -- internal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDefect -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportWeightShift

/-!
# Sign generator conjugations

Exact shifts implement Sobolev conjugation. Need also commutation with infinitesimal
powers when handling borderline regularity by reducing to a defect estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat

@[expose] public section
noncomputable section

open Torus PDO
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type} [Fintype ι] {j : ℝ}

section

variable [DecidableEq ι] {F : Flow d ι} {t : ℝ}
  {p : ℋ (Symb d ℝ)} {g : ℋ (Symb d (EndMat ι))}

theorem Sign.gen_strong (h : Sign F t p g) : plan.Strong 1 1 1 1 g := /-impl-/ by
  have k := h.principal.skew_sym (ι := ι)
  simpa only [sub_add_cancel] using (h.order_zero.order zero_le_one).add (k.lower (by decide))

theorem Sign.sym (h : Sign F t p g) : plan.S 1 1 g := /-impl-/ h.gen_strong.sy

-- begin internal

private theorem delta_high (h : Sign F t p g) {r : ℋ ℝ} {w v : ℝ}
    (hw : (@plan d).Strong 1 ⊤ w 1 (weightM ι 1 r))
    (hv : (@plan d).Strong 1 ⊤ v 1 (weightM ι 1 (-r))) :
    plan.S (w+v-1) 1 (shiftM 1 r g - g - (rateM 1 r p)) := by
  have k := (h.principal.tStrong (T := fullClock) (q := 0)).shift_skew_lower hw hv
    (a := fun _ => g) (l := 0) h.order_zero.tStrong
  exact (k.eval 0 (Ev.all trivial)).sy

private theorem shift_strong (h : Sign F t p g) (r : ℝ) :
    plan.Strong 1 1 0 1 (shiftM 1 r g - skew p) := by
  have hw := (@plan d).strong_weightM ι r
  have hv := (@plan d).strong_weightM ι (-r)
  have h₁ := hw.shift_sub hv h.principal.skew_sym (l := 1) (by decide)
  have h₂ := hw.conj_shift hv h.order_zero
  simp only [add_neg_cancel_right, sub_self, one_pow, one_mul] at h₁ h₂
  refine (h₂.add h₁).congr ?_
  evt [h.order_zero.sy.shift_add h.principal.skew_sym.sy hw.sy hv.sy] with e
  rw [sub_add_cancel] at e
  rw [← add_sub_assoc, ← e]
  rfl

open Filter

private theorem rate_conv (z : Spot d) (b : ℋ (Symb d ℝ)) (u : X d)
    (hx : ∀ i, z.Shows 1 (dx i b z.z) (u i))
    {ρ : ℋ ℝ} (hc : Conv (ρ / z.r) 1) :
    Conv ((z.z.2 ⬝ᵥ (Ray.hamil b z.z).2) / ρ^2) (z.q.2 ⬝ᵥ -u) := by
  have hv : Conv (z.r⁻¹ • (Ray.hamil b z.z).2) (-u) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    apply (Tendsto.neg (hx i)).congr
    intro _
    change - (z.r ^ (-1:ℝ) • dx i b z.z) = z.r⁻¹ • (-dx i b z.z)
    rw [Real.rpow_neg z.pos.le, Real.rpow_one, smul_neg]
  have c : Continuous (fun x : X d × X d => x.1 ⬝ᵥ x.2) := by unfold dotProduct; fun_prop
  have hu := c.continuousAt.tendsto.comp (z.fiber.prodMk_nhds hv)
  change Conv ((z.r⁻¹ • z.z.2) ⬝ᵥ (z.r⁻¹ • (Ray.hamil b z.z).2)) (z.q.2 ⬝ᵥ -u) at hu
  have h := hu.div (hc.pow 2) (by simp)
  rw [one_pow, div_one] at h
  apply h.congr
  intro _
  rw [Pi.div_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact rescale _ _ _ z.pos.ne'
where
  rescale (a r s : ℝ) (hr : r ≠ 0) :
      r⁻¹ * (r⁻¹ * a) / (s/r)^2 = a / s^2 := by field_simp

-- end internal

/-- Shift generator by Λʲ. Its order-zero part changes by the log-weight rate,
whose principal limit accounts for the change in the flow. -/
theorem Sign.shift (h : Sign F t p g) (j : ℝ) :
    Sign (F.shift j) t p (shiftM 1 j g) := /-impl-/ by
  refine ⟨h.principal, shift_strong h j, h.lim_p, h.lim_x, h.lim_v, asym_iff.mpr fun z => ?_⟩
  -- No separate cosphere regularity assumption needed. Obtain a scaled limit u of ∂ₓp
  -- at this spot, hence matching limits for log-weight rate and log-frequency rate.
  have hh (i : Fin d) : ∃ c, z.Shows 1 (dx i p z.z) c := by
    apply z.shows_exists
    simpa only [one_mul] using!
      (h.principal.dx i (r' := 1) (by decide)).sy.val z.z
  choose u hu using hh
  have hu' i := ((h.lim_x i).shows_iff z _).mp (hu i)
  have c₀ := rate_conv z (F.p t) u hu' z.freq_conv
  have c := rate_conv z p u hu (ρ := z.r)
    (tendsto_const_nhds.congr fun _ => (div_self z.pos.ne').symm)
  have hd : z.Shows 0 (rateM 1 j p z.z -
      (j * freqRate (F.p t) z.z) • (1 : EndMat ι)) 0 := by
    apply Spot.Shows.at_zero.mpr
    have one := tendsto_const_nhds (x := (1 : EndMat ι)) (f := (curU : Filter Cur))
    have d := ((c.const_mul j).smul one).sub ((c₀.const_mul j).smul one)
    rw [sub_self] at d
    exact d
  have k := delta_high h (plan.strong_weightM ι j) (plan.strong_weightM ι (-j))
  have he := z.shows_symbol k (n := 0) (by simp)
  have hsum := (he.add hd).add (asym_iff.mp h.lim_b z)
  simp only [add_zero] at hsum
  apply hsum.congr
  evt []
  simp only [Flow.shift, Pi.sub_apply]
  abel

/-! ## Conjugation by an infinitesimal power

Assign the weight and inverse order 1/4 each. By the two-term shift formula
`delta_high`, error after accounting for the log-weight rate has order ≤ −1/2;
the rate itself has infinitesimal coefficient. Thus change in generator has order
zero with vanishing limit principal. -/

-- begin internal

open Gauge

private theorem small_pow {r : ℋ ℝ} (h : Conv r 0) :
    (@plan d).Strong 1 ⊤ (1/4) 1 (weightM ι 1 r) := by
  suffices u : (@plan d).Strong 1 ⊤ (1/4) 1 (fun z => br z.2 ^ r) from
    (u.smul (Plan.Strong.const 1)).relabel (add_zero _) (one_mul _)
  let P := (@plan d).atRates sharp
  apply Plan.strong_of_sharp
  refine ⟨Ev.all (fun _ _ _ => rfl), ?_⟩
  intro z
  -- Nonstandard exponent: compose with smooth (x,r) ↦ x^r after normalizing the base.
  let L : ℋ ℝ := br z.2
  have hL [Cur] : 0 < L := zero_lt_one.trans_le (one_le_br _)
  have g : ordinary.Sym ⊤ (fun y => br y.2) z (P.cap z.2) L := by
    simpa only [Real.rpow_one, one_mul] using! (P.s_weight 1).jet z
  have g₁ := g.drift.ratio Dom.self_norm (Ev.all hL.ne')
  have hs : ordinary.Safe (Set.Icc (-1) (1/4)) r :=
    Safe.of_compact isCompact_Icc (h.eventually (Icc_mem_nhds (by norm_num) (by norm_num)))
  have hc : COn ⊤ (fun x : ℝ × ℝ => x.1 ^ x.2) (Set.Ioi 0 ×ˢ Set.Icc (-1) (1/4)) :=
    fun x hx => contDiffAt_fst.rpow contDiffAt_snd (ne_of_gt hx.1)
  have hx : ordinary.Safe (Set.Ioi 0) (br z.2 / L) :=
    (Safe.const (Set.mem_Ioi.mpr one_pos)).congr (Ev.all (div_self hL.ne').symm)
  have k := (g₁.prodMk (Sym.const hs.dom)).smooth hc (hx.prod hs)
  have hd : ordinary.Dom (L ^ r) (L ^ (1/4:ℝ)) := by
    apply Dom.of_le
    evt [hs.mem] with hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)]
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_br _) hr.2).trans (le_abs_self _)
  apply (k.mul (Sym.const hd)).congr
  evt []
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [← Real.mul_rpow (div_nonneg (zero_le_one.trans (one_le_br _)) hL.le) hL.le,
    div_mul_cancel₀ _ hL.ne']

private theorem negligible {x : ℋ (V d ι)} (hx : Weak (H d ι) j x)
    {r : ℋ ℝ} (hr : Conv r 0) {m : ℝ} (hg : plan.S m 1 g)
    (h : Principal 0 (shiftM 1 (-r) g - g) 0) :
    Small (H d ι) j (up (-r) (opM (1/2) g (up r x)) - opM (1/2) g x) := by
  have hs := h.small hx (1/2)
  rw [sub_zero] at hs
  have hw := (small_pow (d := d) (ι := ι) hr).sy
  have hv := (small_pow (d := d) (ι := ι) (r := -r) (by simpa using hr.neg)).sy
  have ha := hg.compM hw (1/2)
  have hx' := has_plan hx.has
  apply hs.congr
  evt [(hv.compM ha (1/2)).opM_sub_left hg (1/2) hx',
    hv.opM_compM ha (1/2) hx', hg.opM_compM hw (1/2) hx'] with e f k
  unfold shiftM
  rw [neg_neg, e, f, k, opM_weightM _ le_rfl, opM_weightM _ le_rfl, ← up_eq, ← up_eq]

private theorem rate_negligible (h : Sign F t p g) {r : ℋ ℝ} (hr : Conv r 0) :
    Principal 0 (rateM (ι := ι) 1 r p) 0 := by
  -- First get `a`: order zero for rate at exponent 1 by solving the shift formula.
  have b := (shift_strong h 1).sy.sub h.order_zero.sy
  have c := delta_high h (plan.strong_weightM ι 1) (plan.strong_weightM ι (-1))
  have a := b.sub (c.order (by norm_num))
  simp only [sub_sub_sub_cancel_right, sub_sub_cancel] at a
  have e : (fun [Cur] => rateM (ι := ι) 1 r p) =
      (fun [Cur] z => r • rateM (ι := ι) 1 1 p z) := by
    funext i z
    rw [rateM, rateM, one_mul, smul_smul]
  rw [e]
  have dr : (@plan d).g.Dom r 1 :=
    ⟨1, by simpa using! hr.norm.eventually (ge_mem_nhds (by simp : ‖(0:ℝ)‖ < 1))⟩
  refine principal_iff.mpr ⟨?_, Cos.zero, fun z => ?_⟩
  · simpa using (Plan.S.const' dr).smul a
  · obtain ⟨u, hu⟩ := z.shows_exists (x := rateM (ι := ι) 1 1 p z.z) (m := 0)
      (by simpa using! a.val z.z)
    simpa using (Spot.Shows.at_zero.mpr hr).smul hu

private theorem negligible_lower {x : ℋ (V d ι)} (hx : Weak (H d ι) j x)
    {r : ℋ ℝ} (hr : Conv r 0) (hg : plan.Strong 1 1 0 1 g) :
    Small (H d ι) j (up (-r) (opM (1/2) g (up r x)) - opM (1/2) g x) := by
  have h := ((small_pow (r := -r) (by simpa using hr.neg)).shift_sub
    (small_pow (by simpa using hr)) hg (l := 0) (by decide)).sy
  simp only [one_pow, one_mul] at h
  exact negligible hx hr hg.sy (principal_lower h (by norm_num))

-- end internal

/-- Conjugation by an infinitesimal power is trivial on weakly null sequences. -/
theorem Sign.small_shift (h : Sign F t p g)
    {x : ℋ (V d ι)} (hx : Weak (H d ι) j x) {r : ℋ ℝ} (hr : Conv r 0) :
    Small (H d ι) j (up (-r) (opM (1/2) g (up r x)) - opM (1/2) g x) := /-impl-/ by
  have hn : Conv (-r) 0 := by simpa using hr.neg
  have k := delta_high h (small_pow hn) (small_pow (by simpa using hr))
  have b := (principal_lower k (m := 0) (by norm_num)).add (rate_negligible h hn)
  exact negligible hx hr h.sym (by simpa using b)

end

theorem small_shift_mul {x : ℋ (V d ι)} (hx : Weak (H d ι) j x)
    {χ : X d → ℂ} (hχ : Test χ) {r : ℋ ℝ} (hr : Conv r 0) :
    Small (H d ι) j
      (up (-r) (fun i => mulD (fc χ) (up r x i)) - fun i => mulD (fc χ) (x i)) := /-impl-/ by
  classical
  let f (x : X d) := χ x • (1 : EndMat ι)
  have h : plan.Strong 1 1 0 1 (fun z => f z.1) := by
    apply Plan.Strong.lower _ le_top
    apply Plan.strong_of_sharp
    exact s_space _ (fun x i => congrArg (· • (1 : EndMat ι)) (hχ.1 x i))
      (fun _ _ => hχ.2.contDiffAt.smul contDiffAt_const)
  have k := negligible_lower hx hr h
  unfold f at k
  simpa only [opM_space_diag] using k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
