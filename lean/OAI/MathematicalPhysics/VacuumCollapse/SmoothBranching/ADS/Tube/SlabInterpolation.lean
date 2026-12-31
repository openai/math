module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabSurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Interpolation and embedding in slab Sobolev norms

Part of tube continuation (ADS, `atube`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll RealArith Ultra.Grow

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

open Micro (tvol)
variable [Setup] {E : Type} [NormedAddCommGroup E]

section
open Tube.Extensions SmoothBranching.Extensions
open scoped DecArith
variable [UIdx]

/-! ## Crossing a timestep -/

/-- Points such that a shift lands in the slab. -/
def lands (a : V 4) : Set (V 4) := {x | x+a ∈ slab}

lemma meas_slab : MeasurableSet slab := measurableSet_Icc.preimage (measurable_pi_apply 0)
lemma meas_lands (a : V 4) : MeasurableSet (lands a) :=
  meas_slab.preimage (measurable_id.add_const a)

private def allowed (d : ℝ) : Set ℝ := {t ∈ times | t+d ∈ times}

variable [NormedSpace ℝ E]

private lemma integral_lands (a : V 4) {g : Fld E}
    (h : IntegrableOn g (lands a) svol) :
    ∫ x in lands a, g x ∂svol =
      ∫ t in allowed (a 0), ∫ x, g (tx t x) ∂tvol := by
  rw [← integral_indicator (meas_lands a), integral_svol ((integrable_indicator_iff
    (meas_lands a)).mpr h)]
  let s := {t | t + a 0 ∈ times}
  have hs : MeasurableSet s := measurableSet_Icc.preimage (measurable_id.add_const _)
  refine Eq.trans ?_ (setIntegral_indicator hs (s := times) (t := s))
  congr 1
  funext t
  by_cases ht : t ∈ s
  · simp only [Set.indicator_of_mem ht,
      Set.indicator_of_mem ((show ∀ x, tx t x ∈ lands a from fun _ => ht) _)]
  · simp only [Set.indicator_of_notMem ht,
      Set.indicator_of_notMem ((show ∀ x, tx t x ∉ lands a from fun _ => ht) _), integral_zero]

lemma integral_cross (a : V 4) {g : Fld E} (hp : SpacePer g)
    (h : IntegrableOn (fun x => g (x+a)) (lands a) svol)
    (h' : IntegrableOn g (lands (-a)) svol) :
    ∫ x in lands a, g (x+a) ∂svol = ∫ x in lands (-a), g x ∂svol := by
  rw [integral_lands _ h, integral_lands _ h',
    ← (measurePreserving_add_right volume (a 0)).setIntegral_preimage_emb
      (Homeomorph.addRight _).measurableEmbedding (fun t => ∫ x, g (tx t x) ∂tvol)]
  have he : (· + a 0) ⁻¹' allowed ((-a) 0) = allowed (a 0) := by
    ext t
    simp [allowed, and_comm]
  rw [he]
  congr 1
  funext t
  convert (hp.slice (t+a 0)).integral_comp_add (sp a) using 2
  simp only [tx_add, tx_sp]

variable {f : Fld E} {Λ : ℝ}

lemma spacePer_height (Λ : ℝ) (hf : Fine f) : SpacePer (height Λ f) := by
  intro x k
  rw [height, height, hf.periodic, Pi.add_apply, lat, tx_zero, add_zero]

lemma localMass.shift (Λ : ℝ) (hf : Fine f) (a : V 4) :
    localMass (lands a) Λ (fun x => f (x+a)) =
      Real.exp (Λ*a 0) * localMass (lands (-a)) Λ f := by
  have hp := spacePer_height Λ hf
  have c : Continuous (fun x => height Λ f x ^ 2) := (cont_height Λ hf.cont).pow 2
  apply (sq_eq_sq₀ nonneg (mul_nonneg (Real.exp_pos _).le nonneg)).mp
  rw [mul_pow, sq', sq', ← integral_cross a (g := fun x => height Λ f x ^ 2)
    (fun x k => congrArg (· ^ 2) (hp x k))
    (c.comp (continuous_id.add continuous_const)).integrable_svol.restrict
    c.integrable_svol.restrict, ← integral_const_mul]
  simp only [← mul_pow, height, wt, ← mul_assoc, ← Real.exp_add, Pi.add_apply,
    show ∀ t, Λ * a 0 + -Λ * (t + a 0 - firstTime) = -Λ * (t - firstTime) from
      fun _ => by rarith]

lemma localMass.shift_le (hf : Fine f) (a : V 4) {s} (hs : s ⊆ lands a) :
    localMass s 0 (fun x => f (x+a)) ≤ mass 0 f := by
  refine (shrink (hf.cont.comp (continuous_id.add continuous_const)) hs).trans ?_
  change localMass _ 0 (fun x => f (x+a)) ≤ _
  rw [shift _ hf, zero_mul, Real.exp_zero, one_mul]
  exact le_mass hf.cont

lemma Quiet.trim_shift (hf : Quiet f) {a : V 4} (ha : a 0 ≤ 0) :
    mass Λ (fun x => trim f (x+a)) ≤ Real.exp (Λ*a 0) * mass Λ f := by
  have hc : Continuous (fun x => trim f (x+a)) :=
    hf.trim.cont.comp (continuous_id.add continuous_const)
  let z := slab \ lands a
  have he : Set.EqOn (fun x => trim f (x+a)) 0 z := by
    rintro x ⟨hx,hn⟩
    exact trim_le (le_of_not_ge fun h => hn ⟨h,(add_le_of_nonpos_right ha).trans hx.2⟩)
  have hs : slab ⊆ lands a ∪ z := fun x hx =>
    (em (x ∈ lands a)).imp_right (fun h => ⟨hx,h⟩)
  refine (localMass.shrink hc hs).trans ((localMass.union hc).trans ?_)
  rw [localMass.congr hc continuous_zero he, localMass.zero, add_zero,
    localMass.shift _ hf.trim.toFine]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (localMass.le_mass hf.trim.cont).trans (localMass.congr hf.trim.cont hf.cont
    (fun _ hx => hf.trim_ge hx.1)).le

/-! ## Derivative interpolation -/

section
variable [CompleteSpace E]

private lemma interp_one_side (hf : Fine f) (i : Fin 4) (d : ℝ) :
    |d| * localMass (slab ∩ lands (d • Pi.single i 1)) 0 (pd i f)
      ≤ 2 * mass 0 f + d^2 * mass 0 (pd i (pd i f)) := by
  let a : V 4 := d • Pi.single i 1
  let s := slab ∩ lands a
  let g := pd i f
  let h := pd i g
  have hg := hf.pd i
  have hh : Fine h := hg.pd i
  let e : ℝ → Fld E := fun t => ((1-t)*d^2) • (fun x => h (x+t•a))
  have ce : Continuous (fun z : ℝ × V 4 => e z.1 z.2) :=
    (((continuous_const.sub continuous_fst).mul continuous_const)).smul
      (hh.cont.comp (continuous_snd.add (continuous_fst.smul continuous_const)))
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  have tank : Tank μ := .of_cp isCompact_Icc
  have eq : d • g = ((fun x => f (x+a))-f) - (fun x => ∫ t, e t x ∂μ) := by
    funext x
    let path := fun t : ℝ => f (x+t•a) + ((1-t)*d) • g (x+t•a)
    have hv (t) : HasDerivAt path (e t x) t := by
      have hu : HasDerivAt (fun r : ℝ => x+r•a) a t := by
        simpa only [one_smul] using (((hasDerivAt_id' t).smul_const a).const_add x)
      have step {k : Fld E} (hk : Fine k) :
          HasDerivAt (fun r => k (x+r•a)) (d • pd i k (x+t•a)) t :=
        (show fderiv ℝ k (x+t•a) a = d • pd i k (x+t•a) from map_smul _ _ _) ▸
          ((hk.diff _).hasFDerivAt.comp_hasDerivAt t hu)
      convert! (step hf).add ((((hasDerivAt_id' t).const_sub 1).mul_const d).smul
        (step hg)) using 1
      simp only [e,h,g,Pi.smul_apply, sq, neg_mul, one_mul, neg_smul,
        smul_smul, ← mul_assoc]
      abel
    unfold μ
    rw [Pi.sub_apply, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hv t)
        ((ce.comp (continuous_id.prodMk continuous_const)).intervalIntegrable ..)]
    simp only [path, sub_self, sub_zero, zero_mul, one_mul, one_smul, zero_smul, add_zero,
      Pi.sub_apply, Pi.smul_apply]
    abel
  change |d| * localMass s 0 g ≤ _
  rw [← localMass.smul, eq]
  have c : Continuous (fun x => f (x+a)) := hf.cont.comp (continuous_id.add continuous_const)
  refine (localMass.sub (c.sub hf.cont)
    (tank.cont (ce.comp (continuous_snd.prodMk continuous_fst)))).trans (add_le_add ?_ ?_)
  · rw [two_mul]
    exact (localMass.sub c hf.cont).trans (add_le_add
      (localMass.shift_le hf a Set.inter_subset_right) (localMass.le_mass hf.cont))
  refine (localMass.integral tank ce).trans ?_
  calc
    _ ≤ ∫ _ : ℝ, d^2 * mass 0 h ∂μ := by
      refine integral_mono_ae (tank.int (localMass.cont ce)) (tank.int continuous_const) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hs : s ⊆ lands (t•a) := by
        rintro x ⟨hx,hxa⟩
        have hc : Convex ℝ slab := convex_slabTo
        have h' := hc.add_smul_sub_mem hx (show x+a ∈ slab from hxa) ht
        rw [add_sub_cancel_left] at h'
        exact h'
      dsimp only [e]
      rw [localMass.smul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))]
      exact mul_le_mul (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ ht.1))
        (localMass.shift_le hh _ hs) localMass.nonneg (sq_nonneg _)
    _ = _ := by simp [μ,h,g]

lemma mass_pd_interp (h : Span) (hf : Fine f) (i : Fin 4) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    d * mass 0 (pd i f) ≤ 160 * mass 0 f + d^2 * mass 0 (pd i (pd i f)) := by
  let c := d/40
  let s := fun z : ℝ => slab ∩ lands (z • Pi.single i 1)
  have hc : 0 ≤ c := div_nonneg hd (by rarith)
  have hs : slab ⊆ s c ∪ s (-c) := by
    rintro x ⟨hx,hx'⟩
    by_cases hi : (0 : Fin 4) = i
    · by_cases ht : x 0 + c ≤ topTime
      · left; refine ⟨⟨hx,hx'⟩, ?_⟩
        simp only [lands,slab,slabTo, Set.mem_ofPred_eq, Pi.add_apply,
          Pi.smul_apply,Pi.single_apply, ite_eq_left hi, smul_eq_mul, mul_one]
        exact ⟨hx.trans (le_add_of_nonneg_right hc),ht⟩
      right; refine ⟨⟨hx,hx'⟩, ?_⟩
      simp only [lands,slab,slabTo, Set.mem_ofPred_eq, Pi.add_apply,
        Pi.smul_apply,Pi.single_apply, ite_eq_left hi, smul_eq_mul, mul_one]
      exact ⟨by unfold c at *; darith [h.gap, not_le.mp ht, hd'],
        by rarith [hx',hc]⟩
    left; refine ⟨⟨hx,hx'⟩, ?_⟩
    simp only [lands,slab,slabTo, Set.mem_ofPred_eq, Pi.add_apply,
      Pi.smul_apply,Pi.single_apply, ite_eq_right hi, smul_eq_mul, mul_zero, add_zero]
    exact ⟨hx,hx'⟩
  have cg := (hf.pd i).cont
  refine (mul_le_mul_of_nonneg_left
    ((localMass.shrink cg hs).trans (localMass.union cg)) hd).trans ?_
  have h₁ := interp_one_side hf i c
  have h₂ := interp_one_side hf i (-c)
  rw [abs_of_nonneg hc] at h₁
  rw [abs_neg,abs_of_nonneg hc] at h₂
  have hn : 0 ≤ d^2 * mass 0 (pd i (pd i f)) := mul_nonneg (sq_nonneg _) mass_nonneg
  unfold s c
  unfold c at h₁ h₂
  rarith [h₁,h₂,hn]

lemma mass_pd_long (h : Span) (hf : Fine f) (i : Fin 4) (n : ℕ) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    d * mass 0 (pd i f) ≤ 640^n * mass 0 f + d^(n+1) * burden (n+1) f := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, pow_one, one_mul]
    exact (mul_le_mul_of_nonneg_left (burden.term (l := [i]) le_rfl) hd).trans
      (le_add_of_nonneg_left mass_nonneg)
  | succ n ih =>
    let c : ℝ := 640^n
    have hc : 1 ≤ c := one_le_pow₀ (by rarith)
    let e := (2*c)⁻¹
    have he : 0 ≤ e := inv_nonneg.mpr (by rarith [hc])
    have ec : e * (2*c) = 1 := inv_mul_cancel₀ (by rarith [hc])
    have hde : 2*e ≤ 1 := by rarith [he * hc, ec]
    have h₁ := mass_pd_interp h hf i (mul_nonneg he hd)
      ((mul_le_of_le_one_right he hd').trans (by rarith [hde]))
    have h₂ : d * mass 0 (pd i (pd i f)) ≤
        c * mass 0 (pd i f) + d^(n+1) * burden (n+1+1) f :=
      (ih (hf.pd i)).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (burden.deriv _) (pow_nonneg hd _)))
    have ep : 0 < e := inv_pos.mpr (by rarith [hc])
    rw [pow_succ (640:ℝ), pow_succ d]
    apply le_of_mul_le_mul_left _ ep
    have hn : 0 ≤ e * (d ^ (n+1)*d * burden (n+1+1) f) :=
      mul_nonneg he (mul_nonneg (mul_nonneg (pow_nonneg hd _) hd) burden.nonneg)
    change _ ≤ e * (c * 640 * mass 0 f + _)
    rarith [h₁, h₂ * mul_nonneg (sq_nonneg e) hd, ec * (e*d*mass 0 (pd i f)),
      ec * (mass 0 f), hde * hn]

end

/-! ## Trace -/

private lemma trace_one (hf : Fine f) (x : V 3) {t u} (ht : t ∈ times) (hu : u ∈ times) :
    ‖f (tx t x)‖^2 ≤ ‖f (tx u x)‖^2 +
      2 * ∫ v in times, ‖f (tx v x)‖ * ‖pd 0 f (tx v x)‖ := by
  obtain ⟨L,hL,he⟩ := exists_dual_vector'' ℝ (f (tx t x))
  let F v := f (tx v x)
  let G v := pd 0 f (tx v x)
  have hF : Continuous F := hf.cont.comp (continuous_id.tx continuous_const)
  have hG : Continuous G := (hf.pd 0).cont.comp (continuous_id.tx continuous_const)
  have l (y) : ‖L y‖ ≤ ‖y‖ :=
    (L.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hv v : HasDerivAt (fun s => (L (F s))^2) (2 * (L (F v)*L (G v))) v := by
    have hd : HasDerivAt (fun s => L (F s)) (L (G v)) v :=
      L.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_tx_left (hf.diff _))
    simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_assoc] using! hd.pow 2
  have c : Continuous (fun v => L (F v)*L (G v)) :=
    (L.continuous.comp hF).mul (L.continuous.comp hG)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hv v)
    ((continuous_const.mul c).intervalIntegrable u t)
  change L (F t) = ‖f (tx t x)‖ at he
  rw [intervalIntegral.integral_const_mul,he] at e
  have hu' : L (F u)^2 ≤ ‖F u‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (l _) _
  rw [← sub_add_cancel (‖f (tx t x)‖^2) (L (F u)^2), ← e, add_comm]
  refine add_le_add hu' (mul_le_mul_of_nonneg_left ?_ (by rarith))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have i := c.norm.continuousOn.integrableOn_compact (K := times) (μ := volume) isCompact_Icc
  have hs : Set.uIoc u t ⊆ times :=
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (le_min hu.1 ht.1) (max_le hu.2 ht.2))
  refine (integral_mono_measure (Measure.restrict_mono hs le_rfl)
    (.of_forall fun _ => norm_nonneg _) i).trans ?_
  refine integral_mono i ((hF.norm.mul hG.norm).continuousOn.integrableOn_compact
    isCompact_Icc) fun v => ?_
  change ‖L _ * L _‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (l _) (l _) (norm_nonneg _) (norm_nonneg _)

/-- Squared L² trace estimate with one time derivative on one factor. -/
lemma mass_trace (h : Span) (hf : Fine f) {t} (ht : t ∈ times) :
    ∫ x, ‖f (tx t x)‖^2 ∂tvol ≤
      20 * mass 0 f ^ 2 + 2 * (mass 0 f * mass 0 (pd 0 f)) := by
  let k := fun y => ‖f y‖^2
  let g := fun y => ‖f y‖ * ‖pd 0 f y‖
  have ck : Continuous k := hf.cont.norm.pow 2
  have cg : Continuous g := hf.cont.norm.mul (hf.pd 0).cont.norm
  have tt : Tank (volume.restrict times) := .of_cp isCompact_Icc
  have sx : Tank (tvol (n := 3)) := .of_cp isCompact_Icc
  have c : Continuous (fun z : V 3 × ℝ => g (tx z.2 z.1)) :=
    cg.comp (continuous_snd.tx continuous_fst)
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMinOn (show times.Nonempty from ⟨_,ht⟩)
    ck.integral_slice.continuousOn
  refine (integral_mono (ck.integrable_slice t)
    ((ck.integrable_slice u).add ((sx.int (tt.cont c)).const_mul 2))
    (fun x => trace_one hf x ht hu)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (ck.integrable_slice u) ((sx.int (tt.cont c)).const_mul 2),
    integral_const_mul, sx.swap tt c, ← integral_svol cg.integrable_svol]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by rarith))
  · have hm : ∫ _ in times, (∫ x, k (tx u x) ∂tvol) ≤ mass 0 f ^ 2 := by
      rw [mass_sq_zero, integral_svol ck.integrable_svol]
      exact integral_mono_ae (integrable_const _) (tt.int ck.integral_slice)
        ((ae_restrict_mem measurableSet_Icc).mono fun _ hv => hu' hv)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le h.order.le] at hm
    have hn : 0 ≤ ∫ x, k (tx u x) ∂tvol := integral_nonneg fun _ => sq_nonneg _
    darith [hm, mul_le_mul_of_nonneg_right h.gap.le hn]
  · simpa only [wt_zero, one_pow, one_mul] using
      integral_cauchy (Λ := 0) hf.cont (hf.pd 0).cont

/-! ## Sobolev embedding -/

omit [Setup] [UIdx] in
lemma Fine.pds_slice (hf : Fine f) (t : ℝ) (l : List (Fin 3)) :
    pds l (fun x => f (tx t x)) = fun x => pds (l.map Fin.succ) f (tx t x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pds_cons, ih]
    funext x
    exact pd_tx_right ((hf.pds _).diff _) i

def burdenC : ℝ := 80 * Micro.embedC 3 2

omit [Setup] [UIdx] in
lemma burdenC_nonneg : 0 ≤ burdenC :=
  mul_nonneg (by rarith) (Micro.embedC_nonneg ..)

lemma burden_embed (h : Span) (hf : Fine f) {x} (hx : x ∈ slab) :
    ‖f x‖ ≤ burdenC * burden 3 f := by
  let t := x 0
  have hb := burden.nonneg (f := f) (k := 3)
  have hd : ∀ l : List (Fin 3), l.length ≤ 2 →
      Micro.TorBall 1 (pds l (fun z => f (tx t z))) (5 * burden 3 f) := by
    intro l hl
    rw [hf.pds_slice]
    let g := pds (l.map Fin.succ) f
    have hg : Fine g := hf.pds _
    refine Micro.torBall_of_integral (hg.periodic.slice t)
      (hg.cont.comp (continuous_const.tx continuous_id)) (by rarith [hb]) ?_
    refine (mass_trace h hg hx).trans ?_
    have hu : mass 0 g ≤ burden 3 f := burden.term (by simpa using Nat.le.step hl)
    have hv : mass 0 (pd 0 g) ≤ burden 3 f :=
      burden.term (l := 0 :: l.map Fin.succ) (by simp only [List.length_cons,List.length_map]; omega)
    rarith [pow_le_pow_left₀ mass_nonneg hu 2,
      mul_le_mul hu hv mass_nonneg hb, sq_nonneg (burden 3 f)]
  have he := (Micro.torBall_integer ((hf.cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
    (contDiff_const.tx contDiff_id)) hd).norm_le_sob (by norm_num) (sp x)
  simp only [Function.comp_apply,t,id_eq,tx_sp,Nat.cast_ofNat] at he
  refine he.trans ?_
  unfold burdenC; rarith

end

/-! ## Consequences for size bounds -/

variable [NormedSpace ℝ E] {f : HF E} {v p : ℝ} {k : ℕ}

lemma size_burden :
    Size v (burden k f) ↔ ∀ l : Word, l.length ≤ k → Size v (mass 0 (pds l f)) :=
  ⟨fun h _ hl => Size.real.mpr (.trans
    (.of_le (.of_forall mass_nonneg) (.of_forall (burden.term hl))) (Size.real.mp h)),
   fun h => Size.real.mpr (bsum (words k) fun l hl => Size.real.mp (h l (mem_words.mp hl)))⟩

lemma size_burden_sea (hf : Ev (Fine f)) :
    Size v (burden k f) ↔ ∀ l : Word, l.length ≤ k → Sea v (pds l f) := by
  rw [size_burden]
  exact ⟨fun h l hl => ⟨filter_all _ => (¡hf).pds l,h l hl⟩,
    fun h l hl => (h l hl).est⟩

variable [Ready]

lemma Spot.size_burden (hf : Spot slab p v f) (hp : 0 ≤ p) (k : ℕ) :
    Size (v-p*k) (burden k f) :=
  (size_burden_sea hf.fine).mpr fun l hl =>
    (hf.pds l).peak.surf.mono (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hp))

lemma peak_of_burden (hf : Ev (Fine f)) (h : Size v (burden 3 f)) :
    Peak slab v f :=
  ⟨hf, fun {_} hx => Size.smaller h (.trans
    (.of_le (.of_forall (norm_nonneg _)) (filter_all _ => burden_embed ¡span ¡hf ¡hx))
    (by vgrow []))⟩

lemma peak_pds_of_burden (hf : Ev (Fine f)) (h : Size v (burden k f))
    {l : Word} (hl : 3 + l.length ≤ k) :
    Peak slab v (pds l f) :=
  peak_of_burden (filter_all _ => (¡hf).pds l)
    (Size.real.mpr (.trans (.of_le (.of_forall burden.nonneg)
      (.of_forall ((burden.diff l).trans (burden.mono hl)))) (Size.real.mp h)))

variable [CompleteSpace E]

lemma Surf.interp_pd (hf : Sea v f) (hp : 0 ≤ p) (hk : 0 < k)
    (h : Size (v-p*k) (burden k f)) (i : Fin 4) :
    Sea (v-p) (pd i f) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hd : Ev (0 < w^p) := .of_forall (wppos _)
  have hn : (w^p)^(n+1) * burden (n+1) f ≲[loss] w^v := by
    have h' := (Budget.Bound.refl (w^(p*(n+1 : ℕ)))) |>.mul (Size.real.mp h)
    simp only [← wp_add, add_sub_cancel] at h'
    have he [UIdx] := Real.rpow_mul_natCast wpos.le p (n+1)
    simpa only [he] using h'
  have hm : 640^n * mass 0 f ≲[loss] w^v := by vgrow [hf.bound]
  have hx : w^p * mass 0 (pd i f) ≲[loss] w^v :=
    .trans (.of_le (.of_forall (mul_nonneg (wppos _).le mass_nonneg))
      (filter_all _ => mass_pd_long ¡span ¡hf.fine i n (wppos _).le
        ((wple hp).trans (Real.rpow_zero w).le))) (hm.add hn)
  refine ⟨filter_all _ => (¡hf.fine).pd i, Size.real.mpr ?_⟩
  have he : w^v ≲[loss] w^p * w^(v-p) := by
    simp only [← wp_add,add_sub_cancel]; exact .refl _
  vgrow [hx, he, hd]

lemma Surf.interp (hf : Sea v f) (hp : 0 ≤ p) (h : Size (v-p*k) (burden k f))
    {l : Word} (hl : l.length ≤ k) :
    Sea (v-p*l.length) (pds l f) := by
  induction l using List.reverseRecOn generalizing f v k with
  | nil => simpa using hf
  | append_singleton l i ih =>
    simp only [List.length_append,List.length_singleton] at hl
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
    have hd : Size (v-p-p*n) (burden n (pd i f)) := by
      rw [show v-p-p*n = v-p*(n+1 : ℕ) by push_cast; rarith]
      exact Size.real.mpr (.trans (.of_le (.of_forall burden.nonneg)
        (.of_forall (burden.deriv i))) (Size.real.mp h))
    simp only [pds_append,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    exact (ih (hf.interp_pd hp (by omega) h i) hd (by omega)).mono (by rarith)

lemma Surf.sharp (hf : Sea v f) (hp : 0 ≤ p) {v' : ℝ} (h : Spot slab p v' f)
    (l : Word) :
    Sea (v-p*l.length) (pds l f) := by
  refine Surf.ofLt fun c hc => ?_
  obtain ⟨r, hr, hr'⟩ : ∃ r > p, c < v-r*l.length := by
    have h₁ : ∀ᶠ r in 𝓝[>] p, c < v-r*l.length :=
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousWithinAt
        |>.eventually (lt_mem_nhds hc)
    exact ((eventually_mem_nhdsWithin).and h₁).exists
  obtain ⟨n,hn⟩ := exists_nat_gt ((v-v')/(r-p))
  let k := max l.length n
  have hh := (div_lt_iff₀ (sub_pos.mpr hr)).mp
    (hn.trans_le (Nat.cast_le.mpr (show n ≤ k from le_max_right ..)))
  exact (hf.interp (hp.trans hr.le) ((h.size_burden hp k).mono (by rarith [hh]))
    (le_max_left ..)).mono hr'.le

lemma Ghost.interp (hf : Ghost Sea f) (h : Mild Size (burden k f)) {l : Word}
    (hl : l.length < k) : Ghost Sea (pds l f) := by
  obtain ⟨a,ha⟩ := h
  intro v
  let p := max 0 (v-a)
  have hp : 0 ≤ p := le_max_left ..
  have hv : v - a ≤ p := le_max_right ..
  have hh : (l.length : ℝ)+1 ≤ k := by exact_mod_cast hl
  exact ((hf (a+p*k)).interp hp (k := k) (ha.mono (by rarith)) hl.le).mono
    (by rarith [hp * hh,hv])

lemma Ghost.tiny_burden (hf : Ghost Sea f) (h : Mild Size (burden k f)) {n : ℕ}
    (hn : n < k) : Tiny (burden n f) :=
  fun v => size_burden.mpr fun _ hl => (hf.interp h (hl.trans_lt hn) v).est

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
