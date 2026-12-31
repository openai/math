module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Arc properties of elementary functions

Provider for `ElemTheory`. We normalize a few arguments by identities to
reach delta-sized discs around fixed points, then use ordinary smoothness of
the raw function near the point. Derivatives also come from the raw functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ElemProof

set_option autoImplicit false

noncomputable section

section
open Ultra Filter Topology
open scoped ContDiff

section
variable [Zoom] {p : ℝ}

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

-- Smooth transfer at a fixed point.

private theorem smooth_rate [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]
    [RepsCart A R] {a : A} {x : R} (ha : Reads a x) {g : R → R} (hg : ContDiffAt ℝ ∞ g x) :
    RateZ g (disc 0 a) 0 0 := by
  intro b hb y hy n
  have lim : Near (𝓝 x) y := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    change Ev (dist y x < ε)
    simpa only [dist_eq_norm, stepR_zero, abs_norm, abs_one, mul_one] using
      ((hy.sub ha).high_norm_iff.mp hb).strict.lt_mul hε
  have le : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine ⟨lim.ev ((hg.of_le le).eventually (by simp)), ?_⟩
  simp only [mul_zero, sub_zero, stepR_zero]
  have less := lim.ev ((hg.continuousAt_iteratedFDeriv le).norm.eventually
    (gt_mem_nhds (lt_add_one _)))
  refine thin.of_at (thin.const (‖iteratedFDeriv ℝ n g x‖ + 1)) ?_
  filter_upwards [less] with i h
  rw [abs_norm, abs_one, mul_one]
  exact le_of_lt h

private theorem apply_arc [ArcTheory] {B : Type} [Arcs B] {g : A → B}
    {f : K → A} (h : Hol g (disc p (f 0))) (hf : Arc f)
    (w : ∀ t ∈ delta, Price p (f t - f 0)) :
    Arc (fun t => g (f t)) :=
  h hf (fun _ ht => hf.high_sub_zero w ht)

end

/-! ## Complex exponential -/

private theorem cexp_model {a : KC} (ha : ExpOK a.re) :
    ModelsOn KC.exp Complex.exp (disc 0 a) := by
  intro b hb x hx
  have hi := High.re hb
  rw [KC.sub_re] at hi
  exact hx.cexp (ha.disc hi)

private theorem hol_cexp [TransferTheory] {a : KC} (ha : ExpOK a.re) :
    Hol KC.exp (disc 0 a) := by
  have hd : Hol KC.exp (disc 0 0) :=
    (cexp_model (a := 0) (by simp)).hol_of_rate
      (smooth_rate .zero Complex.contDiff_exp.contDiffAt)
  intro f hf w
  have ht : Arc (fun t => (f t - a).exp) :=
    hd (hf.sub (.const a)) (fun t ht => by
      change High 0 (f t - a - 0)
      rw [sub_zero]
      exact w ht)
  refine (ht.mul (.const a.exp)).congr (fun t ht => ?_)
  dsimp only
  rw [← KC.exp_add (High.re (w ht)).expOK ha, sub_add_cancel]

private theorem cexp_has [TransferTheory] {a v : KC} (ha : ExpOK a.re) :
    HasDifZ KC.exp a v (a.exp * v) := by
  rw [mul_comm]
  refine (cexp_model ha).hasDifZ_of_first (.disc ..) (.rep v) ?_
  have d := fun (x : ℂ) => ((Complex.hasDerivAt_exp x).hasFDerivAt.restrictScalars ℝ)
  intro x hx
  refine ⟨.of_forall (fun [_] => (d x).differentiableAt),
    ((Reads.rep v).mul (hx.cexp ha)).congr (.of_forall ?_)⟩
  intro i
  rw [(d x).fderiv]
  rfl

variable {A : Type} [Add A] [SMul K A] {x u : A}

private theorem dif_re {f : A → KC} {v : KC} (h : HasDifZ f x u v) :
    HasDifZ (fun t => (f t).re) x u v.re :=
  h.linear KC.reₗ

private theorem dif_im {f : A → KC} {v : KC} (h : HasDifZ f x u v) :
    HasDifZ (fun t => (f t).im) x u v.im :=
  h.linear KC.imₗ

private theorem dif_ofK {f : A → K} {v : K} (h : HasDifZ f x u v) :
    HasDifZ (fun t => KC.ofK (f t)) x u (KC.ofK v) :=
  h.linear (Algebra.linearMap K KC)

section
variable [ArcTheory] [TransferTheory]

private theorem dif_cexp {f : A → KC} {v : KC} (h : HasDifZ f x u v) (ha : ExpOK (f x).re) :
    HasDifZ (fun t => (f t).exp) x u ((f x).exp * v) := by
  rw [← (cexp_has ha).difZ]
  exact h.comp ((hol_cexp ha).at_disc mem_disc_self)

private theorem arc_cexp {f : K → KC} (h : Arc f) (ha : ExpOK (f 0).re)
    (w : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => (f t).exp) :=
  apply_arc (hol_cexp ha) h w

private theorem dif_exp {f : A → K} {v : K} (h : HasDifZ f x u v) (ha : ExpOK (f x)) :
    HasDifZ (fun t => (f t).exp) x u ((f x).exp * v) := by
  simpa using dif_re (dif_cexp (dif_ofK h) (by simpa using ha))

private theorem arc_exp {f : K → K} (h : Arc f) (ha : ExpOK (f 0))
    (w : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => (f t).exp) := by
  have g := arc_cexp h.ofK (by simpa using ha)
    (fun t ht => by simpa only [KC.ofK_sub] using (w t ht).ofK)
  simpa using g.re

private theorem dif_phase {f : A → K} {v : K} (h : HasDifZ f x u v) :
    HasDifZ (fun t => KC.phase (f t)) x u (KC.phase (f x) * KC.I * v) := by
  have g := dif_cexp ((dif_ofK h).mul (.const KC.I)) (by simp)
  rw [mul_right_comm, mul_assoc]
  simpa using g

private theorem arc_phase {f : K → K} (h : Arc f) (w : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => KC.phase (f t)) := by
  have g := arc_cexp (h.ofK.mul (.const KC.I)) (by simp) (fun t ht => by
    simpa only [KC.ofK_sub, sub_mul, add_zero] using (w t ht).ofK.mul .I)
  simpa using g

private theorem dif_wave {f : A → K} {v : K} (h : HasDifZ f x u v) :
    HasDifZ (fun t => KC.wave (f t)) x u (KC.wave (f x) * KC.I * (2 * (K.pi : KC)) * v) := by
  rw [mul_assoc]
  simpa only [KC.wave, zero_mul, zero_add, KC.ofK_mul, KC.ofK_ofNat] using
    dif_phase ((HasDifZ.const (2 * K.pi)).mul h)

private theorem arc_wave {f : K → K} (h : Arc f) (w : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => KC.wave (f t)) := by
  refine arc_phase ((Arc.const (2 * K.pi)).mul h) (fun t ht => ?_)
  simpa only [mul_sub, add_zero] using
    ((Price.ofNat 2).mul .pi_const).mul (w t ht)

end

/-! ## Positive and negative arguments -/

variable {a b : K}

private theorem low_disc (ha : Low p a) (hb : b ∈ disc p a) : Low p b := by
  simpa using ha.add hb

private theorem pos_disc (ha : Low p a) (pos : 0 < a) (hb : b ∈ disc p a) : 0 < b := by
  have h : a - b < a := by
    simpa only [abs_of_pos pos] using
      (le_abs_self _).trans_lt ((High.sub_symm hb).abs_lt ha)
  simpa using h

private theorem divide_disc (ha : Low p a) (hb : b ∈ disc p a) :
    b * a⁻¹ ∈ disc 0 1 := by
  change High 0 (b * a⁻¹ - 1)
  simpa only [sub_mul, mul_inv_cancel₀ ha.ne_zero, add_neg_cancel] using
    High.mul_price hb ha.inv

private theorem scalar [ArcTheory] [TransferTheory]
    {f : A → K} {v : K} (h : HasDifZ f x u v) {g : K → K} {c : K}
    {raw raw' : ℝ → ℝ}
    (hg : Hol g (disc p (f x)))
    (m : ModelsOn g raw (disc p (f x)))
    (r : ∀ t : Hy ℝ, Reads (f x) t →
      Ev (HasDerivAt raw (raw' t) t) ∧ Reads c (raw' t)) :
    HasDifZ (fun y => g (f y)) x u (v * c) := by
  have d : HasDifZ g (f x) v (v * c) := by
    refine m.hasDifZ_of_first (.disc ..) (.rep v) ?_
    intro t ht
    obtain ⟨hd, hr⟩ := r t ht
    refine ⟨hd.mono fun e => e.differentiableAt, ((Reads.rep v).mul hr).congr ?_⟩
    filter_upwards [hd] with i e
    rw [e.hasFDerivAt.fderiv]
    rfl
  rw [← d.difZ]
  exact h.comp (hg.at_disc mem_disc_self)

private theorem log_model (ha : Low p a) : ModelsOn K.log Real.log (disc p a) :=
  fun _ hb _ hx => hx.log (low_disc ha hb).ne_zero

private theorem sqrt_model (U : Set K) : ModelsOn K.sqrt Real.sqrt U :=
  fun _ _ _ hx => hx.sqrt

section
variable [TransferTheory]

private theorem hol_log (ha : Low p a) : Hol K.log (disc p a) := by
  have hd : Hol K.log (disc 0 1) :=
    (log_model ExactPrice.one.low).hol_of_rate
      (smooth_rate .one (Real.contDiffAt_log.mpr one_ne_zero))
  intro f hf w
  have ht : Arc (fun t => K.log (f t * a⁻¹)) :=
    hd (hf.mul (.const _)) (fun _ h => divide_disc ha (w h))
  refine (ht.add (.const a.log)).congr (fun t ht => ?_)
  dsimp only
  rw [K.log_mul (low_disc ha (w ht)).ne_zero (inv_ne_zero ha.ne_zero),
    K.log_inv, neg_add_cancel_right]

private theorem hol_sqrt (ha : Low p a) : Hol K.sqrt (disc p a) := by
  have hd : Hol K.sqrt (disc 0 1) :=
    (sqrt_model _).hol_of_rate (smooth_rate .one (Real.contDiffAt_sqrt one_ne_zero))
  intro f hf w
  have ht : Arc (fun t => K.sqrt (f t * a⁻¹)) :=
    hd (hf.mul (.const _)) (fun _ h => divide_disc ha (w h))
  refine (ht.mul (.const a.sqrt)).congr (fun t ht => ?_)
  dsimp only
  have h := pos_disc ExactPrice.one.low one_pos (divide_disc ha (w ht))
  rw [← K.sqrt_mul h.le, inv_mul_cancel_right₀ ha.ne_zero]

variable [ArcTheory]

private theorem dif_log {f : A → K} {v : K} (h : HasDifZ f x u v) (hn : f x ≠ 0) :
    HasDifZ (fun t => (f t).log) x u (v / f x) := by
  obtain ⟨_, ha⟩ := exists_low hn
  rw [div_eq_mul_inv]
  exact scalar (raw' := fun t => t⁻¹) h (hol_log ha) (log_model ha) fun _ ht =>
    ⟨(nz_of_not_flat (mt ht.flat_iff.mp hn)).mono Real.hasDerivAt_log, ht.inv hn⟩

private theorem dif_sqrt {f : A → K} {v : K} (h : HasDifZ f x u v) (hp : 0 < f x) :
    HasDifZ (fun t => (f t).sqrt) x u (v / (2 * (f x).sqrt)) := by
  obtain ⟨_, ha⟩ := exists_low hp.ne'
  rw [div_eq_mul_one_div]
  exact scalar (raw' := fun t => 1 / (2 * √t)) h (hol_sqrt ha) (sqrt_model _) fun _ ht =>
    ⟨(ht.ev_pos hp).mono fun e => Real.hasDerivAt_sqrt e.ne',
     Reads.one.div ((Reads.ofNat 2).mul ht.sqrt)
      (mul_ne_zero two_ne_zero (K.sqrt_pos.mpr hp).ne')⟩

private theorem dif_rlog {f : A → K} {v : K} (h : HasDifZ f x u v) (hn : f x ≠ 0) :
    HasDifZ (fun t => (f t).rlog) x u (((f x).log + 1) * v) := by
  apply (h.mul (dif_log h hn)).congr_value
  rw [mul_div_cancel₀ _ hn]
  ring

end

/-! ## Complex norm and square root -/

private theorem origin : 0 ∈ delta := High.zero

private theorem two : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2 : ℝ) ≠ 0)

private theorem choose_q {f : K → KC} (ha : Low p (f 0))
    (w : ∀ t ∈ delta, Price p (f t - f 0)) :
    ∃ q, Low q (f 0) ∧ ∀ t ∈ delta, Price q (f t) := by
  obtain ⟨q, hq⟩ := exists_exact ha.ne_zero
  refine ⟨q, hq.low, fun t ht => ?_⟩
  simpa using ((w t ht).mono (hq.price.le ha)).add hq.price

section
variable [ArcTheory] [TransferTheory]

private theorem sqrt_arc {f : K → K} (h : Arc f) (ha : Low p (f 0))
    (hp : ∀ t ∈ delta, Price p (f t)) :
    Arc (fun t => (f t).sqrt) :=
  apply_arc (hol_sqrt ha) h fun _ ht => (hp _ ht).sub (hp _ origin)

private theorem arc_norm {f : K → KC} (h : Arc f) (ha : Low p (f 0))
    (w : ∀ t ∈ delta, Price p (f t - f 0)) :
    Arc (fun t => (f t).abs) := by
  obtain ⟨q, l, b⟩ := choose_q ha w
  have hh : Arc (fun t => (f t).normSq) := by
    simp only [KC.normSq_apply]
    exact (h.re.pow 2).add (h.im.pow 2)
  exact sqrt_arc hh l.normSq (fun t ht => (b t ht).normSq)

private theorem arc_csqrt {f : K → KC} (h : Arc f) (ha : Low p (f 0))
    (w : ∀ t ∈ delta, Price p (f t - f 0)) (pos : ∀ t ∈ delta, 0 < (f t).re) :
    Arc (fun t => (f t).sqrt) := by
  let g (t : K) := ((f t).abs + (f t).re) / 2
  have hg : Arc g :=
    ((arc_norm h ha w).add h.re).div (.const _) (fun _ _ => two.price) two.low
  obtain ⟨q, l, b⟩ := choose_q ha w
  have pg (t) (ht : t ∈ delta) : Price (q - 0) (g t) :=
    ((b t ht).norm.add (b t ht).re).div two.low
  have pos' := (pos 0 origin).le
  have lg : Low (q - 0) (g 0) := by
    refine (l.norm.of_abs_le ?_).div two.price two_ne_zero
    rw [abs_of_nonneg (KC.abs_nonneg _)]
    exact (le_add_of_nonneg_right pos').trans (le_abs_self _)
  have nn : 0 ≤ g 0 := div_nonneg (add_nonneg (KC.abs_nonneg _) pos') zero_le_two
  have h' := sqrt_arc hg lg pg
  exact h'.mk (h.im.div ((Arc.const 2).mul h')
    (fun t ht => two.price.mul (pg t ht).sqrt) (two.low.mul (lg.sqrt nn)))

private theorem dif_norm {f : A → KC} {v : KC} (h : HasDifZ f x u v) (hn : f x ≠ 0) :
    HasDifZ (fun t => (f t).abs) x u (((f x).re * v.re + (f x).im * v.im) / (f x).abs) := by
  have g := dif_sqrt (((dif_re h).pow 2).add ((dif_im h).pow 2))
  simp only [← KC.normSq_apply] at g
  apply (g (KC.normSq_pos hn)).congr_value
  simp only [KC.abs, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc, ← mul_add]
  rw [mul_div_mul_left _ _ two_ne_zero]

private theorem dif_csqrt {f : A → KC} {v : KC} (h : HasDifZ f x u v) (hp : 0 < (f x).re) :
    HasDifZ (fun t => (f t).sqrt) x u (v / (2 * (f x).sqrt)) := by
  obtain ⟨r, l⟩ := exists_low hp.ne'
  have re {z : KC} (hz : z ∈ disc r (f x)) : z.re ∈ disc r (f x).re := by
    have q := High.re hz
    rw [KC.sub_re] at q
    exact q
  have ho : HolAt KC.sqrt (f x) := by
    refine ⟨r, ?_⟩
    intro g hg w
    exact arc_csqrt hg
      (p := r) (fun k => low_disc l (re (w origin)) k.re)
      (fun _ ht => (High.sub_trans (w ht) (High.sub_symm (w origin))).price)
      (fun _ ht => pos_disc l hp (re (w ht)))
  apply (h.comp ho).congr_value
  rw [eq_div_iff (mul_ne_zero two_ne_zero (KC.sqrt_ne_zero hp)), mul_comm]
  have s := (ho.hasDifZ v).pow 2
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at s
  have e := s.congr (g := fun z => z)
    ⟨r, fun _ hz => KC.sq_sqrt (pos_disc l hp (re hz))⟩
  exact e.uniq .id

end

/-! ## Cutoff -/

private theorem arc_flatGlue [ArcTheory] [TransferTheory] {f : K → K}
    (h : Arc f) (w : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => (f t).flatGlue) := by
  have d {t} (ht : t ∈ delta) : High 0 (f t - f 0) := h.high_sub_zero w ht
  by_cases hi : High 0 (f 0)
  · refine (Arc.const 0).congr fun t ht => (K.flatGlue_small ?_).symm
    simpa using (d ht).add hi
  change Low 0 (f 0) at hi
  rcases lt_or_gt_of_ne hi.ne_zero with neg | pos
  · refine (Arc.const 0).congr fun t ht => (K.flatGlue_zero ?_).symm
    apply nonpos_of_neg_nonneg
    apply le_of_lt
    apply pos_disc hi.neg (neg_pos.mpr neg)
    change High 0 _
    simpa only [neg_sub_neg] using (d ht).sub_symm
  · have he := h.inv_of_price_sub w hi
    have hg : Arc (fun t => K.exp (-(f t)⁻¹)) :=
      arc_exp he.neg (.of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr pos.le))) (fun t ht => by
        simpa only [neg_zero] using (low_disc hi (d ht)).inv.neg.sub hi.inv.neg)
    exact hg.congr fun _ ht => (K.flatGlue_pos_case (pos_disc hi pos (d ht))).symm

end

public theorem provider [ArcTheory] [TransferTheory] : ElemTheory where
  arc_sin h w := by simpa using (arc_phase h w).im
  arc_cos h w := by simpa using (arc_phase h w).re
  arc_phase h := arc_phase h
  arc_wave h := arc_wave h
  arc_exp h := arc_exp h
  arc_cexp h := arc_cexp h
  arc_norm h := arc_norm h
  arc_csqrt h := arc_csqrt h
  arc_flatGlue h := arc_flatGlue h
  arc_sqrt h ha := apply_arc (hol_sqrt ha) h
  arc_log h ha := apply_arc (hol_log ha) h
  arc_rlog h ha w := h.mul (apply_arc (hol_log ha) h w)
  arc_smoothTransition h w := by
    have g := arc_flatGlue h w
    have g' := arc_flatGlue ((Arc.const 1).sub h) (fun t ht => by
      rw [sub_sub_sub_cancel_left]
      exact (w t ht).sub_symm)
    exact g.div (g.add g') (fun _ _ => (Price.flatGlue _).add (.flatGlue _)) (.glue_denom _)
  dif_sin h := by simpa using dif_im (dif_phase h)
  dif_cos h := by simpa using dif_re (dif_phase h)
  dif_phase h := dif_phase h
  dif_wave h := dif_wave h
  dif_exp h := dif_exp h
  dif_cexp h := dif_cexp h
  dif_norm h := dif_norm h
  dif_csqrt h := dif_csqrt h
  dif_sqrt h := dif_sqrt h
  dif_log h := dif_log h
  dif_rlog h := dif_rlog h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.ElemProof.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ElemProof
