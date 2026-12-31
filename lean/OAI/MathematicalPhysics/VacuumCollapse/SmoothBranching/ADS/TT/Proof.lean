module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.Wall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Graviton classification

ADS qres, qecho. Link compact-cylinder TT wave synthesis and oscillator data.
Together with `Series` and `Wall`, proves the real-variable contract `TT.Theory`.

* Synthesis on positive Fock coefficients is a tame linear map, evaluating
  on beams by the explicit harmonic formula; this characterizes `graviton`.
  It intertwines energy with i∂ₜ. The slice inner product becomes a
  diagonal weight proportional to energy cubed minus energy.
* For both frequencies, oscillator pairs give exactly rapid series,
  thus exactly free waves. This includes Weyl encoding and wall uniqueness.
* Both directions have explicit finite losses (in particular to be used
  on zooms).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open Set Matrix MeasureTheory
open scoped Real ComplexConjugate ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Synthesis

open Grav

local notation "WaveF" => ESU → CM 3
local notation "I" => Complex.I

def plus (a : GravOsc) (i : Index) : ℂ := if i.1 then GMode.coeff a i.2 else 0

lemma plus_pos (a k) : plus a (true,k) = ip2 k.fock a := rfl
lemma plus_neg (a k) : plus a (false,k) = 0 := rfl

variable {a b : GravOsc}

lemma plus_smul (z : ℂ) (a) : plus (z • a) = z • plus a := by
  apply funext; rintro ⟨_|_, k⟩
  · simp [plus_neg]
  · exact ip2_smul_right ..

variable [OscAPI]

lemma plus_weight (n m : ℕ) (hm : 2*n+5 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃a⦄, Rapid a → Weight n (plus a) (C * spn m a) := by
  obtain ⟨C, hc, h⟩ := GMode.coeff_fock_est n
  refine ⟨C, hc, ?_⟩
  rintro a ha ⟨_|_, k⟩
  · rw [plus_neg, norm_zero, mul_zero]
    exact mul_nonneg hc.le (spn_nonneg ..)
  · exact (h ha k).trans (mul_le_mul_of_nonneg_left (ha.spn_mono hm) hc.le)

lemma plus_fast (ha : Rapid a) : Fast (plus a) := by
  intro n
  obtain ⟨_, _, h⟩ := plus_weight n _ le_rfl
  exact ⟨_, h ha⟩

lemma plus_est (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃a⦄, Rapid a →
      ∀ x, eNorm j (synth (plus a)) x ≤ C * spn (10 * (j+100)) a := by
  obtain ⟨C, hc, h⟩ := synth_est j
  obtain ⟨D, hd, g⟩ := plus_weight (j+10) (10 * (j+100)) (by omega)
  refine ⟨C*D, mul_pos hc hd, fun a ha x => ?_⟩
  rw [mul_assoc]
  exact h (plus_fast ha) (g ha) x

section
omit [OscAPI]

lemma note_pos (k : GMode) : note (true,k) = k.freq := one_mul _

lemma phase_pos (k : GMode) (t) :
    phase (true,k) t = Complex.exp (-I * k.freq * t) := by
  rw [phase, note_pos, Int.cast_natCast]

lemma phase_ax (k : GMode) (t) : phase (true,k) t = Spin.axPhase (k.1 + 3) t := by
  rw [phase_pos, Spin.axPhase, GMode.freq]
  congr 1; push_cast; ring

end

lemma plus_sum (ha : Rapid a) (x) :
    HasSum (fun k : GMode => ip2 k.fock a • mode (true,k) x) (synth (plus a) x) :=
  (plus_fast ha).sum_pos (plus_neg a) x

lemma synth_plus_smul (z : ℂ) (ha : Rapid a) :
    synth (plus (z • a)) = z • synth (plus a) := by
  rw [plus_smul, (plus_fast ha).synth_smul]

variable [SchAPI]

lemma plus_beam (v w) (x) : synth (plus (beam v w)) x = beamField v w x := by
  refine Eq.symm ((hasSum_harmonic_beam v w x.1 x.2).unique ?_)
  apply (plus_sum (rapid_beam v w) x).sigma
  intro n
  rw [GMode.harmonic_eq_sum_spatial, Finset.smul_sum]
  have u (k : GMode) : wave (true,k) = k.spatial := rfl
  simp only [mode, GMode.fock_ip2_beam, phase_ax, u, of_apply, smul_comm _ (Spin.axPhase ..)]
  exact hasSum_fintype _

lemma plus_add (ha : Rapid a) (hb : Rapid b) : plus (a+b) = plus a + plus b := by
  apply funext; rintro ⟨_|_, k⟩
  · simp [plus_neg]
  · exact k.rapid_fock.ip2_add_right ha hb

lemma synth_plus_add (ha : Rapid a) (hb : Rapid b) :
    synth (plus (a+b)) = synth (plus a) + synth (plus b) := by
  rw [plus_add ha hb, (plus_fast ha).synth_add (plus_fast hb)]

lemma plus_obs (x i j) : RapObs (fun a => synth (plus a) x i j) where
  add _ _ ha hb := by rw [synth_plus_add ha hb]; rfl
  smul r a ha := by rw [← Complex.coe_smul, synth_plus_smul _ ha]; simp
  bound := by
    obtain ⟨_, hc, h⟩ := plus_est 0
    exact ⟨_, _, hc, fun {a} ha => (norm_entry_le_entrywise_sup_norm _).trans
      ((norm_le_frNorm ESU.frame 0 (synth (plus a)) x).trans (h ha x))⟩

lemma main (ha : Rapid a) : graviton a = synth (plus a) := by
  funext x; ext i j : 1
  refine observe_eq _ (plus_obs x i j) (fun z _ hf => ?_) (fun v w => ?_) ha
  · rw [synth_plus_smul z hf]; rfl
  · rw [plus_beam]

lemma free_graviton (ha : Rapid a) : Free (graviton a) :=
  main ha ▸ (plus_fast ha).free

lemma graviton_add (ha : Rapid a) (hb : Rapid b) :
    graviton (a+b) = graviton a + graviton b := by
  rw [main (ha.add hb), main ha, main hb, synth_plus_add ha hb]

lemma graviton_smul (z : ℂ) (ha : Rapid a) :
    graviton (z • a) = z • graviton a := by
  rw [main (ha.smul z), main ha, synth_plus_smul z ha]

lemma graviton_zero : graviton 0 = 0 := by
  simpa using graviton_smul 0 (a := 0) rapid_zero

lemma graviton_proj (ha : Rapid a) : graviton (Grav.proj a) = graviton a := by
  have hr : Rapid (Grav.proj a) :=
    GMode.synth_coeff_proj ha ▸ (GMode.state_synth (GMode.rapid_coeff ha)).rapid
  have e : plus (Grav.proj a) = plus a := by unfold plus; rw [GMode.coeff_proj ha]
  rw [main hr, main ha, e]

lemma rapObs_graviton (x i j) : RapObs (fun a => graviton a x i j) :=
  (plus_obs x i j).congr fun _ ha => by rw [main ha]

lemma graviton_beam (v w) : graviton (beam v w) = beamField v w :=
  (main (rapid_beam ..)).trans (funext (plus_beam v w))

lemma graviton_fock (k : GMode) : graviton k.fock = mode (true,k) := by
  rw [main k.rapid_fock]
  funext x
  rw [← (plus_sum k.rapid_fock x).tsum_eq]
  simp [GMode.ip2_fock, ite_smul]

lemma hasSum_graviton (ha : Rapid a) :
    HasSum (fun k : GMode => ip2 k.fock a • graviton k.fock) (graviton a) := by
  simp_rw [graviton_fock]
  rw [main ha]
  apply tendsto_pi_nhds.mpr
  intro x
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact plus_sum ha x

omit [SchAPI] [OscAPI] in
lemma synth_time (α β : ℂ) {c d} (hc : Fast c) (hd : Fast d)
    (h : ∀ i, d i = (α + β * (-I * note i)) * c i) :
    synth d = α • synth c + β • Ederiv 0 (synth c) := by
  funext x
  have j : HasSum (fun i => c i • Ederiv 0 (mode i) x) (Ederiv 0 (synth c) x) :=
    (ContinuousLinearMap.proj (R := ℝ) 0).hasSum (hc.jetSum x)
  refine (hd.hasSum x).unique
    ((((hc.hasSum x).const_smul α).add (j.const_smul β)).congr_fun fun i => ?_)
  rw [h, time_mode, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1; ring

lemma graviton_energy (ha : Rapid a) :
    graviton (energy a) = I • Ederiv 0 (graviton a) := by
  have hr := rapOp_energy.rapid ha
  rw [main ha, main hr, synth_time 0 I (plus_fast ha) (plus_fast hr), zero_smul, zero_add]
  rintro ⟨_|_, k⟩
  · simp [plus_neg]
  · rw [zero_add, note_pos, Int.cast_natCast, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg,
      one_mul]
    exact GMode.coeff_energy ha k

omit [SchAPI] in
lemma primitive (ha : Rapid a) {n : ℤ} (hn : n < 3) :
    ∃ f, Free f ∧ synth (plus a) = (I*n) • f + Ederiv 0 f := by
  let g (i) := (I*n + -I * note i)
  have hg (k : GMode) : 1 ≤ ‖g (true,k)‖ := by
    rw [show g (true,k) = -I * ((k.freq : ℂ) - n) by
      unfold g; rw [note_pos, Int.cast_natCast]; ring]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    apply le_trans _ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.natCast_re, Complex.intCast_re]
    exact_mod_cast (show 1 ≤ (k.freq : ℤ) - n by unfold GMode.freq; omega)
  let d i := plus a i / g i
  have hd : Fast d := by
    apply (plus_fast ha).mono
    rintro ⟨_|_, k⟩
    · simp [d, plus_neg]
    · unfold d; rw [norm_div]
      exact div_le_self (norm_nonneg _) (hg k)
  refine ⟨_, hd.free, ?_⟩
  rw [synth_time (I*n) 1 hd (plus_fast ha), one_smul]
  rintro ⟨_|_, k⟩
  · simp [d, plus_neg]
  · rw [one_mul]; exact (mul_div_cancel₀ _ (norm_pos_iff.mp (zero_lt_one.trans_le (hg k)))).symm

lemma graviton_low (ha : Rapid a) (n : ℤ) (hn : n < 3) (q) :
    (∫ t : ℝ in 0..(2*π), Complex.exp (I*n*t) • graviton a (t,q)) = 0 := by
  obtain ⟨f, hf, he⟩ := primitive ha hn
  have per : f (2*π,q) = f (0,q) := by
    have e (s p) : f (s+π,-p) = -f (s,p) := hf.projective (s,p)
    have h := e (0+π) (-q)
    rw [e 0 q, neg_neg, Quilt.opp, zero_add, ← two_mul] at h
    exact h
  let E (t : ℝ) := Complex.exp (I*n*t)
  have hd (t : ℝ) : HasDerivAt E (E t * (I*n)) t := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I*n)).cexp
    simpa using h
  have diff (t : ℝ) :
      HasDerivAt (fun s => E s • f (s,q)) (E t • graviton a (t,q)) t := by
    rw [main ha, he, Pi.add_apply, smul_add, Pi.smul_apply, smul_smul, add_comm]
    exact (hd t).smul (hasDerivAt_Ederiv (hf.smooth.one _))
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => diff t)
    ((continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).smul
      ((free_graviton ha).smooth.continuous.comp (continuous_id.prodMk continuous_const))
      |>.intervalIntegrable ..)).trans ?_
  rw [per, show E (2*π) = E 0 by
    simp [E, show I*n*(2*π) = n*(2*π*I) by ring], sub_self]

lemma cube_sum (ha : State a) (hb : State b) :
    HasSum (fun k : GMode => power k.1 * conj (GMode.coeff a k) * GMode.coeff b k)
      (512 * π^4 * ip2 a (cube b)) := by
  have h₁ := state_energy hb
  have h₂ := state_energy h₁
  have h₃ := state_energy h₂
  rw [cube, ha.rapid.rapObs_ip2.sub h₃.rapid h₁.rapid]
  refine (((GMode.parseval_fock ha.rapid h₃).sub (GMode.parseval_fock ha.rapid h₁)).mul_left
    _).congr_fun fun k => ?_
  rw [GMode.coeff_energy h₂.rapid, GMode.coeff_energy h₁.rapid, GMode.coeff_energy hb.rapid,
    GMode.freq, power]
  push_cast; ring

lemma IP_graviton (ha : State a) (hb : State b) (t) :
    sliceIP (slice t (graviton a)) (slice t (graviton b)) =
      512 * π^4 * ip2 a (cube b) := by
  rw [main ha.rapid, main hb.rapid]
  exact (hasSum_pos ((plus_fast ha.rapid).parseval (plus_fast hb.rapid) t)
    (fun k => by simp [plus_neg])).unique (cube_sum ha hb)

lemma cube_lower (ha : State a) :
    (ip2 a a).re ≤ (512 * π^4 * ip2 a (cube a)).re := by
  refine hasSum_le (fun k => ?_) (Complex.reCLM.hasSum (GMode.parseval_fock ha.rapid ha))
    (Complex.reCLM.hasSum (cube_sum ha ha))
  simp only [Complex.reCLM_apply, mul_assoc, Complex.re_ofReal_mul,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (one_le_power _)

def signed (a b : GravOsc) : Index → ℂ :=
  plus a + reverse (plus b)

section
omit [SchAPI] [OscAPI]

lemma signed_pos (a b k) : signed a b (true,k) = GMode.coeff a k := by
  simp [signed, plus, reverse]

lemma signed_neg (a b k) : signed a b (false,k) = conj (GMode.coeff b k) := by
  simp [signed, plus, reverse]

lemma sum_blocks {f : Index → ℂ} {z u v} (hf : HasSum f z)
    (hp : HasSum (fun k => f (true,k)) u) (hm : HasSum (fun k => f (false,k)) v) :
    z = u + v := by
  have h : HasSum (fun b : Bool => if b then u else v) z :=
    hf.prod_fiberwise (by rintro (_|_); exact hm; exact hp)
  rw [h.unique (hasSum_fintype _)]
  simp

end

omit [SchAPI] in
lemma signed_fast (ha : Rapid a) (hb : Rapid b) : Fast (signed a b) :=
  (plus_fast ha).add (plus_fast hb).reverse

lemma polar_eq (ha : Rapid a) (hb : Rapid b) : polar a b = synth (signed a b) := by
  rw [signed, (plus_fast ha).synth_add (plus_fast hb).reverse, (plus_fast hb).synth_reverse,
    ← main ha, ← main hb]
  rfl

lemma IP_polar {c d} (ha : State a) (hb : State b) (hc : State c) (hd : State d) (t) :
    sliceIP (slice t (polar a b)) (slice t (polar c d)) =
      512 * π^4 * (ip2 a (cube c) + conj (ip2 b (cube d))) := by
  rw [polar_eq ha.rapid hb.rapid, polar_eq hc.rapid hd.rapid, mul_add]
  refine sum_blocks ((signed_fast ha.rapid hb.rapid).parseval (signed_fast hc.rapid hd.rapid) t)
    ?_ ?_
  · simp_rw [signed_pos]; exact cube_sum ha hc
  · have h := Complex.conjCLE.toContinuousLinearMap.hasSum (cube_sum hb hd)
    simpa [signed_neg, map_ofNat] using h

lemma IP_polar_lower (ha : State a) (hb : State b) (t) :
    (ip2 a a + ip2 b b).re ≤
      (sliceIP (slice t (polar a b)) (slice t (polar a b))).re := by
  rw [IP_polar ha hb ha hb, mul_add, Complex.add_re, Complex.add_re]
  refine add_le_add (cube_lower ha) ((cube_lower hb).trans_eq ?_)
  rw [← Complex.conj_re]
  simp

section
omit [SchAPI] [OscAPI]

lemma flip_add (f g : WaveF) : flip (f+g) = flip f + flip g :=
  funext fun x => congrFun (mirror_add (slice x.1 f) (slice x.1 g)) x.2

lemma flip_smul (z : ℂ) (f : WaveF) : flip (z • f) = z • flip f :=
  funext fun x => congrFun (mirror_smul z (slice x.1 f)) x.2

lemma flip_bar (f : WaveF) : flip (bar f) = bar (flip f) :=
  funext fun x => congrFun (mirror_bar (slice x.1 f)) x.2

lemma bar_add (f g : WaveF) : bar (f+g) = bar f + bar g := by ext; simp [bar]

lemma bar_smul (z : ℂ) (f : WaveF) : bar (z • f) = conj z • bar f := by ext; simp [bar]

lemma polar_apply (a b) : polar a b = graviton a + bar (flip (graviton b)) := rfl

lemma flip_polar (a b) : flip (polar a b) = bar (polar b a) := by
  rw [polar_apply, polar_apply, flip_add, flip_bar, flip_flip, bar_add, bar_twice]
  exact add_comm ..

lemma flip_field (a : GravPair) : flip a.field = bar a.flip.field := by
  unfold GravPair.field GravPair.flip; simp only [flip_polar, star_star]

end

def dataMode (a : GravPair) : Index → ℂ := signed a.1 (star a.2)

variable {p q : GravPair}

omit [SchAPI] in
lemma fast (h : p.State) : Fast (dataMode p) := signed_fast h.pos.rapid h.neg.rapid

lemma field_eq (h : p.State) : p.field = synth (dataMode p) :=
  polar_eq h.pos.rapid h.neg.rapid

lemma free_field (h : p.State) : Free p.field :=
  field_eq h ▸ (fast h).free

lemma field_add (hp : p.State) (hq : q.State) :
    GravPair.field (p+q) = p.field + q.field := by
  simp only [GravPair.field, polar_apply, Prod.fst_add, Prod.snd_add, star_add]
  rw [graviton_add hp.pos.rapid hq.pos.rapid, graviton_add hp.neg.rapid hq.neg.rapid,
    flip_add, bar_add]
  exact add_add_add_comm ..

lemma field_smul (z : ℂ) (hp : p.State) :
    GravPair.field (z • p) = z • p.field := by
  simp only [GravPair.field, polar_apply, Prod.smul_fst, Prod.smul_snd, star_smul]
  rw [graviton_smul z hp.pos.rapid, graviton_smul _ hp.neg.rapid,
    flip_smul, bar_smul, smul_add, Complex.star_def, starRingEnd_self_apply]

lemma exists_data {c} (hc : Fast c) :
    ∃ p : GravPair, p.State ∧ dataMode p = c := by
  let plus' k := c (true,k)
  let minus k := conj (c (false,k))
  have hp : RapidSeq GMode.weight plus' := by
    apply RapidSeq.of_bound GMode.one_le_weight
    intro j
    obtain ⟨B, h⟩ := hc j
    exact ⟨B, fun k => h (true,k)⟩
  have hm : RapidSeq GMode.weight minus := by
    apply RapidSeq.of_bound GMode.one_le_weight
    intro j
    obtain ⟨B, h⟩ := hc j
    refine ⟨B, fun k => ?_⟩
    unfold minus
    rw [Complex.norm_conj]
    exact h (false,k)
  refine ⟨(GMode.synth plus', star (GMode.synth minus)), ⟨GMode.state_synth hp, ?_⟩, ?_⟩
  · simpa only [star_star] using GMode.state_synth hm
  · apply funext; rintro ⟨_|_, k⟩ <;>
      simp [dataMode, signed_pos, signed_neg, GMode.coeff_synth hp, GMode.coeff_synth hm] <;>
      simp [minus, plus']

lemma exists_field {f} (h : Free f) : ∃ p : GravPair, p.State ∧ p.field = f := by
  obtain ⟨_, hc, rfl⟩ := free_iff.mp h
  obtain ⟨p, hp, rfl⟩ := exists_data hc
  exact ⟨p, hp, field_eq hp⟩

lemma field_shift_iff (hp : p.State) (hq : q.State) (t : ℝ) :
    (∀ x, p.field (ESU.shift t x) = q.field x) ↔ ∀ k : GMode,
      Complex.exp (-I * k.freq * t) * GMode.coeff p.1 k = GMode.coeff q.1 k ∧
      Complex.exp (-I * k.freq * t) * GMode.coeff (star p.2) k = GMode.coeff (star q.2) k := by
  have e (k) : phase (false,k) t = conj (phase (true,k) t) := (phase_flip (false,k) t).symm
  rw [field_eq hp, field_eq hq, (fast hp).shift_iff (fast hq)]
  simp only [Index, Prod.forall, Bool.forall_bool, dataMode, signed_neg, signed_pos,
    e, phase_pos, ← map_mul, (starRingEnd ℂ).injective.eq_iff, forall_and]
  exact and_comm

lemma field_inj (hp : p.State) (hq : q.State) (he : p.field = q.field) : p = q := by
  have hc := (field_shift_iff hp hq 0).mp (fun x => by simp [ESU.shift, he])
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hc
  exact Prod.ext (GMode.coeff_ext hp.pos hq.pos fun k => (hc k).1)
    (star_injective (GMode.coeff_ext hp.neg hq.neg fun k => (hc k).2))

omit [SchAPI] [OscAPI] in
lemma wall_eq (p : GravPair) : p.wall = wall p.1 + bar (wall (star p.2)) := by
  change traceL (polar _ _) = _
  rw [polar_apply, map_add]
  congr 1
  exact (trace_bar _).trans (congrArg bar (trace_flip _))

lemma wall_inj (hp : p.State) (hq : q.State) (he : p.wall = q.wall) : p = q :=
  field_inj hp hq (trace_inj (free_field hp) (free_field hq) he)

lemma wallReal_inj (ha : State a) (hb : State b) (he : wallReal a = wallReal b) : a = b := by
  have hs (u : GravOsc) (h : State u) : GravPair.State (u, star u) :=
    ⟨h, by simpa⟩
  have hw (u : GravOsc) : GravPair.wall (u, star u) =
      fun x => (wallReal u x).map Complex.ofReal := by
    rw [wall_eq]
    funext x; ext i j : 1
    simp [wallReal, bar, Complex.add_conj]
  exact congrArg Prod.fst (wall_inj (hs _ ha) (hs _ hb) (by rw [hw, hw, he]))

/-! ## Weyl encoding -/

open WCart (chiral_stf chiral_both neg_chiral_both both_chiral both_add both_smul
  DiracTheory both R4)

section
omit [SchAPI] [OscAPI]

lemma plus_pack (f) : WCart.chiral I ∘ pack f = f :=
  funext fun _ => chiral_both Complex.I_sq ..

lemma minus_pack (f) : WCart.chiral (-I) ∘ pack f = flip f :=
  funext fun _ => neg_chiral_both Complex.I_sq ..

lemma pack_eq {f g} (h : EqOn (pack f) (pack g) ESU.half) : f = g := by
  have h₁ : EqOn f g ESU.half := by
    rw [← plus_pack f, ← plus_pack g]
    exact h.comp_left
  have h₂ : EqOn (flip f) (flip g) ESU.half := by
    rw [← minus_pack f, ← minus_pack g]
    exact h.comp_left
  funext x
  rcases le_total 0 (ESU.z x) with hx|hx
  · exact h₁ hx
  · have hm : ESU.mirror x ∈ ESU.half := by change 0 ≤ ESU.z _; simpa [ESU.z_mirror]
    rw [← flip_flip f, ← flip_flip g, flip_pullC, h₂ hm, ← flip_pullC]

lemma pack_add (f g) : pack (f+g) = pack f + pack g := by
  funext x; rw [pack, flip_add]
  exact both_add ..

lemma pack_smul (z : ℂ) (f) : pack (z • f) = z • pack f := by
  funext x; rw [pack, flip_smul]
  exact both_smul ..

lemma biv_star (a b : CV 3) (i j) :
    conj (WCart.biv a b i j) = WCart.biv (star a) (star b) i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [WCart.biv]
  split_ifs <;> simp

local notation "C" => starRingEnd ℂ

lemma pack_star (a b : CM 3) :
    star (WCart.pack a b) = WCart.pack (a.map C) (b.map C) := by
  funext i j k l
  simp only [Pi.star_apply, Complex.star_def, WCart.pack, biv_star]
  congr 1
  · funext p; rw [Pi.star_apply, Complex.star_def, biv_star]; rfl
  · funext p; rw [Pi.star_apply, Complex.star_def, biv_star, star_neg]; rfl

lemma both_star (a b : CM 3) :
    star (both I a b) = both I (b.map C) (a.map C) := by
  rw [WCart.both, WCart.both, pack_star]
  congr 1 <;> ext i j : 1 <;> simp [map_ofNat] <;> ring

lemma weyl_flip (p : GravPair) : p.flip.weyl = star p.weyl := by
  have e : flip p.flip.field = bar p.field := by rw [flip_field, GravPair.flip_flip]
  have d : bar (flip p.field) = p.flip.field := by rw [flip_field, bar_twice]
  funext x
  rw [GravPair.weyl, pack, e, ← d]
  exact (both_star ..).symm

lemma shift_pack (t : ℝ) (f : WaveF) :
    pack (f ∘ ESU.shift t) = pack f ∘ ESU.shift t := rfl

end

lemma weyl_shift_iff (hp : p.State) (hq : q.State) (t : ℝ) :
    EqOn (p.weyl ∘ ESU.shift t) q.weyl ESU.half ↔ ∀ k : GMode,
      Complex.exp (-I * k.freq * t) * ip2 k.fock p.1 = ip2 k.fock q.1 ∧
      Complex.exp (-I * k.freq * t) * ip2 k.fock (star p.2) = ip2 k.fock (star q.2) := by
  refine Iff.trans ?_ (field_shift_iff hp hq t)
  rw [GravPair.weyl, GravPair.weyl, ← shift_pack]
  change _ ↔ ∀ x, (p.field ∘ ESU.shift t) x = _
  rw [← funext_iff]
  exact ⟨pack_eq, fun h _ _ => congrFun (congrArg pack h) _⟩

variable {w : ESU → R4 ℂ}

lemma ofWeyl_eq (hp : p.State) (he : EqOn p.weyl w ESU.half) :
    GravPair.ofWeyl w = p := by
  have h : ∃ q : GravPair, q.State ∧ EqOn q.weyl w ESU.half := ⟨p, hp, he⟩
  obtain ⟨h1,h2⟩ := Classical.epsilon_spec h
  exact field_inj h1 hp (pack_eq (h2.trans he.symm))

variable [DiracTheory]

section
omit [OscAPI] [SchAPI]

lemma weak_pack {f} (hf : Free f) : WeakFree (pack f) where
  smooth _ hx := cmAt_pack hf.smooth.cmAt (hf.half.smooth_minus _ hx)
  isW _ hx := WCart.isW_both (hf.stf _) (hf.half.stf_minus _ hx) _
  plus _ hx := by rw [plus_pack]; exact hf.half.plus _ hx
  minus _ hx := by rw [minus_pack]; exact hf.half.minus _ hx
  matching x hx := by
    rw [minus_pack, pack, chiral_both Complex.I_sq]
    exact hf.half.matching x hx

lemma weak_chiral (h : WeakFree w) :
    HalfFree (WCart.chiral I ∘ w) (WCart.chiral (-I) ∘ w) where
  smooth_plus _ hx := cmAt_chiral _ (h.smooth _ hx)
  smooth_minus _ hx := cmAt_chiral _ (h.smooth _ hx)
  stf_plus _ hx := chiral_stf (h.isW _ hx) _
  stf_minus _ hx := chiral_stf (h.isW _ hx) _
  plus := h.plus
  minus := h.minus
  matching := h.matching

def stream (w : ESU → R4 ℂ) :=
  Quilt.stream (double (WCart.chiral I ∘ w) (WCart.chiral (-I) ∘ w))

end

lemma exists_half {f g} (h : HalfFree f g) :
    ∃ p : GravPair, p.State ∧ EqOn p.field f ESU.half ∧ EqOn (flip p.field) g ESU.half := by
  obtain ⟨p, hp, he⟩ := exists_field h.song.fast.free
  refine ⟨p, hp, ?_⟩
  rw [he]
  exact h.extend

lemma ofWeyl (h : WeakFree w) :
    (GravPair.ofWeyl w).State ∧ EqOn (GravPair.ofWeyl w).weyl w ESU.half ∧
    dataMode (GravPair.ofWeyl w) = stream w := by
  have hd := weak_chiral h
  obtain ⟨p, hp, he⟩ := exists_data hd.song.fast
  have eq : EqOn p.weyl w ESU.half := by
    intro x hx
    rw [GravPair.weyl, field_eq hp, he, pack, hd.extend.1 hx, hd.extend.2 hx]
    exact both_chiral Complex.I_sq (h.isW _ hx)
  rw [ofWeyl_eq hp eq]
  exact ⟨hp, eq, he⟩

/-! ## Two-way estimates -/

def sizePair (j : ℕ) (p : GravPair) := spn j p.1 + spn j (star p.2)

section
omit [DiracTheory]

section
omit [OscAPI] [SchAPI]

lemma sizePair_eq (hp : p.State) (j) : sizePair j p = spn j p.1 + spn j p.2 := by
  have e : spn j (star (star p.2)) = spn j (star p.2) := hp.neg.rapid.spn_conj j
  rw [sizePair, ← e, star_star]

lemma sizePair_flip (j p) : sizePair j (GravPair.flip p) = sizePair j p := by
  simp [sizePair, GravPair.flip, add_comm]

end

lemma field_est (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃p : GravPair⦄, p.State →
      ∀ x, eNorm j p.field x ≤ C * sizePair (10*(j+100)) p := by
  obtain ⟨C, hc, h⟩ := synth_est j
  obtain ⟨D, hd, g⟩ := GMode.coeff_fock_est (j+10)
  refine ⟨C*D, mul_pos hc hd, fun p hp x => ?_⟩
  rw [field_eq hp, mul_assoc]
  apply h (fast hp)
  rintro ⟨_|_, k⟩
  · rw [dataMode, signed_neg, Complex.norm_conj]
    exact (g hp.neg.rapid k).trans (mul_le_mul_of_nonneg_left
      ((hp.neg.rapid.spn_mono (by omega)).trans
        (le_add_of_nonneg_left (spn_nonneg ..))) hd.le)
  · rw [dataMode, signed_pos]
    exact (g hp.pos.rapid k).trans (mul_le_mul_of_nonneg_left
      ((hp.pos.rapid.spn_mono (by omega)).trans
        (le_add_of_nonneg_right (spn_nonneg ..))) hd.le)

def encode : CM 3 × CM 3 →L[ℝ] R4 ℂ :=
  ((bothL I).restrictScalars ℝ).comp ((ContinuousLinearMap.id ℝ _).prodMap barL)

omit [SchAPI] [OscAPI] in
lemma weyl_eq (p : GravPair) : p.weyl = fun x => encode (p.field x, p.flip.field x) := by
  funext x; rw [GravPair.weyl, pack, flip_field]; rfl

lemma weyl_est (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ p : GravPair, p.State →
    ∀ x, eNorm j p.weyl x ≤ C * (spn (10 * (j+100)) p.1 + spn (10 * (j+100)) p.2) := by
  obtain ⟨C, hc, h⟩ := field_est j
  have he : 0 < max 1 ‖encode‖ := lt_max_of_lt_left zero_lt_one
  refine ⟨_ * C, mul_pos he hc, fun p hp x => ?_⟩
  rw [← sizePair_eq hp, weyl_eq, mul_assoc]
  have h₁ := ((free_field hp).smooth x).order j
  have h₂ := ((free_field hp.flip).smooth x).order j
  refine (ESU.isDFrame.frNorm_clm (h₁.prodMk h₂) encode).trans
    (mul_le_mul (le_max_right ..) ?_ frNorm_nonneg he.le)
  rw [ESU.isDFrame.frNorm_prodMk h₁ h₂]
  refine max_le (h hp x) ?_
  rw [← sizePair_flip]
  exact h hp.flip x

lemma sizePair_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃p : GravPair⦄, p.State →
      ∀ ⦃B⦄, Weight (j+14) (dataMode p) B → sizePair j p ≤ C * B := by
  obtain ⟨C, hc, h⟩ := GMode.spn_from_coeff_est j
  refine ⟨C+C, add_pos hc hc, fun p hp B hb => ?_⟩
  rw [add_mul]
  refine add_le_add (h hp.pos fun k => ?_) (h hp.neg fun k => ?_)
  · simpa only [pitch, dataMode, signed_pos] using hb (true,k)
  · simpa only [pitch, dataMode, signed_neg, Complex.norm_conj] using hb (false,k)

end

def decode (χ : ℂ) : R4 ℂ →L[ℝ] CM 3 := (chiralL χ).restrictScalars ℝ

section
omit [OscAPI] [SchAPI] [DiracTheory]

lemma initial_compact : IsCompact initialSet := by
  have e : initialSet = ({0} : Set ℝ) ×ˢ Quilt.hemi := by ext; exact and_comm
  rw [e]
  exact isCompact_singleton.prod
    (isClosed_le continuous_const (S3.cm_z (k := 0)).continuous).isCompact

lemma chiral_bound (h : WeakFree w) (χ : ℂ) {n m : ℕ} (hm : n ≤ m)
    {D : ℝ} (hd : ‖decode χ‖ ≤ D) (hD : 0 ≤ D) :
    ∀ x ∈ initialSet, ‖timesD n (WCart.chiral χ ∘ w) x‖ ≤ D * eSup m w initialSet := by
  intro x hx
  have hw : ∀ y ∈ initialSet, CmAt ESU m w y :=
    fun _ hy => (h.smooth _ hy.1).order m
  change ‖frDs ESU ESU.frame (List.replicate n 0) (fun x => decode χ (w x)) x‖ ≤ _
  refine (norm_frDs_le_frNorm (by simpa only [List.length_replicate] using hm)).trans
    ((ESU.isDFrame.frNorm_clm (hw _ hx) _).trans (mul_le_mul hd
      (ESU.isDFrame.frNorm_le_frSup initial_compact hw hx) frNorm_nonneg hD))

end

lemma ofWeyl_est (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ w, WeakFree w →
    spn j (GravPair.ofWeyl w).1 + spn j (GravPair.ofWeyl w).2 ≤
      C * eSup (10 * (j+100)) w initialSet := by
  obtain ⟨C, hc, h⟩ := sizePair_bound j
  let D := max 1 (max ‖decode I‖ ‖decode (-I)‖)
  have hd : 0 < D := lt_max_of_lt_left zero_lt_one
  have hr : 0 < radius := zero_lt_one.trans_le radius_one
  refine ⟨C * (gain * (radius * D)), mul_pos hc (mul_pos gain_pos (mul_pos hr hd)),
    fun w hw => ?_⟩
  obtain ⟨hp, -, he⟩ := ofWeyl hw
  rw [← sizePair_eq hp, mul_assoc, mul_assoc, mul_assoc]
  apply h hp
  rw [he]
  apply (weak_chiral hw).weight
  · exact chiral_bound hw I (by omega) ((le_max_left ..).trans (le_max_right ..)) hd.le
  · exact chiral_bound hw (-I) (by omega) ((le_max_right ..).trans (le_max_right ..)) hd.le

end Synthesis

open Synthesis in
public theorem providesTheory [SchAPI] [OscAPI] [WCart.DiracTheory] : Theory where
  mirror_mirror := mirror_mirror
  flip_flip := flip_flip
  mirror_add := mirror_add
  mirror_smul := mirror_smul
  mirror_bar := mirror_bar
  continuous_mirror := continuous_mirror
  cm_mirror := cm_mirror
  sliceIP_mirror := ip_mirror
  flipO_equator := flipO_equator
  trace_flip := trace_flip
  trace_bar := trace_bar
  cmAt_flip := cmAt_flip
  jet_flip := fun h => (hasJet h).flip.eq
  jet_flipB := fun h => (hasJet h).flipB.eq
  d_flip := d_flip
  q_flip := q_flip
  left_lap := left_lap
  both_curl := Both.curl_eq
  project_comm := project_comm
  both_band := Both.band
  both_triangle := Both.triangle
  both_bar := both_bar
  both_IP := Both.orthogonal
  both_antipode := Both.antipode
  both_cm := Both.cm
  both_harmonic := both_harmonic
  both_spatial := both_spatial
  spatial_IP := spatial_IP
  spatial_span := spatial_span
  both_tt := Both.tt
  both_tt_gap := Both.tt_gap
  tt_add := IsTT.add
  tt_smul := fun z _ h => IsTT.smul h z
  tt_mirror := IsTT.mirror
  tt_bar := IsTT.bar
  tt_cotton := tt_cotton
  cotton_add := cotton_add
  cotton_grad := cotton_grad
  ofCotton_spec := ofCotton_spec
  tt_slice := Free.tt
  evol_slice := evol_slice
  evol_zero := evol_zero
  free_evol := free_evol
  reality_evol := reality_evol
  cone_evol := fun _ => cone_evol
  graviton_zero := graviton_zero
  graviton_add := graviton_add
  graviton_smul := fun z _ => graviton_smul z
  graviton_proj := graviton_proj
  rapObs_graviton := rapObs_graviton
  graviton_beam := graviton_beam
  graviton_fock := fun k x => by rw [graviton_fock, mode, phase_pos]; rfl
  hasSum_graviton := hasSum_graviton
  free_graviton := free_graviton
  graviton_energy := graviton_energy
  IP_graviton := IP_graviton
  graviton_low := graviton_low
  IP_polar := IP_polar
  IP_polar_lower := IP_polar_lower
  free_field := free_field
  field_add := field_add
  field_smul := fun z _ => field_smul z
  weyl_add := fun h g => (congrArg pack (field_add h g)).trans (pack_add ..)
  weyl_smul := fun z _ h => (congrArg pack (field_smul z h)).trans (pack_smul ..)
  weyl_flip := fun _ => weyl_flip _
  weyl_shift_iff := weyl_shift_iff
  exists_field := exists_field
  projective := Free.projective
  weak_pack := weak_pack
  weak_chiral := weak_chiral
  exists_half := exists_half
  state_ofWeyl := fun h => (ofWeyl h).1
  weyl_ofWeyl := fun h => (ofWeyl h).2.1
  ofWeyl_eq := ofWeyl_eq
  cm_trace := fun h _ => cmAt_trace h.smooth.cmAt
  trace_inj := trace_inj
  wall_eq := wall_eq
  wall_inj := wall_inj
  wallReal_inj := wallReal_inj
  spatial_est := spatial_est
  ofCotton_est := ofCotton_est
  evol_est := evol_est
  graviton_est := fun j => by
    obtain ⟨C, hc, h⟩ := plus_est j
    refine ⟨C, hc, fun a ha => ?_⟩
    rw [Synthesis.main ha]; exact h ha
  fock_est := fun j => by
    obtain ⟨C, hc, h⟩ := mode_est j
    refine ⟨C, hc, fun k x => ?_⟩
    rw [graviton_fock]
    exact (h (true,k) x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pitch (true,k)) (by omega)) hc.le)
  weyl_est := weyl_est
  ofWeyl_est := ofWeyl_est
  tt_approx := by
    simp_rw [graviton_fock]
    exact TT.approx

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.TT.providesTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT
