module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.RadialRotations

/-! # Reaching the target

Generate short fields and local plane waves.
Write the target as curl, localize with short slots.
Each Fourier-mode bracket is reached exactly by short-slot
locality; then sum. Final tiny correction once back at the
target (so solidity is clear).
-/

open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis

open Set Metric Filter Analysis.AsymptoticField
open scoped ContDiff FastVector

namespace Build

/-! ## Short slots and axial rotation -/

private def brief : RadialCut := ⟨9/8, 5/4, by norm_num, by norm_num⟩

/-- Generation with agreement on 9/8 and support in 11/8. -/
def Short {s : Scene} (R : s.Fields → Prop) (r : RepresentativeSequence ℝ) (v : VF) : Prop :=
  ∃ u : RepresentativeSequence VF, R (fun i _ => u i) ∧ Ev i,
    tsupport (u i) ⊆ ball 0 (11/8 * r i) ∧ EqOn (u i) v (ball 0 (9/8 * r i))

namespace Setup

variable {s : Scene} {r W : RepresentativeSequence ℝ} {R : s.Fields → Prop} (p : Setup s r W R)
include p

private theorem short_far : Ev i, ball (0 : R3) (9/8 * r i) ⊆ ball 0 (2 * W i) := by
  filter_upwards [p.r_one, p.rW] with i hr hrw
  exact ball_subset_ball (mul_le_mul (by norm_num) hrw (zero_le_one.trans hr) zero_le_two)

private theorem short_const (a : R3) : Short R r (fun _ => a) := by
  obtain ⟨b, d, rfl⟩ := exists_cross a
  obtain ⟨u, hu, he⟩ := p.seed.const d
  have ht := p.taper (c := brief) (by norm_num [brief]) b
  refine ⟨fun i => lieBracket (u i) (radial b (brief.taper (r i))), p.bracket hu ht, ?_⟩
  filter_upwards [p.r_one, p.short_far, he] with i hr hf he
  have hp := zero_lt_one.trans_le hr
  constructor
  · exact lieBracket_op.tsupport_right.trans ((brief.taper_support hp b).trans
      (closedBall_subset_ball (mul_lt_mul_of_pos_right (by norm_num [brief]) hp)))
  · rw [← const_cross]
    exact bracket_eqOn isOpen_ball (he.mono hf) fun x hx => by
      rw [radial, brief.taper_one hp (mem_ball_zero_iff.mp hx).le, one_smul]

theorem short : ∀ l, Short R r (slot l)
  | some _ => p.short_const _
  | none => by
    obtain ⟨u, hu, eu⟩ := p.short_const ones
    obtain ⟨v, hv, ev⟩ := p.seed.quad
    refine ⟨fun i => lieBracket (u i) (v i), p.bracket hu hv, ?_⟩
    filter_upwards [p.short_far, eu, ev] with i hf eu ev
    rw [slot, D, ← const_Q]
    exact ⟨lieBracket_op.tsupport_left.trans eu.1,
      bracket_eqOn isOpen_ball eu.2 (ev.mono hf)⟩

end Setup

def wider : RadialCut := ⟨11/8, 23/16, by norm_num, by norm_num⟩

/-- Angular velocity for axial rotation. -/
def phase (a : R3) (r k : ℝ) (x : R3) :=
  k * (deriv (wider.tilt r) (dot x x) * dot a x)

theorem phase_eq (a : R3) {r : ℝ} (hr : 0 < r) (k) (x) (hx : ‖x‖ < 11/8 * r) :
    phase a r k x = k * dot a x := by rw [phase, wider.deriv_one hr hx, one_mul]

theorem phase_zero (a : R3) {r : ℝ} (hr : 0 < r) (k) (x) (hx : 3/2 * r ≤ ‖x‖) :
    phase a r k x = 0 := by
  rw [phase, wider.deriv_zero hr
    ((mul_lt_mul_of_pos_right (by norm_num [wider]) hr).trans_le hx),
    zero_mul, mul_zero]

namespace Setup

variable {s : Scene} {r W : RepresentativeSequence ℝ} {R : s.Fields → Prop} (p : Setup s r W R)
include p
variable {a : RepresentativeSequence R3} {k : RepresentativeSequence ℝ}

/-- The excursion for generating plane waves. -/
theorem axial_spin (ha : Ev i, ‖a i‖ = 1) (hk : Cheap s.l.N k) :
    R (fun i _ x => phase (a i) (r i) (k i) x • cross (a i) x) ∧
      s.Excursion (fun i _ x => phase (a i) (r i) (k i) x • cross (a i) x)
        (fun i _ => ISynth.spin (a i) (phase (a i) (r i) (k i))) := by
  have hc : Cheap s.l.N a := axis_cheap ha
  have hw : wider.b ≤ 3/2 := by norm_num [wider]
  constructor
  · have he := p.far_const (a := fun i _ => a i) ⟨fun _ => hc, s.lip_const _⟩
    apply p.congr (p.scale (p.bracket he (p.tilt hw hc)) (hk.mul (.const 2⁻¹)))
    filter_upwards [p.r_one, p.rW] with i hr hrw
    funext j x
    rw [bracket_replace_left isOpen_ball
        ((wider.tilt_support (zero_lt_one.trans_le hr) _).trans
          (closedBall_subset_ball (scaled_radius hw hr hrw))) (farConst_eq (hr.trans hrw) _),
      const_radial (wider.tilt_diff _), Pi.smul_apply, phase, smul_smul]
    congr 1
    ring
  refine p.spin_excursion ha _ ?_ ?_ ?_ ?_
  · internal i
    intro t x
    rw [phase, phase, dot_self, dot_self, ISynth.norm_turn ha, ISynth.dot_axis_turn ha]
  · filter_upwards [p.r_one, p.rW] with i hr hrw x hx
    exact phase_zero _ (zero_lt_one.trans_le hr) _ _ (by linarith only [hr, hrw, hx])
  · intro x hx
    have X := JGood.id hx
    have S := X.dot_good X
    exact (JGood.const (hk.weaken s.l.N_weight)).mul
      ((S.post (wider.deriv_good p.r_one S.val)).mul
        ((JGood.const (axis_cheap ha)).dot_good X))
  · filter_upwards [p.r_one] with i hr t _
    refine ⟨0, ?_, fun x hx _ => ?_⟩
    · rw [abs_zero]
      exact pow_nonneg (s.l.K.pos i).le _
    · rw [ISynth.spin, phase_zero _ (zero_lt_one.trans_le hr) _ _ hx,
        mul_zero, ISynth.turn_angle_zero,
        twist_angle_zero]

/-! ## Plane waves locally -/

variable {b : ∀ i, s.J i → R3}

omit p in
theorem cheap_cross {P : Rate} {v : RepresentativeSequence R3} (h : Cheap P v) :
    Cheap P (fun i => crossCLM ℝ (v i)) :=
  ((Cheap.const ‖crossCLM ℝ‖).mul h.norm).of_norm_le
    (holds_of_all fun _ => ContinuousLinearMap.le_opNorm ..)

/-- The rotation-pulled translation. -/
private theorem local_turn (ha : Ev i, ‖a i‖ = 1) (hk : Cheap s.l.N k)
    (hb : Amplitude s b) (ht : Ev i, ∀ j, dot (a i) (b i j) = 0) :
    ∃ u, R u ∧ Ev i, ∀ j x, ‖x‖ < 11/8 * r i →
      u i j x = ISynth.turn (a i) (-(k i * dot (a i) x)) (b i j) := by
  obtain ⟨h, he⟩ := p.axial_spin ha hk
  refine ⟨_, p.conjugate h (p.far_const hb) he, ?_⟩
  filter_upwards [back_diff he, ha, ht, p.r_one, p.rW] with i hd ha ht hr hrw j x hx
  have hx' : ISynth.spin (a i) (phase (a i) (r i) (k i)) 1 x ∈ ball 0 (2 * W i) := by
    rw [mem_ball_zero_iff, ISynth.norm_spin _ ha]
    linarith only [hr, hrw, hx]
  rw [Scene.pull, farConst_eq (hr.trans hrw) _ hx']
  exact ISynth.spin_pull_translation _ ha (ht j) hd (phase_eq _ (zero_lt_one.trans_le hr) _) hx

theorem local_wave (ha : Ev i, ‖a i‖ = 1) (hk : Cheap s.l.N k)
    (hb : Amplitude s b) (ht : Ev i, ∀ j, dot (a i) (b i j) = 0) :
    ∃ u, R u ∧ Ev i, ∀ j x, ‖x‖ < 11/8 * r i →
      u i j x = cas (k i * dot (a i) x) • b i j := by
  have c := cheap_cross (P := s.l.N) (axis_cheap ha)
  have d := Cheap.const (P := s.l.N) (ContinuousLinearMap.id ℝ R3)
  have bm : Amplitude s (fun i j => b i j - cross (a i) (b i j)) := hb.map (d.sub c)
  have bp : Amplitude s (fun i j => b i j + cross (a i) (b i j)) := hb.map (d.add c)
  obtain ⟨u, hu, eu⟩ := p.local_turn ha hk.neg bm (ht.mono fun i hi j => by
    rw [dot_sub_right, hi, dot_cross_self_left, sub_self])
  obtain ⟨v, hv, ev⟩ := p.local_turn ha hk bp (ht.mono fun i hi j => by
    rw [dot_add_right, hi, dot_cross_self_left, add_zero])
  refine ⟨_, p.scale (p.add hu hv) (.const 2⁻¹), ?_⟩
  filter_upwards [eu, ev, ha, ht] with i eu ev ha ht j x hx
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.add_apply, eu j x hx, ev j x hx,
    cas_smul ha (ht j), neg_mul, neg_neg]

end Setup

/-! ## Target-like fields -/

/-- Supported on inner radius, with uniform inner spatial budget and
the requested dependence on data keys. -/
structure Inside (s : Scene) (r : RepresentativeSequence ℝ) (v : s.Fields) : Prop where
  support : Ev i, ∀ j, tsupport (v i j) ⊆ closedBall 0 (r i)
  good : ∀ (j : s.Keys) x, JGood s.l.N (fun i => v i (j i)) x
  lip : s.Lip v

namespace Inside

variable {s : Scene} {r : RepresentativeSequence ℝ} {v : s.Fields}

theorem spatial (h : Inside s r v) : s.Spatial v :=
  fun j x => (h.good j x).weaken s.l.N_weight

theorem smooth (h : Inside s r v) : Ev i, ∀ j, ContDiff ℝ ∞ (v i j) :=
  h.spatial.smooth

end Inside

namespace Setup

variable {s : Scene} {r W : RepresentativeSequence ℝ} {R : s.Fields → Prop} (p : Setup s r W R)
include p

variable {v : s.Fields}

/-! ## The potential -/

theorem potential (h : Inside s r v)
    (hd : Ev i, ∀ j, coordDivergence (v i j) = 0) :
    ∃ u : s.Fields, Inside s r u ∧ Ev i, ∀ j, curl (u i j) = v i j := by
  let u i j := bogCurl 0 (r i) (v i j)
  have hp := Bog.totalCost_pos
  have hr := p.r_one.mono fun _ hi => zero_lt_one.trans_le hi
  have ho := hr.mono fun i hi => Bog.bogCurl_est ℝ 0 hi
  have hc := (Cheap.const Bog.totalCost).mul p.rN
  have he : Ev i, (∀ j, tsupport (u i j) ⊆ closedBall 0 (r i)) ∧
      ∀ j, curl (u i j) = v i j := by
    filter_upwards [hr, h.smooth, hd, h.support] with i hr hs hd hu
    exact forall_and.mp (fun j => (bog_potential hr (hs j) (hd j) (hu j)).2)
  refine ⟨u, ⟨he.mono (fun _ => And.left),
    fun j => bog_good ho hc hp ?_ (fun x _ => h.good j x),
    bog_lip h.lip (h.smooth.mono (fun _ hi j => (hi j).continuous))
      ho (hc.weaken s.l.NH)⟩, he.mono fun _ => And.right⟩
  exact p.r_one.mono fun _ hi => by
    rw [← one_div]
    exact div_le_div_of_nonneg_right hi hp.le

omit p in
private theorem factor_good {P : Rate} {x : RepresentativeSequence R3} (hx : Cheap P x) :
    ∀ l, JGood P (fun _ => factor l) x
  | none => .const (.const 1)
  | some i => (JGood.id hx).map (component i)

private theorem factor_bound (l) :
    ∃ e : ℕ, Ev i, ∀ x, ‖x‖ ≤ r i → ‖factor l x‖ ≤ s.l.N i ^ e := by
  cases l with
  | none => exact ⟨0, holds_of_all fun _ _ _ => by simp [factor]⟩
  | some a =>
    obtain ⟨e, h⟩ := ((Cheap.const ‖component a‖).mul p.rN).bound
    exact ⟨e, h.mono fun _ hi _ hx => ((component a).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans hi)⟩

theorem inside_test (h : Inside s r v) (l) :
    Inside s r (fun i j => test l (v i j)) := by
  have hs : Ev i, ∀ j, tsupport (test l (v i j)) ⊆ closedBall 0 (r i) :=
    h.support.mono fun _ hi j => test_support.trans (hi j)
  refine ⟨hs, ?_, ?_⟩
  · intro j x
    rcases holds_em (fun i => ‖x i‖ ≤ r i) with hx | hx
    · exact (factor_good (p.rN.of_norm_le hx) l).smul ((h.good j x).map (transp invD))
    · apply JGood.zero.congr_germ
      internal i
      exact notMem_tsupport_iff_eventuallyEq.mp (fun hy =>
        hx (mem_closedBall_zero_iff.mp (hs _ hy)))
  · obtain ⟨e, he⟩ := p.factor_bound l
    let L := transp invD
    refine lip_of_bound h.lip ((s.l.NH.pow e).mul (.const ‖L‖)) ?_
    filter_upwards [he, hs] with i he hs n j c d hd hv x
    have hp := s.l.N.pos i
    by_cases hx : x ∈ closedBall 0 (r i)
    · simp_rw [test, smul_comm _ (factor l x), ← Finset.smul_sum, ← map_smul, ← map_sum]
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (he x (mem_closedBall_zero_iff.mp hx))
        ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv x) (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
    · simp_rw [fun k => zero_of_support (hs k) hx, smul_zero]
      rw [Finset.sum_const_zero, norm_zero]
      positivity

/-! ## The localized bracket -/

variable {L : RepresentativeSequence ℝ}

omit p in
private theorem hartley_amp (h : Inside s r v) (hl : Ev i, 0 < L i)
    (k : RepresentativeSequence (Fin 3 → ℤ)) :
    Amplitude s (fun i j => perHartley (L i) (v i j) (k i)) where
  cheap j := by
    obtain ⟨e, he⟩ := uniform_global h.good
    exact ((Cheap.const 2).mul (s.l.N.cheap_pow e)).of_norm_le
      ((hl.and he).mono fun _ hi => norm_perHartley_le_const hi.1
        (fun _ _ => (hi.2 _ _ 0).norm_le) _)
  lip := by
    refine lip_of_bound h.lip (.const 2) ?_
    filter_upwards [hl, h.smooth] with i hl hs n j c d _ hv _
    simp_rw [← perHartley_smul]
    rw [← perHartley_sum]
    · exact norm_perHartley_le_const hl (fun x _ => hv x) _
    · exact fun a _ => (hs (j a)).continuous.const_smul (c a)

section
variable {u : RepresentativeSequence VF}
  (hu : R (fun i _ => u i))
  (hs : Ev i, tsupport (u i) ⊆ ball 0 (11/8 * r i))

include hu hs

/-- Each Fourier term in the bracket can be generated literally:
agreement on the first slot's support suffices. -/
private theorem bracket_wave (h : Inside s r v) (hl : Ev i, 0 < L i)
    {k : RepresentativeSequence (Fin 3 → ℤ)}
    (hc : Cheap s.l.N (fun i => perFreq (L i) (k i))) :
    R (fun i j => lieBracket (u i) (wave (L i) (v i j) (k i))) := by
  have hb : Amplitude s (fun i j => amp (L i) (v i j) (k i)) :=
    (hartley_amp h hl k).map (cheap_cross hc)
  choose a ha he using fun i => exists_axis (perFreq (L i) (k i))
  obtain ⟨b, hb', eb⟩ := p.local_wave (holds_of_all ha) hc.norm.neg hb
    (holds_of_all fun i j => transverse_amp _ _ _ (he i))
  apply p.congr (p.bracket hu hb')
  filter_upwards [hs, eb] with i hs eb
  refine funext fun j => bracket_replace_right isOpen_ball hs ?_
  rw [wave_cas _ _ _ (he i)]
  exact fun x hx => eb j x (mem_ball_zero_iff.mp hx)

private theorem bracket_trunc (h : Inside s r v)
    {T : RepresentativeSequence ℝ} (hl : Ev i, 1 ≤ L i) (ht : Ev i, 1 ≤ T i)
    (hc : Cheap s.l.N L) (hc' : Cheap s.l.N T) :
    R (fun i j => lieBracket (u i) (curl (perTrunc (L i) ⌊L i * T i⌋₊ (v i j)))) := by
  let : ∀ i, Nonempty (Band (L i) (T i)) := fun _ => modes_nonempty ..
  have hb := cheap_band hc hc' ((hl.and ht).mono fun _ hi =>
    one_le_mul_of_one_le_of_one_le hi.1 hi.2)
  refine p.congr (p.sum_N (fun i (k : Band (L i) (T i)) j =>
    lieBracket (u i) (wave (L i) (v i j) k)) hb ?_)
    (holds_of_all fun i => funext fun j =>
      (bracket_waves (L i) (v i j) (u i) _).symm)
  intro k
  have hp := hl.mono fun _ hi => zero_lt_one.trans_le hi
  exact p.bracket_wave hu hs h hp (k := fun i => k i)
    (((Cheap.const (3 * (2 * Real.pi))).mul hc').of_norm_le
      ((hp.and ht).mono fun i hi => band_freq hi.1 (zero_le_one.trans hi.2) (k i)))

private theorem approx_bracket (h : Inside s r v) :
    Approx R (fun i j => lieBracket (u i) (curl (v i j))) := by
  obtain ⟨a, ha⟩ := JGood.global (fun x =>
    ((p.solid hu).spatial (fun _ => Classical.ofNonempty) x).weaken s.l.weight_H)
  obtain ⟨e, he⟩ := uniform_global h.good
  let Z := fun i => s.l.N i ^ e
  let T := fun i => Z i * s.l.K i
  let L := fun i => 10 * r i
  have cz : Cheap s.l.N Z := s.l.N.cheap_pow e
  have cl : Cheap s.l.N L := (Cheap.const _).mul p.rN
  have hz i : 1 ≤ Z i := one_le_pow₀ (s.l.N.one i)
  have ht : Ev i, 1 ≤ T i := holds_of_all fun i =>
    one_le_mul_of_one_le_of_one_le (hz i) (s.l.K.one i)
  have hl : Ev i, 1 ≤ L i := p.r_one.mono fun _ hi =>
    one_le_mul_of_one_le_of_one_le (by norm_num) hi
  refine ⟨_, p.bracket_trunc hu hs h hl ht cl (cz.mul s.l.KN), fun j x => ?_⟩
  -- For the approximation error use the unit jet on the Fourier box.
  have hf := err_faint p.late (cl.weaken s.l.NH) (cz.weaken s.l.NH)
  apply (Faint.mul ((Cheap.const 12).mul (unitCost_cheap (s.l.H.cheap_pow a) 2))
    (Faint.mul (.const 9) hf)).of_norm_le
  filter_upwards [he, ha, hs, h.smooth, h.support, hl, p.r_one]
    with i he ha hs hc hv hl hr
  have hbox : ball (0 : R3) (11/8 * r i) ⊆ perBox (L i) := (ball_subset_ball (by
      change _ ≤ 10 * r i / 2
      linarith only [hr])).trans (ball_subset_perBox _)
  have hr' : r i < L i / 2 := by dsimp [L]; linarith only [hr]
  have tr := truncate hl (hz i) (s.l.K.one i) (he (j i)) (hv (j i)) hr' (s.l.p i)
  have ct : ContDiff ℝ ∞ (perTrunc (L i) ⌊L i * T i⌋₊ (v i (j i))) := contDiff_perTrunc ..
  have jb y := jb_unit (one_le_pow₀ (s.l.H.one i)) (ha y) 2
  have cj := curl_diff (hc (j i)) ct tr
  have zero : (0 : R3) ∈ perBox (L i) := zero_mem_perBox (zero_lt_one.trans_le hl)
  exact (bracket_diff (jb 0).nonneg (cj 0 zero).nonneg (hs.trans hbox)
    (fun y _ => jb y) (contDiff_curl (hc (j i))
      (by simp)) (contDiff_curl ct (by simp)) cj (x i) trivial).norm_le

end

/-! ## The target -/

theorem target (h : Inside s r v)
    (hd : Ev i, ∀ j, coordDivergence (v i j) = 0) :
    R v := by
  obtain ⟨b, hb, eb⟩ := p.potential h hd
  choose w hw ew using p.short
  let z : Slot → s.Fields :=
    fun l i j => lieBracket (w l i) (curl (test l (b i j)))
  have eqn : Ev i, v i = (∑ l, z l) i := by
    filter_upwards [hb.support, hb.smooth, p.r_one, eventually_all.mpr ew, eb]
      with i hs hc hr ew eb
    funext j
    rw [Finset.sum_apply, Finset.sum_apply, ← eb]
    exact (localize (hc j) isOpen_ball
      ((hs j).trans (closedBall_subset_ball (by linarith only [hr])))
      (w := fun l => w l i) (fun l => (ew l).2)).symm
  obtain ⟨y, hy, ey⟩ := p.approx_sum Finset.univ z (fun l =>
    p.approx_bracket (hw l) ((ew l).mono fun _ => And.left) (p.inside_test hb l))
  apply p.exact_of_approx ⟨?_, hd, h.spatial⟩
  · exact ⟨y, hy, fun j x => (ey j x).congr (eqn.mono fun _ hi => by rw [hi])⟩
  · rw [p.support]
    filter_upwards [h.support, p.rW, p.W_one] with i hs hrw hw j x
    exact zero_of_support ((hs j).trans (closedBall_subset_closedBall
      (hrw.trans (le_mul_of_one_le_left (zero_le_one.trans hw) (by norm_num)))))

end Setup

end Build
open Build

/-- Synthesize any target in any ball scene with K sufficiently large,
by the Lie-algebraic schedule engine rules. -/
theorem ball_reached : ∃ B : ℕ → ℝ,
    ∀ {s : Scene} {r W : RepresentativeSequence ℝ} {R : s.Fields → Prop},
      (Ev i, B (s.l.p i) ≤ s.l.K i) →
      s.Ball r W → s.Engine R →
      ∀ v : s.Fields, (Ev i, ∀ j, coordDivergence (v i j) = 0) →
        (Ev i, ∀ j x, x ∉ closedBall 0 (r i) → v i j x = 0) →
        (∀ j : s.Keys, ∀ x, JGood s.l.N (fun i => v i (j i)) x) →
        s.Lip v → R v := by
  refine ⟨threshold, ?_⟩
  intro s r W R late ball engine v hd hs good lip
  have p : Setup s r W R := ⟨ball, engine, late⟩
  exact p.target ⟨hs.mono (fun _ hi j => support_of_zero isClosed_closedBall (hi j)),
    good, lip⟩ hd

end VorticityPreparation.PotentialSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
