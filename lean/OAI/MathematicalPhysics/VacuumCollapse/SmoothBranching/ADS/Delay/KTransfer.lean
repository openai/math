module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.KRays

/-!
# Transferring incidence

This proves the K rays contract from the real rays one.
We lift valid K twistors to pointwise valid real twistors (correcting the
scalar phase momentum explicitly). Thus polynomial expressions,
the ray formula (dividing an energy-sized quaternion by its radius)
and covariance conclusions transfer simply. To transfer uniqueness
modulo phase even when incidence agrees only in K, we use a quantitative
real bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.KTransfer

set_option autoImplicit false
noncomputable section

section
open scoped RealArith

open Ultra ZoomCalc Pack WGeo KSpin
open scoped Matrix

/-! ## Elementary bounds -/

lemma ev_ne {A R : Type} [Reps A R] [AddCommGroup A] [AddCommGroup R] [RepsGroup A R]
    {a : A} {x : Hy R} (h : Reads a x) (ha : a ≠ 0) : Ev (x ≠ 0) :=
  ev_not.mpr (fun eq => ha (h.eq .zero eq))

variable [Zoom] {n : ℕ} {Z W : Zond} {U X : Hy Tw} {t : K} {a : Hy ℝ}

lemma krad_zero_iff {x : Fin n → K} : krad x = 0 ↔ x = 0 := by
  rw [← sq_eq_zero_iff, krad_sq, dotProduct_self_eq_zero]

lemma dot_nn (x : Fin n → K) : 0 ≤ x ⬝ᵥ x := by
  rw [← krad_sq]
  exact sq_nonneg _

lemma erg_nn (x : Sp) : 0 ≤ erg x :=
  div_nonneg (dot_nn _) zero_lt_four.le

lemma erg_pos {x : Sp} (hx : x ≠ 0) : 0 < erg x :=
  div_pos (lt_of_le_of_ne' (dot_nn _) (dotProduct_self_eq_zero.not.mpr hx)) zero_lt_four

lemma energy_pos (hz : Z ≠ 0) : 0 < twEnergy Z := by
  by_cases h : Z.1 = 0
  · exact add_pos_of_nonneg_of_pos (erg_nn _) (erg_pos fun he => hz (Prod.ext h he))
  · exact add_pos_of_pos_of_nonneg (erg_pos h) (erg_nn _)

lemma ne_zero (he : twEnergy Z ≠ 0) : Z ≠ 0 := by
  rintro rfl
  simp [twEnergy, erg] at he

/-! ## Unconditional polynomial readings -/

lemma dot {v w : CVec n} {b c : Hy (CV n)} (h : Reads v b) (g : Reads w c) :
    Reads (v ⬝ᵥ w) (b ⬝ᵥ c) :=
  Reads.sum fun i _ => (h.apply i).mul (g.apply i)

lemma ip {v w : CVec n} {b c : Hy (CV n)} (h : Reads v b) (g : Reads w c) :
    Reads (star v ⬝ᵥ w) (star b ⬝ᵥ c) :=
  dot (fun i => (h.apply i).conj) g

lemma reads_twX (h : Reads Z U) (g : Reads W X) : Reads (twX Z W) (crossX U X) :=
  ((ip h.fst.asSpin g.snd.asSpin).sub (ip h.snd.asSpin g.fst.asSpin)).div
    (.ofNat 2) two_ne_zero

lemma reads_twY (h : Reads Z U) (g : Reads W X) : Reads (twY Z W) (crossY U X) :=
  ((dot h.fst.asSpin g.snd.asSpin).sub (dot h.snd.asSpin g.fst.asSpin)).div
    (.ofNat 2) two_ne_zero

lemma twHorizontal_of_reads (h : Reads Z U) (hh : Ev (horizontal U)) :
    twHorizontal Z :=
  (ip h.fst.asSpin h.snd.asSpin).im.eq .zero hh

lemma reads_erg {v : Sp} {b : Hy (V 4)} (h : Reads v b) :
    Reads (erg v) ((b ⬝ᵥ b) / 4) :=
  (h.kdot h).div (.ofNat 4) zero_lt_four.ne'

lemma reads_twEnergy (h : Reads Z U) : Reads (twEnergy Z) (rtEnergy U) :=
  (reads_erg h.fst).add (reads_erg h.snd)

lemma half_read : Reads (2 : KC)⁻¹ (2 : ℂ)⁻¹ := (Reads.ofNat 2).inv two_ne_zero

lemma sqrt_read : Reads (K.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ :=
  (Reads.ofNat 2).sqrt.inv ((K.sqrt_pos.mpr zero_lt_two).ne')

lemma quarter_read : Reads kWallQuarter Grav.wallQuarter :=
  (sqrt_read.smul (.arr4 .zero .zero (.neg .one) .one)).qmat

lemma reads_l (h : Reads Z U) : Reads (kLeft Z) (left U) :=
  quarter_read.mulVec (half_read.smul (h.fst.asSpin.add (.smul .I h.snd.asSpin)))

lemma reads_r (h : Reads Z U) : Reads (kRight Z) (right U) :=
  have hq : Reads kWallQuarterᴴ Grav.wallQuarterᴴ :=
    fun i j => (quarter_read.entry j i).conj
  hq.mulVec (half_read.smul (h.fst.asSpin.sub (.smul .I h.snd.asSpin)))

lemma reads_m (h : Reads Z U) : Reads (kMomentum Z) (momentum U) :=
  .smul (.ofNat 2) (reads_l h).nullVec.space

lemma col {v : CVec 2} {b : Hy (CV 2)} (h : Reads v b) :
    Reads (kColQ v) (colQ b) :=
  .packQ (.arr3 (h.apply 0).im.neg (h.apply 1).im.neg (h.apply 1).re) (h.apply 0).re

lemma reads_pos (h : Reads Z U) (ha : Reads t a) : Reads (kPosNum Z t) (posNum U a) := by
  have he : Reads (KC.phase (-t)) (Complex.exp (-Complex.I * a)) :=
    ha.neg.phase.congr (.of_forall (by intro; rw [Complex.ofReal_neg, neg_mul, neg_mul, mul_comm]))
  exact (col (he.smul (reads_l h))).mulQ (col (reads_r h)).conjQ

lemma reads_kChart {x p : Fin 3 → K} {y q : Hy (V 3)} (hx : Reads x y) (hp : Reads p q) :
    Reads (kChart x p) (rChart y q) :=
  (hx.unstereo true).pair
    (((hx.packQ .one).mulQ (hp.packQ .zero)).mulQ (hx.neg.packQ .one)).imQ

lemma reads_kMirror {p : KPoint} {q : Hy Ray.Point} (hp : Reads p q) :
    Reads (kMirror p) (rMirror q) :=
  have h : Reads (KS3.rotate p.1⁻¹) (S3.rotate q.1⁻¹) := hp.fst.ks3_inv.rotate_entry
  hp.fst.ks3_mirror.pair (h.neg.mulVec hp.snd)

lemma polar {p : KS2} {q : Hy S2} (ht : Reads t a) (hp : Reads p q) :
    Reads (KS3.polar t p) (S3.polar a q) := by
  let b := packQ (K.sin t • p.1) (K.cos t)
  have hb : Reads b (S3.polar a q).1 := (ht.sin.smul hp.ksph_val).packQ ht.cos
  have hr : Reads b (S3.polar (rep t) (rep p)).1 :=
    ((Reads.rep t).sin.smul (Reads.rep p).ksph_val).packQ (Reads.rep t).cos
  have h : (KS3.polar t p).1 = b := (KSph.reads_val_of _).uniq hr
  rw [KSph.reads_iff, h]
  exact hb

lemma reads_kRound {p : KPoint} {q : Hy Ray.Point}
    (ht : Reads t a) (hp : Reads p q) (hne : p.2 ≠ 0) : Reads (kRound t p) (rRound a q) :=
  ((polar ht (hp.snd.toSph hne)).mul hp.fst).pair hp.snd

lemma reads_phase (h : Reads Z U) (ht : Reads t a) :
    Reads (twPhase t Z) (rtPhase a U) :=
  (ht.spinPhase h.fst).pair (ht.spinPhase h.snd)

lemma reads_flip (h : Reads Z U) :
    Reads (twFlip Z) (rtFlip U) :=
  h.fst.spinFlip.pair h.snd.spinFlip

lemma reads_rot (h : Reads Z U) (ht : Reads t a) :
    Reads (twRot t Z) (rtRot a U) :=
  let hb := ht.div (.ofNat 2) two_ne_zero
  ((hb.cos.smul h.fst).sub (hb.sin.smul h.snd)).pair
    ((hb.sin.smul h.fst).add (hb.cos.smul h.snd))

lemma reads_sigma {x : Fin 3 → K} {z : Sp} {y : Hy (V 3)} {v : Hy (V 4)}
    (hx : Reads x y) (hz : Reads z v) : Reads (spSigma x z) (rSigma y v) :=
  (hx.psigma.mulVec hz.asSpin).asReal

lemma reads_wall (h : Reads Z U) : Reads (twWall Z) (rtWall U) := by
  have hx : Reads (Pi.single 2 1 : Fin 3 → K) (Pi.single 2 1) := by
    intro i
    by_cases hi : i = 2
    · subst i; simp only [Pi.single_eq_same]; exact .one
    · simp only [Pi.single_eq_of_ne hi]; exact .zero
  exact sqrt_read.smul ((h.fst.add (reads_sigma hx h.snd)).pair
    (h.snd.sub (reads_sigma hx h.fst)))

lemma reads_loc {u : K} {b : Hy ℝ} (ht : Reads t a) (hu : Reads u b) (h : Reads Z U) :
    Reads (twLoc t u Z) (rtLoc a b U) :=
  reads_wall (reads_rot (h.fst.pair (hu.smul h.snd)) ht)

/-! ## Valid lifts

For nonzero position, correct momentum along the phase-fiber direction.
-/

def jMap {R : Type} [Neg R] (x : Fin 4 → R) : Fin 4 → R :=
  arr4 (-x 2) (-x 3) (x 0) (x 1)

omit [Zoom] in
lemma jdot (x y : V 4) :
    (star (Spin.asSpin x) ⬝ᵥ Spin.asSpin y).im = jMap x ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, Pi.star_apply,
    Complex.star_def, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Spin.asSpin, arr2_0, arr2_1, jMap, arr4_0, arr4_1, arr4_2, arr4_3]
  ac_rfl

omit [Zoom] in
lemma project {x : V 4} (hx : x ≠ 0) (y : V 4) :
    horizontal (x, y - ((star (Spin.asSpin x) ⬝ᵥ Spin.asSpin y).im / (x ⬝ᵥ x)) • jMap x) := by
  have sq : jMap x ⬝ᵥ jMap x = x ⬝ᵥ x := by
    simp only [jMap, dotProduct, Fin.sum_univ_four, arr4_0, arr4_1, arr4_2, arr4_3, neg_mul_neg]
    ac_rfl
  simp only [horizontal, jdot, dotProduct_sub, dotProduct_smul, sq, smul_eq_mul,
    div_mul_cancel₀ _ (dotProduct_self_eq_zero.not.mpr hx), sub_self]

lemma valid_lift (hz : KValid Z) : ∃ U : Hy Tw, Reads Z U ∧ Ev (Valid U) := by
  have hy := Reads.rep Z.2
  by_cases hx : Z.1 = 0
  · have hy0 : Z.2 ≠ 0 := fun h => hz.2 (Prod.ext hx h)
    have hr : Reads Z.1 0 := hx ▸ Reads.zero
    exact ⟨_, hr.pair hy, (ev_ne hy hy0).mono (fun ne => valid_right ne)⟩
  let x : Hy (V 4) := rep Z.1
  let y : Hy (V 4) := rep Z.2
  have h : Reads Z.1 x := Reads.rep Z.1
  let c : Hy ℝ := (star (Spin.asSpin x) ⬝ᵥ Spin.asSpin y).im / (x ⬝ᵥ x)
  have hc : Reads (0 : K) c := by
    have h' := (ip h.asSpin hy.asSpin).im.div (h.kdot h)
      (dotProduct_self_eq_zero.not.mpr hx)
    rw [hz.1, zero_div] at h'
    exact h'
  have hj : Reads (jMap Z.1) (jMap x) :=
    .arr4 (h 2).neg (h 3).neg (h 0) (h 1)
  have hr : Reads Z.2 (y - c • jMap x) := by
    simpa only [zero_smul, sub_zero] using hy.sub (hc.smul hj)
  refine ⟨_, h.pair hr, (ev_ne h hx).mono ?_⟩
  intro _ he
  exact ⟨project he y, fun h0 => he (congrArg Prod.fst h0)⟩

variable [RaysAPI]

lemma pos_rad (hz : KValid Z) (t : K) : krad (kPosNum Z t) = twEnergy Z := by
  obtain ⟨U, h, g⟩ := valid_lift hz
  refine (reads_pos h (.rep t)).krad.eq (reads_twEnergy h) (g.mono ?_)
  intro _ hu
  rw [(hu.onRay _).numerator, rad_smul, abs_of_pos hu.energy_pos,
    rad_eq_one.mpr (ray U (rep t)).1.2, mul_one]

lemma reads_kRay (hz : KValid Z) (h : Reads Z U) (ha : Reads t a) :
    Reads (kRay Z t) (ray U a) := by
  have ne : kPosNum Z t ≠ 0 := by
    rw [Ne, ← krad_zero_iff, pos_rad hz]
    exact (energy_pos hz.2).ne'
  exact ((reads_pos h ha).toSph ne).pair (reads_m h)

lemma kRay_energy (hz : KValid Z) (t : K) : krad (kRay Z t).2 = twEnergy Z := by
  obtain ⟨U, h, g⟩ := valid_lift hz
  exact (reads_kRay hz h (.rep t)).snd.krad.eq (reads_twEnergy h)
    (g.mono fun hu => (hu.onRay _).energy)

lemma kRay_ne (hz : KValid Z) (t : K) : (kRay Z t).2 ≠ 0 := by
  rw [Ne, ← krad_zero_iff, kRay_energy hz]
  exact (energy_pos hz.2).ne'

/-- Generic incidence transfer. Nonzero momentum on the K side
ensures we also recover validity. -/
lemma of_on {p : KPoint} {q : Hy Ray.Point}
    (h : Reads Z U) (ha : Reads t a) (hp : Reads p q)
    (ne : p.2 ≠ 0) (g : Ev (OnRay U a q)) : KValid Z ∧ kRay Z t = p := by
  have hz : KValid Z := by
    have he := hp.snd.krad.eq (reads_twEnergy h) (g.mono fun ho => ho.energy)
    refine ⟨twHorizontal_of_reads h (g.mono fun ho => ho.valid.1), ne_zero ?_⟩
    rw [← he]
    exact krad_zero_iff.not.mpr ne
  exact ⟨hz, (reads_kRay hz h ha).eq hp (g.mono fun ho => ho.eq)⟩

/-! ## Covariance -/

lemma phase (hz : KValid Z) (s t : K) :
    KValid (twPhase s Z) ∧ kRay (twPhase s Z) t = kRay Z t := by
  obtain ⟨U, h, g⟩ := valid_lift hz
  have ht := Reads.rep t
  exact of_on (reads_phase h (.rep s)) ht (reads_kRay hz h ht) (kRay_ne hz _)
    (g.mono fun hu => (hu.onRay _).phase _)

lemma smul (hz : KValid Z) {c : K} (hc : c ≠ 0) (t : K) :
    KValid (c • Z) ∧ kRay (c • Z) t = ((kRay Z t).1, c ^ 2 • (kRay Z t).2) := by
  obtain ⟨U, h, g⟩ := valid_lift hz
  have ht := Reads.rep t
  have hr := reads_kRay hz h ht
  have hc' := Reads.rep c
  exact of_on (hc'.smul h) ht (hr.fst.pair ((hc'.pow 2).smul hr.snd))
    (smul_ne_zero (pow_ne_zero 2 hc) (kRay_ne hz _))
    ((g.and (ev_ne hc' hc)).mono fun hx => (hx.1.onRay _).smul hx.2)

omit [RaysAPI] in
lemma mirror_ne {p : KPoint} (hp : p.2 ≠ 0) : (kMirror p).2 ≠ 0 := by
  rw [Ne, ← dotProduct_self_eq_zero]
  change ¬ ((-KS3.rotate p.1⁻¹) *ᵥ p.2) ⬝ᵥ ((-KS3.rotate p.1⁻¹) *ᵥ p.2) = 0
  rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_neg, neg_neg, KS3.rotate_dot,
    dotProduct_self_eq_zero]
  exact hp

lemma flip (hz : KValid Z) (t : K) :
    KValid (twFlip Z) ∧ kRay (twFlip Z) t = kMirror (kRay Z t) := by
  obtain ⟨U, h, g⟩ := valid_lift hz
  have ht := Reads.rep t
  exact of_on (reads_flip h) ht (reads_kMirror (reads_kRay hz h ht))
    (mirror_ne (kRay_ne hz _)) (g.mono fun hu => (hu.onRay _).mirror)

lemma rot (hz : KValid Z) (s t : K) :
    KValid (twRot s Z) ∧ kRay (twRot s Z) t = kRay Z (t-s) := by
  obtain ⟨U, h, g⟩ := valid_lift hz
  have hs := Reads.rep s
  have ha := (Reads.rep t).sub hs
  have ht := ha.add hs
  rw [sub_add_cancel] at ht
  exact of_on (reads_rot h hs) ht (reads_kRay hz h ha)
    (kRay_ne hz _) (g.mono fun hu => (hu.onRay _).rot _)

lemma kRay_add (hz : KValid Z) (t s : K) :
    kRay Z (t+s) = kRound s (kRay Z t) := by
  obtain ⟨U, h, g⟩ := valid_lift hz
  have ht := Reads.rep t
  have hs := Reads.rep s
  have hp := reads_kRound hs (reads_kRay hz h ht) (kRay_ne hz _)
  exact (of_on h (ht.add hs) hp (kRay_ne hz t) (g.mono fun hu => (hu.onRay _).shift _)).2

lemma krad_kChart (x p : Fin 3 → K) :
    krad (kChart x p).2 = (1 + x ⬝ᵥ x) * krad p :=
  let hx := Reads.rep x
  let hp := Reads.rep p
  (reads_kChart hx hp).snd.krad.eq ((Reads.one.add (hx.kdot hx)).mul hp.krad)
    (.of_forall (rad_rChart _ _))

lemma chart_ne (x : Fin 3 → K) {p : Fin 3 → K} (hp : p ≠ 0) : (kChart x p).2 ≠ 0 := by
  rw [Ne, ← krad_zero_iff, krad_kChart]
  exact mul_ne_zero (KSph.one_add_dot_pos _).ne' (krad_zero_iff.not.mpr hp)

lemma dir_read {z : Sp} {v : Hy (V 4)} (hz : z ≠ 0) (hv : Reads z v) :
    Reads (Pack.dir z) (sph.toSph (space (Spin.nullVec (Spin.asSpin v)))) := by
  have hp := hv.asSpin.nullVec.space
  apply hp.toSph
  rw [Ne, ← krad_zero_iff]
  have he := hp.krad.eq ((hv.kdot hv).div (.ofNat 2) two_ne_zero) (.of_forall (rad_null _))
  rw [he]
  exact div_ne_zero (dotProduct_self_eq_zero.not.mpr hz) two_ne_zero

lemma loc (t u : K) {z : Sp} (hz : z ≠ 0) (x : Fin 3 → K) :
    KValid (twLoc t u (z, (2 : K)⁻¹ • spSigma x z)) ∧
    kRay (twLoc t u (z, (2 : K)⁻¹ • spSigma x z)) t =
      kChart ((-u/2) • x) (erg z • (Pack.dir z).1) := by
  have ht := Reads.rep t
  have hu := Reads.rep u
  have hx := Reads.rep x
  have hv := Reads.rep z
  have hh : Reads (2 : K)⁻¹ (2 : ℝ)⁻¹ := (Reads.ofNat 2).inv two_ne_zero
  have h := reads_loc ht hu (hv.pair (hh.smul (reads_sigma hx hv)))
  have hp := reads_kChart ((hu.neg.div (.ofNat 2) two_ne_zero).smul hx)
    ((reads_erg hv).smul (dir_read hz hv).ksph_val)
  refine of_on h ht hp (chart_ne _ (smul_ne_zero (erg_pos hz).ne' ?_))
    ((ev_ne hv hz).mono fun hne => onRay_loc _ _ hne _)
  rw [Ne, ← krad_zero_iff, KSph.krad_val]
  exact one_ne_zero

/-! ## Onto -/

omit [Zoom] [RaysAPI] in
lemma energy_bound (u : Tw) :
    rad u.1 ≤ rtEnergy u + 1 ∧ rad u.2 ≤ rtEnergy u + 1 := by
  rw [rtEnergy, ← rad_sq, ← rad_sq]
  constructor
  · rarith [sq_nonneg (rad u.1 - 2), sq_nonneg (rad u.2)]
  · rarith [sq_nonneg (rad u.2 - 2), sq_nonneg (rad u.1)]

omit [RaysAPI] in
lemma vec_exists {x : Hy (V n)} (hm : Moderate a) (h : Ev (rad x ≤ a)) :
    ∃ v : Fin n → K, Reads v x := by
  refine ⟨fun i => K.of (x i), fun i => Moderate.reads (hm.of_bound (.of_abs_le ?_))⟩
  exact h.mono fun hi => (norm_le_pi_norm x i).trans
    ((norm_le_rad x).trans (hi.trans (le_abs_self _)))

omit [RaysAPI] in
lemma tw_exists (hm : Moderate (rtEnergy U)) : ∃ Z : Zond, Reads Z U := by
  have e := hm.add (.const 1)
  obtain ⟨z, hz⟩ := vec_exists e (.of_forall (energy_bound U).1)
  obtain ⟨w, hw⟩ := vec_exists e (.of_forall (energy_bound U).2)
  exact ⟨(z,w), hz.pair hw⟩

lemma onto (t : K) {p : KPoint} (hp : p.2 ≠ 0) : ∃ Z : Zond, KValid Z ∧ kRay Z t = p := by
  have h := Reads.rep p
  have he : Ev (∃ u, OnRay u (rep t) (rep p)) :=
    (ev_ne h.snd hp).mono (fun ne => exists_onRay _ ne)
  obtain ⟨U, hu⟩ := ev_exists.mp he
  obtain ⟨Z, hz⟩ := tw_exists (U := U)
    (h.snd.krad.congr (hu.mono fun ho => ho.energy)).moderate
  exact ⟨Z, of_on hz (.rep t) h hp hu⟩

/-! ## Fiber uniqueness -/

lemma kRay_unique (hz : KValid Z) (hw : KValid W) (he : kRay Z t = kRay W t) :
    ∃ s, W = twPhase s Z := by
  obtain ⟨U, hu, gu⟩ := valid_lift hz
  obtain ⟨X, hx, gx⟩ := valid_lift hw
  let p : Hy Ray.Point := ray U (rep t)
  let q : Hy Ray.Point := ray X (rep t)
  have hp : Reads (kRay W t) p := he ▸ reads_kRay hz hu (.rep t)
  have hq : Reads (kRay W t) q := reads_kRay hw hx (.rep t)
  have ex : Ev (∃ s : ℝ, |s| ≤ Real.pi ∧ rtEnergy (X - rtPhase s U) ≤
      2 * rad (q.2 - p.2) + rtEnergy U * rad (q.1.1 - p.1.1)^2) :=
    (gu.and gx).mono fun h => (h.1.onRay _).fiber_bound (h.2.onRay _)
  obtain ⟨b, hb⟩ := ev_exists.mp ex
  have hm : Moderate b := (Moderate.const Real.pi).of_bound (.of_abs_le
    (hb.left.mono fun h => h.trans (le_abs_self _)))
  obtain ⟨s, hs⟩ := hm.exists_value
  have hr := (reads_twEnergy (hx.sub (reads_phase hu hs))).le
    (((Reads.ofNat 2).mul (hq.snd.sub hp.snd).krad).add ((reads_twEnergy hu).mul
      ((hq.fst.ksph_val.sub hp.fst.ksph_val).krad.pow 2))) hb.right
  rw [sub_self, sub_self, krad_zero_iff.mpr rfl, krad_zero_iff.mpr rfl, sq,
    mul_zero, mul_zero, mul_zero, add_zero] at hr
  exact ⟨s, sub_eq_zero.mp (not_ne_iff.mp fun h => (energy_pos h).not_ge hr)⟩

omit [Zoom] in
public theorem provide : KRaysAPI where
  kRay_ne := kRay_ne
  kRay_energy := kRay_energy
  exists_kRay := onto
  phase h s := (phase h s 0).1
  kRay_phase h s t := (phase h s t).2
  kRay_unique := kRay_unique
  smul h _ hc := (smul h hc 0).1
  kRay_smul h _ hc t := (smul h hc t).2
  flip h := (flip h 0).1
  kRay_flip h t := (flip h t).2
  rot h s := (rot h s 0).1
  kRay_rot h s t := (rot h s t).2
  kRay_add := kRay_add
  kValid_loc t u _ hz x := (loc t u hz x).1
  kRay_loc t u _ hz x := (loc t u hz x).2
  reads_kRay := reads_kRay
  lift := valid_lift
  reads_kRound := reads_kRound
  reads_kMirror := reads_kMirror
  reads_kChart := reads_kChart
  twHorizontal_of_reads := twHorizontal_of_reads
  reads_twX := reads_twX
  reads_twY := reads_twY
  reads_twEnergy := reads_twEnergy

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Delay.KTransfer.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.KTransfer
