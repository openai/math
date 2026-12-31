module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Filament
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI

/-!
# Soot

The second building block: fields smooth with bounds on either side
of the wall, and their images by order-zero operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith Ultra.Grow
open Ultra Micro RM Years MeasureTheory Set Filter
open scoped Real ContDiff Topology Years.TimePrice FastInstances FastInstances.Normed

lemma z_cont : Continuous ESU.z := (ESU.cm_z (k := 0)).continuous

lemma side_cm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}
    (h : PW univ f) {p} (hp : ESU.z p ≠ 0) : CmAt ESU ∞ f p := by
  obtain ⟨a,b,h⟩ := h
  rcases hp.lt_or_gt with g|g
  · exact (h.minus_cm _ ⟨trivial,g.le⟩).congr_of_eventuallyEq
      ((z_cont.continuousAt.eventually (gt_mem_nhds g)).mono
        fun _ x => h.minus ⟨trivial,x⟩)
  · exact (h.plus_cm _ ⟨trivial,g.le⟩).congr_of_eventuallyEq
      ((z_cont.continuousAt.eventually (lt_mem_nhds g)).mono
        fun _ x => h.plus ⟨trivial,x⟩)

def Body [Period] (p : ESU) : Prop := p.1 ∈ Icc 0 Period.len ∧ ESU.z p ≠ 0

/-- Cost of restricting real part and direction of the imaginary part. -/
lemma zonal {s : Set S3} (hs : MeasurableSet s) {d} (hd : 0 ≤ d)
    (hz : ∀ q ∈ s, |S3.z q| ≤ d)
    {t : Set (V 3)} (ht : MeasurableSet t)
    (hx : ∀ q ∈ s, dir (S3.xyz q) ∈ t) :
    area3.real s ≤ (8/3) * d * (roundArea 3).real t := by
  let e : V 4 ≃ᵐ ℝ × V 3 := MeasurableEquiv.piFinSuccAbove _ (Fin.last 3)
  have mp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (α := fun _ => ℝ) _ _
  have ee (r : ℝ) (q : S3) : e (r • q.1) = (r * S3.z q, r • S3.xyz q) := by
    apply Prod.ext (by rfl)
    funext i
    fin_cases i <;> rfl
  let p := (rad ⁻¹' Iio 1 : Set (V 3)) ∩ dir ⁻¹' t
  have x : area3 s ≤ 4 * (volume (Icc (-d) d) * volume p) := by
    rw [sph.area_apply, Round.area_apply (sph.me_incl.measurableSet_image' hs),
      ← Measure.prod_prod, ← mp.measure_preimage_emb e.measurableEmbedding]
    refine mul_le_mul' (by norm_num) (measure_mono ?_)
    rintro y ⟨hy, q, hq, eq⟩
    change rad y < 1 at hy
    change q.1 = dir y at eq
    have g : 0 < rad y := by
      refine (rad_nonneg _).lt_of_ne ?_
      intro z
      have h := rad_eq_one.mpr q.2
      rw [eq, dir, ← z, inv_zero, zero_smul, rad_zero] at h
      exact zero_ne_one h
    rw [mem_preimage, ← rad_smul_dir y, ← eq, ee]
    constructor
    · apply abs_le.mp
      rw [abs_mul, abs_of_pos g]
      exact (mul_le_mul_of_nonneg_left (hz q hq) g.le).trans (mul_le_of_le_one_left hd hy.le)
    constructor
    · rw [mem_preimage, mem_Iio, rad_smul, abs_of_pos g]
      apply lt_of_le_of_lt _ hy
      exact mul_le_of_le_one_right g.le <|
        (S3.sin_chi q).symm.trans_le (Real.sin_le_one _)
    · rw [mem_preimage, dir_smul g]; exact hx q hq
  have vp : volume p ≠ ⊤ := (lt_of_le_of_lt
    (measure_mono (t := {x | rad x ≤ 1}) (fun x h => (show rad x < 1 from h.1).le))
      (isCompact_rad_le 1).measure_lt_top).ne
  rw [Real.volume_Icc] at x
  refine (ENNReal.toReal_mono (by finiteness) x).trans ?_
  rw [measureReal_def, Round.area_apply ht, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by rarith [hd])]
  norm_num [p]
  exact le_of_eq (by ring)

def hem (d : ℝ) := {q | |S3.z q| ≤ d}

lemma hem_meas (d) : MeasurableSet (hem d) :=
  measurableSet_le (S3.cm_z (k := 0)).continuous.abs.measurable measurable_const

lemma hem_cost {d} (hd : 0 ≤ d) :
    area3.real (hem d) ≤ (8/3) * d * (roundArea 3).real univ :=
  zonal (hem_meas d) hd (fun _ h => h) .univ (fun _ _ => trivial)

lemma off_ae : ∀ᵐ q ∂area3, S3.z q ≠ 0 := by
  have h : area3.real (hem 0) = 0 :=
    le_antisymm (by simpa using hem_cost (le_refl 0)) measureReal_nonneg
  simpa [ae_iff, hem] using (measureReal_eq_zero_iff (by finiteness)).mp h

lemma body_ae [Period] : ∀ᵐ p ∂cylVol, Body p :=
  (Measure.ae_prod_iff_ae_ae
    ((measurable_fst measurableSet_Icc).inter (z_cont.measurable (measurableSet_singleton 0).compl))).mpr <|
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h =>
      off_ae.mono fun _ g => ⟨Ioc_subset_Icc_self h,g⟩

section
open scoped Ultra.Auction
variable [Request] [Design] [Scene]
  {E : Type} [NormedAddCommGroup E]
  {c : Budget} {A : Hy ℝ} {f : Hy (ESU → E)}

structure Held (c : Budget) (A : Hy ℝ) (f : Hy (ESU → E)) : Prop where
  val (p : Hy ESU) (hp : Ev (Body p)) : ‖f p‖ ≲[c] A
  short : Ev (∀ p, Body p → 1 < (p.1 : ℝ) → f p = 0)

lemma Held.bound (h : Held c A f) :
    ∃ C : Hy ℝ, C ≲[c] A ∧ Ev (0 ≤ C ∧ ∀ p, Body p → ‖f p‖ ≤ C) := by
  obtain ⟨z,hz,zp,u⟩ := c.uniform Body (fun p => ‖f p‖) (fun _ => A) h.val

  exact ⟨z * |A|, by aprice [hz], (zp.and u).mono fun g =>
    ⟨mul_nonneg g.1.le (abs_nonneg _), fun _ w => (le_abs_self _).trans (g.2 _ w)⟩⟩

lemma Held.lp_on (h : Held c A f) {s : Hy (Set S3)} (hs : Ev (MeasurableSet s))
    (z : Ev (∀ p, Body p → p.2 ∉ s → f p = 0)) :
    lpNorm f 2 cylVol ≲[c] A * √(area3.real s) := by
  obtain ⟨C,hc,hC⟩ := h.bound
  have x : Ev (0 ≤ lpNorm f 2 cylVol ∧ lpNorm f 2 cylVol ≤ √(area3.real s) * C) := by
    filter_upwards [hs,z,hC,h.short] with _ m o c' e
    refine ⟨lpNorm_nonneg, (lp_patch (s := Icc (0:ℝ) 1 ×ˢ s) (measurableSet_Icc.prod m)
      (by finiteness) c'.1 ?_).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) c'.1)⟩
    · filter_upwards [body_ae] with p hp
      exact ⟨c'.2 _ hp, fun g => if a : 1 < p.1 then e _ hp a else
        o _ hp (fun u => g ⟨⟨hp.1.1,le_of_not_gt a⟩,u⟩)⟩
    · apply ENNReal.toReal_mono (by finiteness)
      rw [cylVol, Measure.prod_prod]
      have : timeVol (Icc 0 1) ≤ 1 :=
        (Measure.restrict_le_self _).trans (by simp)
      simpa using mul_le_mul_left this (area3 s)
  ugrow [x,hc]

lemma Held.lp (h : Held c A f) :
    lpNorm f 2 cylVol ≲[c] A :=
  (h.lp_on (.of_forall .univ)
    (.of_forall fun _ _ g => (g trivial).elim)).trans (by ugrow [])

variable [NormedSpace ℝ E]

structure Still (c : Budget) (A : Hy ℝ) (f : Hy (ESU → E)) : Prop where
  pw : Ev (PW univ f)
  per : Ev (Per f)
  all (is : List (Fin 4)) : Held c A (Ederivs is f)

lemma Still.held (h : Still c A f) : Held c A f := h.all []

lemma Still.mem [SecondCountableTopology E] (h : Still c A f) :
    Ev (MemLp f 2 cylVol) := by
  obtain ⟨C,_,g⟩ := h.held.bound
  filter_upwards [g,h.pw] with _ k j
  refine MemLp.of_bound ?_ _ (body_ae.mono k.2)
  let s := {p | ESU.z p ≠ 0}
  have hm : MeasurableSet s := z_cont.measurable (measurableSet_singleton 0).compl
  have hc : ContinuousOn f s :=
    fun _ hp => (side_cm j hp).continuousAt.continuousWithinAt
  rw [← Measure.restrict_eq_self_of_ae_mem (s := s) (body_ae.mono fun _ g => g.2)]
  exact hc.aestronglyMeasurable hm

lemma Still.mono (h : Still c A f) {d : Budget} {B : Hy ℝ}
    (hd : c ≤ d) (hb : A ≲[d] B) : Still d B f :=
  ⟨h.pw, h.per, fun is => ⟨fun p hp => (((h.all is).val p hp).mono hd).trans hb,
    (h.all is).short⟩⟩

end

variable [Request] [Design] [Scene]
  {I J : Type} {c : Budget} {A : Hy ℝ}

inductive Soot (c : Budget) (A : Hy ℝ) {J : Type} : Hy (CField J) → Prop
  | gen {I : Type} [Fintype I] {f : Hy (ESU → Arr I)} {X : Hy (COp I J)}
      (hf : Still c A f) (hx : Smooth .base 1 0 X) : Soot c A (X (coeff f))
  | zero : Soot c A 0
  | add {x y : Hy (CField J)} : Soot c A x → Soot c A y → Soot c A (x + y)
  | congr {x y : Hy (CField J)} : Soot c A x → Ev (x = y) → Soot c A y

variable {x : Hy (CField I)}

lemma Soot.mono (h : Soot c A (@x)) {d : Budget} {B : Hy ℝ}
    (hd : c ≤ d) (hb : A ≲[d] B) : Soot d B x := by
  induction h with
  | gen hf hx => exact .gen (hf.mono hd hb) hx
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | congr _ e a => exact a.congr e

variable [Fintype I] [Fintype J] {f : Hy (ESU → Arr I)}

omit [Request] [Design] [Scene] in
lemma finite_bound {D : Type} {s : Finset D} {p : Hy (D → ℝ)}
    (h : ∀ i ∈ s, p i ≲[c] A) : ∑ i ∈ s, p i ≲[c] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ugrow []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    ugrow [ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), h i (by simp)]

section
variable [ConAPI]

lemma Still.motif (h : Still c A f) (k : ℕ) :
    MotifOver k c A (coeff f) := by
  refine .of_pw h.pw h.per ?_
  unfold dNorm
  exact finite_bound (fun i _ => (h.all i).lp)

variable [RoughAPI]

lemma Soot.smooth (h : Soot c A (@x)) {X : Hy (COp I J)} (hx : Smooth .base 1 0 X) :
    Soot c A (X x) := by
  induction h with
  | gen hf hg =>
    exact (.gen hf (by simpa only [mul_one, zero_add] using hx.mul hg) : Soot ..).congr
      ((hx.tt le_rfl).ready.mul_ap (hg.tt le_rfl).ready (hf.motif 0).conorm)
  | zero => simp only [map_zero]; exact .zero
  | add _ _ a b => simp only [map_add]; exact a.add b
  | congr _ e a => exact a.congr (e.mono fun g => congrArg _ g)

lemma Soot.neg (h : Soot c A x) : Soot c A (-x) := by
  simpa [MatOp.neg_ap] using h.smooth Smooth.one.neg

lemma Soot.motif (h : Soot c A (@x)) (k : ℕ) : MotifOver k c A x := by
  induction h with
  | gen hf hx => exact (hf.motif k).rough₁ ((hx.tt le_rfl).mono_budget c.base_le)
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | congr _ e a => exact a.congr e

lemma Soot.temp (h : Soot c A x) (k : ℝ) : OBall c (RM.temp k) x A :=
  (h.motif ⌈k⌉₊).temp.wmono_ev (.of_forall (RM.temp.mono (Nat.le_ceil k)))

open Leak

lemma Soot.band [BandAPI] (h : Soot faint A x) (ha : A ≲[coarse] 1) :
    Bw 1 1 x :=
  Band.of_motif (.one) (fun k => by simpa using h.motif k) ha

end

/-! ## Cutting across the wall

A small fractional gain in joint frequency for piecewise fields. We
only need a single gap estimate, so we give a decomposition rather
than interpolate. -/

section
omit [Request] [Design] [Scene]

def fog (q : ℝ) (p : ESU) := plateau (-1) 1 (q * ESU.z p)

def clearPart (q : ℝ) (f : ESU → Arr I) (p : ESU) :=
  (1 - fog q p) • f p

lemma fog_cm (q) : Cm ESU ∞ (fog q) :=
  ((cm_const.mul ESU.cm_z).postcomp (plateau.smooth _ _))

lemma fog_mem (q p) : fog q p ∈ Icc 0 1 := plateau.mem ..

lemma fog_apart {q} (hq : 0 < q) (p : ESU) (hp : p.2 ∉ hem (2/q)) : fog q p = 0 := by
  apply plateau.zero
  rintro ⟨l,r⟩
  apply hp
  change |ESU.z p| ≤ _
  rw [le_div_iff₀ hq, mul_comm, ← abs_of_pos hq, ← abs_mul, abs_le]
  constructor <;> linarith

lemma clear_clean [Period] (q) {f : ESU → Arr I} (h : PW univ f) (hp : Per f) :
    Clean (clearPart q f) := by
  refine ⟨fun p => by unfold clearPart; rw [hp]; rfl, ?_⟩
  intro p
  by_cases e : ESU.z p = 0
  · refine cmAt_const (y := 0) |>.congr_of_eventuallyEq ?_
    have m : q * ESU.z p ∈ Ioo (-1) 1 := by simp [e]
    filter_upwards [(continuous_const.mul z_cont).continuousAt.eventually
      (isOpen_Ioo.mem_nhds m)] with y hy
    change q * ESU.z y ∈ Ioo (-1) 1 at hy
    rw [clearPart, fog, plateau.one (Ioo_subset_Icc_self hy), sub_self, zero_smul]
  · exact (cmAt_const.sub (fog_cm q).cmAt).smul (side_cm h e)

lemma clear_e (q) {f : ESU → Arr I} (h : PW univ f) {p} (hp : ESU.z p ≠ 0) (i : Fin 4) :
    Ederiv i (clearPart q f) p =
      (-Ederiv i (fog q) p) • f p + (1 - fog q p) • Ederiv i f p := by
  have g : CmAt ESU 1 (fog q) p := (fog_cm q).cmAt.of_le (by decide)
  unfold Ederiv clearPart
  rw [frD_smul _ (cmAt_const.sub g) ((side_cm h hp).of_le (by decide)), frD_sub _ cmAt_const g,
    frD_const, zero_sub]

lemma fog_e (i : Fin 4) :
    ∃ C, ∀ q p, ‖Ederiv i (fog q) p‖ ≤ C * |q| := by
  have hp : HasCompactSupport (plateau (-1) 1) :=
    .of_support_subset_isCompact isCompact_Icc
      (fun _ h => Ioo_subset_Icc_self (by_contra fun g => h (plateau.zero g)))
  obtain ⟨C,hc⟩ := (hp.fderiv ℝ).exists_bound_of_continuous
    ((plateau.smooth ..).continuous_fderiv (by decide))
  obtain ⟨D,hd⟩ := (isCompact_singleton (x := (0 : ℝ))).prod isCompact_univ
    |>.exists_bound_of_continuousOn (ESU.cm_z.Ederiv i).continuous.continuousOn
  refine ⟨C * D, fun q p => ?_⟩
  have he : Ederiv i (fog q) p =
      fderiv ℝ (plateau (-1) 1) (q * ESU.z p) (q • Ederiv i ESU.z p) := by
    unfold Ederiv fog
    rw [show (fun p => plateau (-1) 1 (q * ESU.z p)) =
      (fun p => plateau (-1) 1 (q • ESU.z p)) from rfl]
    rw [frD_postcomp _ (cmAt_const.smul ESU.cm_z.cmAt)
      ((plateau.smooth ..).differentiable (by decide) _)]
    rw [frD_const_smul _ ESU.cm_z.cmAt]
    rfl
  have g : ‖Ederiv i ESU.z p‖ ≤ D := by
    simpa only [Ederiv_z] using hd (0,p.2) ⟨rfl,trivial⟩
  rw [he]
  apply (ContinuousLinearMap.le_of_opNorm_le _ (hc _) _).trans
  rw [norm_smul, Real.norm_eq_abs, mul_assoc C, mul_comm D]
  gcongr
  exact (norm_nonneg _).trans (hc 0)

end

variable {q : Hy ℝ}

lemma Still.clear0 (h : Still c A f) (q : Hy ℝ) :
    Held c A (clearPart q f) := by
  constructor
  · intro p hp
    unfold clearPart
    have x : Ev (0 ≤ fog q p ∧ fog q p ≤ 1) := .of_forall (fog_mem ..)
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [x,h.held.val p hp]
  · exact h.held.short.mono fun g p hp hp' => by rw [clearPart, g p hp hp', smul_zero]

lemma Still.clear1 (h : Still c A f) (hq : Ev (1 ≤ q)) (i : Fin 4) :
    Held c (q * A) (Ederiv i (clearPart q f)) := by
  have t : Held c A (Ederiv i f) := h.all [i]
  constructor
  · intro p hp
    obtain ⟨C,hc⟩ := fog_e i
    have x : Ev (0 ≤ fog q p ∧ fog q p ≤ 1 ∧ ‖Ederiv i (fog q) p‖ ≤ C * |q|) :=
      .of_forall ⟨(fog_mem ..).1,(fog_mem ..).2,hc _ _⟩
    have y : Ev (‖Ederiv i (clearPart q f) p‖ ≤ ‖Ederiv i (fog q) p‖ * ‖f p‖
        + |1 - fog q p| * ‖Ederiv i f p‖) := by
      filter_upwards [hp,h.pw] with _ pe g
      rw [clear_e q g pe.2]
      exact (norm_add_le ..).trans (by rw [norm_smul,norm_smul,norm_neg]; rfl)
    ugrow [hq,x,y,h.held.val p hp,t.val p hp]
  · filter_upwards [h.pw,h.held.short,t.short] with _ k x y p hp hp'
    rw [clear_e q k hp.2, x _ hp hp', y _ hp hp', smul_zero, smul_zero, add_zero]

lemma Still.rem (h : Still c A f) (hq : Ev (1 ≤ q)) :
    lpNorm (f - clearPart q f) 2 cylVol ≲[c] A / √q := by
  have g : Held c A (f - clearPart q f) := by
    constructor
    · intro p hp
      have v : Ev (‖(f - clearPart q f) p‖ ≤ ‖f p‖ + ‖clearPart q f p‖) :=
        .of_forall (norm_sub_le ..)
      ugrow [v,h.held.val p hp,(h.clear0 q).val p hp]
    · exact (h.held.short.and (h.clear0 q).short).mono fun e p hp hp' => by
        rw [Pi.sub_apply,e.1 p hp hp',e.2 p hp hp',sub_zero]
  refine (g.lp_on (.of_forall (hem_meas (2/q))) ?_).trans ?_
  · exact hq.mono fun z p _ hp => by
      rw [Pi.sub_apply, clearPart, fog_apart (lt_of_lt_of_le zero_lt_one z) p hp,
        sub_zero, one_smul, sub_self]
  · have v : Ev (0 ≤ area3.real (hem (2/q)) ∧
        area3.real (hem (2/q)) ≤ (8/3)*(2/q)*(roundArea 3).real univ) :=
      hq.mono fun z => ⟨measureReal_nonneg,hem_cost (by positivity)⟩
    ugrow [hq,v]

lemma Still.rep (h : Still c A f) : Ev (CRep (coeff f) f) :=
  (h.per.and h.mem).mono fun g => ⟨g.1,g.2,rfl⟩

lemma clean_full [BaseAPI] (h : Ev (Clean f)) (k : ℕ)
    (ha : ∀ l : List (Fin 4), l.length ≤ k → lpNorm (Ederivs l f) 2 cylVol ≲[c] A) :
    OBall c (full k) (coeff f) A := by
  have g : dNorm k cylVol f ≲[c] A :=
    finite_bound (fun l hl => ha l (mem_frameWords.mp hl))
  refine ⟨_, h.mono (fun e => ball_full_coeff e.per
    (e.cm.of_le (WithTop.coe_le_coe.mpr le_top)) (fun l hl => dNorm_bound hl)), by ugrow [g]⟩

lemma Still.split [BaseAPI] (h : Still c A f) (hq : Ev (1 ≤ q)) :
    ∃ y : Hy (CField I), OBall c (full 1) y (q*A) ∧ OBall c 1 (coeff f - y) (A/√q) := by
  have g : Ev (Clean (clearPart q f)) :=
    (h.pw.and h.per).mono fun e => clear_clean q e.1 e.2
  refine ⟨coeff (clearPart q f),?_,?_⟩
  · rw [← Nat.cast_one (R := ℝ)]
    apply clean_full g
    rintro (_|⟨i,_|_⟩) hl
    · exact (h.clear0 q).lp.trans (by ugrow [hq])
    · exact (h.clear1 hq i).lp
    · simp at hl
  · have r : Ev (CRep (coeff f - coeff (clearPart q f)) (f - clearPart q f)) :=
      (h.rep.and g).mono fun j => j.1.sub (.of_continuous j.2.per j.2.cm.continuous)
    rw [← cyl_iff r, ltwo_iff (r.mono fun i => i.memLp)]
    exact h.rem hq

lemma Soot.split [BaseAPI] [RoughAPI] (h : Soot c A (@x)) (hq : Ev (1 ≤ q)) :
    ∃ y : Hy (CField I), OBall c (full 1) y (q*A) ∧ OBall c 1 (x - y) (A/√q) := by
  induction h with
  | @gen J _ f X hf hx =>
    obtain ⟨y,p,g⟩ := hf.split hq
    refine ⟨X y, ?_, ?_⟩
    · have a := (hx.mono_budget c.base_le).shift.bound 1
      rw [add_zero] at a
      simpa using a.ap p
    · have a := (hx.mono_budget c.base_le).shift.bound 0
      simp [Lane.wt] at a
      simpa using a.ap g
  | zero => exact ⟨0,.zero,by simp only [sub_zero]; exact .zero⟩
  | add _ _ i j =>
    obtain ⟨y,p,g⟩ := i; obtain ⟨z,s,r⟩ := j
    exact ⟨y+z,p.add s,(g.add r).congr (.of_forall (sub_add_sub_comm ..))⟩
  | congr _ e i =>
    obtain ⟨y,p,g⟩ := i
    exact ⟨y,p,g.congr (e.mono fun k => congrArg (fun z : CField I => z - y) k)⟩

/-! ## Winding the two-sided data

We assume ordinary smoothness on a neighborhood of the physical half.
This neighborhood is used for the piecewise condition only, so it need
not have controlled size.
-/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
omit [Request] [Design] [Scene]

/-- A standard smooth linear action (in applications depends only on space). -/
structure Loom (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  run : Bool → ESU → E →L[ℝ] F
  cm (a) : Cm ESU ∞ (run a)

def face (p : ESU) : Bool := if 0 ≤ ESU.z p then false else true

lemma face_false {p} (h : 0 ≤ ESU.z p) : face p = false := ite_eq_left h
lemma face_true {p} (h : ESU.z p < 0) : face p = true := ite_eq_right (not_le.mpr h)

lemma face_local {p} (hp : ESU.z p ≠ 0) :
    ∀ᶠ y in 𝓝 p, face y = face p := by
  rcases hp.lt_or_gt with g|g
  · exact (z_cont.continuousAt.eventually (gt_mem_nhds g)).mono
      fun _ h => (face_true h).trans (face_true g).symm
  · exact (z_cont.continuousAt.eventually (lt_mem_nhds g)).mono
      fun _ h => (face_false h.le).trans (face_false g.le).symm

lemma pane_face (p) : 0 ≤ ESU.z (pane (face p) p) := by
  unfold face
  split
  · assumption
  · rw [pane,ite_eq_left rfl,ESU.z_mirror]
    linarith

variable (L : Loom E F)

def Loom.side (a : Bool) (g : ESU → E) (p : ESU) :=
  L.run a p (g (pane a p))

def Loom.twice (g : ESU → E) (p : ESU) :=
  L.side (face p) g p

lemma Loom.side_cm (a : Bool) {g : ESU → E} {p}
    (h : CmAt ESU ∞ g (pane a p)) :
    CmAt ESU ∞ (L.side a g) p :=
  (L.cm a).cmAt.clm_apply (h.comp p ((cd_pane a) p))

end

/-- Input on the line with ordinary costs on the physical half. -/
structure Petal (c : Budget) (A : Hy ℝ) (g : Hy (ESU → E)) : Prop where
  smooth : Ev (∀ p, 0 ≤ ESU.z p → ∀ᶠ y in 𝓝 p, CmAt ESU ∞ g y)
  early : Ev (Early g)
  ord (a : Bool) (d : Dot) (h : Ev (0 ≤ ESU.z (pane a d.x))) :
    d.Ord c A (g ∘ pane a)

section
variable (L : Loom E F) [UIdx] {g : ESU → E}

def Loom.weave (g : ESU → E) := wind (L.twice g)

lemma Early.side (h : Early g) (a) : Early (L.side a g) := by
  intro p hp
  rw [Loom.side, h (pane a p) (by rwa [pane_fst]), map_zero]

lemma Early.twice (h : Early g) : Early (L.twice g) := fun p hp => h.side L _ p hp

lemma Early.near {p} (h : Early g) (c : Clear)
    (hc : ∀ q : ESU, q.2 = p.2 → ∀ᶠ y in 𝓝 q, CmAt ESU ∞ g y) :
    ∀ᶠ y in 𝓝 p, CmAt ESU ∞ (wind g) y := by
  obtain ⟨n,hn⟩ := shift_into p
  let S := ESU.shift (n • Period.len)
  have sm : Cd ESU ESU ∞ S := ESU.cd_shift _
  have e : wind g ∘ S = wind g := funext ((wind_per g).zshift n)
  have t := sm.continuous.continuousAt (x := p)
  filter_upwards [t.eventually (hc (S p) rfl), t.eventually (h.germ c hn).eventuallyEq_nhds]
    with y hy eq
  rw [← e]
  exact CmAt.comp (M := ESU) (p := S) y (hy.congr_of_eventuallyEq eq) (sm y)

lemma Loom.weave_pw (h : Early g) (c : Clear)
    (hc : ∀ p, 0 ≤ ESU.z p → ∀ᶠ y in 𝓝 p, CmAt ESU ∞ g y) :
    PW univ (L.weave g) := by
  have H (a) (p : ESU) (hp : 0 ≤ ESU.z (pane a p)) :=
    (h.side L a).near (p := p) c (fun q e =>
      ((cd_pane (k := ∞) a).continuous.continuousAt.eventually (hc (pane a q) (by
        rcases q with ⟨_,_⟩; rcases p with ⟨_,_⟩; cases e; cases a <;> exact hp))).mono
      fun _ k => L.side_cm a k)
  refine ⟨wind (L.side false g), wind (L.side true g), ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact congrArg (fun a => L.side a g (winding p)) (face_false (p := p) hp.2.le)
  · intro p hp
    exact congrArg (fun a => L.side a g (winding p)) (face_true (p := p) hp.2)
  · exact fun p hp => H false p hp.2
  · exact fun p hp => H true p (by rw [pane, ite_eq_left rfl, ESU.z_mirror]; exact neg_nonneg.mpr hp.2)
end

variable {g : Hy (ESU → E)}

lemma Petal.still [Sparse] (h : Petal c A g) (L : Loom E F) :
    Still c A (L.weave g) := by
  refine ⟨?_, .of_forall (wind_per _), fun is => ?_⟩
  · filter_upwards [h.early, clear_ev, h.smooth] with _ e s k using L.weave_pw e s k
  have e : Ev (Early (L.twice g)) := h.early.mono fun j => j.twice L
  let r : Hy (ESU → F) := Ederivs is (L.weave g)
  have short : Ev (∀ p, Body p → 1 < (p.1 : ℝ) → r p = 0) := by
    filter_upwards [e, clear_ev] with _ x y p hp t
    have o : p.1 ∉ Force.early := fun w => not_lt_of_ge t.le ((y.day w).2.trans (by norm_num))
    have eq : L.weave g =ᶠ[𝓝 p] 0 :=
      (x.germ y hp.1).trans
        (((isClosed_Icc.preimage continuous_fst).isOpen_compl.eventually_mem o).mono x)
    unfold r Ederivs
    rw [frDs_congr _ is eq, frDs_zero]
    rfl
  refine ⟨fun p hp => ?_,short⟩
  by_cases t : Ev (1 < (p.1 : ℝ))
  · have z : Ev (‖r p‖ = 0) := by
      filter_upwards [short,hp,t] with _ k x y using norm_eq_zero.mpr (k _ x y)
    change ‖r p‖ ≲[c] A
    ugrow [z]
  obtain ⟨q,hq⟩ := shadow p ((hp.and (ev_not.mpr t)).mono fun ⟨j,k⟩ =>
    (abs_of_nonneg j.1.1).trans_le (le_of_not_gt k))
  let d : Dot := ⟨p,q,hq⟩
  suffices w : d.Ord c A (L.weave g) from (w.es is).val
  obtain ⟨a,ha⟩ : ∃ a, Ev (face p = a) := by
    by_cases k : Ev (face p = false)
    · exact ⟨_, k⟩
    · exact ⟨true, (ev_not.mpr k).mono fun x => Bool.eq_true_of_not_eq_false x⟩
  have v := h.ord a d (ha.mono fun k => by rw [← k]; exact pane_face p)
  refine (((d.std (L.cm a).cmAt).ap v).mono (by ugrow [])).congr ?_
  filter_upwards [ha,hp,clear_ev,e] with _ k x y z
  exact (z.germ y x.1).trans ((face_local x.2).mono fun _ u => by
    rw [Loom.twice,u,k]; rfl)

open Action.Strip

omit [Request] [Design] [Scene] in
lemma chi_half {p : ESU} (h : 0 ≤ ESU.z p) : ESU.chi p ≤ π/2 :=
  (Real.arccos_le_arccos h).trans_eq Real.arccos_zero

omit [Request] [Design] [Scene] in
lemma chi_lt {p : ESU} (h : 0 ≤ ESU.z p) : ESU.chi p < π :=
  (chi_half h).trans_lt (half_lt_self Real.pi_pos)

omit [Request] [Design] [Scene] in
lemma Dot.pane_ord (d : Dot) (a : Bool) (hp : Ev (0 ≤ ESU.z (pane a d.x)))
    (h : AllJetAt c A (g ∘ ESU.exp) (ESU.log (pane a d.x))) :
    d.Ord c A (g ∘ pane a) := by
  have hc := hp.mono (fun p => chi_half p)
  have hd : radius a d.pt ≤ π/2 := by
    exact isClosed_Iic.mem_of_tendsto (d.near.map (radius_cont a).continuousAt) hc
  have e : d.Ord c 1 (ESU.log ∘ pane a) :=
    d.std ((ESU.cdAt_log (hd.trans_lt (half_lt_self Real.pi_pos))).cmAt.comp _ (cd_pane a _))
  exact (e.post h).congr (hp.mono fun p =>
    ((radius_cont a).continuousAt.eventually (gt_mem_nhds (chi_lt p))).mono
      fun y k => congrArg g (ESU.exp_log k).symm)
lemma Petal.of_tube
    (s : Ev (∀ p, 0 ≤ ESU.z p → ∀ᶠ y in 𝓝 p, CmAt ESU ∞ g y))
    (e : Ev (Early g))
    (h : Tube univ c A g) :
    Petal c A g :=
  ⟨s,e,fun a d p => d.pane_ord a p (h _ (p.mono fun j =>
    ⟨trivial,(ESU.rad_log (chi_lt j)).trans_le (chi_half j)⟩))⟩

lemma Petal.global (s : Ev (Cm ESU ∞ g)) (e : Ev (Early g)) (h : Tube univ c A g) :
    Petal c A g :=
  of_tube (s.mono fun j _ _ => .of_forall j) e h

/-! ## Sharp data

Split by a collar of the prospective singular support of a pulse band.
The outer part has piecewise ordinary bounds, the inner part conormal.
-/

section
variable [UIdx]

def innerPart (g : ESU → E) (p : ESU) := mask false 0.22 p • g p
def outerPart (g : ESU → E) (p : ESU) := (1-mask false 0.22 p) • g p

lemma core_split (g : ESU → E) : innerPart g + outerPart g = g := by
  funext p
  rw [Pi.add_apply, innerPart, outerPart, ← add_smul, add_sub_cancel, one_smul]

lemma inner_pane (a) (g : ESU → E) (p) :
    innerPart g (pane a p) = mask a 0.22 p • g (pane a p) := rfl

end

structure Sharp (s : Hy Slide) (k : ℕ) (g : Hy (ESU → E)) : Prop where
  small : Small s
  cm : Ev (Cm ESU ∞ g)
  time : Ev (∀ p : ESU, p.1 ∉ launch → g p = 0)
  band : Band univ s k g

variable [Sparse] {s : Hy Slide} {k : ℕ}

lemma tile22 (a : Bool) : Tile (mask a 0.22) := tile_mask a (by norm_num)

lemma Sharp.outer (h : Sharp s k g) : Petal tone m (outerPart g) := by
  constructor
  · filter_upwards [h.cm,(tile22 false).smooth] with _ c r p hp
    exact .of_forall ((cm_const.sub r).smul c)
  · exact h.time.mono fun y p hp => by
      rw [outerPart, y p (fun t => hp (launch_early t)), smul_zero]
  intro a d p
  by_cases z : Ev (Patch a 0.21 d.x)
  · exact In.zero.congr (z.mono fun q =>
      (q.near (j := 0.22) (by norm_num)).mono fun y t => by
        change (1 - mask a 0.22 y) • _ = 0
        rw [t.mask, sub_self,zero_smul])
  have v : d.Ord tone m (g ∘ pane a) := by
    refine d.pane_ord a p ((h.band.off _ ?_).mono_budget Cost.strap_tone)
    filter_upwards [p,ev_not.mpr z] with _ j r
    rw [ESU.rad_log (chi_lt j)]
    refine ⟨trivial,chi_half j,?_⟩
    change radius a d.x ∉ _
    rintro ⟨l,u⟩
    apply r
    constructor <;> unfold rho
    · rw [le_div_iff₀ r0_pos]; linarith [r0_pos]
    · rw [div_le_iff₀ r0_pos]; linarith [r0_pos]
  exact (((In.const (.const _)).sub ((tile22 a).ord d)).smul v).mono (by ugrow [])

lemma Sharp.inner_cm (h : Sharp s k g) : Ev (Cm ESU ∞ (innerPart g)) :=
  ((tile22 false).smooth.and h.cm).mono fun z => z.1.smul z.2

lemma Sharp.inner (h : Sharp s k g) (L : Loom E F) (a) :
    Fil a s tone k (wind (L.side a (innerPart g))) := by
  apply wind_fil h.small
  · exact h.inner_cm.mono fun v p => L.side_cm a v.cmAt
  · filter_upwards [h.time] with _ t p x
    rw [Loom.side, inner_pane]
    by_cases z : p.1 ∈ launch
    · rw [mask_zero (j := 0.25) (by norm_num) (fun u => x ⟨z,u⟩), zero_smul,map_zero]
    · rw [t _ (by rwa [pane_fst]), smul_zero,map_zero]
  · intro l x
    have hi := l.of_band h.band (x.mono fun y => by
      obtain ⟨j,r⟩ := y.2
      rw [rho,le_div_iff₀ r0_pos] at j
      rw [rho,div_le_iff₀ r0_pos] at r
      constructor <;> linarith [r0_pos])
    have hm := l.lift le_rfl ((tile22 a).ord l.toDot)
    exact ((l.lift le_rfl (l.std (L.cm a).cmAt)).ap (hm.smul hi)).mono (by ugrow [])

lemma mask_face :
    Ev (∀ a p, face p ≠ a → mask a 0.22 p = 0) := by
  filter_upwards [annulus] with _ t a p x
  refine mask_zero (j := 0.25) (by norm_num) (fun g => x ?_)
  obtain ⟨h,z⟩ := t a p (g.ann (by norm_num))
  have c : 0 < Real.cos (radius a p) :=
    lt_of_lt_of_le (by nlinarith [h.1]) Real.one_sub_sq_div_two_le_cos
  cases a
  · apply face_false
    rw [ESU.z, z_radius false]
    simpa [eps] using c.le
  · apply face_true
    rw [ESU.z, z_radius true]
    simpa [eps]

lemma weave_inner (L : Loom E F) (g : Hy (ESU → E)) :
    Ev (L.weave (innerPart g) = wind (L.side false (innerPart g)) +
      wind (L.side true (innerPart g))) := by
  filter_upwards [mask_face] with _ k
  funext p
  have z (a) (x : face (winding p) ≠ a) : L.side a (innerPart g) (winding p) = 0 := by
    rw [Loom.side, inner_pane, k a _ x, zero_smul,map_zero]
  simp only [Loom.weave, wind, Function.comp_apply,Loom.twice,Pi.add_apply]
  cases e : face (winding p)
  · rw [z true (by simp [e]),add_zero]
  · rw [z false (by simp [e]),zero_add]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force
