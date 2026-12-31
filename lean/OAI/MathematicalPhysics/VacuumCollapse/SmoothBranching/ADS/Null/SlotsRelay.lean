module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Carrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGlideAPI

/-!
# Evaluating an operator at a frame frequency

Averaging over kernel displacements gives the symbol calculus on streams.
We take the mean after translating in space and time. The kernel gives
a Lipschitz multiplier (plus an acceptable error) for each displacement.
The phases in the mail then give the principal symbol by inversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Carrier
open scoped Extensions.Matrix

open Micro Ultra Gauge RM Front MeasureTheory Set
open scoped Matrix Real
open Action WGeo
open scoped Matrix.Norms.Elementwise

variable {I J : Type} [Fintype I] [Fintype J]

abbrev silk (z : V 4) := 1 / (1 + ‖z‖) ^ 3

lemma silk_cont : Continuous silk := by unfold silk; fun_prop (disch := intro; positivity)
lemma silk_pos (z : V 4) : 0 < silk z := by unfold silk; positivity
lemma silk_int : Integrable (fun z => silk z ^ 2) := by
  apply (integrable_one_add_norm (E := V 4) (r := 6) (by norm_num [V])).congr
  refine .of_forall (fun z => ?_); dsimp only; rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
  simp only [silk, one_div, inv_pow, ← pow_mul]

lemma silk_weight : Weight volume silk :=
  ⟨silk_pos, silk_cont.measurable, _, .lof_integrable_sq
    (by simpa only [Real.norm_eq_abs, sq_abs] using silk_int)⟩

section

variable [Period] [BaseAPI] [TimeAPI]

open scoped ComplexConjugate

lemma lit_coeff {x : CField I} (h : Lit x) (t : ℝ) (i : S3.Freq × I) :
    atTime x t i = ∫ q, conj (S3.psi i.1 q) * toFn x (t, q) i.2 ∂area3 := by
  rw [← (h.slice t).coeff_eq, scoeff_apply]
  exact (memLp_area3 (p := 1)
    (h.cont.comp (continuous_const.prodMk continuous_id))).integrable le_rfl

lemma lit_mean {x : CField I} {y : V 4 → CField I}
    (hx : Lit x) (hy : ∀ z, Lit (y z))
    (hm : ∀ p i, Measurable (fun z => toFn (y z) p i))
    (hg : ∀ p, Integrable (fun z => toFn (y z) p))
    (he : ∀ p, toFn x p = ∫ z, toFn (y z) p)
    {D : ℝ} (hd : ∀ z p i, ‖toFn (y z) p i‖ ≤ D * silk z ^ 2) (t : ℝ) :
    Mean volume (atTime x t) (fun z => atTime (y z) t) := by
  have c (k : S3.Freq) : Continuous (S3.psi k) := by
    apply (continuous_pi_iff.mp (cm_sWave (k, ())).continuous ()).congr
    intro p; simp [sWave]
  let f (i : S3.Freq × I) z q := conj (S3.psi i.1 q) * toFn (y z) (t, q) i.2
  have m (i) : StronglyMeasurable (Function.uncurry (f i)) :=
    ((measurable_uncurry_of_continuous_of_measurable (u := fun q z => f i z q)

      (fun z => (c _).star.mul (continuous_pi_iff.mp
        ((hy z).cont.comp (continuous_const.prodMk continuous_id)) _))
      (fun q => measurable_const.mul (hm (t, q) i.2))).comp measurable_swap).stronglyMeasurable
  constructor
  · intro i; simp_rw [lit_coeff (hy _)]
    exact (m i).integral_prod_right.measurable
  intro i
  have h : Integrable (Function.uncurry (f i)) (volume.prod area3) :=
    ((silk_int.const_mul D).mul_prod
      ((memLp_area3 (p := 1) (c i.1).norm).integrable le_rfl)).mono'
        (m i).aestronglyMeasurable (.of_forall fun ⟨z, q⟩ => by
          simpa [f, mul_comm] using mul_le_mul_of_nonneg_left (hd z (t, q) i.2)
            (norm_nonneg (S3.psi i.1 q)))
  simp_rw [lit_coeff (hy _), lit_coeff hx, he]
  change hintegral _ (fun z=>∫ q, f i z q ∂area3) = _
  refine (hintegral_eq _ h.integral_prod_left).trans ((integral_integral_swap h).trans ?_)
  refine integral_congr_ae (.of_forall fun q=> ?_)
  dsimp only [f]; rw [integral_const_mul]
  exact congrArg _ ((ContinuousLinearMap.proj (R := ℂ) i.2).integral_comp_comm (hg (t, q)))

end

abbrev disp (q : ℝ) (z : V 4) := -(q⁻¹ • z)

section

variable [Period]

def look (q : ℝ) (x : CField I) (z : V 4) :=
  turnField (space (disp q z)) (rollField (disp q z 0) x)

abbrev glaze (q : ℝ) (O : COp I J) (z : V 4) (p : ESU) :=
  stepKernel .cyl q O p z

def sample (q : ℝ) (O : COp I J) (x : CField I) (z : V 4) :=
  matrixOp (glaze q O z) (look q x z)

attribute [local instance] sphere_mul

variable [KernelAPI] [BaseAPI] [TimeAPI] [TranslateAPI]

lemma sample_mean {O : COp I J} {q D : ℝ} {x : CField I}
    (h : RegularKernel .cyl O) (hx : Lit x) (hq : 0 < q)
    (hd : ∀ z p, ‖glaze q O z p‖ ≤ D * silk z ^ 2) :
    Lit (O x) ∧ ∀ t, Mean volume (atTime (O x) t) (fun z => atTime (sample q O x z) t) := by
  obtain ⟨_, g⟩ := h.exists_mbd
  have a : Lit (O x) := ⟨(g.ap hx.fits.self).fits, h.toFn_continuous hx.fits⟩
  have e (z : V 4) : Lit (sample q O x z) ∧
      toFn (sample q O x z) = (fun p => glaze q O z p *ᵥ toFn x (Page.cyl.step (disp q z) p)) := by
    have r := roll_phys hx (disp q z 0)
    have u := turn_phys r.1 (space (disp q z))

    have c := paint u.1 (f := glaze q O z) (fun p => congrFun (h.stepKernel_per q p) z)
      (h.stepKernel_continuous q z)
    unfold sample look
    rw [c.2.1, u.2.1, r.2.1]
    exact ⟨c.1, rfl⟩
  obtain ⟨B, hB⟩ := (toFn_per x).exists_bound hx.cont
  refine ⟨a, lit_mean a (fun z => (e z).1) ?_ ?_ ?_ (D := Fintype.card I * (D * B)) ?_⟩
  · intro p i; simp_rw [fun z => (e z).2]
    have m : StronglyMeasurable (fun z => glaze q O z p) :=
      (h.stepKernel_measurable q).comp_measurable (measurable_const.prodMk measurable_id)
    have d : Continuous (disp q) := ((continuous_id (X := V 4)).const_smul q⁻¹).neg
    have v : Continuous (fun z => Page.cyl.step (disp q z) p) :=
      (continuous_const.add (continuous_pi_iff.mp d 0)).prodMk
        (((S3.cd_exp (k := 0)).continuous.comp
          (continuous_pi fun _ => continuous_pi_iff.mp d _)).mul continuous_const)
    exact ((continuous_pi_iff.mp
      (continuous_fst.matrix_mulVec continuous_snd) i).comp_stronglyMeasurable
      (m.prodMk (hx.cont.comp v).stronglyMeasurable)).measurable
  · intro p; simp_rw [fun z => (e z).2]; exact h.integrable_step_rep hx.rep hq p
  · intro p; simp_rw [fun z => (e z).2]; exact h.step_rep hx.rep hq p
  · intro z p i; rw [(e z).2]
    apply (norm_sum_le ..).trans
    refine (Finset.sum_le_sum (g := fun _ => D * silk z ^ 2 * B) fun j _ => ?_).trans ?_

    · rw [norm_mul]
      exact mul_le_mul ((Matrix.norm_entry_le_entrywise_sup_norm _).trans (hd ..))
        ((norm_le_pi_norm ..).trans (hB _)) (norm_nonneg _) ((norm_nonneg _).trans (hd z p))
    · simp; exact le_of_eq (by ring)

end

/-! ## The corresponding mean on the labels -/

abbrev Ink (I J : Type) := ESU → V 4 → Matrix J I ℂ

abbrev pigment (a : Ink I J) (z : V 4) (p : ESU) := kernelIFT (a p) z

section
variable [StagePt] [RakePt]

abbrev dyeMail (p R tc : ℝ) (s : Sense) (q : ℝ) (a : Ink I J) (t : ℝ) :=
  MatOp.mmul (fun j => a ((rake p R tc).site t s j) (q⁻¹ • (rake p R tc).cov t s j))

/-- The phased shift action on mail. -/
def tint (q p R tc : ℝ) (s : Sense) (a : Ink I J) (z : V 4) (t : ℝ) (b) :=
  stain p R tc s (pigment a z) t (spin p R tc s (space (disp q z)) t
    (tick p R tc s (disp q z 0) t b))

end

lemma phases [StagePt] [RakePt] (p R tc : ℝ) (s : Sense) (q t : ℝ) (z : V 4) (j) :
    tone (space (disp q z) ⬝ᵥ (rake p R tc).freq t s j) *
      tone ((-disp q z 0) * beat p R tc s t j) =
      plusExp (q⁻¹ • (rake p R tc).cov t s j) (-z) := by
  rw [← tone_add, beat, neg_mul_neg]
  unfold plusExp tone
  congr 3
  rw [dotProduct_neg, smul_dotProduct, dotProduct_comm _ z, ← smul_dotProduct, ← neg_dotProduct]
  change _ = disp q z ⬝ᵥ _
  symm; rw [dotProduct, Fin.sum_univ_succ, add_comm]
  simp only [Rake.cov, rootCov, vecT_succ]; rfl

open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

lemma integral_block {x : Matrix J I ℂ} {y : V 4 → Matrix J I ℂ}
    (hg : Integrable y) (hc : Continuous y)
    (he : ∫ z, y z = x) (b : Arr I) :
    Mean volume (x *ᵥ b) (fun z => y z *ᵥ b) where
  meas i := (continuous_pi_iff.mp (hc.matrix_mulVec continuous_const) i).measurable
  eq i := by
    let L : Matrix J I ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun c => (c *ᵥ b) i
        map_add' := by intros; rw [Matrix.add_mulVec]; rfl
        map_smul' := by intros; rw [Matrix.smul_mulVec]; rfl }
    rw [← he]
    exact (hintegral_eq _ (L.integrable_comp hg)).trans (L.integral_comp_comm hg)

lemma tint_mean [StagePt] [RakePt] {a : Ink I J}
    (hc : Continuous (Function.uncurry (fun p => kernelIFT (a p))))
    (hg : ∀ p, Integrable (kernelIFT (a p)))
    (he : ∀ p ξ, ∫ z, plusExp ξ (-z) • kernelIFT (a p) z = a p ξ)
    (q p R tc : ℝ) (s : Sense) (t : ℝ) (b) :
    Mean volume (dyeMail p R tc s q a t b) (fun z => tint q p R tc s a z t b) := by
  let r := rake p R tc
  have h (j : Fin r.n) :=
    show Mean volume (fun i => dyeMail p R tc s q a t b (j, i))
        (fun z i => tint q p R tc s a z t b (j, i)) by
      let ξ := q⁻¹ • r.cov t s j
      let u := r.site t s j
      let e z := plusExp ξ (-z)
      have c : Continuous e :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.dotProduct continuous_id.neg))).cexp
      have l := memLp_top_of_bound (μ := volume) c.aestronglyMeasurable 1
        (.of_forall fun z => (Complex.norm_exp_I_mul_ofReal _).le)
      convert! integral_block ((hg u).smul_of_top_right l)
        (c.smul (hc.comp (continuous_const.prodMk continuous_id))) (he u ξ) (fun i => b (j, i))
      · rw [dyeMail, MatOp.mmul_ap]; rfl
      · rename_i z i
        rw [tint, stain, MatOp.mmul_ap, Pi.smul_apply', Matrix.smul_mulVec, ← Matrix.mulVec_smul]
        simp only [spin, tick, dial, MatOp.diag_ap, Function.comp_apply,
          ← mul_assoc (tone _) (tone _), phases]
        rfl
  exact ⟨fun j => (h j.1).meas j.2, fun j => (h j.1).eq j.2⟩

variable [Request] [Design] [Scene] [KernelAPI] [SnapAPI]
    {p R tc A q r C : Hy ℝ}
    {a : Hy (Ink I J)} {O : Hy (COp I J)}

abbrev Bouquet (q r C : Hy ℝ) (O : Hy (COp I J)) (a : Hy (Ink I J)) :=
    Snap .cyl faint C q r 128 1 O a

omit [KernelAPI] in
lemma colors (h : Bouquet q r C O a) (l : SnapRange faint q r) :
    Profile .cyl faint C r 120 1 (fun p => kernelIFT (a p)) :=
  h.profile.ift l.hr

omit [KernelAPI] in
lemma pigment_patch [GeoMetric] (h : Bouquet q r C O a) (l : SnapRange faint q r)
    (hr : Ev (0 < R)) (z : Hy (V 4)) :
    PatchLip R ((1 + r * R) * C / (1 + ‖z‖) ^ 9) (pigment a z) where
  per := (colors h l).per.mono fun g x => congrFun (g x) z
  bound x := (((colors h l).fleet x).val z).trans (by price [l.hr, hr])
  lip y x := (((colors h l).lip y x).val z).trans (by
    have d : Page.cyl.cdist y x ≲[faint] dist y x :=
      .of_le (.of_forall (cdist_nonneg ..)) (.of_forall (cdist_le_dist ..))
    price [l.hr, hr, d])

omit [KernelAPI] in
lemma glaze_amp (h : Bouquet q r C O a) (l : SnapRange faint q r) :
    Ev (∃ D, ∀ z x, ‖glaze q O z x‖ ≤ D * silk z ^ 2) := by
  have b(z : Hy (V 4)) (x : Hy ESU) : ‖glaze q O z x‖ ≲[faint] C * silk z ^ 2 := by
    unfold glaze silk
    refine (.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_norm_sub_add (stepKernel .cyl q O x z) (kernelIFT (a x) z)))) ?_)
    price [h.step (n := 64) l x z, ((colors h l).fleet x).val z, l.hrp, l.hp]
  obtain ⟨L, _, _, g⟩ := faint.uniform (fun _ : V 4 × ESU => True)
    (fun y => ‖glaze q O y.1 y.2‖) (fun y => C * silk y.1 ^ 2) (fun y _ => b y.1 y.2)
  exact g.mono fun a => ⟨L * |C|, fun z x => by
    simpa only [abs_norm, abs_mul, abs_pow, sq_abs, mul_assoc] using a (z, x) trivial⟩

variable [RakeData] [RakeBasic] [BaseAPI] [TimeAPI]

omit [SnapAPI] [KernelAPI] in
lemma weak_dye {s : Sense} {x : Hy (CField I)} {b : Fetch p R tc I}
    (hx : Stream p R tc s x b A) (k : RakeScale p R)
    {f : Hy (ESU → Matrix J I ℂ)} {D : Hy ℝ}
    (hp : Ev (Per f)) (hc : Ev (Continuous f))
    (hb : ∀ z : Hy ESU, ‖f z‖ ≲[faint] D) :
    Stream p R tc s (matrixOp f x) 0 (D * A * √(p * R)) := by
  obtain ⟨L, hL, _, u⟩ := faint.uniform (fun _ => True) (fun z => ‖f z‖) (fun _ => D)
    (fun z _ => hb z)
  have g := ((hx.lit.and hp).and hc).mono fun a => paint a.1.1 a.1.2 a.2
  have amp (t : Hy ℝ) : OBall faint 1 (atTime (matrixOp f x) t) (D * A) := by
    have m : OMB faint 1 1 (smatrixOp (fun j => f (t, j))) D := by
      refine RMB.trans (c := dimCost I J * (L * |D|)) (.of_mbd ?_) (by price [hL])
      filter_upwards [hc, u] with _ c u
      exact mbd_smatrixOp (c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (.of_forall fun _ => (le_abs_self _).trans (u _ trivial))
    exact (m.ap (hx.amp t)).congr (g.mono fun a => (a.2.2 _).symm)

  refine small_stream k (g.mono And.left)
    (fun t => (amp t).trans (by price [k.p_pos, k.R_pos, k.high])) ?_
  majorize [yard R tc] with t B hr
  exact (amp t).trans (by price [k.p_pos, k.R_pos, hr])

variable [Stage] [Yard] [Kit] [RakeDynamics] [Soft.Geo.Match] [LabelAPI] [RakePhase]
    [TranslateAPI]
    {s : Sense} {x : Hy (CField I)} {b : Fetch p R tc I}

abbrev accent [StagePt] [RakePt] (q p R tc : ℝ) (s : Sense) (z : V 4) (t : ℝ) (m) :=
  spin (I := I) p R tc s (space (disp q z)) t (tick p R tc s (disp q z 0) t m)

omit [SnapAPI] [KernelAPI] in
lemma Stream.see (hx : Stream p R tc s x b A) (k : RakeScale p R)
    (pq : p ≲[faint] q) (z : Hy (V 4)) :
    Stream p R tc s (look q x z) (fun t => accent q p R tc s z t (b t))
      ((1 + ‖z‖) ^ 3 * A) := by
  refine ((hx.roll k (disp q z 0)).turn k (space (disp q z))).trans ?_
  have e : Ev (‖disp q z‖ = ‖q⁻¹‖ * ‖z‖) := .of_forall (by intro; rw [disp, norm_neg, norm_smul])
  have a : Ev (|disp q z 0| ≤ ‖disp q z‖) := .of_forall (norm_le_pi_norm (disp q z) 0)
  have g : Ev (‖space (disp q z)‖ ≤ ‖disp q z‖) :=
    .of_forall ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm (disp q z) i.succ))
  price [e, a, g, pq, k.p_pos]

variable [GeoMetric]

lemma sample_stream (hx : Stream p R tc s x b A) (k : RakeScale p R)
    (h : Bouquet q r C O a) (l : SnapRange faint q r) (pq : p ≲[faint] q)
    (z : Hy (V 4)) :
    Stream p R tc s (sample q O x z)
      (fun t => tint q p R tc s a z t (b t)) (silk z ^ 2 * ((1 + r * R) * C * A)) := by
  have g := hx.see k pq z
  have m := pigment_patch h l k.R_pos z
  have reg := h.swift.reg
  let f : Hy (ESU → Matrix J I ℂ) := glaze q O z - pigment a z
  have hp : Ev (Per f) := (reg.and m.per).mono fun v u => congrArg₂ (·-·)
    (congrFun (v.1.stepKernel_per q u) z) (v.2 u)
  have hc : Ev (Continuous f) := (reg.and (cont_patch m)).mono fun v =>
    (v.1.stepKernel_continuous q z).sub v.2
  refine (((weak_dye g k hp hc (fun y => h.step (n := 64) l y z)).trans (by
    unfold silk
    price [l.hp, l.hr, k.p_pos, k.R_pos, k.high, pq])).add
    ((g.dye k m).trans (by unfold silk; price []))).congr
      (.of_forall (by intro; unfold f sample; rw [map_sub, MatOp.sub_ap, sub_add_cancel]))
      (.of_forall (by intro; rw [zero_add]; intro _ _; rfl))

lemma Stream.decode (hx : Stream p R tc s x b A) (k : RakeScale p R)
    (h : Bouquet q r C O a) (l : SnapRange faint q r) (pq : p ≲[faint] q) :
    Stream p R tc s (O x) (fun t => dyeMail p R tc s q a t (b t)) ((1 + r * R) * C * A) := by
  have m := (((h.swift.reg.and hx.lit).and l.hp).and (glaze_amp h l)).mono fun v =>
    let ⟨_, g⟩ := v.2
    sample_mean v.1.1.1 v.1.1.2 (zero_lt_one.trans_le v.1.2) g
  refine mean_stream silk_weight k (c := fun z t => tint q p R tc s a z t (b t))
     (m.mono And.left) ?_ (m.mono And.right) ?_
    (sample_stream hx k h l pq)
  · filter_upwards [LabelAPI.labels k tc, hx.cont, h.profile.cont] with _ g hb ha
    exact cont_block (fun j => (ha.comp ((continuous_id.prodMk (g.pos_cont s j)).prodMk
      ((g.cov_cont s j).const_smul q⁻¹))).continuousOn) hb
  · have hg : Ev (∀ u, Integrable (kernelIFT (a u))) :=
      ev_forall.mpr fun u => ((colors h l).fleet u).integrable (by decide)
    have he : Ev (∀ u ξ, ∫ z, plusExp ξ (-z) • kernelIFT (a u) z = a u ξ) :=
      ev_forall.mpr fun u => (h.profile.fleet u).inversion (by decide) (by decide)
    filter_upwards [(colors h l).cont, hg, he] with _ c g e t _
    exact tint_mean c g e ..

lemma dem_decode {m : HMail p R tc I} (hx : Demod p R tc A x m)
    (h : Bouquet q r C O a) (l : SnapRange faint q r) (pq : p ≲[faint] q) :
    Demod p R tc ((1 + r * R) * C * A) (O x) (carry (fun z ξ => a z (q⁻¹ • ξ)) m) := by
  have e (s : Sense) : Ev (EqOn (fun t => dyeMail p R tc s q a t (row m s t))
      (row (carry (fun z ξ => a z (q⁻¹ • ξ)) m) s) (dTime R tc)) := .of_forall (by
        intro _ _ _; funext ⟨j, i⟩; simp only [dyeMail, MatOp.mmul_ap]; rfl)
  obtain ⟨_, _, g, b, c⟩ := split_stream hx
  exact join hx.scale (by filter_upwards [g] with _ g; rw [g, map_add])
    ((b.decode hx.scale h l pq).congr (.of_forall rfl) (e _))
    ((c.decode hx.scale h l pq).congr (.of_forall rfl) (e _))

end Carrier
end

/-!
# Reading pairs

We can read same-sign pairs on the mail. To bound opposite-sign or
scale-separated pairs on the window, taper each field first (very
small error from the edges), then use a selfadjoint filter separating
the symbols. We also assemble the demodulation API.
-/

section
namespace Carrier

open Micro Ultra Gauge RM Front MeasureTheory Set
open scoped Matrix Real
open Action WGeo
open scoped ContDiff

variable {I : Type}

open scoped ComplexConjugate

section
variable [Period]

/-- Linearized window pairing. -/
def echo (R tc : ℝ) (x y : CField I) :=
  hintegral (volume.restrict (dTime R tc)) (fun t => pair (atTime x t) (atTime y t))

variable {x y : CField I} {R tc : ℝ}

lemma echo_conj : conj (echo R tc x y) = echo R tc y x := by
  rw [echo, ← Complex.star_def, ← hintegral_star]
  unfold echo; congr; funext t; exact conj_pair ..

lemma echo_gap (u v : CField I) :
    echo R tc x y = echo R tc (x - u) y + echo R tc u (y - v) + echo R tc u v := by
  simp only [echo, map_sub, Pi.sub_apply, pair_sub_left, pair_sub_right, hintegral_sub]
  abel

lemma echo_eq [Fintype I] [BaseAPI] [TimeAPI] (hx : Lit x) (hy : Lit y) :
    echo R tc x y = dPair R tc x y :=
  hintegral_eq _ ((hx.continuous_slice_pair hy).continuousOn.integrableOn_compact
    (isCompact_dTime ..))

end

def listen (R tc : ℝ) (b c : ℝ → Arr I) :=
  hintegral (volume.restrict (dTime R tc)) (fun t => pair (b t) (c t))

lemma finite_pair [Fintype I] (x y : Arr I) : pair x y = ∑ i, conj (x i) * y i :=
  (hasSum_pair ((hasSum_fintype _).summable)).unique (hasSum_fintype _)

lemma pair_c [Fintype I] {d : Set ℝ} {b c : ℝ → Arr I} (hb : ContinuousOn b d)
    (hc : ContinuousOn c d) : ContinuousOn (fun t => pair (b t) (c t)) d := by
  simp_rw [finite_pair]; fun_prop

variable [Request] [Design] [Scene]
    {p q R tc A B D : Hy ℝ}

abbrev Cost (x : Hy ℂ) (D : Hy ℝ) := ‖x‖ ≲[faint] D

lemma cast_cost {x y : Hy ℂ} (h : Cost x D) (e : Ev (y = x)) : Cost y D :=
  .trans (.of_ev_eq (e.mono (congrArg (fun z : ℂ => ‖z‖)))) h

lemma plus {x y : Hy ℂ} (h : Cost x D) (g : Cost y D) : Cost (x + y) D :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (h.add g)

lemma fee {K : Hy Type} {x y : [UIdx] → Arr K} (h : OBall faint 1 x A) (g : OBall faint 1 y B)
    (l : A * B ≲[faint] D) : Cost (pair x y) D :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := g
  .trans (.of_le (.of_forall (norm_nonneg _)) ((a.and c).mono fun z =>
    Ball.pair_le (by rw [inv_one]; exact z.1) z.2)) ((b.mul d).trans l)

lemma collect {f : Hy (ℝ → ℂ)} (hc : Ev (ContinuousOn f (dTime R tc)))
    (h : Often (dTime R tc) (fun t V => Cost (f t) (D * V ^ 2))) :
    Cost (hintegral (volume.restrict (dTime R tc)) f) D :=
  cast_cost (gbound_major_one.mpr h).lintegral
    (hc.mono fun g => hintegral_eq _ (g.integrableOn_compact (isCompact_dTime ..)))

variable [BaseAPI] [TimeAPI] [Fintype I]
    {x y : Hy (CField I)}

lemma listen_pair (hx : Ev (Lit x)) (hy : Ev (Lit y)) (sx : Post (dTime R tc) (atTime x) A)
    (sy : Post (dTime R tc) (atTime y) B) (l : A * B ≲[faint] D) :
    Cost (echo R tc x y) D := by
  apply collect ((hx.and hy).mono fun z => (z.1.continuous_slice_pair z.2).continuousOn)
  majorize [sx, sy] with t V a b
  exact fee a b (by price [l])

variable [RakeData] {b c : Fetch p R tc I} {s s' : Sense}

omit [BaseAPI] [TimeAPI] [Fintype I] in
lemma Stream.mass (h : Stream p R tc s x b A) :
    Post (dTime R tc) (atTime x) (A * √R) := by
  majorize [yard R tc] with t V g
  exact (h.amp t).trans (by price [g])

lemma in_phase (hx : Stream p R tc s x b A) (hy : Stream p R tc s y c B)
    (k : RakeScale p R) :
    Cost (echo R tc x y - listen R tc b c) (A * B * √(R / p)) := by
  unfold echo listen; simp only [← hintegral_sub]
  apply collect
  · filter_upwards [hx.lit, hy.lit, hx.cont, hy.cont] with _ u v a b
    exact (u.continuous_slice_pair v).continuousOn.sub (pair_c a b)
  majorize [post_in sub_m, hx.send, hy.recv, yard R tc] with t V ht a b g
  refine cast_cost (plus
    (fee a (hy.amp t) (by price [g, k.R_pos, k.p_pos]))
    (fee (hx.size ht) b (by price [g, k.R_pos, k.p_pos]))) (.of_forall ?_)

  intro; rw [pair_sub_left, pair_sub_right,
    MatOp.pair_finSupp (Rake.finite_finSupp _), MatOp.dag_dag]
  abel

end Carrier
end
section
namespace Carrier

open Micro Ultra Gauge RM Front Action WGeo MeasureTheory Set
open scoped Matrix Real

/-! ## Tapering -/

variable {I : Type} [Fintype I]

section
variable [Period]

def tap (p R tc : ℝ) (t : ℝ) : ℝ :=
  min 1 (max 0 ((0.001 * R - arc t tc) * p))

def tipped (p R tc : ℝ) (x : CField I) :=
  coeff (fun z => (tap p R tc z.1 : ℂ) • toFn x z)

lemma tipped_ok [BaseAPI] [TimeAPI] {p : ℝ} (hp : 0 < p) {x : CField I} (h : Lit x) (R tc : ℝ) :
    Lit (tipped p R tc x) ∧ DSupp R tc (tipped p R tc x) ∧
    ∀ t, atTime (tipped p R tc x) t = (tap p R tc t : ℂ) • atTime x t := by
  have a : Continuous (arc · tc) := (LipschitzWith.of_dist_le_mul (K := 1) (fun t u =>
    by simpa [Real.dist_eq] using (arc_sub_arc_le t u tc).trans (arc_le ..))).continuous
  have c : Continuous (tap p R tc) := by unfold tap; fun_prop
  obtain ⟨u, e, g⟩ := body (f := fun z => (tap p R tc z.1 : ℂ) • toFn x z)
    (fun z => by
      dsimp only; rw [toFn_per x z]; simp only [tap, ESU.shift, arc_periodic_left tc z.1])
    ((Complex.continuous_ofReal.comp (c.comp continuous_fst)).smul h.cont)
  unfold tipped; refine ⟨u, ?_, fun t=> ?_⟩
  · intro z hz; by_contra! k
    have i := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k.le) hp.le
    apply hz; rw [e]; dsimp only; rw [tap, max_eq_left i]; simp
  · rw [g, ← (h.slice t).coeff_eq, ← map_smul]; rfl

lemma tap_one {p R tc t : ℝ} (hp : 0 < p) (h : |t - tc| < 0.001 * R - 1 / p) :
    tap p R tc t = 1 :=
  min_eq_left (le_max_of_le_right ((div_le_iff₀ hp).mp
    (by linarith only [h, arc_le t tc])))

end

variable [Request] [Design] [Scene] [RakeData]
    {p q R tc A B : Hy ℝ} {x y : Hy (CField I)}
    {b c : Fetch p R tc I} {s s' : Sense}

omit [Fintype I] in
lemma Stream.sub (hx : Stream p R tc s x b A) (hy : Stream p R tc s y c A) :
    Stream p R tc s (x - y) (b - c) A := by
  simpa [sub_eq_add_neg] using hx.add ((hy.smul (-1)).trans (by price []))

variable [RakeBasic]

lemma shrink (h : Stream p R tc s x b A) (k : RakeScale p R)
    (e : Ev (EqOn b 0 (dTime R tc))) :
    Post (dTime R tc) (atTime x) (A / √p) :=
  h.toLine.small k (.refl _) (Post.congr
    (Major.of_forall fun _ _ => RBall.zero) sub_m (e.mono EqOn.symm))

variable [BaseAPI] [TimeAPI]

lemma trim (h : Stream p R tc s x b A) (k : RakeScale p R) :
    ∃ v : Hy (CField I), Stream p R tc s v b A ∧ Ev (DSupp R tc v) ∧
      Post (dTime R tc) (atTime (x - v)) (A / √p) := by
  let v : Hy (CField I) := tipped p R tc x
  have pp := k.p_pos
  have g := (pp.and h.lit).mono fun z => tipped_ok z.1 z.2 R tc
  have a (t : Hy ℝ) : OBall faint 1 (atTime (x - v) t) A := by

    have c : ‖(tap p R tc t : ℂ)‖ ≲[faint] 1 := by
      refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
      intro; rw [Complex.norm_real, Real.norm_of_nonneg
        (show 0 ≤ tap p R tc t from le_min zero_le_one (le_max_left ..))]
      exact min_le_left ..
    exact ((h.amp t).sub (((h.amp t).smul c).trans (by price []))).congr
      (by unfold v; filter_upwards [g] with _ g; rw [map_sub, Pi.sub_apply, g.2.2])
  have w : Post (dTime R tc) (atTime (x - v)) (A / √p) := by
    majorize [border R tc (1 / p)] with t V u
    rcases ev_or.mp (.of_forall (lt_or_ge |t - tc| (0.001 * R - 1 / p))) with d|d
    · refine RBall.zero.congr ?_; unfold v
      filter_upwards [pp, d, g] with _ pp d g
      rw [map_sub, Pi.sub_apply, g.2.2, tap_one pp d]; simp
    · exact (a t).trans (by price [pp, u d])
  refine ⟨v, ?_, g.mono (fun z => z.2.1), w⟩
  simpa using h.sub (small_stream k ((h.lit.and g).mono fun z => z.1.sub z.2.1) a w)

variable [Stage] [Yard] [Kit] [RakeDynamics] [Soft.Geo.Match] [LabelAPI] [RakePhase]
    [TranslateAPI] [KernelAPI] [SnapAPI] [GeoMetric]
    [Glide.FocusTheory]

open scoped ContDiff

abbrev splitOp [Period] (q : ℝ) (χ g : ℝ → ℝ) : COp I I :=
  MatOp.diag fun i => ((χ (lam i.1 / q) * g (tau i.1.1 / q) : ℝ) : ℂ)

def response [RakePt] [StagePt] (q p R tc : ℝ) (s : Sense) (χ g : ℝ → ℝ) (d : ℝ)
    (b : ℝ → Arr (Fin (rake p R tc).n × I)) :=
  ∀ t ∈ dTime R tc, ∀ j, b t j ≠ 0 →
    let w := (rake p R tc).cov t s j.1
    χ (rad w / q) * g (-w 0 / q) = d

lemma filtered (h : Stream p R tc s x b A) (k : RakeScale p R)
    (hq : Ev (1 ≤ q)) (pq : p ≲[faint] q) {χ g : ℝ → ℝ} (hχ : RingCut χ) (hg : ContDiff ℝ ∞ g)
    (d : ℝ) (e : Ev (response q p R tc s χ g d b)) :
    Stream p R tc s (splitOp q χ g x) ((d : ℂ) • b) A := by
  classical
  have f := focus_lam_mul (I := I) (b := faint) hχ hg hq
  refine ((h.decode k (f.snap hq ..) ⟨hq, .of_forall le_rfl, by price [hq]⟩ pq).trans
    (by price [k.R_pos, k.R_le])).congr (.of_forall rfl) ?_
  filter_upwards [hq, e] with _ q1 e t ht
  funext ⟨j, i⟩; have q0 := (zero_lt_one.trans_le q1).ne'
  simp [dyeMail, MatOp.mmul_ap, expand, smul_inv_smul₀ q0, Matrix.one_apply,
    Complex.real_smul]

  refine or_iff_not_imp_right.mpr fun n => ?_
  rw [← mul_assoc q, mul_inv_cancel₀ q0, one_mul]
  exact_mod_cast (e t ht (j, i) n)

lemma disjoint {c : Fetch q R tc I}
    (hx : Stream p R tc s x b A) (hy : Stream q R tc s' y c B)
    (k : RakeScale p R) (l : RakeScale q R) (pq : p ≲[faint] q)
    {χ g : ℝ → ℝ} (hχ : RingCut χ) (hg : ContDiff ℝ ∞ g)
    (zero : Ev (response q p R tc s χ g 0 b)) (one : Ev (response q q R tc s' χ g 1 c)) :
    Cost (echo R tc x y) (A * B * √(R / p)) := by
  obtain ⟨u, hu, su, xu⟩ := trim hx k
  obtain ⟨v, hv, sv, yv⟩ := trim hy l
  have pp := k.p_pos; have rp := k.R_pos; have qp := l.p_pos
  refine cast_cost (plus (plus
    (listen_pair ((hx.sub hu).lit) hy.lit xu hy.mass (by price [pp, rp]))
    (listen_pair hu.lit ((hy.sub hv).lit) hu.mass yv (by price [pp, qp, rp, pq])))
    (x := _) (y := echo R tc u v) ?_) (.of_forall (echo_gap u v))
  have hq : Ev (1 ≤ q) := by
    by_contra e
    have a : Ev (q < 1) := (ev_not.mpr e).mono fun z => lt_of_not_ge z
    exact l.high (by price [a, qp, rp, k.R_le])
  have gu := filtered hu k hq pq hχ hg 0 zero
  have gv := filtered hv l hq (.refl _) hχ hg 1 one

  refine cast_cost (plus
    (listen_pair gu.lit hv.lit (shrink gu k (.of_forall (by intro; simp [EqOn]))) hv.mass
      (by price [pp, rp]))
    (listen_pair hu.lit (hv.sub gv).lit hu.mass (shrink (hv.sub gv) l
      (.of_forall (by intro; simp [EqOn]))) (by price [pp, qp, rp, pq]))) ?_
  filter_upwards [hu.lit, hv.lit, gu.lit, gv.lit, su, sv, k.R_le] with _ a d f g su sv r
  rw [echo_eq a d, echo_eq f d, echo_eq a (d.sub g),
    a.dPair_eq d r (.inl su), f.dPair_eq d r (.inr sv),
    a.dPair_eq (d.sub g) r (.inl su)]
  unfold splitOp; rw [MatOp.pair_diag, pair_sub_right]
  have e (F : CIdx × I → ℝ) :
      (MatOp.diag (fun i => (F i : ℂ)))† = MatOp.diag (fun i => (F i : ℂ)) := by
    rw [MatOp.dag_diag]; congr; funext; simp
  rw [e]; abel

end Carrier
end
section
namespace Carrier

open Micro Ultra Gauge RM Front Action WGeo MeasureTheory Set
open scoped Matrix Real
open scoped ContDiff ComplexConjugate

def band (L x : ℝ) :=
  Real.smoothTransition (L * x - 1) * Real.smoothTransition (L + 1 - x)

lemma band_zero {L x : ℝ} (h : L * x ≤ 1) : band L x = 0 := by
  rw [band, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul]

lemma band_one {L x : ℝ} (a : 2 ≤ L * x) (b : x ≤ L) : band L x = 1 := by
  rw [band, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma band_cut {L : ℝ} (h : 0 < L) : RingCut (band L) := by
  refine ⟨(Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)), L + 1, by linarith, ?_⟩
  intro x hx
  have a : 1 < L * x := lt_of_not_ge fun g => hx (band_zero g)
  refine ⟨(one_div (L + 1)).symm.le.trans ((one_div_le_one_div_of_le h (by linarith)).trans
    ((div_le_iff₀' h).mpr a.le)), le_of_not_gt fun g => hx ?_⟩
  unfold band
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr g.le), mul_zero]

variable {I : Type}

section

variable [RakePt] {p R tc : ℝ}

lemma sector [StagePt] (k : GoodLabels p R tc (rake p R tc))
    (hp : 0 < p) {t : ℝ} (ht : t ∈ dTime R tc) (s j) :
    let w := (rake p R tc).cov t s j
    band (2 ^ 48) (rad w / p) = 1 ∧ 1 ≤ (2 : ℝ) ^ 48 * (s.val * (-w 0 / p)) := by
  dsimp only
  obtain ⟨a, b⟩ := k.cov_band (dTime_sub ht) s j
  constructor
  · apply band_one
    · rw [← mul_div_assoc, le_div_iff₀ hp]; linarith only [a, hp]
    · rw [div_le_iff₀ hp]; linarith only [b, hp]
  · rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hp]
    linarith only [a, hp, (k.cov_cmp t s j).2, (k.time_cmp t s j).1]

lemma row_band [StagePt] {m : Mail p R tc I} (h : m.OnBand p)
    {t : ℝ} (ht : t ∈ dTime R tc) (s j) (n : row m s t j ≠ 0) :
    rad ((rake p R tc).cov t s j.1) ∈ Icc (p / 2) (2 * p) :=
  h t ht s j.1 fun e => n (congrFun e j.2)

variable [Fintype I] {m n : Mail p R tc I}

omit [RakePt] in
lemma signs (f : Sense → ℂ) : ∑ s, f s = f .pos + f .neg := by
  classical
  rw [show Finset.univ = {Sense.pos, .neg} by ext i; cases i <;> simp]
  simp

lemma report (a : ContinuousOn (row m .pos) (dTime R tc))
    (b : ContinuousOn (row n .pos) (dTime R tc))
    (c : ContinuousOn (row m .neg) (dTime R tc))
    (d : ContinuousOn (row n .neg) (dTime R tc)) :
    dRead m n =
      listen R tc (row m .pos) (row n .pos) + listen R tc (row m .neg) (row n .neg) := by
  unfold listen; rw [← hintegral_add, hintegral_eq]
  swap; exact ((pair_c a b).add (pair_c c d)).integrableOn_compact (isCompact_dTime ..)
  simp only [dRead, signs, finite_pair, Fintype.sum_prod_type]; rfl

lemma report_bi :
    dReadBi m n = dRead (fun t s j => star (m t (-s) j)) n := by
  simp only [dReadBi, dRead, signs, star_star]; rw [show - Sense.pos = .neg from rfl,
    show - Sense.neg = .pos from rfl]
  simp only [add_comm]

end

lemma four [Period] {x y u v : CField I} {R tc : ℝ} :
    echo R tc (x + y) (u + v) =
      (echo R tc x u + echo R tc y v) + (echo R tc x v + echo R tc y u) := by
  simp only [echo, map_add, Pi.add_apply, pair_add_left, pair_add_right, hintegral_add]; abel

variable [Request] [Design] [Scene] [RakeData] [RakeBasic] [BaseAPI] [TimeAPI]
    [Stage] [Yard] [Kit] [RakeDynamics] [Soft.Geo.Match] [LabelAPI] [RakePhase]
    [TranslateAPI] [KernelAPI] [SnapAPI] [GeoMetric] [Glide.FocusTheory]
    [Fintype I] {p q R tc A B : Hy ℝ} {x y : Hy (CField I)} {m n : HMail p R tc I}

lemma cross {s : Sense} {b c : Fetch p R tc I}
    (hx : Stream p R tc (-s) x b A) (hy : Stream p R tc s y c B) (k : RakeScale p R) :
    Cost (echo R tc x y) (A * B * √(R / p)) := by
  let g (x : ℝ) := Real.smoothTransition (2 ^ 48 * (s.val * x))
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.mul contDiff_id))
  have h := LabelAPI.labels k tc
  apply disjoint hx hy k k (.refl _) (band_cut (show (0 : ℝ) < 2 ^ 48 by positivity)) hg
  · filter_upwards [k.p_pos, h] with _ hp h t ht j _
    obtain ⟨_, a⟩ := sector h hp ht (-s) j.1
    rw [Sense.val_neg, neg_mul, mul_neg] at a
    dsimp only [g]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith only [a]), mul_zero]

  · filter_upwards [k.p_pos, h] with _ hp h t ht j _
    obtain ⟨b, a⟩ := sector h hp ht s j.1
    dsimp only [g]; rw [b, Real.smoothTransition.one_of_one_le a, one_mul]

lemma dem_pair (hx : Demod p R tc A x m) (hy : Demod p R tc B y n) :
    Cost (dPair R tc x y - dRead m n) (A * B * √(R / p)) := by
  obtain ⟨_, _, e, a, b⟩ := split_stream hx
  obtain ⟨_, _, f, c, d⟩ := split_stream hy
  have k := hx.scale
  refine cast_cost (plus (plus (in_phase a c k) (in_phase b d k))
    (plus (cross (s:=.neg) a d k) (cross (s:=.pos) b c k))) ?_
  filter_upwards [hx.lit, hy.lit, e, f, a.cont, b.cont, c.cont, d.cont] with _ h g e f a b c d
  rw [← echo_eq h g, e, f, four, report a c b d]; abel

lemma dem_bi (hx : Demod p R tc A x m) (hy : Demod p R tc B y n) :
    Cost (dPair R tc (barOp x) y - dReadBi m n) (A * B * √(R / p)) :=
  cast_cost (dem_pair (dem_bar hx) hy) (.of_forall (by intro; rw [report_bi]))

lemma low_echo {n : HMail q R tc I}
    (hx : Demod p R tc A x m) (hy : Demod q R tc B y n)
    (a : Ev (m.OnBand p)) (b : Ev (n.OnBand q)) (g : Ev (8 * p ≤ q)) :
    Cost (echo R tc x y) (A * B * √(R / p)) := by
  have k := hx.scale; have l := hy.scale; have pp := k.p_pos; have qp := l.p_pos
  have pq : p ≲[faint] q := by price [g, pp, qp]
  have aux {s s' : Sense} {u v : Hy (CField I)}
      (h : Stream p R tc s u (row m s) A) (i : Stream q R tc s' v (row n s') B) :
      Cost (echo R tc u v) (A * B * √(R / p)) := by
    apply disjoint h i k l pq (band_cut (show (0 : ℝ) < 4 by norm_num))
      (show ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) from contDiff_const)
    · filter_upwards [qp, g, a] with _ qp g h t ht j z
      dsimp only; rw [band_zero, zero_mul]
      rw [← mul_div_assoc, div_le_iff₀ qp]
      linarith only [g, (row_band h ht s j z).2]
    · filter_upwards [qp, b] with _ qp h t ht j z
      obtain ⟨a, b⟩ := row_band h ht s' j z
      dsimp only; rw [mul_one]
      apply band_one
      · rw [← mul_div_assoc, le_div_iff₀ qp]; linarith only [a]
      · rw [div_le_iff₀ qp]; linarith only [b, qp]

  obtain ⟨_, _, e, a, b⟩ := split_stream hx
  obtain ⟨_, _, f, c, d⟩ := split_stream hy
  exact cast_cost (plus (plus (aux a c) (aux b d)) (plus (aux a d) (aux b c))) (by
    filter_upwards [e, f] with _ e f; rw [e, f, four])

lemma gap_pair {n : HMail q R tc I}
    (hx : Demod p R tc A x m) (hy : Demod q R tc B y n)
    (a : Ev (m.OnBand p)) (b : Ev (n.OnBand q)) (g : Ev (8 * p ≤ q ∨ 8 * q ≤ p)) :
    Cost (dPair R tc x y) (A * B * √(R / min p q)) := by
  have pp := hx.scale.p_pos; have qp := hy.scale.p_pos
  refine cast_cost (x := echo R tc x y) ?_ ((hx.lit.and hy.lit).mono fun z =>
    (echo_eq z.1 z.2).symm)
  rcases ev_or.mp g with g|g
  · have e : Ev (min p q = p) := by
      filter_upwards [g, pp] with _ a b; exact min_eq_left (by linarith)
    exact (low_echo hx hy a b g).trans (by price [e])
  · have e : Ev (min p q = q) := by
      filter_upwards [g, qp] with _ a b; exact min_eq_right (by linarith)
    exact .trans (.of_ev_eq (.of_forall (by
      intro; change ‖echo R tc x y‖ = _
      rw [← echo_conj, Complex.norm_conj])))
      ((low_echo hy hx b a g).trans (by price [e]))

end Carrier
end

section
open Carrier RM Front Action WGeo Ultra

public theorem provideDemod [Request] [Design] [Scene] [RakeData] [RakeBasic] [BaseAPI] [TimeAPI]
    [Stage] [Yard] [Kit] [RakeDynamics] [Soft.Geo.Match] [LabelAPI] [RakePhase]
    [TranslateAPI] [KernelAPI] [SnapAPI] [LocalGeoAPI] [GlideAPI] :
    DemodAPI where
  mono h := dem_mono h
  congr h := dem_congr h
  add h := dem_add h
  sub h := dem_sub h
  smul h := dem_smul h
  of_small := dem_of_small
  bound := dem_bound
  small := dem_small
  bar := dem_bar
  multiplier hx _ _ _ _ h := dem_dye hx h
  snap hx _ _ _ _ _ _ _ h _ q r rq pq := dem_decode hx h ⟨q, r, rq⟩ pq
  pair_est hx _ _ _ hy := dem_pair hx hy
  pair_bi hx _ _ _ hy := dem_bi hx hy
  pair_gap hx _ _ _ _ hy a b g := by
    refine ⟨gap_pair hx hy a b g, gap_pair (dem_bar hx) hy ?_ b g⟩
    rename_i I _ p R tc A x m q B y n
    filter_upwards [a, LabelAPI.labels hx.scale tc] with _ a k t ht s j d
    have h := a t ht (-s) j (fun e => d (by simp [e]))
    rwa [k.cov_neg, rad_neg] at h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.provideDemod

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
