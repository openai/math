module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3.CommonEmptyPeterSine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Green identities for the doubled retarded kernel

For the scalar parametrix with discontinuous sources (ADS qecho).
The sources live on the two closed hemispheres; the second is
presented via the antipodal map.

We call a pair of scalar fields a `Score`. Its pairing with a global
test function is the sum of integrals over the two hemispheres. We
develop:

* Basic pairing calculus.
* Left and right parametrix identities for an integrated sine kernel
  in the weak formulation. One Wronskian calculation covers both.
* A linear relation on (output, source, wall) also encoding the
  differentiated identity with possible boundary term. This will
  allow transmitting first-order constraints from sources to
  outputs.

Here we do **not** yet show that the kernel has an output with
sufficient regularity up to the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff Real ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

abbrev Voice := ESU → ℂ

/-- false = primary (+) side; true = antipodal (-) side. -/
abbrev Score := Bool → Voice

abbrev Test := S3 → ℂ

def Audible (b : Score) : Prop := ∀ i, Continuous (b i)
def Tone (b : Score) : Prop := ∀ i, Cm ESU ∞ (b i)

variable {a b v : Score}

lemma Tone.aud (hb : Tone b) : Audible b := fun i => (hb i).continuous

lemma Audible.zero : Audible 0 := fun _ => continuous_zero

lemma Audible.add (ha : Audible a) (hb : Audible b) : Audible (a + b) :=
  fun i => (ha i).add (hb i)
lemma Audible.smul (c : ℂ) (hb : Audible b) : Audible (c • b) :=
  fun i => continuous_const.mul (hb i)

def shift (s : ℝ) (b : Score) : Score := fun i => b i ∘ ESU.shift s
def swap (b : Score) : Score := fun i => b (!i)

lemma Audible.shift (hb : Audible b) (s) : Audible (shift s b) :=
  fun i => (hb i).comp ((ESU.cd_shift (k := 0) s).continuous)

def D (μ : Fin 4) (b : Score) : Score := fun i => Ederiv μ (b i)

def d (b : Score) : Score := D 0 b + (2 * Complex.I) • b

def box (b : Score) : Score :=
  d (d b) + b - ∑ i : Fin 3, D i.succ (D i.succ b)

def Match (b : Score) : Prop :=
  ∀ x, ESU.z x = 0 → b false x = b true (ESU.opposite x)

structure Sewing (b : Score) : Prop where
  val : Match b
  der (μ) : Match (D μ b)

lemma Tone.D (hb : Tone b) (μ) : Tone (D μ b) :=
  fun i => (hb i).Ederiv μ

lemma Tone.d (hb : Tone b) : Tone (d b) :=
  fun i => (hb.D 0 i).add (cm_const.mul (hb i))

lemma Tone.box (hb : Tone b) : Tone (box b) := by
  intro i
  unfold Carillon.box
  rw [Pi.sub_apply, Finset.sum_apply]
  exact ((hb.d.d i).add (hb i)).sub (
    Finset.sum_induction _ _ (fun _ _ => Cm.add) cm_const fun _ _ => (hb.D _).D _ i)

/-! ## Pairing -/

local notation "H" => Set.ofPred (fun q : S3 => 0 ≤ S3.z q)

def duet (b : Score) (t : ℝ) (φ : Test) (q : S3) :=
  b false (t,q) * φ q + b true (t,q) * φ (-q)

def hear (b : Score) (t : ℝ) (φ : Test) :=
  ∫ q in H, duet b t φ q ∂area3

variable {φ ψ : Test}

lemma Audible.fiber (hb : Audible b) (i t) : Continuous (fun q => b i (t,q)) :=
  (hb i).comp (continuous_const.prodMk continuous_id')

lemma cont_neg : Continuous (fun q : S3 => -q) :=
  (S3.cd_neg (k := 0)).continuous

lemma Audible.duet_cont (hb : Audible b) (hφ : Continuous φ) (t) :
    Continuous (duet b t φ) :=
  ((hb.fiber _ _).mul hφ).add ((hb.fiber _ _).mul (hφ.comp cont_neg))

section
variable {X : Type} [TopologicalSpace X] {t : X → ℝ} {u : X → Test}

lemma Audible.cont_duet (hb : Audible b) (ht : Continuous t)
    (hu : Continuous (Function.uncurry u)) :
    Continuous (Function.uncurry (fun x => duet b (t x) (u x))) :=
  (((hb _).comp ((ht.comp continuous_fst).prodMk continuous_snd)).mul hu).add
    (((hb _).comp ((ht.comp continuous_fst).prodMk continuous_snd)).mul
      (hu.comp (continuous_fst.prodMk (cont_neg.comp continuous_snd))))

lemma Audible.cont_hear [FirstCountableTopology X] [LocallyCompactSpace X] (hb : Audible b)
    (ht : Continuous t) (hu : Continuous (Function.uncurry u)) :
    Continuous (fun x => hear b (t x) (u x)) :=
  continuous_parametric_integral_of_continuous (hb.cont_duet ht hu) S3.compact_hemi

end

lemma hear_congr (h : ∀ i, EqOn (a i) (b i) ESU.half) (t φ) :
    hear a t φ = hear b t φ := by
  refine setIntegral_congr_fun S3.compact_hemi.measurableSet (fun q hq => ?_)
  rw [duet, duet, h false (show (t, q) ∈ ESU.half from hq), h true (show (t,q) ∈ ESU.half from hq)]

lemma hear_zero (t φ) : hear 0 t φ = 0 := by simp [hear, duet]

lemma hear_add (ha : Audible a) (hb : Audible b) (hφ : Continuous φ) (t) :
    hear (a+b) t φ = hear a t φ + hear b t φ := by
  unfold hear
  rw [← integral_add (S3.ci (ha.duet_cont hφ t)) (S3.ci (hb.duet_cont hφ t))]
  simp only [duet, Pi.add_apply, add_mul]
  exact integral_congr_ae (.of_forall fun _ => add_add_add_comm ..)

lemma hear_add' (hb : Audible b) (hφ : Continuous φ) (hψ : Continuous ψ) (t) :
    hear b t (φ+ψ) = hear b t φ + hear b t ψ := by
  unfold hear
  rw [← integral_add (S3.ci (hb.duet_cont hφ t)) (S3.ci (hb.duet_cont hψ t))]
  simp only [duet, Pi.add_apply, mul_add]
  exact integral_congr_ae (.of_forall fun _ => add_add_add_comm ..)

lemma hear_smul (c : ℂ) (b t φ) : hear (c • b) t φ = c * hear b t φ := by
  simp [hear, duet, mul_assoc, ← mul_add, integral_const_mul]

lemma hear_neg (b t φ) : hear (-b) t φ = - hear b t φ := by
  simpa using hear_smul (-1) b t φ

lemma Audible.neg (hb : Audible b) : Audible (-b) := fun i => (hb i).neg

lemma hear_sub (ha : Audible a) (hb : Audible b) (hφ : Continuous φ) (t) :
    hear (a-b) t φ = hear a t φ - hear b t φ := by
  rw [sub_eq_add_neg, hear_add ha hb.neg hφ, hear_neg, sub_eq_add_neg]

lemma hear_zero' (b t) : hear b t 0 = 0 := by simp [hear, duet]

lemma hear_neg' (b t φ) : hear b t (-φ) = - hear b t φ := by
  simp only [hear, duet, Pi.neg_apply, mul_neg, ← neg_add, integral_neg]

lemma hear_shift (s b t φ) : hear (shift s b) t φ = hear b (t+s) φ := rfl

lemma anti₂ (q : S3) : - -q = q := Subtype.ext (neg_neg q.1)

lemma hear_swap (b t φ) : hear (swap b) t φ = hear b t (fun q => φ (-q)) := by
  refine integral_congr_ae (.of_forall fun q => ?_)
  rw [duet, duet, anti₂]
  exact add_comm ..

lemma int_double {f : Test} (hf : Continuous f) :
    ∫ q, f q ∂area3 = ∫ q in H, f q + f (-q) ∂area3 := by
  rw [integral_add (g := fun q => f (-q)) (S3.ci hf) (S3.ci (hf.comp cont_neg))]
  exact S3.integral_split_neg (S3.ci hf)

private lemma detect_false (hb : Audible b) {t}
    (h : ∀ φ, Cm S3 ∞ φ → hear b t φ = 0) :
    EqOn (fun q => b false (t,q)) 0 H := by
  let z q := Real.smoothTransition (S3.z q)
  have hz : Cm S3 ∞ z := S3.cm_z.postcomp Real.smoothTransition.contDiff
  let f q := z q • b false (t,q)
  have hf : Continuous f := hz.continuous.smul (hb.fiber false t)
  suffices f = 0 by
    rw [← SlabLaw.closure_pos]
    exact EqOn.closure (fun q hq => (smul_eq_zero.mp (congrFun this q)).resolve_left
      (Real.smoothTransition.pos_of_pos hq).ne') (hb.fiber _ _) continuous_zero
  refine S3.project_ext hf continuous_zero (fun n => ?_)
  rw [S3.project_zero]
  ext p : 1
  rw [Pi.zero_apply, S3.project, ← smul_right_inj (show (2 * π^2) ≠ 0 by positivity),
    ← S3.int_area, smul_zero]
  have hk : Cm S3 ∞ (S3.kernel n p) := (S3.kernel_deg n p).cm
  rw [int_double (f := fun q => S3.kernel n p q • f q) (hk.continuous.smul hf), ← h _
    ((hk.mul hz).postcomp Complex.ofRealCLM.contDiff)]
  refine setIntegral_congr_fun S3.compact_hemi.measurableSet (fun q hq => ?_)
  have e : z (-q) = 0 :=
    Real.smoothTransition.zero_of_nonpos (show -S3.z q ≤ 0 from neg_nonpos.mpr hq)
  dsimp [duet, f]
  rw [e]
  simp
  ring

lemma detect (hb : Audible b) (h : ∀ t φ, Cm S3 ∞ φ → hear b t φ = 0)
    (i) : EqOn (b i) 0 ESU.half := by
  rintro ⟨t,q⟩ hq
  cases i
  · exact detect_false hb (h t) hq
  · exact detect_false (b := swap b) (t := t) (fun _ => hb _) (fun φ hφ =>
      (hear_swap ..).trans (h _ _ (hφ.comp S3.cd_neg))) hq

lemma Audible.sub (ha : Audible a) (hb : Audible b) : Audible (a-b) :=
  fun i => (ha i).sub (hb i)

lemma ext_hear (ha : Audible a) (hb : Audible b)
    (h : ∀ t φ, Cm S3 ∞ φ → hear a t φ = hear b t φ)
    (i) : EqOn (a i) (b i) ESU.half :=
  fun _ hx => sub_eq_zero.mp (detect (ha.sub hb) (fun t φ hφ => by
    rw [hear_sub ha hb hφ.continuous, h t φ hφ, sub_self]) i hx)

/-! ## Pairing derivatives -/

lemma Tone.time (hb : Tone b) (i q t) :
    HasDerivAt (fun r => b i (r,q)) (Carillon.D 0 b i (t,q)) t :=
  hasDerivAt_Ederiv ((hb i).of_le (by simp) (t,q))

lemma deriv_hear (hb : Tone b) (hφ : Continuous φ) (t) :
    HasDerivAt (fun r => hear b r φ) (hear (D 0 b) t φ) t :=
  S3.deriv_int (hb.aud.duet_cont hφ) ((hb.D 0).aud.cont_duet continuous_id'
    (u := fun _ => φ) (hφ.comp continuous_snd))
    (fun _ q => ((hb.time false q _).mul_const _).add ((hb.time true q _).mul_const _)) t

def phase (s : ℝ) := Complex.exp (-2 * Complex.I * s)

lemma deriv_phase (s) : HasDerivAt phase (-2 * Complex.I * phase s) s := by
  have h := (((hasDerivAt_id' s).ofReal_comp.const_mul (-2 * Complex.I)).cexp)
  simp only [Complex.ofReal_one, mul_one, mul_comm _ (-2 * Complex.I)] at h
  exact h

lemma cont_phase : Continuous phase :=
  continuous_iff_continuousAt.mpr fun s => (deriv_phase s).continuousAt

lemma deriv_reverse (hb : Tone b) {u u' : ℝ → Test}
    (hu : Continuous (Function.uncurry u)) (hu' : Continuous (Function.uncurry u'))
    (hd : ∀ s q, HasDerivAt (fun r => u r q) (u' s q) s) (t s : ℝ) :
    HasDerivAt (fun r => phase r * hear b (t-r) (u r))
      (phase s * (hear b (t-s) (u' s) - hear (d b) (t-s) (u s))) s := by
  have ht : Continuous (fun r => t-r) := continuous_const.sub continuous_id'
  have uc r : Continuous (u r) := hu.comp (continuous_const.prodMk continuous_id')
  have uc' r : Continuous (u' r) := hu'.comp (continuous_const.prodMk continuous_id')
  have h : HasDerivAt (fun r => hear b (t-r) (u r))
      (hear b (t-s) (u' s) - hear (D 0 b) (t-s) (u s)) s := by
    unfold hear
    rw [← integral_sub (S3.ci (hb.aud.duet_cont (uc' s) _))
      (S3.ci ((hb.D 0).aud.duet_cont (uc s) _))]
    refine S3.deriv_int (g' := fun r q =>
      duet b (t-r) (u' r) q - duet (D 0 b) (t-r) (u r) q)
      (fun r => hb.aud.duet_cont (uc r) _)
      ((hb.aud.cont_duet ht hu').sub ((hb.D 0).aud.cont_duet ht hu)) (fun r q => ?_) s
    have aux i := (hb.time i q _).scomp r ((hasDerivAt_id' r).const_sub t)
    simp only [neg_smul, one_smul] at aux
    refine (((aux false).mul (hd r q)).add ((aux true).mul (hd r (-q)))).congr_deriv ?_
    simp only [duet, Function.comp_apply]
    ring
  refine ((deriv_phase s).mul h).congr_deriv ?_
  rw [d, hear_add (hb.D 0).aud (hb.aud.smul _) (uc s), hear_smul]
  ring

abbrev Wall := BCyl → ℂ

def rim (w : Wall) (t : ℝ) (φ : Test) :=
  ∫ u, w (t,u) * φ (S3.equator u) ∂area2

lemma rim_zero (t φ) : rim 0 t φ = 0 := by simp [rim]

def jump (b : Score) (μ : Fin 4) (p : BCyl) : ℂ :=
  vecT 0 p.2.val μ •
    (b false (BCyl.embed p) - b true (ESU.opposite (BCyl.embed p)))

lemma Audible.cont_jump (hb : Audible b) (μ) : Continuous (jump b μ) := by
  have h : Continuous (fun p : BCyl => vecT 0 p.2.val μ) := by
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact continuous_const
    · simp only [vecT_succ]
      exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have e := (BCyl.cd_embed (k := 0)).continuous
  exact h.smul (((hb _).comp e).sub ((hb _).comp
    ((ESU.cd_opposite (k := 0)).continuous.comp e)))

lemma Match.jump_zero (h : Match b) (μ) : jump b μ = 0 := by
  funext p
  rw [jump, h (BCyl.embed p) (S3.z_equator p.2), sub_self, smul_zero]
  rfl

lemma jump_zero (b) : jump b 0 = 0 := by
  funext; simp [jump]

private lemma rim_split {f g : Test} (hf : Continuous f) (hg : Continuous g) (i : Fin 3) :
    (∫ u : S2, u.val i • (f (S3.equator u) + g (S3.equator u)) ∂area2)
    = ∫ u : S2, u.val i • (f (S3.equator u) - g (-S3.equator u)) ∂area2 := by
  have he := (S3.cd_equator (k := 0)).continuous
  have ci {h : Test} (hh : Continuous h) :
      Integrable (fun u : S2 => u.val i • h (S3.equator u)) area2 :=
    S3.ci (((continuous_apply i).comp continuous_subtype_val).smul (hh.comp he))
  simp_rw [smul_add, smul_sub]
  rw [integral_add (ci hf) (ci hg),
    integral_sub (ci hf) (ci (h := fun q => g (-q)) (hg.comp cont_neg))]
  have hm : MeasurableEmbedding (fun u : S2 => -u) :=
    S2.area_mp_neg.measurable.measurableEmbedding
      (Function.LeftInverse.injective (g := Neg.neg) (fun _ => Subtype.ext (neg_neg _)))
  rw [← S2.area_mp_neg.integral_comp hm (fun u => u.val i • g (S3.equator u)),
    sub_eq_add_neg, ← integral_neg]
  refine congrArg (_ + ·) (integral_congr_ae (.of_forall fun u => ?_))
  have hs : S3.equator (-u) = - S3.equator u := by
    apply Subtype.ext
    change packQ (-u.val) 0 = -packQ u.val 0
    ext j; fin_cases j <;> simp [packQ]
  dsimp only; rw [hs, ← neg_smul]; rfl

lemma hear_space (hb : Tone b) (hφ : Cm S3 ∞ φ) (i : Fin 3) (t) :
    hear (D i.succ b) t φ + hear b t (Qderiv i φ) =
      rim (jump b i.succ) t φ := by
  have h₁ : Cm S3 1 φ := hφ.of_le (by simp)
  have hf j : Cm S3 1 (fun q => b j (t,q)) :=
    ((hb j).of_le (by simp)).comp (cd_const.prodMk S3.reg)
  have hl := (hf false).mul h₁
  have hr := (hf true).mul (h₁.comp S3.cd_neg)
  have ha : Cm S3 1 (duet b t φ) := hl.add hr
  refine Eq.trans ?_ ((integral_Qderiv_half (fun q _ => ha q) i).trans ?_)
  · unfold hear
    rw [← integral_add (S3.ci ((hb.D _).aud.duet_cont hφ.continuous t))
      (S3.ci (hb.aud.duet_cont (S3.continuous_Qderiv h₁ i) t))]
    refine integral_congr_ae (.of_forall fun q => ?_)
    have e j : D i.succ b j (t,q) = Qderiv i (fun r => b j (t,r)) q :=
      Ederiv_space ((hb j).of_le (by simp) _) i
    refine Eq.trans ?_ (frD_add _ (hl q) (hr q) i).symm
    rw [frD_mul _ (hf false q) (h₁ q), frD_mul _ (hf true q) (h₁.comp S3.cd_neg q)]
    dsimp only [Function.comp_def, duet]
    rw [e, e, ← Qderiv_neg_arg (h₁ _) i]
    exact add_add_add_comm ..
  · refine (rim_split hl.continuous hr.continuous i).trans
      (integral_congr_ae (.of_forall fun u => ?_))
    dsimp only [Function.comp_def, jump]
    rw [anti₂, ← sub_mul, vecT_succ, smul_mul_assoc]
    rfl

lemma hear_stokes (hb : Tone b) (hm : Match b) (hφ : Cm S3 ∞ φ) (i : Fin 3) (t) :
    hear (D i.succ b) t φ = - hear b t (Qderiv i φ) := by
  rw [eq_neg_iff_add_eq_zero, hear_space hb hφ, hm.jump_zero, rim_zero]

/-! ## Spatial wave operator -/

def A (φ : Test) := S3.lap φ - φ

lemma smooth_A (hφ : Cm S3 ∞ φ) : Cm S3 ∞ (A φ) :=
  Cm.sub (Finset.sum_induction _ _ (fun _ _ => Cm.add) cm_const
    (fun _ _ => (hφ.Qderiv _).Qderiv _)) hφ

lemma A_sine (hφ : Cm S3 ∞ φ) (s : ℝ) :
    A (S3.sine s φ) = S3.sine s (A φ) := by
  have hs := S3.cm_sine_fixed le_rfl hφ s
  refine S3.project_ext (smooth_A hs).continuous
    (S3.cm_sine_fixed le_rfl (smooth_A hφ) s).continuous (fun n => ?_)
  have e {f : Test} (hf : Cm S3 ∞ f) :
      S3.project n (A f) = (- (n : ℝ) * (n + 2)) • S3.project n f - S3.project n f := by
    have h : Cm S3 2 f := hf.of_le (by decide)
    rw [A, S3.project_sub (S3.ci (S3.continuous_lap h)) (S3.ci hf.continuous), S3.project_eigen h]
  rw [e hs, S3.sine_project hφ.continuous, S3.sine_project (smooth_A hφ).continuous,
    e hφ, smul_sub, smul_comm]

lemma hear_box (hb : Tone b) (hs : Sewing b) (hφ : Cm S3 ∞ φ) (t) :
    hear (box b) t φ = hear (d (d b)) t φ - hear b t (A φ) := by
  let f (i : Fin 3) := D i.succ (D i.succ b)
  let g (i : Fin 3) := Qderiv i (Qderiv i φ)
  have key (s : Finset (Fin 3)) :
      Audible (∑ i ∈ s, f i) ∧ Continuous (∑ i ∈ s, g i) ∧
      hear (∑ i ∈ s, f i) t φ = hear b t (∑ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, hear_zero, hear_zero']
      exact ⟨.zero, continuous_zero, rfl⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have hf : Audible (f i) := ((hb.D _).D _).aud
      have hg : Continuous (g i) := ((hφ.Qderiv _).Qderiv _).continuous
      refine ⟨hf.add ih.1, hg.add ih.2.1, ?_⟩
      rw [hear_add hf ih.1 hφ.continuous, hear_add' hb.aud hg ih.2.1, ih.2.2]
      unfold f g
      rw [hear_stokes (hb.D _) (hs.der _) hφ, hear_stokes hb hs.val (hφ.Qderiv _), neg_neg]
  obtain ⟨hf,hg,e⟩ := key Finset.univ
  change hear (_ - ∑ i, f i) t φ = _ - hear b t ((∑ i, g i) - φ)
  rw [hear_sub (hb.d.d.aud.add hb.aud) hf hφ.continuous, hear_add hb.d.d.aud hb.aud hφ.continuous,
    e, sub_eq_add_neg _ φ, hear_add' hb.aud hg hφ.continuous.neg, hear_neg']
  abel

/-! ## Delays -/

inductive Tap where
  | short
  | long

def Tap.L : Tap → ℝ
  | .short => π
  | .long => 2*π

lemma Tap.pos (τ) : 0 < Tap.L τ := by cases τ <;> unfold Tap.L <;> positivity

def weight : ℂ := (2 * (π : ℂ))⁻¹

def tail (b : Score) : Tap → Score
  | .short => - swap b
  | .long => b

def delta (τ : Tap) (b : Score) :=
  weight • (b - shift (-τ.L) (tail b τ))

lemma tail_aud (hb : Audible b) (τ) : Audible (tail b τ) := by
  cases τ
  · exact Audible.neg (fun _ => hb _)
  · exact hb

lemma delta_aud (hb : Audible b) (τ) : Audible (delta τ b) :=
  (hb.sub ((tail_aud hb τ).shift _)).smul _

lemma phase_pi (s) : phase (s+π) = phase s := by
  unfold phase
  rw [Complex.ofReal_add, show -2 * Complex.I * ((s:ℂ)+π) =
    -2 * Complex.I * s - 2 * π * Complex.I by ring]
  rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

lemma phase_L (τ : Tap) : phase τ.L = 1 := by
  have h : phase π = 1 := by simpa [phase] using phase_pi 0
  cases τ
  · exact h
  · rw [Tap.L, two_mul, phase_pi, h]

lemma sine_L (φ : Test) (τ : Tap) : S3.sine τ.L φ = 0 := by
  funext q
  cases τ <;> simp [S3.sine, Tap.L]

lemma hear_tail (hφ : Cm S3 ∞ φ) (b t) (τ : Tap) :
    hear b t (S3.slopeSine τ.L φ) = hear (tail b τ) t φ := by
  have h : Cm S3 1 φ := hφ.of_le (by simp)
  have step (s q) : S3.slopeSine (s+π) φ q = - S3.slopeSine s φ (-q) := by
    have e := (S3.hasDerivAt_sine h _ q).scomp s ((hasDerivAt_id' s).add_const π)
    simp only [one_smul, Function.comp_def, S3.sine_pi] at e
    exact e.unique (S3.hasDerivAt_sine h s (-q)).neg
  have ep (q) : S3.slopeSine π φ q = - φ (-q) := by
    simpa only [zero_add, S3.slopeSine_zero hφ.continuous] using step 0 q
  cases τ
  · have e : S3.slopeSine π φ = -(fun q => φ (-q)) := funext ep
    rw [Tap.L, e, hear_neg', tail, hear_neg, hear_swap]
  · have e : S3.slopeSine (2*π) φ = φ := by
      funext q; rw [two_mul, step, ep, anti₂, neg_neg]
    rw [Tap.L, e]; rfl

/-! ## Green identity -/

def integrand (b : Score) (t : ℝ) (φ : Test) (s : ℝ) :=
  phase s * hear b (t-s) (S3.sine s φ)

lemma cont_integrand (hb : Audible b) (hφ : Cm S3 ∞ φ) (t) :
    Continuous (integrand b t φ) :=
  cont_phase.mul (hb.cont_hear (continuous_const.sub continuous_id')
    (u := fun s => S3.sine s φ) (S3.cm_sine le_rfl hφ).continuous)

def kernel (τ : Tap) (b : Score) (t : ℝ) (φ : Test) :=
  weight * ∫ s in 0..τ.L, integrand b t φ s

private lemma continuous_hear2 (hb : Audible b) {u : ℝ → Test} (hu : Continuous (Function.uncurry u)) :
    Continuous (fun p : ℝ × ℝ => phase p.2 * hear b (p.1-p.2) (u p.2)) :=
  (cont_phase.comp continuous_snd).mul (hb.cont_hear
    (continuous_fst.sub continuous_snd) (u := fun p : ℝ × ℝ => u p.2)
    (hu.comp (continuous_fst.snd.prodMk continuous_snd)))

def compactVol (a b : ℝ) : Measure (Icc a b) :=
  Measure.comap Subtype.val volume

lemma integral_compactVol (a b : ℝ) (f : ℝ → ℂ) :
    (∫ s in Icc a b, f s) = ∫ s, f s.val ∂compactVol a b :=
  (integral_subtype measurableSet_Icc _).symm

instance (a b : ℝ) : IsFiniteMeasure (compactVol a b) := by
  constructor
  change (Measure.comap (Subtype.val : Icc a b → ℝ) volume) univ < _
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_univ, Subtype.range_coe]
  exact isCompact_Icc.measure_lt_top

private lemma deriv_interval {f g : ℝ → ℝ → ℂ} (hf : ∀ r, Continuous (f r))
    (hg : Continuous (Function.uncurry g)) (hd : ∀ r s, HasDerivAt (fun x => f x s) (g r s) r)
    (τ : Tap) (t) :
    HasDerivAt (fun r => ∫ s in 0..τ.L, f r s) (∫ s in 0..τ.L, g t s) t := by
  simp_rw [intervalIntegral.integral_of_le τ.pos.le, ← integral_Icc_eq_integral_Ioc,
    integral_compactVol]
  exact S3.deriv_int (g' := fun r (s : Icc 0 τ.L) => g r s) (fun r => (hf r).comp continuous_subtype_val)
    (hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (fun _ _ => hd _ _) t

/-- The time derivative commutes with the integrated propagator. -/
lemma deriv_kernel (hb : Tone b) (hφ : Cm S3 ∞ φ) (τ t) :
    HasDerivAt (fun r => kernel τ b r φ) (kernel τ (D 0 b) t φ) t := by
  have hd r s : HasDerivAt (fun x => integrand b x φ s) (integrand (D 0 b) r φ s) r := by
    have h := (deriv_hear hb (S3.cm_sine_fixed le_rfl hφ s).continuous _).scomp r
      ((hasDerivAt_id' r).sub_const s)
    rw [one_smul] at h
    exact h.const_mul _
  have hc : Continuous (fun p : ℝ × ℝ => integrand (D 0 b) p.1 φ p.2) :=
    continuous_hear2 (hb.D 0).aud (u := fun s => S3.sine s φ) (S3.cm_sine le_rfl hφ).continuous
  exact (deriv_interval (g := fun r => integrand (D 0 b) r φ)
    (cont_integrand hb.aud hφ) hc hd τ t).const_mul weight

/-- The Wronskian identity; no sewing condition here. -/
lemma wronskian (hb : Tone b) (hφ : Cm S3 ∞ φ) (τ t) :
    kernel τ (d (d b)) t φ - kernel τ b t (A φ) = hear (delta τ b) t φ := by
  let W (s : ℝ) := -(phase s * hear (d b) (t-s) (S3.sine s φ)) -
    phase s * hear b (t-s) (S3.slopeSine s φ)
  have hd s : HasDerivAt W
      (integrand (d (d b)) t φ s - integrand b t (A φ) s) s := by
    have hs := (S3.cm_sine le_rfl hφ).continuous
    have hc := (S3.cm_slopeSine (r := ∞) le_rfl (by simp) hφ).continuous
    have ha := (S3.cm_sine le_rfl (smooth_A hφ)).continuous
    have e := deriv_reverse hb.d (u := fun r => S3.sine r φ)
      (u' := fun r => S3.slopeSine r φ) hs hc (S3.hasDerivAt_sine (hφ.of_le (by simp))) t s
    have g := deriv_reverse hb (u := fun r => S3.slopeSine r φ)
      (u' := fun r => S3.sine r (A φ)) hc ha (fun r q => by
        rw [← A_sine hφ]; exact S3.wave (hφ.of_le (by decide)) _ _) t s
    refine (e.neg.sub g).congr_deriv ?_
    unfold integrand; ring
  have hi := (cont_integrand hb.d.d.aud hφ t).intervalIntegrable 0 τ.L
    (μ := volume)
  have hj := (cont_integrand hb.aud (smooth_A hφ) t).intervalIntegrable 0 τ.L
    (μ := volume)
  rw [kernel, kernel, ← mul_sub, ← intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hi.sub hj)]
  unfold W
  rw [phase_L, show phase 0 = 1 by simp [phase], sine_L, S3.sine_zero, hear_zero', hear_zero',
    S3.slopeSine_zero hφ.continuous, sub_zero, hear_tail hφ, delta, hear_smul,
    hear_sub hb.aud ((tail_aud hb.aud τ).shift _) hφ.continuous, hear_shift, ← sub_eq_add_neg]
  ring

lemma kernel_box (hb : Tone b) (hs : Sewing b) (hφ : Cm S3 ∞ φ) (τ t) :
    kernel τ (box b) t φ = hear (delta τ b) t φ := by
  rw [← wronskian hb hφ, kernel, kernel, kernel, ← mul_sub,
    ← intervalIntegral.integral_sub
      ((cont_integrand hb.d.d.aud hφ _).intervalIntegrable ..)
      ((cont_integrand hb.aud (smooth_A hφ) _).intervalIntegrable ..)]
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp only [integrand]
  rw [hear_box hb hs (S3.cm_sine_fixed le_rfl hφ s), A_sine hφ, mul_sub]

/-! ## Source-output relation -/

def echo (b : Score) (w : Wall) (t : ℝ) (φ : Test) (s : ℝ) :=
  phase s * (hear b (t-s) (S3.sine s φ) - rim w (t-s) (S3.sine s φ))

/-- Weak sine formula with extra wall source (-w). -/
structure Rel (τ : Tap) (b v : Score) (w : Wall) : Prop where
  src : Audible b
  recv : Audible v
  wall : Continuous w
  weak (t φ) : Cm S3 ∞ φ →
    hear v t φ = weight * ∫ s in 0..τ.L, echo b w t φ s

abbrev Weak (τ : Tap) (b v : Score) := Rel τ b v 0

variable {τ : Tap} {w : Wall}

lemma echo_zero (b t φ) : echo b 0 t φ = integrand b t φ := by
  funext; rw [echo, rim_zero, sub_zero]; rfl

lemma Weak.hears (h : Weak τ b v) (t) (hφ : Cm S3 ∞ φ) :
    hear v t φ = kernel τ b t φ := by
  rw [h.weak _ _ hφ, echo_zero]; rfl

lemma mkWeak (hb : Audible b) (hv : Audible v)
    (h : ∀ t φ, Cm S3 ∞ φ → hear v t φ = kernel τ b t φ) : Weak τ b v where
  src := hb
  recv := hv
  wall := continuous_zero
  weak t φ hφ := by rw [echo_zero, h t φ hφ]; rfl

lemma Weak.unique {u} (h : Weak τ b v) (h' : Weak τ b u) (i) :
    EqOn (v i) (u i) ESU.half :=
  ext_hear h.recv h'.recv (fun _ _ hφ => (h.hears _ hφ).trans (h'.hears _ hφ).symm) i

lemma Rel.congr_src (h : Rel τ b v w) (ha : Audible a)
    (he : ∀ i, EqOn (b i) (a i) ESU.half) : Rel τ a v w where
  src := ha
  recv := h.recv
  wall := h.wall
  weak t φ hφ := by
    rw [h.weak _ _ hφ]; unfold echo; simp only [hear_congr he]

lemma Rel.congr_recv {u} (h : Rel τ b v w) (hu : Audible u)
    (he : ∀ i, EqOn (u i) (v i) ESU.half) : Rel τ b u w :=
  ⟨h.src, hu, h.wall, fun _ _ hφ => (hear_congr he ..).trans (h.weak _ _ hφ)⟩

lemma Rel.zero (τ) : Rel τ 0 0 0 :=
  mkWeak .zero .zero (by intros; simp [kernel, integrand, hear_zero])

lemma Rel.detect (h : Rel τ b v w) (hb : ∀ i, EqOn (b i) 0 ESU.half) (hw : w = 0)
    (i) : EqOn (v i) 0 ESU.half := by
  subst w
  exact Weak.unique (h.congr_src .zero hb) (Rel.zero _) i

lemma rim_smul (c : ℂ) (w t φ) : rim (c • w) t φ = c * rim w t φ := by
  simp [rim, mul_assoc, integral_const_mul]

lemma Rel.smul (h : Rel τ b v w) (c : ℂ) : Rel τ (c • b) (c • v) (c • w) where
  src := h.src.smul _
  recv := h.recv.smul _
  wall := continuous_const.mul h.wall
  weak t φ hφ := by
    rw [hear_smul, h.weak _ _ hφ, mul_left_comm,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    dsimp only [echo]
    rw [hear_smul, rim_smul, ← mul_sub, mul_left_comm]

lemma rim_add {z} (hw : Continuous w) (hz : Continuous z) (hφ : Continuous φ) (t) :
    rim (w+z) t φ = rim w t φ + rim z t φ := by
  have hf {f : Wall} (h : Continuous f) :
      Integrable (fun u => f (t,u) * φ (S3.equator u)) area2 :=
    S3.ci ((h.comp (continuous_const.prodMk continuous_id')).mul
      (hφ.comp (S3.cd_equator (k := 0)).continuous))
  simp [rim, add_mul, integral_add (hf hw) (hf hz)]

lemma cont_rim (hw : Continuous w) {t : ℝ → ℝ} {f : ℝ → Test}
    (ht : Continuous t) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun r => rim w (t r) (f r)) := by
  unfold rim
  rw [← Measure.restrict_univ (μ := area2)]
  exact continuous_parametric_integral_of_continuous
    (f := fun r u => w (t r,u) * f r (S3.equator u))
    ((hw.comp ((ht.comp continuous_fst).prodMk continuous_snd)).mul
      (hf.comp (continuous_fst.prodMk
        ((S3.cd_equator (k := 0)).continuous.comp continuous_snd)))) isCompact_univ

lemma cont_echo (hb : Audible b) (hw : Continuous w) (hφ : Cm S3 ∞ φ) (t) :
    Continuous (echo b w t φ) := by
  have ht : Continuous (fun s => t-s) := continuous_const.sub continuous_id'
  have hf : Continuous (Function.uncurry (fun s => S3.sine s φ)) :=
    (S3.cm_sine le_rfl hφ).continuous
  exact cont_phase.mul ((hb.cont_hear ht hf).sub (cont_rim hw ht hf))

lemma Rel.add {u z} (h : Rel τ a u z) (g : Rel τ b v w) :
    Rel τ (a+b) (u+v) (z+w) where
  src := h.src.add g.src
  recv := h.recv.add g.recv
  wall := h.wall.add g.wall
  weak t φ hφ := by
    rw [hear_add h.recv g.recv hφ.continuous, h.weak _ _ hφ, g.weak _ _ hφ, ← mul_add,
      ← intervalIntegral.integral_add ((cont_echo h.src h.wall hφ _).intervalIntegrable ..)
        ((cont_echo g.src g.wall hφ _).intervalIntegrable ..)]
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    dsimp only [echo]
    have hc := (S3.cm_sine_fixed le_rfl hφ s).continuous
    rw [hear_add h.src g.src hc, rim_add h.wall g.wall hc]
    ring

lemma Weak.add {u} (h : Weak τ a u) (g : Weak τ b v) : Weak τ (a+b) (u+v) := by
  simpa only [add_zero] using Rel.add h g

lemma Weak.smul (h : Weak τ b v) (c : ℂ) : Weak τ (c • b) (c • v) := by
  simpa only [smul_zero] using Rel.smul h c

lemma Weak.time_shift (h : Weak τ b v) (r : ℝ) :
    Weak τ (shift r b) (shift r v) := by
  refine mkWeak (h.src.shift _) (h.recv.shift _) (fun t φ hφ => ?_)
  rw [hear_shift, h.hears _ hφ]
  unfold kernel integrand
  simp only [hear_shift, sub_add_eq_add_sub]

/-! ## Intertwining and parametrix -/

lemma Weak.time (h : Weak τ b v) (hb : Tone b) (hv : Tone v) :
    Weak τ (D 0 b) (D 0 v) := by
  refine mkWeak (hb.D 0).aud (hv.D 0).aud (fun t φ hφ => ?_)
  have hd := deriv_hear hv hφ.continuous t
  simp only [fun r => h.hears r hφ] at hd
  exact hd.unique (deriv_kernel hb hφ _ _)

lemma Weak.cov (h : Weak τ b v) (hb : Tone b) (hv : Tone v) :
    Weak τ (d b) (d v) :=
  (h.time hb hv).add (h.smul _)

lemma Weak.jet (h : Weak τ b v) (hb : Tone b) (hv : Tone v) (hm : Match v) (μ) :
    Rel τ (D μ b) (D μ v) (jump b μ) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · rw [jump_zero]
    exact h.time hb hv
  refine ⟨(hb.D _).aud, (hv.D _).aud, hb.aud.cont_jump _, fun t φ hφ => ?_⟩
  rw [hear_stokes hv hm hφ, h.hears _ (hφ.Qderiv i), kernel, ← mul_neg,
    ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  dsimp only [integrand, echo]
  rw [← S3.Qderiv_sine (hφ.of_le (by simp)),
    ← hear_space hb (S3.cm_sine_fixed le_rfl hφ s)]
  ring

lemma weak_box (τ) (hb : Tone b) (hs : Sewing b) : Weak τ (box b) (delta τ b) :=
  mkWeak hb.box.aud (delta_aud hb.aud _) (fun _ _ hφ => (kernel_box hb hs hφ _ _).symm)

lemma Weak.equation (h : Weak τ b v) (hb : Tone b) (hv : Tone v) (hs : Sewing v) (i) :
    EqOn (box v i) (delta τ b i) ESU.half := by
  refine ext_hear hv.box.aud (delta_aud hb.aud _) (fun t φ hφ => ?_) i
  have hd := (h.cov hb hv).cov hb.d hv.d
  rw [hear_box hv hs hφ, hd.hears _ hφ, h.hears _ (smooth_A hφ), wronskian hb hφ]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon
