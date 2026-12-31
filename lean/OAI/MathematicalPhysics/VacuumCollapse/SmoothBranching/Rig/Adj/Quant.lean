module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral

/-!
# Kernel quantization

* Periodic continuous fields; pairing and integration in a parameter.
* Left symbols of compact frequency support. Quantization by Euclidean kernels.
* Plane waves; truncated composition identities. [No estimates yet.]

We use `mint`, linear extension of integration (via the Micro Hamel integral), for
clean exact algebra. Estimates also prove integrability.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra Filter Set
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace
open scoped FastInstances FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise Speed

sb_fix_matrix

open MeasureTheory Micro

/-! ## Linear integral -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {X : Type} [MeasurableSpace X] (μ : Measure X)

def hamel : Micro.Op X Unit := LinearMap.pi fun _ => hintegral μ

private lemma hamel_star (u) : star (hamel μ u) = hamel μ (star u) :=
  funext fun _ => (hintegral_star μ u).symm

/-- Linear integral on all fields, for any finite dimensional values. -/
def mint : (X → E) →ₗ[ℝ] E :=
  (LinearMap.proj ()) ∘ₗ Physical.act (hamel μ)

lemma mint_project (l : E →L[ℝ] ℂ) (u : X → E) :
    l (mint μ u) = hintegral μ (l ∘ u) :=
  congrFun (Physical.act_project (hamel_star μ) l.toLinearMap u) ()

lemma mint_clm (l : E →L[ℝ] F) (u : X → E) :
    mint μ (fun x => l (u x)) = l (mint μ u) :=
  (congrFun (Physical.act_natural (hamel_star μ) l.toLinearMap u) ()).symm

variable {μ}

lemma mint_eq {u : X → E} (hu : Integrable u μ) :
    mint μ u = ∫ x, u x ∂μ := by
  suffices (fun _ : Unit => mint μ u) = (fun _ => ∫ x, u x ∂μ) from congrFun this ()
  refine Physical.ext_proj fun L => funext fun _ => ?_
  let l := L.toContinuousLinearMap
  change l _ = l _
  rw [mint_project, Function.comp_def, hintegral_eq μ (l.integrable_comp hu)]
  let := FiniteDimensional.complete ℝ E
  exact l.integral_comp_comm hu

attribute [irreducible] mint

variable (μ)

lemma mint_congr {u v : X → E} (h : ∀ x, u x = v x) : mint μ u = mint μ v :=
  congrArg _ (funext h)

@[simp] lemma mint_zero : mint μ (fun _ => (0 : E)) = 0 := map_zero _

lemma mint_add (u v : X → E) :
    mint μ (fun x => u x + v x) = mint μ u + mint μ v :=
  map_add _ u v

lemma mint_sub (u v : X → E) :
    mint μ (fun x => u x - v x) = mint μ u - mint μ v :=
  map_sub _ u v

lemma mint_smul (r : ℝ) (u : X → E) :
    mint μ (fun x => r • u x) = r • mint μ u :=
  map_smul _ r u

lemma mint_sum {ι : Type*} (s : Finset ι) (u : ι → X → E) :
    mint μ (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, mint μ (u i) := by
  rw [← map_sum]
  apply mint_congr
  simp

end

lemma mint_csmul {X G : Type} [MeasurableSpace X] [NormedAddCommGroup G]
    [NormedSpace ℂ G] [FiniteDimensional ℝ G]
    (μ : Measure X) (r : ℂ) (u : X → G) :
    mint μ (fun x => r • u x) = r • mint μ u :=
  mint_clm μ ((r • ContinuousLinearMap.id ℂ G).restrictScalars ℝ) u

/-! ## Fields -/

abbrev Vec := X4 → CV
abbrev MatFn := X4 → CM

section

variable {G H : Type} [TopologicalSpace G] [TopologicalSpace H]

/-- Periodic continuous field. -/
structure FieldOK (u : X4 → G) : Prop where
  per : TPer u
  cont : Continuous u

/-- Translation by s: u(x-s). -/
def slide (s : X4) (u : X4 → G) : X4 → G := fun x => u (x - s)

def post (M : MatFn) (u : Vec) : Vec := fun x => M x (u x)

lemma post_add (M : MatFn) (u v : Vec) : post M (u+v) = post M u + post M v := by
  ext; simp [post]

namespace FieldOK

variable {u : X4 → G}

lemma const (g : G) : FieldOK (fun _ => g) :=
  ⟨fun _ _ => rfl, continuous_const⟩

lemma slide (h : FieldOK u) (s : X4) : FieldOK (slide s u) :=
  ⟨h.per.comp_add (-s), h.cont.comp (continuous_id'.sub continuous_const)⟩

lemma comp (h : FieldOK u) {l : G → H} (hl : Continuous l) : FieldOK (fun x => l (u x)) :=
  ⟨h.per.map _, hl.comp h.cont⟩

lemma prod (h : FieldOK u) {v : X4 → H} (g : FieldOK v) :
    FieldOK (fun x => (u x, v x)) :=
  ⟨by intro x n; dsimp; rw [h.per x n, g.per x n], h.cont.prodMk g.cont⟩

lemma zero [Zero G] : FieldOK (0 : X4 → G) := const _

lemma add [Add G] [ContinuousAdd G] (h : FieldOK u) {v : X4 → G} (g : FieldOK v) :
    FieldOK (u + v) :=
  (h.prod g).comp continuous_add

lemma sub [Sub G] [ContinuousSub G] (h : FieldOK u) {v : X4 → G} (g : FieldOK v) :
    FieldOK (u - v) :=
  (h.prod g).comp continuous_sub

lemma sum [AddCommMonoid G] [ContinuousAdd G] {ι : Type*} {s : Finset ι} {f : ι → X4 → G}
    (h : ∀ i ∈ s, FieldOK (f i)) : FieldOK (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ h g => add h g) zero h

lemma smul [SMul G H] [ContinuousSMul G H] (h : FieldOK u) {v : X4 → H} (g : FieldOK v) :
    FieldOK (fun x => u x • v x) :=
  (h.prod g).comp continuous_smul

lemma const_smul [SMul H G] [ContinuousSMul H G] (h : FieldOK u) (r : H) :
    FieldOK (r • u) :=
  (const r).smul h

lemma post {M : MatFn} (h : FieldOK M) {v : Vec} (g : FieldOK v) :
    FieldOK (post M v) :=
  (h.prod g).comp ((act.continuous.comp continuous_fst).clm_apply continuous_snd)

end FieldOK

end

lemma cont_act {X : Type*} [TopologicalSpace X] {f : X → CM} {g : X → CV}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x (g x) :=
  (act.continuous.comp hf).clm_apply hg

/-- Torus integral pairing (real part). -/
def tp : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => mint tvol (fun x => ⟪u x, v x⟫))
    (by intros; simp [inner_add_left, mint_add])
    (by intros; simp only [Pi.smul_apply, real_inner_smul_left]; exact mint_smul ..)
    (by intros; simp [inner_add_right, mint_add])
    (by intros; simp only [Pi.smul_apply, real_inner_smul_right]; exact mint_smul ..)

lemma tp_def (u v : Vec) : tp u v = mint tvol (fun x => ⟪u x, v x⟫) := rfl

lemma tp_eq {u v : Vec} (hu : Continuous u) (hv : Continuous v) :
    tp u v = ∫ x, ⟪u x, v x⟫ ∂tvol :=
  mint_eq (integrable_tvol (hu.inner hv))

lemma tp_congr {u v u' v' : Vec} (h : ∀ x, ⟪u x, v x⟫ = ⟪u' x, v' x⟫) :
    tp u v = tp u' v' :=
  mint_congr _ h

lemma tp_comm (u v : Vec) : tp u v = tp v u :=
  tp_congr fun _ => real_inner_comm ..

lemma tp_post (u v : Vec) (M : MatFn) :
    tp u (post M v) = tp (post (fun x => star (M x)) u) v :=
  tp_congr fun _ => (star_left ..).symm

lemma tp_rmul (u v : Vec) (f : X4 → ℝ) :
    tp u (fun x => f x • v x) = tp (fun x => f x • u x) v :=
  tp_congr fun _ => by rw [real_inner_smul_left, real_inner_smul_right]

attribute [irreducible] tp

lemma tp_slide {u v : Vec} (hu : FieldOK u) (hv : FieldOK v) (s : X4) :
    tp (slide s u) (slide s v) = tp u v := by
  rw [tp_eq (hu.slide s).cont (hv.slide s).cont, tp_eq hu.cont hv.cont]
  exact ((hu.prod hv).per.map (fun p => ⟪p.1, p.2⟫)).integral_comp_add (-s)

/-- Superposition of a family of fields parameterized by X4. -/
def pile [FiniteDimensional ℝ E] (F : X4 → X4 → E) : X4 → E :=
  fun x => mint volume (fun s => F s x)

/-- Conditions for Fubini in the pairing. -/
structure Ripe (f : X4 → X4 → E) : Prop where
  per (s) : TPer (f s)
  cont : Continuous (Function.uncurry f)
  dom : ∃ g : X4 → ℝ, Integrable g ∧ ∀ s x, ‖f s x‖ ≤ g s

omit [NormedSpace ℝ E] in
lemma FieldOK.bound {u : X4 → E} (h : FieldOK u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖u x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.per.exists_bound h.cont
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

namespace Ripe

section

omit [NormedSpace ℝ E] [NormedSpace ℝ F]

variable {f : X4 → X4 → E} (hf : Ripe f)
include hf

lemma ok (s) : FieldOK (f s) :=
  ⟨hf.per s, hf.cont.comp (continuous_const.prodMk continuous_id')⟩

lemma int (x) : Integrable (fun s => f s x) := by
  obtain ⟨_, i, h⟩ := hf.dom
  exact i.mono' (hf.cont.comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable
    (.of_forall fun _ => h _ _)

lemma int_prod : Integrable (Function.uncurry f) (volume.prod tvol) := by
  obtain ⟨_, i, h⟩ := hf.dom
  exact (i.comp_fst tvol).mono' hf.cont.aestronglyMeasurable (.of_forall fun _ => h _ _)

lemma mono {p : X4 → X4 → F} (hp : ∀ s, TPer (p s)) (hc : Continuous (Function.uncurry p))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ s x, ‖p s x‖ ≤ C * ‖f s x‖) :
    Ripe p := by
  obtain ⟨_, i, w⟩ := hf.dom
  exact ⟨hp, hc, _, i.const_mul C, fun _ _ => (h ..).trans (mul_le_mul_of_nonneg_left (w ..) hC)⟩

end

section

variable [FiniteDimensional ℝ E] {f : X4 → X4 → E} (hf : Ripe f)
include hf

lemma pile_eq (x) : pile f x = ∫ s, f s x :=
  mint_eq (hf.int x)

lemma pile_ok : FieldOK (pile f) := by
  obtain ⟨_, i, w⟩ := hf.dom
  refine ⟨fun x n => mint_congr _ (fun s => hf.per s x n), ?_⟩
  rw [show pile f = _ from funext hf.pile_eq]
  exact continuous_of_dominated (fun x => (hf.int x).1)
    (fun x => .of_forall fun s => w s x) i (.of_forall fun s => (hf.ok s).cont)

lemma swap :
    mint tvol (pile f) = ∫ s, mint tvol (f s) := by
  rw [mint_eq (integrable_tvol hf.pile_ok.cont)]
  simp_rw [hf.pile_eq, ← integral_integral_swap hf.int_prod,
    mint_eq (integrable_tvol (hf.ok _).cont)]

end

variable {f : X4 → Vec} (hf : Ripe f) {v : Vec} (hv : FieldOK v)
include hf hv

lemma pair : Ripe (fun s x => ⟪v x, f s x⟫) := by
  obtain ⟨_, h, w⟩ := hv.bound
  refine hf.mono (fun s => (hv.prod (hf.ok s)).per.map (fun p => ⟪p.1, p.2⟫))
    ((hv.cont.comp continuous_snd).inner hf.cont) h fun s x => ?_
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (w _) (norm_nonneg _))

lemma test :
    tp v (pile f) = ∫ s, tp v (f s) := by
  simp only [tp_def]
  rw [← (hf.pair hv).swap]
  exact mint_congr _ fun x => (mint_clm _ (innerSL ℝ (v x)) _).symm

end Ripe

/-! ## Quantization -/

/-- Left kernel indexed by displacement `s`, from x−s to x. -/
def kern (a : Code) (s : X4) : MatFn :=
  fun x => ift (fun ξ => a (x, ξ)) s

def shot (a : Code) (u : Vec) (s : X4) : Vec :=
  post (kern a s) (slide s u)

/-- Left quantization. -/
def paint (a : Code) : Vec →ₗ[ℂ] Vec where
  toFun u := pile (shot a u)
  map_add' u v := by
    ext
    simp only [pile, shot, post, slide, Pi.add_apply, CM.apply_add, mint_add]
  map_smul' c u := by
    ext
    simp only [pile, shot, post, slide, Pi.smul_apply, RingHom.id_apply, CM.apply_csmul, mint_csmul]

lemma paint_eq (a : Code) (u : Vec) : paint a u = pile (shot a u) := rfl

lemma paint_def (a : Code) (u : Vec) (x : X4) :
    paint a u x = mint volume (fun s => kern a s x (u (x-s))) := rfl

attribute [irreducible] paint

lemma ripe_shot {a : Code} (ha : Ripe (kern a)) {u : Vec} (hu : FieldOK u) :
    Ripe (shot a u) := by
  obtain ⟨_, h, w⟩ := hu.bound
  refine ha.mono (fun s => ((ha.ok s).post (hu.slide s)).per)
    (cont_act ha.cont (hu.cont.comp (continuous_snd.sub continuous_fst))) h (fun s x => ?_)
  exact ((kern a s x).lin.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (w _) (norm_nonneg _)).trans_eq (mul_comm ..))

def mode (ξ : X4) (v : CV) : Vec := fun x => plane ξ x • v

structure Slice (a : Code) (x : X4) : Prop where
  cd : ContDiff ℝ (8 : ℕ) (fun ξ => a (x, ξ))
  compact : HasCompactSupport (fun ξ => a (x, ξ))

namespace Slice

variable {a : Code} {x : X4} (ha : Slice a x)

include ha

lemma kern_int : Integrable (fun s => kern a s x) :=
  integrable_ift ha.cd ha.compact (by simp)

/-- General moment identity. -/
lemma moment (l : List Ix4) (hl : l.length ≤ 2) (ξ : X4) :
    mint volume (fun s => plane ξ (x-s) • freqMon (-I) l s • kern a s x)
      = plane ξ x • pds l (fun y => a (x, y)) ξ := by
  have hd : l.length + Fintype.card Ix4 < 8 := by simp; omega
  have e (s) : plane ξ (x-s) = plane ξ x * cis (-(ξ ⬝ᵥ s)) := by
    rw [sub_eq_add_neg, plane_add]
    simp [plane_eq, cis]
  simp_rw [e, mul_smul, mint_csmul]
  rw [← ft_freqMon_ift ha.cd ha.compact l hd]
  exact congrArg _ (mint_eq (integrable_ft_integrand (integrable_freqMon_ift ha.cd ha.compact l hd) ξ))

lemma moment0 (ξ : X4) :
    mint volume (fun s => plane ξ (x-s) • kern a s x)
      = plane ξ x • a (x, ξ) := by
  simpa using ha.moment [] (by simp) ξ

lemma moment1 (ξ : X4) (i : Ix4) :
    mint volume (fun s => (-s) i • plane ξ (x-s) • kern a s x)
      = (-I) • plane ξ x • dv i a (x, ξ) := by
  rw [show dv i a (x, ξ) = pds [i] (fun y => a (x, y)) ξ from rfl,
    ← ha.moment _ (by simp), ← mint_csmul]
  apply mint_congr; intro s
  rw [Pi.neg_apply, ← Complex.coe_smul]
  simp [freqMon_cons, smul_smul]
  rw [← neg_smul]; congr 1
  linear_combination -(plane ξ (x-s)) * (s i) * Complex.I_mul_I

lemma moment2 (ξ : X4) (i j : Ix4) :
    mint volume (fun s => (-s) i • (-s) j • plane ξ (x-s) • kern a s x)
      = -(plane ξ x • dv j (dv i a) (x, ξ)) := by
  rw [show dv j (dv i a) (x, ξ) = pds [j, i] (fun y => a (x, y)) ξ from rfl,
    ← ha.moment _ (by simp), ← neg_one_smul ℂ, ← mint_csmul]
  apply mint_congr; intro s
  rw [Pi.neg_apply, Pi.neg_apply, ← Complex.coe_smul, ← Complex.coe_smul (-_)]
  simp [freqMon_cons, smul_smul]
  rw [← neg_smul]; congr 1
  linear_combination (plane ξ (x-s)) * (s i) * (s j) * Complex.I_mul_I

omit ha in
lemma mint_apply (f : X4 → CM) (v : CV) :
    mint volume (fun s => (f s) v) = mint volume f v :=
  mint_clm _ (act.flip v) f

omit ha in
lemma mint_mul (f : X4 → CM) (M : CM) :
    mint volume (fun s => f s * M) = mint volume f * M :=
  mint_clm _ ((ContinuousLinearMap.mul ℝ CM).flip M) f

lemma paint_mode (ξ : X4) (v : CV) :
    paint a (mode ξ v) x = plane ξ x • a (x, ξ) v := by
  rw [paint_def, ← CM.csmul_apply, ← ha.moment0, ← mint_apply]
  simp only [mode, CM.apply_csmul, CM.csmul_apply]

lemma moment_approx (ξ : X4) (P : Op) (h : ∀ w, ContDiffAt ℝ 2 (P.c w) x) :
    mint volume (fun s =>
      (plane ξ (x-s) • kern a s x) * (P.approx x).sym (x-s, ξ))
      = plane ξ x • sharp a P.sym (x, ξ) := by
  simp only [P.approx_sym h, sub_sub_cancel_left,
    mul_add, Finset.mul_sum, mul_smul_comm, mint_add, mint_sum]
  rw [mint_smul]
  simp only [mint_sum]
  simp only [Finset.smul_sum, mint_sum, ← smul_mul_assoc, mint_mul, ha.moment0, ha.moment1, ha.moment2]
  rw [Finset.sum_comm]
  simp only [sharp, cap, oneTerm, twoTerm, smul_add, Finset.smul_sum, neg_div, neg_smul, smul_neg, neg_mul,
    smul_mul_assoc, add_assoc, smul_comm I (plane ξ x), smul_comm (1 / 2 : ℝ) (plane ξ x)]

lemma paint_approx (ξ : X4) (v : CV) (P : Op) (h : ∀ w, ContDiffAt ℝ 2 (P.c w) x) :
    paint a ((P.approx x).run (mode ξ v)) x = plane ξ x • sharp a P.sym (x, ξ) v := by
  rw [paint_def, ← CM.csmul_apply, ← ha.moment_approx _ P h, ← mint_apply]
  unfold mode
  simp only [Op.run_plane, CM.apply_csmul, CM.mul_apply, CM.csmul_apply]

end Slice

/-! ## Testing on finite plane sums -/

/-- Finite plane construction with frequencies in Ω. -/
inductive Built (Ω : Set X4) : Vec → Prop where
  | zero : Built Ω 0
  | mode {ξ} (h : ξ ∈ Ω) (v : CV) : Built Ω (mode ξ v)
  | add {u v} (h : Built Ω u) (g : Built Ω v) : Built Ω (u + v)

namespace Built

variable {Ω : Set X4} {u : Vec}

lemma mono (hu : Built Ω u) {Ω' : Set X4} (hs : Ω ⊆ Ω') : Built Ω' u := by
  induction hu with
  | zero => exact .zero
  | mode h => exact .mode (hs h) _
  | add _ _ h g => exact h.add g

lemma full (hu : Built Ω u) : Built univ u :=
  hu.mono (subset_univ Ω)

lemma sum {ι : Type*} {s : Finset ι} {u : ι → Vec} (h : ∀ i ∈ s, Built Ω (u i)) :
    Built Ω (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma cd (hu : Built Ω u) (n : ℕ∞ω) : ContDiff ℝ n u := by
  induction hu with
  | zero => exact contDiff_const
  | mode => exact (cd_plane _).smul contDiff_const
  | add _ _ h g => exact h.add g

end Built

/-- Symbol representation on finite plane sums. -/
structure Plays (P : Vec → Vec) (a : Code) : Prop where
  mode (ξ : X4) (v : CV) (x : X4) :
    P (mode ξ v) x = plane ξ x • a (x, ξ) v
  plus {u v} : Built univ u → Built univ v → P (u+v) = P u + P v

namespace Plays

variable {P Q : Vec → Vec} {a b : Code} {Ω : Set X4} {u : Vec}

lemma at_zero (h : Plays P a) : P 0 = 0 := by
  simpa using h.plus Built.zero Built.zero

lemma eq_at (h : Plays P a) (g : Plays Q b) (hu : Built Ω u) {x}
    (e : ∀ ξ ∈ Ω, a (x, ξ) = b (x, ξ)) :
    P u x = Q u x := by
  induction hu with
  | zero => rw [h.at_zero, g.at_zero]
  | mode hz => rw [h.mode, g.mode, e _ hz]
  | add v w hi gi =>
    rw [h.plus v.full w.full, g.plus v.full w.full, Pi.add_apply, Pi.add_apply, hi, gi]

lemma eq (h : Plays P a) (g : Plays Q b) (hu : Built Ω u)
    (e : ∀ x ξ, ξ ∈ Ω → a (x, ξ) = b (x, ξ)) :
    P u = Q u :=
  funext fun x => h.eq_at g hu (e x)

lemma add (h : Plays P a) (g : Plays Q b) :
    Plays (fun v => P v + Q v) (fun z => a z + b z) where
  mode := by intros; rw [Pi.add_apply, h.mode, g.mode, CM.add_apply, smul_add]
  plus u v := by rw [h.plus u v, g.plus u v, add_add_add_comm]

lemma sub (h : Plays P a) (g : Plays Q b) :
    Plays (fun v => P v - Q v) (fun z => a z - b z) where
  mode := by intros; rw [Pi.sub_apply, h.mode, g.mode, CM.sub_apply, smul_sub]
  plus u v := by rw [h.plus u v, g.plus u v]; abel

lemma id : Plays (fun u => u) 1 where
  mode := by intros; rfl
  plus _ _ := rfl

lemma zero : Plays (fun _ => 0) 0 where
  mode := by intros; simp
  plus _ _ := by simp

lemma post (h : Plays P a) (M : MatFn) :
    Plays (fun u => post M (P u)) (fun z => M z.1 * a z) where
  mode := by intros; simp only [Adj.post, h.mode, CM.mul_apply, CM.apply_csmul]
  plus u v := by rw [h.plus u v, post_add]

lemma cd (h : Plays P a) (hu : Built Ω u) {n : ℕ∞ω}
    (ha : ∀ ξ ∈ Ω, ContDiff ℝ n (fun x => a (x, ξ))) :
    ContDiff ℝ n (P u) := by
  induction hu with
  | zero => rw [h.at_zero]; exact contDiff_const
  | mode hz v =>
    rw [funext (h.mode _ v)]
    exact (cd_plane _).smul ((act.flip v).contDiff.comp (ha _ hz))
  | add p q ih jh => rw [h.plus p.full q.full]; exact ih.add jh

lemma run (L : Op) : Plays L.run L.sym where
  mode ξ v x := L.run_plane ξ x v
  plus p q := funext fun _ => L.run_add (p.cd 2).contDiffAt (q.cd 2).contDiffAt

lemma left (h : Plays P a) (ha : ∀ ξ, ContDiff ℝ 2 (fun x => a (x, ξ))) (L : Op) :
    Plays (fun u => L.run (P u)) (sharp L.sym a) where
  mode ξ v x := by
    rw [funext (h.mode _ _)]
    exact L.run_sharp (ha _).contDiffAt _
  plus p q := by
    rw [h.plus p q]
    exact funext fun _ => L.run_add (h.cd p (fun ξ _ => ha ξ)).contDiffAt
      (h.cd q (fun ξ _ => ha ξ)).contDiffAt

variable {m : X4 → CM}

lemma pure_mode (h : Plays P (fun z => m z.2)) (ξ : X4) (v : CV) :
    P (Adj.mode ξ v) = Adj.mode ξ (m ξ v) :=
  funext (h.mode ξ v)

lemma built (h : Plays P (fun z => m z.2)) (hu : Built Ω u)
    {Ω' : Set X4} (hs : ∀ ξ ∈ Ω, m ξ ≠ 0 → ξ ∈ Ω') :
    Built Ω' (P u) := by
  induction hu with
  | zero => rw [h.at_zero]; exact .zero
  | @mode ξ hξ v =>
    rw [h.pure_mode]
    by_cases h : m ξ = 0
    · convert (Built.zero (Ω := Ω')) using 1
      ext; simp [Adj.mode, h]
    · exact .mode (hs ξ hξ h) _
  | add p q ih jh => rw [h.plus p.full q.full]; exact ih.add jh

lemma preserve (h : Plays P (fun z => m z.2)) (hu : Built Ω u) :
    Built Ω (P u) :=
  h.built hu fun _ e _ => e

lemma mul (h : Plays P a) (g : Plays Q (fun z => m z.2)) :
    Plays (fun u => P (Q u)) (fun z => a z * m z.2) where
  mode := by intros; rw [g.pure_mode, h.mode, CM.mul_apply]
  plus u v := by rw [g.plus u v, h.plus (g.preserve u) (g.preserve v)]

end Plays

lemma plays_paint {a : Code} (ha : ∀ x, Slice a x) : Plays (paint a) a where
  mode ξ v x := (ha x).paint_mode ξ v
  plus _ _ := map_add ..

def second (a : Code) (L : Op) (u : Vec) : Vec :=
  fun x => paint a ((L.approx x).run u) x

lemma plays_second {a : Code} (ha : ∀ x, Slice a x) {L : Op}
    (hL : ∀ w, ContDiff ℝ 2 (L.c w)) :
    Plays (second a L) (sharp a L.sym) where
  mode ξ v x := (ha x).paint_approx ξ v L fun w => (hL w).contDiffAt
  plus p q := by
    ext x
    rw [Pi.add_apply, second, (Plays.run _).plus p q, map_add]; rfl

def rem (M : MatFn) (s x : X4) : CM :=
  M (x-s) - taylorTwo M x (-s)

def spill (a : Code) (M : MatFn) (u : Vec) : Vec :=
  pile fun s => post (fun x => kern a s x * rem M s x) (slide s u)

/-- Error in truncated composition from Taylor remainder. -/
lemma second_diff (a : Code) (L : Op) (u : Vec) :
    second a L u - paint a (L.run u) = ∑ w, spill a (L.c w) (pds w.l u) := by
  funext x
  rw [Pi.sub_apply, second, paint_def, paint_def, ← mint_sub]
  simp only [Op.run, Op.approx, sub_sub_cancel_left, CM.apply_neg, neg_sub_neg,
    CM.apply_sum, ← Finset.sum_sub_distrib, mint_sum]
  simp [spill, pile, post, rem, slide]

lemma sharp_one_left (q : Code) (z : Phase) : sharp (fun _ => 1) q z = q z := by
  have h (i) (v : CM) : dv i (fun _ => v) = fun _ => 0 := by
    funext z; simp [dv, pd]
  simp [sharp, cap, oneTerm, twoTerm, h]

lemma spill_zero (a : Code) (u : Vec) : spill a (fun _ => 0) u = 0 := by
  ext
  have h (i : Ix4) : pd i (fun _ => (0 : CM)) = fun _ => 0 := by
    ext; simp [pd]
  simp [spill, pile, post, rem, taylorTwo, h]

lemma plateau_error {a : Code} (ha : ∀ x, Slice a x) {Ω : Set X4}
    (hon : ∀ x ξ, ξ ∈ Ω → (fun y => a (x, y)) =ᶠ[𝓝 ξ] fun _ => 1)
    {M : MatFn} (hM : ContDiff ℝ 2 M) {u : Vec} (hu : Built Ω u) :
    paint a (post M u) - post M u = spill a M u := by
  let L : Op := ⟨fun w => w.elim (fun _ => M) (fun _ _ => 0)⟩
  have hl (w : Wd) : ContDiff ℝ 2 (L.c w) := by
    cases w; exact hM; exact contDiff_const
  have e := (plays_second ha hl).eq (Plays.run L) hu fun x ξ hξ => by
    rw [← sharp_one_left L.sym (x, ξ)]
    exact sharp_congr_v (hon x ξ hξ)
  have run : L.run u = -post M u := by
    ext
    simp [Op.run, Fintype.sum_sum_type, L, post, Wd.l]
  have s := second_diff a L u
  rw [e, run, map_neg, neg_sub_neg] at s
  rw [s, Fintype.sum_sum_type]
  simp [L, Wd.l, spill_zero]

/-! ## Kernel regularity -/

def FreqSupp (a : Code) (K : Set X4) :=
  ∀ x ξ, ξ ∉ K → a (x, ξ) = 0

structure Ready (n : ℕ) (a : Code) : Prop where
  per (ξ) : TPer (fun x => a (x, ξ))
  compact : ∃ K, IsCompact K ∧ FreqSupp a K
  cd : ContDiff ℝ n a

lemma FreqSupp.omit {a : Code} {K} (h : FreqSupp a K) (s x : X4) :
    kern a s x = ((2*Real.pi)^4)⁻¹ • ∫ ξ in K, cis (ξ ⬝ᵥ s) • a (x, ξ) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp [kern, ift]
  intro ξ e
  simp [h x ξ e]

lemma FreqSupp.dx {a : Code} {K} (h : FreqSupp a K) (i) :
    FreqSupp (dx i a) K := by
  intro x ξ e
  unfold Adj.dx
  simp only [h _ _ e]
  simp [pd]

namespace Ready
open SmoothBranching.Extensions

variable {n : ℕ} {a : Code}

lemma mono (h : Ready n a) {m} (l : m ≤ n) : Ready m a :=
  ⟨h.per, h.compact, h.cd.of_le (by exact_mod_cast l)⟩

lemma spatial (h : Ready n a) (ξ) :
    ContDiff ℝ n (fun x => a (x, ξ)) :=
  h.cd.comp (contDiff_id.prodMk contDiff_const)

lemma slice (h : Ready n a) (x) (l : 8 ≤ n := by decide) : Slice a x := by
  obtain ⟨_, hk, e⟩ := h.compact
  exact ⟨(h.mono l).cd.comp (contDiff_const.prodMk contDiff_id),
    HasCompactSupport.intro hk (e x)⟩

lemma plays (h : Ready n a) (l : 8 ≤ n := by decide) :
    Plays (paint a) a :=
  plays_paint fun x => h.slice x l

lemma cd_kern (h : Ready n a) : ContDiff ℝ n (Function.uncurry (kern a)) := by
  obtain ⟨K, hk, e⟩ := h.compact
  change ContDiff ℝ n (fun z : Phase => kern a z.1 z.2)
  simp only [e.omit]
  apply contDiff_const.smul
  refine contDiff_iff_contDiffAt.mpr fun x => contDiffAt_setIntegral_compact hk (fun _ _ => ?_)
    (by simp)
  apply ContDiff.contDiffAt
  apply ContDiff.fun_smul
  · have h : ContDiff ℝ n cis :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    exact h.comp (f := fun p : Phase × X4 => p.2 ⬝ᵥ p.1.1) (by unfold dotProduct; fun_prop)
  · exact h.cd.comp (contDiff_fst.snd.prodMk contDiff_snd)

lemma cd_kern_spatial (h : Ready n a) (s) : ContDiff ℝ n (kern a s) :=
  h.cd_kern.comp (f := fun x => (s, x)) (contDiff_const.prodMk contDiff_id)

lemma per_kern (h : Ready n a) (s) : TPer (kern a s) := by
  intro x n
  unfold kern
  simp only [show ∀ ξ, a (x+grid n, ξ) = a (x, ξ) from fun ξ => h.per ξ x n]

lemma d_x (h : Ready (n+1) a) (i) : Ready n (dx i a) := by
  obtain ⟨_, hk, e⟩ := h.compact
  refine ⟨fun ξ => (h.per ξ).pd i, ⟨_, hk, e.dx i⟩, ?_⟩
  have h1 : ContDiff ℝ n (fun z : Phase => fderiv ℝ (fun x => a (x, z.2)) z.1) :=
    (h.cd.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv contDiff_fst (by simp)
  exact h1.clm_apply contDiff_const

lemma pd_kern (h : Ready n a) (hn : 1 ≤ n) (s : X4) (i) :
    pd i (kern a s) = kern (dx i a) s := by
  obtain ⟨K, hk, e⟩ := h.compact
  let f := fun x ξ => cis (ξ ⬝ᵥ s) • a (x, ξ)
  have hd : ContDiff ℝ 1 (fun p : Phase => f p.1 p.2) := by
    simp only [f, dotProduct_comm _ s]
    apply ContDiff.fun_smul
    · exact (cd_plane s).comp contDiff_snd
    · exact h.cd.of_le (by exact_mod_cast hn)
  funext x
  rw [funext (e.omit s), (e.dx i).omit s x, pd_fun_const_smul,
    (hasFDerivAt_setIntegral_compact hk (fun _ _ => hd.contDiffAt)).pd,
    ContinuousLinearMap.integral_apply]
  · refine congrArg _ (integral_congr_ae (.of_forall fun ξ => ?_))
    exact pd_clm_comp (ContinuousLinearMap.lsmul ℝ ℂ (cis (ξ ⬝ᵥ s)))
      ((h.spatial ξ).contDiffAt.differentiableAt (by exact_mod_cast (by omega : n ≠ 0)))
  · have g : ContDiff ℝ 0 (fun y => fderiv ℝ (fun w => f w y) x) :=
      (hd.comp (contDiff_snd.prodMk contDiff_fst)).fderiv contDiff_const (by simp)
    exact g.continuous.continuousOn.integrableOn_compact hk

end Ready

/-! ## Real frequency multipliers -/

def diag (m : X4 → ℝ) (ξ : X4) : CM := m ξ • 1

def flag (m : X4 → ℝ) : Code := fun z => diag m z.2

abbrev filterOp (m : X4 → ℝ) := paint (flag m)

structure Nice (m : X4 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ m
  compact : HasCompactSupport m

namespace Nice

variable {m : X4 → ℝ} (hm : Nice m)
include hm

lemma ready (n : ℕ) : Ready n (flag m) := by
  refine ⟨fun _ _ _ => rfl, ⟨_, hm.compact, fun x ξ e => ?_⟩, ?_⟩
  · have : m ξ = 0 := by_contra fun h => e (subset_tsupport _ h)
    simp [flag, diag, this]
  · have hn : (n:ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤)
    exact ((hm.cd.of_le hn).comp contDiff_snd).fun_smul contDiff_const

lemma plays : Plays (filterOp m) (fun z => diag m z.2) :=
  (hm.ready 8).plays

lemma mode (ξ) (v) : filterOp m (Adj.mode ξ v) = m ξ • Adj.mode ξ v := by
  ext x
  rw [hm.plays.mode]
  simp [diag, Adj.mode, smul_comm (plane ξ x) (m ξ)]

lemma slide (a : X4) : Nice (slide a m) :=
  ⟨hm.cd.comp (contDiff_id.sub contDiff_const), hm.compact.comp_homeomorph (.addRight (-a))⟩

lemma ripe : Ripe (kern (flag m)) :=
  ⟨fun _ _ _ => rfl, (hm.ready 8).cd_kern.continuous,
    _, ((hm.ready 8).slice 0).kern_int.norm, fun _ _ => le_rfl⟩

lemma kern_eq (s x : X4) :
    kern (flag m) s x = ift (fun ξ => (m ξ : ℂ)) s • 1 := by
  let f := fun ξ => (m ξ : ℂ)
  have hi : Integrable f := Complex.ofRealCLM.integrable_comp
    (hm.cd.continuous.integrable_of_hasCompactSupport hm.compact)
  let L := (ContinuousLinearMap.lsmul ℂ ℂ).flip (1 : CM)
  change _ = L (ift f s)
  rw [← ift_clm L hi]
  simp [kern, flag, diag, L, f]

lemma kern_star (s x y : X4) :
    star (kern (flag m) s x) = kern (flag m) (-s) y := by
  rw [hm.kern_eq, hm.kern_eq, star_smul, star_one]
  simp [ift_eq_ft, ← ft_conj]

lemma shot_adj {u v : Vec} (hu : FieldOK u) (hv : FieldOK v) (s : X4) :
    tp u (shot (flag m) v s) = tp (shot (flag m) u (-s)) v := by
  rw [← tp_slide ((ripe_shot hm.ripe hu).ok (-s)) hv s]
  apply tp_congr
  intro x
  simp only [shot, post, Adj.slide, sub_neg_eq_add, sub_add_cancel]
  rw [← star_left, hm.kern_star s x (x-s)]

lemma adj {u v : Vec} (hu : FieldOK u) (hv : FieldOK v) :
    tp u (filterOp m v) = tp (filterOp m u) v := by
  unfold filterOp
  rw [tp_comm _ v, paint_eq, paint_eq,
    (ripe_shot hm.ripe hu).test hv, (ripe_shot hm.ripe hv).test hu]
  simp_rw [hm.shot_adj hu hv, tp_comm _ v]
  exact integral_neg_eq_self (fun s => tp v (shot (flag m) u s)) _

lemma ok {u : Vec} (hu : FieldOK u) : FieldOK (filterOp m u) := by
  rw [filterOp, paint_eq]
  exact (ripe_shot hm.ripe hu).pile_ok

end Nice

/-! ## Freezing identity for positivity

We freeze a compact-frequency symbol a(x, ξ) at each center η and use a smaller
squared frequency bump around η. Integrating the corresponding pairings on a finite
wave sum is also a weighted integral using symbols with frequency argument translated.
This can be checked mode by mode. -/

def fshift (a : Code) (η : X4) : Code :=
  fun z => a (z.1, z.2-η)

lemma Slice.fshift {a : Code} {x} (ha : Slice a x) (η) : Slice (fshift a η) x :=
  ⟨ha.cd.comp (contDiff_id.sub contDiff_const), ha.compact.comp_homeomorph (.addRight (-η))⟩

lemma kern_fshift (a : Code) (η s x : X4) :
    kern (fshift a η) s x = plane η s • kern a s x := by
  simpa only [kern, fshift, sub_eq_add_neg, plane_eq, cis, neg_dotProduct, neg_neg] using
    ift_comp_add (fun ξ => a (x, ξ)) (-η) s

def lens (a : Code) (m : X4 → ℝ) (v : Vec) (η : X4) : Vec :=
  post (fun x => a (x, η)) (filterOp (slide η m) (filterOp (slide η m) v))

lemma lens_mode {a : Code} (ha : ∀ x, Slice a x) {m} (hm : Nice m)
    (ξ : X4) (v : CV) (h : X4) :
    lens a m (mode ξ v) (ξ-h) = m h^2 • paint (fshift a h) (mode ξ v) := by
  rw [lens, (hm.slide _).mode, LinearMap.map_smul_of_tower, (hm.slide _).mode]
  funext x
  rw [Pi.smul_apply, ((ha x).fshift h).paint_mode]
  simp [fshift, post, mode, slide, sq, smul_smul]

lemma continuous_tp {F G : X4 → Vec}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G)) :
    Continuous fun s => tp (F s) (G s) := by
  have e (s) : tp (F s) (G s) = ∫ x, ⟪F s x, G s x⟫ ∂tvol :=
    tp_eq (hf.comp (continuous_const.prodMk continuous_id'))
      (hg.comp (continuous_const.prodMk continuous_id'))
  simp_rw [e]
  exact continuous_parametric_integral_of_continuous (hf.inner hg) isCompact_Icc

/-- Identity for averaging tests. -/
lemma freeze_eq {a : Code} (ha : ∀ x, Slice a x) (hc : Continuous a)
    {m} (hm : Nice m) {u : Vec} (hu : Continuous u) {Ω} {v} (hv : Built Ω v) :
    Integrable (fun η => tp u (lens a m v η)) ∧
    Integrable (fun h => m h^2 * tp u (paint (fshift a h) v)) ∧
    (∫ η, tp u (lens a m v η)) = ∫ h, m h^2 * tp u (paint (fshift a h) v) := by
  induction hv with
  | zero =>
    have g (η) : lens a m 0 η = 0 := by ext; simp [lens, post]
    simp [g]
  | add p q ip iq =>
    rename_i v w
    have g (η) : lens a m (v+w) η = lens a m v η + lens a m w η := by
      simp only [lens, map_add, post_add]
    simp only [g, map_add, mul_add]
    refine ⟨ip.1.add iq.1, ip.2.1.add iq.2.1, ?_⟩
    rw [integral_add ip.1 iq.1, integral_add ip.2.1 iq.2.1, ip.2.2, iq.2.2]
  | @mode ξ _ z =>
    let F := fun η => tp u (lens a m (mode ξ z) η)
    let G := fun h => m h^2 * tp u (paint (fshift a h) (mode ξ z))
    have e (h) : F (ξ-h) = G h := by
      simp [F, G, lens_mode ha hm]
    have i : Integrable G := by
      have mc : HasCompactSupport (fun x => m x^2) := by simp only [sq]; exact hm.compact.mul_right
      refine Continuous.integrable_of_hasCompactSupport
        ((hm.cd.continuous.pow _).mul (continuous_tp (hu.comp continuous_snd) ?_)) mc.mul_right
      have f (h x) : paint (fshift a h) (mode ξ z) x =
          plane ξ x • a (x, ξ-h) z :=
        ((ha x).fshift h).paint_mode ξ z
      unfold Function.uncurry
      simp_rw [f]
      exact ((cd_plane (n := 1) ξ).continuous.comp continuous_snd).smul
        (cont_act (hc.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst))) continuous_const)
    change Integrable F ∧ Integrable G ∧ (∫ η, F η) = ∫ h, G h
    have f : F = fun η => G (ξ-η) := by ext; rw [← e, sub_sub_cancel]
    rw [f, integral_sub_left_eq_self]
    exact ⟨i.comp_sub_left ξ, i, rfl⟩

/-! ## Pull by an integer cover -/

def cover (t : ℝ) (s x : X4) := t • x + s

def pull {G : Type} (t : ℝ) (s : X4) (f : X4 → G) := f ∘ cover t s

def Covering (t : ℝ) := 0 < t ∧ ∃ n : ℕ, t = n

variable {t : ℝ}

lemma cover_cont (t) (s) : Continuous (cover t s) :=
  by unfold cover; fun_prop

lemma pull_per {G : Type} {f : X4 → G} (hf : TPer f) (ht : Covering t) (s : X4) :
    TPer (pull t s f) := by
  intro x k
  obtain ⟨_, n, rfl⟩ := ht
  have e : (n:ℝ) • grid k = grid (n • k) := by
    ext i
    simp [grid]
  simp only [pull, cover, Function.comp_apply, smul_add, e]
  rw [add_right_comm, hf _ _]

lemma FieldOK.pull {G : Type} [TopologicalSpace G] {f : X4 → G}
    (hf : FieldOK f) (ht : Covering t) (s) : FieldOK (pull t s f) :=
  ⟨pull_per hf.per ht _, hf.cont.comp (cover_cont ..)⟩

lemma pull_integral [CompleteSpace E] {f : X4 → E} (hf : FieldOK f) (ht : Covering t) (s) :
    (∫ x, pull t s f x ∂tvol) = ∫ x, f x ∂tvol := by
  let g := pull t s f
  have h (y) : ∫ x, f (y + cover t s x) ∂tvol = ∫ x, g x ∂tvol := by
    rw [← (hf.pull ht s).per.integral_comp_add (t⁻¹ • y)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [pull, cover, smul_add, smul_inv_smul₀ ht.1.ne', add_comm, add_left_comm]
  have i : Integrable (fun p : X4 × X4 => f (p.2 + cover t s p.1)) (tvol.prod tvol) := by
    obtain ⟨C, b⟩ := hf.per.exists_bound hf.cont
    exact (integrable_const C).mono'
      (hf.cont.comp (continuous_snd.add ((cover_cont t s).comp continuous_fst))).aestronglyMeasurable
      (.of_forall fun _ => b _)
  have eq := (integral_integral_swap (f := fun x y => f (y + cover t s x)) i).symm
  simp_rw [h, hf.per.integral_comp_add] at eq
  simpa using eq

lemma shrink_integral (v : X4 → E) (ht : 0 < t) :
    (∫ s, t^4 • v (t • s)) = ∫ s, v s := by
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume v t (hR := ht.le)]
  simp [X4, smul_smul, ht.ne']

lemma paint_pull {u : Vec} (hu : FieldOK u) (ht : Covering t)
    {a b : Code} (ha : Ripe (kern a)) (hb : Ripe (kern b)) {s x}
    (he : ∀ ξ, a (x, t • ξ) = b (cover t s x, ξ)) :
    paint a (pull t s u) x = paint b u (cover t s x) := by
  rw [paint_eq, paint_eq, (ripe_shot ha (hu.pull ht s)).pile_eq, (ripe_shot hb hu).pile_eq]
  rw [← shrink_integral (fun y => shot b u y (cover t s x)) ht.1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have K := ift_comp_smul (fun ξ => a (x, ξ)) ht.1 (t • y)
  simp only [he, Fintype.card_fin, inv_smul_smul₀ ht.1.ne'] at K
  have g : kern a y x = t^4 • kern b (t • y) (cover t s x) := by
    unfold kern; rw [K, smul_inv_smul₀ (pow_ne_zero _ ht.1.ne')]
  simp [shot, post, slide, pull, g, show cover t s (x-y) = cover t s x - t • y by
    unfold cover; rw [smul_sub]; abel]

attribute [irreducible] kern

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj
