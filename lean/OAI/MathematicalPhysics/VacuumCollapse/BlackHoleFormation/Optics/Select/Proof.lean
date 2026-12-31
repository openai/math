module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrHorizonSecant
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriQuadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge.Quad
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriCylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl.PulseRocketJetOpenAPI
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select.Inner

/-!
# Optical selection: endgame

We work at the outer level. Near the template we'll have all catalog
conditions: a window with rank, allowing generic tuning for birth;
and a steerable contact, from analysis of the renormalized gap.
This lets us invoke inner selection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Linear response at the template
-/

section
namespace Optics.Select

open ContinuousLinearMap

section Mixed

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {f : E × Q → ℝ} {a : E} {q : Q}

private def Dq (f : E × Q → ℝ) (z : E × Q) :=
  fderiv ℝ (fun x => f (z.1, x)) z.2

private lemma mixed (h : ContDiffAt ℝ 2 f (a, q)) :
    DifferentiableAt ℝ (Dq f) (a, q) ∧
    ∀ u : E, fderiv ℝ (Dq f) (a, q) (u, 0) =
      fderiv ℝ (fun x => fderiv ℝ f (a, x) (u, 0)) q := by
  let L := (compL ℝ Q (E × Q) ℝ).flip (inr ℝ E Q)
  have df := ((h.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)).hasFDerivAt
  have eq : Dq f =ᶠ[𝓝 (a, q)] L ∘ fderiv ℝ f :=
    (h.eventually (by decide)).mono fun _ hz => fderiv_slice2 (hz.differentiableAt (by decide))
  have dq := (L.hasFDerivAt.comp _ df).congr_of_eventuallyEq eq
  refine ⟨dq.differentiableAt, fun u => ?_⟩
  let V := apply ℝ ℝ ((u, 0) : E × Q)
  have dv := V.hasFDerivAt.comp q (df.comp (f := fun x => (a, x)) q
    (hasFDerivAt_prodMk_right a q))
  calc
    _ = V.comp ((fderiv ℝ (fderiv ℝ f) (a, q)).comp (inr ℝ E Q)) := by
      rw [dq.fderiv]
      exact ContinuousLinearMap.ext fun v => (h.isSymmSndFDerivAt (by simp)).eq (u, 0) (0, v)
    _ = _ := dv.fderiv.symm

/-- If at the waveform the variations control the value and angular
derivative, they control the peak value and angle. -/
private lemma peak_surj {c : E → Q}
    (h : ContDiffAt ℝ 2 f (a, c a))
    (surj : ∀ v, ∃ u, (fderiv ℝ f (a, c a) (u, 0), fderiv ℝ (Dq f) (a, c a) (u, 0)) = v)
    (inj : Function.Injective (fderiv ℝ (fun x => Dq f (a, x)) (c a)))
    (d : DifferentiableAt ℝ c a)
    (zero : ∀ᶠ p in 𝓝 a, Dq f (p, c p) = 0) :
    Function.Surjective (fderiv ℝ (fun p => (f (p, c p), c p)) a) := by
  have dg := (mixed h).1
  rw [fderiv_slice2 dg] at inj
  let F := fderiv ℝ f (a, c a)
  let G := fderiv ℝ (Dq f) (a, c a)
  let C := fderiv ℝ c a
  have lift := (hasFDerivAt_id (𝕜 := ℝ) a).prodMk d.hasFDerivAt
  have dz := (dg.hasFDerivAt.comp (g := Dq f) a lift).unique
    ((hasFDerivAt_const _ _).congr_of_eventuallyEq zero)
  have de := (((h.differentiableAt (by decide)).hasFDerivAt.comp (g := f) a lift).prodMk d.hasFDerivAt).fderiv
  rintro ⟨b, x⟩
  obtain ⟨u, hu⟩ := surj (b - F (0, x), - G (0, x))
  have z : G (u, C u) = 0 := DFunLike.congr_fun dz u
  obtain ⟨hf : F (u, 0) = _, hg : G (u, 0) = _⟩ := Prod.mk.inj hu
  have eq : (u, C u) = (u, (0 : Q)) + (0, C u) := by simp
  rw [eq, map_add, hg] at z
  have cx : C u = x := inj ((neg_add_eq_zero.mp z).symm)
  refine ⟨u, (DFunLike.congr_fun de u).trans (Prod.ext ?_ cx)⟩
  change F (u, C u) = b
  rw [eq, map_add, hf, cx, sub_add_cancel]

end Mixed

section Template

variable {N : ℕ}

private def shape (t : Template N) (s : Bool) (z : V N × V 2) :=
  -t.h ((0, z.1), sph.param s z.2)

variable {t : Template N}

private lemma shape_cd (h : t.Valid) (s : Bool) (q : V 2) :
    ContDiffAt ℝ 2 (shape t s) (0, q) :=
  ((h.h_cd _ ⟨box_origin, layer_mem (rad_eq_one.mpr (sph.param_unit s q))⟩).of_le
    (by decide : (2 : ℕ∞ω) ≤ 8)).neg.comp (0, q)
    ((contDiff_const.prodMk contDiff_fst).prodMk ((sph.contDiff_param s 2).comp contDiff_snd)).contDiffAt

private lemma var_eq (h : t.Valid) (s : Bool) (x : V 2) (v : V N) :
    fderiv ℝ (shape t s) (0, x) (v, 0) =
      -(fderiv ℝ (fun u => t.h ((0, u), sph.param s x)) 0 v) := by
  refine (DFunLike.congr_fun (fderiv_slice1 ((shape_cd h s x).differentiableAt (by decide))) v).symm.trans ?_
  change fderiv ℝ (fun u => -(t.h ((0, u), sph.param s x))) 0 v = _
  rw [fderiv_fun_neg]; rfl

/-- Surjectivity of the mixed Hessian block: swap angular and parameter derivatives,
then use first-jet control. -/
private lemma shape_surj (h : t.Valid) (s : Bool) (q : V 2) (v : ℝ × (V 2 →L[ℝ] ℝ)) :
    ∃ u, (fderiv ℝ (shape t s) (0, q) (u, 0),
      fderiv ℝ (Dq (shape t s)) (0, q) (u, 0)) = v := by
  obtain ⟨r, ℓ⟩ := v
  obtain ⟨u, jet⟩ := h.jets.single s q (fun x => -(ℓ x + (r - ℓ q)))
    ((ℓ.contDiff.contDiffAt.add contDiffAt_const).neg)
  unfold JetControl.view at jet
  dsimp only at jet
  refine ⟨u, Prod.ext ?_ ?_⟩ <;> dsimp only
  · rw [var_eq h, jet.value, neg_neg, add_sub_cancel]
  · rw [(mixed (shape_cd h s q)).2]
    simp_rw [var_eq h, fderiv_fun_neg]
    rw [jet.fderiv_eq (by decide), fderiv_fun_neg, neg_neg, fderiv_add_const,
      ℓ.hasFDerivAt.fderiv]

end Template

/-!
### Openness for surjective derivatives

A version allowing postcomposition at the approximants by arbitrary differentiable
rescalings.
-/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} {l : Filter ι}

private lemma persistent_surj {f : ι → E → F} {g : ι → F → F} {h : E → F} {p : E}
    (t : TendsCAt 1 l (fun i => g i ∘ f i) h p)
    (onto : Function.Surjective (fderiv ℝ h p)) :
    ∀ᶠ z in l ×ˢ 𝓝 p,
      DifferentiableAt ℝ (f z.1) z.2 → DifferentiableAt ℝ (g z.1) (f z.1 z.2) →
        Function.Surjective (fderiv ℝ (f z.1) z.2) := by
  obtain ⟨R, eq⟩ := (fderiv ℝ h p).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  let L := R.toContinuousLinearMap
  let A := (compL ℝ F E F).flip L
  have tv := A.continuous.continuousAt.tendsto.comp (t.tendsto_fderiv le_rfl)
  have inv : (A (fderiv ℝ h p)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ F, ContinuousLinearMap.ext fun x => LinearMap.congr_fun eq.symm x⟩
  filter_upwards [tv.eventually (ContinuousLinearEquiv.isOpen.mem_nhds inv)]
    with z (v : (A (fderiv ℝ _ _)).IsInvertible) df dg
  rw [fderiv_comp _ dg df] at v
  have inj : Function.Injective ((fderiv ℝ (f z.1) z.2).comp L).toLinearMap := fun _ _ h =>
    v.injective (congrArg (fderiv ℝ (g z.1) _) h)
  exact Function.Surjective.of_comp (g := L) (LinearMap.injective_iff_surjective.mp inj)

end
end Optics.Select
end

/-!
## Outer selection

Fix a house and a valid template. Consider refinement by prototypes at shrinking
tolerance.
-/

section
namespace Optics.Select

open Kerr

structure Setup (N : ℕ) where
  h : House
  t : Template N
  valid : t.Valid

namespace Setup

variable {N : ℕ} (s : Setup N)

structure Index where
  ε : ℝ
  P : Prototype N
  approx : P.Approximates s.h.k s.t ε

def finer : Filter s.Index := comap Index.ε (𝓝 0)
def joint := s.finer ×ˢ 𝓝 (0 : V N)

def d (i : s.Index) := back s.h i.P
def tape (i : s.Index) := hero s.h i.P

lemma zero : Tendsto Index.ε s.finer (𝓝 0) := tendsto_comap

lemma scale : Tendsto (fun i => i.P.τ) s.finer (𝓝 0) :=
  squeeze_zero (fun i => i.approx.τ_pos.le) (fun i => i.approx.τ_le) s.zero

lemma tiny : Tendsto (fun i => i.ε * i.P.τ) s.finer (𝓝 0) := by
  simpa only [zero_mul] using s.zero.mul s.scale

lemma param : Tendsto (fun i => i.P.p) s.finer (𝓝 0) :=
  squeeze_zero_norm (fun i => (le_add_of_nonneg_right i.approx.η_pos.le).trans i.approx.tiny)
    s.tiny

lemma size (i : s.Index) : i.P.η ≤ i.ε * i.P.τ :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans i.approx.tiny

lemma error : Tendsto (fun i => i.P.η) s.finer (𝓝 0) :=
  squeeze_zero (fun i => i.approx.η_pos.le) s.size s.tiny

lemma ready : ∀ᶠ i in s.finer, s.h.Ready i.P.p i.P.η := by
  have pos := s.h.δ_pos
  filter_upwards [s.zero.eventually (ge_mem_nhds pos), s.error.eventually (ge_mem_nhds pos),
    s.param.norm.eventually (ge_mem_nhds (by simpa only [norm_zero] using pos))]
    with i small e p
  exact ⟨p, i.approx.η_pos, e,
    i.approx.aligned.trans (mul_le_mul_of_nonneg_right small (rad_nonneg _))⟩

lemma delivered : ∀ᶠ i in s.finer,
    Delivered s.h.OK s.h.C i.P.p i.P.η i.P.g (s.d i) :=
  s.ready.mono fun i r => s.h.deliver r i.approx.input

lemma ok : ∀ᶠ i in s.finer, s.h.OK (s.d i) := s.delivered.mono fun _ v => v.success

lemma schwarz : Approaches s.finer s.d schwarzCyl (fun _ => 1/2) :=
  s.h.schwarz s.ok
    (s.param.congr' (s.delivered.mono fun _ v => v.param.symm))
    ((zero_times s.h.C s.error).congr' (s.delivered.mono fun _ v => v.scale.symm))

/-! ### Edge estimates -/

def round (z : Panel N) := s.t.f0 z.1.1
def wave (i : s.Index) := i.P.profile s.t i.P.τ

lemma decomp (i : s.Index) (z) : i.P.f z = s.round z + i.P.τ * s.wave i z := by
  rw [wave, Patterns.profile, mul_div_cancel₀ _ i.approx.τ_pos.ne', round, add_sub_cancel]

lemma round_cd {z} (hz : z ∈ panel N) : ContDiffAt ℝ 8 s.round z :=
  (s.valid.f0_cd _ hz.1.1).comp z contDiff_fst.fst.contDiffAt

lemma wave_cd (i : s.Index) {z} (hz : z ∈ panel N) : ContDiffAt ℝ 8 (s.wave i) z :=
  ((i.approx.reg.f_cd _ hz).sub (s.round_cd hz)).div_const _

lemma wave_tends {z} (hz : panel N ∈ 𝓝 z) : TendsCAt 8 s.finer s.wave s.t.h z :=
  JSmall.tends_sub (s.valid.h_cd _ (mem_of_mem_nhds hz)).tendsCAt hz s.zero
    (.of_forall fun i _ hx =>
      ⟨(s.wave_cd i hx).sub (s.valid.h_cd _ hx), i.approx.shape.f_est _ hx⟩)

lemma edge : PanelTends 6 s.finer (fun i => i.P.f) s.round 0 := by
  intro b hb n hn
  have hz := panel_nhds (N := N) hb (disk_zero zero_lt_one) hn
  have t := (s.round_cd (mem_of_mem_nhds hz)).tendsCAt.add
    ((tendsCAt_const s.scale).mul (s.wave_tends hz))
  simp only [zero_mul, add_zero] at t
  exact (t.of_le (by decide : (6 : ℕ∞ω) ≤ 8)).congr
    (.of_forall fun _ => (s.decomp _ _).symm) .rfl

lemma addr : PanelTends 1 s.finer (fun i => i.P.A) (fun z => dir z.2) 0 := by
  intro b hb n hn
  have hz := panel_nhds (N := N) hb (disk_zero zero_lt_one) hn
  have cd (x) (hx : x ∈ panel N) : ContDiffAt ℝ 1 (fun z => dir z.2) x :=
    (contDiffAt_dir (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.2.1))).comp x
      contDiff_snd.contDiffAt
  exact JSmall.tends_sub (cd _ (mem_of_mem_nhds hz)).tendsCAt hz s.zero
    (.of_forall fun i _ hx =>
      ⟨(i.approx.reg.A_cd _ hx).sub (cd _ hx), i.approx.shape.A_est _ hx⟩)

end Setup
end Optics.Select
end

/-!
## Choosing a fixed window for rank

Template steering variations give high-order jet control. Comparing through
the normalized profile, we get control on some fixed neighborhood even for
the prototypes.
-/

section
namespace Optics.Select.Setup

open JetControl

variable {N : ℕ} (s : Setup N)

private lemma param_var {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : (ℝ × E) × X → ℝ} {b p x}
    (d : DifferentiableAt ℝ F ((b, p), x)) (v : E) :
    fderiv ℝ F ((b, p), x) ((0, v), 0) =
      fderiv ℝ (fun u => F ((b, u), x)) p v := by
  have f := (hasFDerivAt_prodMk_right (𝕜 := ℝ) b p).prodMk (hasFDerivAt_const x p)
  exact congrArg (fun L : E →L[ℝ] ℝ => L v)
    (d.hasFDerivAt.comp (f := fun u => ((b, u), x)) p f).fderiv.symm

private def variation (F : (ℝ × V N) × V 3 → ℝ)
    (w : ℝ × V N) (v : V N) (n : V 3) :=
  fderiv ℝ F (w, n) ((0, v), 0)

private lemma rescale (i : s.Index) {w n} (hz : (w, n) ∈ panel N) (v : V N) :
    variation (s.wave i) w v n = variation i.P.f w (i.P.τ⁻¹ • v) n := by
  obtain ⟨b, p⟩ := w
  have ds := (s.wave_cd i hz).differentiableAt (by decide)
  have df := (i.approx.reg.f_cd _ hz).differentiableAt (by decide)
  have eq : (fun u => s.wave i ((b, u), n)) =
      i.P.τ⁻¹ • (fun u => i.P.f ((b, u), n) - s.t.f0 b) := by
    funext u
    exact div_eq_inv_mul ..
  rw [variation, variation, param_var ds, param_var df, eq, fderiv_const_smul_field,
    Pi.smul_apply, fderiv_sub_const, map_smul]
  rfl

private lemma var_tends (v : V N) :
    TendsCOn 7 (s.finer ×ˢ 𝓝 (0, 0))
      (fun z => variation z.1.P.f z.2 (z.1.P.τ⁻¹ • v))
      (fun n => fderiv ℝ (fun u => s.t.h ((0, u), n)) 0 v) shell := by
  intro n hn
  have panel0 : panel N ∈ 𝓝 ((0, 0), n) :=
    panel_nhds (Ioo_subset_Icc_self center_mem) (disk_zero zero_lt_one) hn
  have tv : TendsCAt 7 (s.finer ×ˢ 𝓝 (0, 0))
      (fun z => variation (s.wave z.1) z.2 v)
      (variation s.t.h (0, 0) v) n :=
    ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
      ((((s.wave_tends panel0).reindex tendsto_fst).fderiv_right le_rfl).clm_apply tendsCAt_fixed)
  refine tv.congr ?_ ?_
  · exact (((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually panel0).mono
      fun _ hz => s.rescale _ hz v
  · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually panel0] with x hx
    exact param_var ((s.valid.h_cd _ hx).differentiableAt (by decide)) v

lemma window [JetOpenAPI] : ∃ w : Window, ∀ᶠ i in s.finer, Rank i.P w.a := by
  have high : ∀ᶠ z in s.finer ×ˢ 𝓝 (0, 0), OnSphere 7 3 (variation z.1.P.f z.2) := by
    refine JetOpenAPI.attainable s.valid.jets (.of_forall fun i n _ => ?_)
      (fun v => ⟨_, s.var_tends v⟩)
    constructor
    · intro x y
      simp only [variation, ← map_add, Prod.mk_add_mk, add_zero]
    · intro a x
      simp only [variation, ← map_smul, Prod.smul_mk, smul_zero]
  obtain ⟨I, hi, U, hu, rank⟩ := mem_prod_iff.mp high
  obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨a, ap, lt⟩ := exists_between (lt_min pos (by norm_num : (0 : ℝ) < 0.1))
  obtain ⟨ra, tiny⟩ := lt_min_iff.mp lt
  refine ⟨⟨a, ap, tiny⟩, ?_⟩
  filter_upwards [hi] with i hi b hb p hp
  have mem : (b, p) ∈ U := by
    apply sub
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt ((abs_lt.mpr hb).trans ra) (lt_trans hp ra)
  have v := rank (a := (i, b, p)) ⟨hi, mem⟩
  exact ⟨fun _ _ => (v.single _ _).lower (by decide), v.paired⟩

end Optics.Select.Setup
end

/-!
## Outer gap and contact

Write the gap as a round term (baseline minus round radius) plus `τ` times
a profile. At that scale even horizon variation is negligible.
-/

section
namespace Optics.Select.Setup

variable {N : ℕ} (s : Setup N)

def arc (i : s.Index) (p : V N) := (s.tape i p).arc

/-- Base arc for the limit (independent of steering). -/
def base : Arc where
  gap b _ := 1/2 - s.t.f0 b
  addr _ n := dir n

lemma touch (n) : s.base.gap 0 n = 0 := sub_eq_zero.mpr s.valid.center.symm

lemma descending : s.base.Descending where
  cd z hz := contDiffAt_const.sub
    (((s.valid.f0_cd _ (spanB_inner hz.1)).of_le (by decide)).comp z contDiff_fst.contDiffAt)
  pos z hz := by
    have d := ((s.valid.f0_cd _ (spanB_inner hz.1)).differentiableAt (by decide)).hasFDerivAt
    change 0 < -(fderiv ℝ (fun z : ℝ × V 3 => 1/2 - s.t.f0 z.1) z (1, 0))
    rw [fderiv_const_sub, neg_apply, neg_neg]
    have dv := (d.comp z (hasFDerivAt_fst ..)).fderiv
    rw [show (fun z => s.t.f0 z.1) = s.t.f0 ∘ Prod.fst from rfl, dv]
    exact s.valid.inward _ (spanB_inner hz.1)

lemma mild : s.base.Mild := by
  refine ⟨0, by norm_num, fun z hz w hw => ?_⟩
  simp only [base, dir_eq hz.2, dir_eq hw.2, sub_self, dist_self, zero_mul, le_refl]

private lemma shell_ne {n} (hn : n ∈ shell) : n ≠ 0 :=
  rad_pos_iff.mp (by rw [show rad n = 1 from hn]; exact zero_lt_one)

lemma gaps :
    PanelTends 1 s.finer (fun i => Arc.gapField (s.arc i)) (Arc.gapField (fun _ => s.base)) 0 := by
  intro b hb n hn
  exact ((tendsCAt_snd.post (contDiffAt_dir (shell_ne hn))).andThen
    ((s.schwarz.horizon (dir n)).of_le (by decide : (1 : ℕ∞ω) ≤ 2))).sub
    ((s.edge b hb n hn).of_le (by decide))

/-- Horizon perturbation about its baseline, at the profile scale. -/
def fringe (i : s.Index) :=
  i.P.τ⁻¹ • (fun n => level (s.d i) n - baseline (s.d i))

def profile (i : s.Index) (z : Panel N) :=
  s.fringe i (dir z.2) - s.wave i z

lemma fringe_tends (n) : TendsCAt 2 s.finer s.fringe (fun _ => 0) n := by
  refine JSmall.tends (k := 2) univ_mem (zero_times (s.h.H * s.h.C) s.zero) ?_
  filter_upwards [s.delivered] with i v x _
  refine JSmall.div ((s.h.level_bound v.success x).mono ?_) i.approx.τ_pos
  rw [v.scale, mul_assoc (_ * _) _ i.P.τ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s.size i) s.h.Cp.le) s.h.Hp.le

lemma fine : Arc.Fine s.finer s.profile (-s.t.h) 0 := by
  apply Arc.Fine.of_two
  intro b hb n hn
  have w := s.wave_tends (panel_nhds hb (disk_zero zero_lt_one) hn)
  have t := ((tendsCAt_snd.post (contDiffAt_dir (shell_ne hn))).andThen (s.fringe_tends (dir n))).sub
    (w.of_le (by decide))
  simp only [zero_sub] at t
  exact t

lemma link (i) (p b n) :
    (s.arc i p).gap b n =
      i.P.τ * s.profile i ((b, p), n) + (baseline (s.d i) - s.t.f0 b) := by
  change level (s.d i) (dir n) - i.P.f ((b, p), n) = _
  rw [s.decomp, round, profile, fringe, Pi.smul_apply, smul_eq_mul,
    mul_sub, mul_inv_cancel_left₀ i.approx.τ_pos.ne']
  abel

/-- Limit behavior of prototype contact, still with all steering parameters.
`q` is the limiting angle response in a suitable chart. It tracks a critical
point in the template; so variations give independent control of angle
and value. -/
structure Reply (side : Bool) (q : V N → V 2) : Prop where
  good : ∀ᶠ z in s.joint, (s.arc z.1 z.2).Good
  center : sph.param side (q 0) = s.t.n0
  surj : Function.Surjective (fderiv ℝ (fun p => (shape s.t side (p, q p), q p)) 0)
  stop : TendsCAt 1 s.finer (fun i p => (s.arc i p).stop) (fun p => (0, sph.param side (q p))) 0

lemma reply : ∃ side q, s.Reply side q := by
  have max : IsMaxOn (s.base.gap 0) shell s.t.n0 := isMaxOn_iff.mpr fun _ _ => le_rfl
  obtain ⟨good, side, r, e, center, inj, cd, zero, stop⟩ := Arc.response s.gaps s.fine
    (.of_forall fun i p b => ⟨i.P.τ, i.approx.τ_pos, _, funext (s.link i p b)⟩)
    s.descending center_mem s.valid.peak max (s.touch _)
  have anti : StrictAntiOn (fun b => s.base.gap b s.t.n0) spanB :=
    fun _ b _ c lt => s.descending.anti b c lt s.valid.peak.unit
  have mem : ∀ᶠ p in 𝓝 0, (r p).1 ∈ spanB :=
    cd.continuousAt.fst.eventually (show spanB ∈ 𝓝 (r 0).1 by
      rw [e]; exact Icc_mem_nhds center_mem.1 center_mem.2)
  have eq : ∀ᶠ p in 𝓝 0, (r p).1 = 0 := by
    filter_upwards [mem, zero] with p m z
    exact anti.injOn m (Ioo_subset_Icc_self center_mem)
      ((congrArg Prod.fst z).trans (s.touch _).symm)
  refine ⟨side, fun p => (r p).2, good, center, ?_, stop.congr (.of_forall fun _ => rfl)
    (eq.mono fun _ v => Prod.ext v rfl)⟩
  refine peak_surj (shape_cd s.valid side _) (shape_surj s.valid side _) inj
    (cd.snd.differentiableAt one_ne_zero) ?_
  filter_upwards [zero, eq] with p z v
  have h : Arc.chartGrad (-s.t.h) side (r p).1 p (r p).2 = 0 := congrArg Prod.snd z
  rw [v] at h
  exact h

end Optics.Select.Setup
end

/-!
## Shot success

We use the reply to get surjective steering on prototypes. Combine with
the seed argument to get all shot conditions for the catalog.
-/

section
namespace Optics.Select.Setup

open Kerr

variable {N : ℕ} (s : Setup N)

def zoom (i : s.Index) (z : ℝ × V 2) :=
  ((s.t.f0 z.1 - baseline (s.d i)) / i.P.τ, z.2)

lemma zoom_diff (i : s.Index) {z} (hz : z.1 ∈ spanB) : DifferentiableAt ℝ (s.zoom i) z := by
  refine ContDiffAt.differentiableAt (n := 8) ?_ (by decide)
  exact (((s.valid.f0_cd _ (spanB_inner hz)).comp z contDiff_fst.contDiffAt).sub
    contDiffAt_const |>.div_const _).prodMk contDiff_snd.contDiffAt

namespace Reply

variable {s} {side : Bool} {q : V N → V 2} (r : s.Reply side q)
include r

lemma path : TendsCAt 1 s.finer
    (fun i p => (((s.arc i p).C, p), (s.arc i p).point))
    (fun p => ((0, p), sph.param side (q p))) 0 :=
  (r.stop.fst.prodMk tendsCAt_id).prodMk r.stop.snd

lemma mark : TendsCAt 1 s.finer (fun i p => (s.arc i p).mark) (fun p => sph.param side (q p)) 0 :=
  (r.path.andThen (s.addr 0 (Ioo_subset_Icc_self center_mem) _ (Peak.param_unit ..))).congr
    (.of_forall fun _ => rfl) (.of_forall fun _ => dir_eq (Peak.param_unit ..))

lemma target : TendsCAt 1 s.finer (fun i p => aim (s.tape i p) side) (fun p => (0, q p)) 0 := by
  have ne : sph.denom side (sph.param side (q 0)) ≠ 0 := by
    rw [sph.denom_param]; exact (sph.factor_pos _).ne'
  exact r.stop.fst.prodMk ((r.mark.post (sph.contDiffAt_proj side 1 ne)).congr
    (.of_forall fun _ => rfl) (.of_forall fun _ => sph.proj_param ..))

/-- View the threshold through a rescaled function. Because this is
exactly the profile evaluation at contact, we have smooth convergence. -/
lemma zoomed : TendsCAt 1 s.finer (fun i p => s.zoom i (aim (s.tape i p) side))
    (fun p => (shape s.t side (p, q p), q p)) 0 := by
  have value := r.path.andThen (s.fine.value 0 (Ioo_subset_Icc_self center_mem) _
    (Peak.param_unit ..))
  refine (value.prodMk r.target.snd).congr ?_ .rfl
  refine r.good.mono ?_
  rintro ⟨i, p⟩ g
  have touch := g.touch
  rw [s.link, add_comm, add_eq_zero_iff_neg_eq, neg_sub] at touch
  exact Prod.ext ((eq_div_iff i.approx.τ_pos.ne').mpr ((mul_comm ..).trans touch.symm)) rfl

/-- Though the limiting contact threshold doesn't move with `p`,
zooming shows surjectivity on refined prototypes. -/
lemma steering : ∀ᶠ z in s.joint,
    Function.Surjective (fderiv ℝ (fun p => aim (s.tape z.1 p) side) z.2) := by
  have v := persistent_surj (g := s.zoom) r.zoomed r.surj
  filter_upwards [v, r.target.eventually_differentiableAt le_rfl, r.good] with z v d g
  exact v d (s.zoom_diff _ g.span)

lemma tapes : ∀ᶠ z in s.joint, Tape.Good s.h (s.tape z.1 z.2) := by
  have rad : ∀ᶠ z in s.joint, ∀ w ∈ Arc.band, (s.tape z.1 z.2).f w ∈ Ioo 0.49 wallX :=
    Arc.compact.eventually_all fun w hw =>
      (s.edge.slice w hw).tendsto.eventually
        (isOpen_Ioo.mem_nhds (Ioo_subset_Ioo le_rfl (by norm_num [wallX])
          (s.valid.radius _ (spanB_inner hw.1))))
  have mild := s.mild.persist (f := fun z : s.Index × V N => s.arc z.1 z.2) s.addr.slice
  have cd := s.edge.slice.eventually_contDiffAt Arc.compact le_rfl (by decide)
  filter_upwards [r.good, rad, mild, cd.all_of_nhdsSet, tendsto_fst.eventually s.ok,
    tendsto_snd.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with z g radius m cd ok hp
  exact ⟨⟨fun _ _ => ok, fun _ hb _ hn => z.1.approx.reg.A_unit _ (box_mem hb hp) _ hn,
    cd, fun _ => Cyl.Tends.const ok.cyl⟩, radius, g, m⟩

open Tape.Motion

omit r in
private lemma in_band {p : V 4} {n m : V 3} (small : |n ⬝ᵥ dir (Model.spin p)| ≤ 0.01)
    (near : rad (m - n) ≤ 0.1) : Band p m := by
  have le : rad (dir (Model.spin p)) ≤ 1 := by
    by_cases e : Model.spin p = 0
    · simp [e]
    · exact (rad_dir e).le
  rw [Band, dotProduct_comm, ← sub_add_cancel m n, add_dotProduct]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_dotProduct_le ..).trans
    (mul_le_mul near le (rad_nonneg _) (by norm_num))) small).trans (by norm_num))

lemma band : ∀ᶠ z in s.joint, Band z.1.P.p (s.arc z.1 z.2).point := by
  have tp := r.stop.snd.tendsto
  dsimp only at tp
  rw [r.center] at tp
  have t0 := continuous_rad.continuousAt.tendsto.comp (tp.sub (tendsto_const_nhds (x := s.t.n0)))
  rw [sub_self, rad_zero] at t0
  exact (t0.eventually (ge_mem_nhds (by norm_num))).mono fun z near =>
    in_band z.1.approx.band near

lemma amplitude : Tendsto (fun z => (s.arc z.1 z.2).C) s.joint (𝓝 0) :=
  r.stop.fst.tendsto

variable [Cyl.API] [Bridge.CoreAPI] [Bridge.API] [Lens.API] [Backdrop.ScriAPI]

lemma clear {b} (hb : b ∈ spanB) (neg : b < 0) :
    ∀ᶠ z in s.joint, ((s.tape z.1 z.2).lens b).Clear := by
  rcases s.joint.eq_or_neBot with bot|inst
  · rw [bot]; exact eventually_bot
  have lo := (s.valid.radius _ (spanB_inner hb)).1
  have hi := s.descending.anti hb (Ioo_subset_Icc_self center_mem) neg s.valid.peak.unit
  rw [s.touch] at hi
  have tf : Tendsto Prod.fst s.joint s.finer := tendsto_fst
  refine seed (tf.eventually s.ok)
    ⟨s.schwarz.cyl.reindex tf, fun n => (s.schwarz.horizon n).reindex tf⟩ lo
    (sub_pos.mp hi) ?_ ?_
  · filter_upwards [r.tapes, r.amplitude.eventually (lt_mem_nhds neg)] with z g lt
    exact g.has hb lt
  · intro n hn
    exact (tendsCAt_fixed.prodMk tendsCAt_id).andThen (s.edge.slice (b, n) ⟨hb, hn⟩)

lemma shots (w : Window) : ∀ᶠ z in s.joint, Shot s.h w z.1.P z.2 := by
  have chart := r.mark.tendsto.eventually (Peak.proj_near side (q 0)).2
  filter_upwards [r.tapes, r.amplitude.eventually (Ioo_mem_nhds w.neg w.pos),
    r.band, r.clear (w.span w.start_mem) w.neg, r.steering, chart]
    with z g c b clear steer chart
  exact ⟨g, c, b, clear, side, _, (chart g.mark_unit).symm, steer⟩

end Reply
end Optics.Select.Setup
end

/-!
## Optical selection

Choose a window for the inner selection using higher jet control. With the
catalog guarantees now established for all refined prototypes, the inner
selection works on each of these prototypes.
-/

section
namespace Optics.Select

open Kerr

variable [Cyl.API] [Bridge.CoreAPI] [Bridge.API] [Lens.API] [Backdrop.ScriAPI]
variable [Bridge.QuadAPI]

theorem Setup.select [JetControl.JetOpenAPI] {N : ℕ} (s : Setup N) :
    ∃ ε > 0, ∀ P : Prototype N, P.Approximates s.h.k s.t ε → Selected s.h P := by
  obtain ⟨w, rank⟩ := s.window
  obtain ⟨_, _, r⟩ := s.reply
  have ev : ∀ᶠ i in s.finer, Selected s.h i.P := by
    filter_upwards [s.ready, rank, (r.shots w).curry] with i ready rank shots
    exact Catalog.select ⟨ready, i.approx.reg, i.approx.input, rank, shots⟩
  obtain ⟨ε, pos, all⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_comap.mp ev).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact ⟨ε, pos, fun P approx => all ⟨ε, P, approx⟩ rfl⟩

public theorem provider [JetControl.JetOpenAPI] [FlowAPI] [HorizonAPI] [Backdrop.ScriQuadAPI]
    [Backdrop.HorizonQuadAPI] [Backdrop.DelayAPI] [Transfer.API] : SelectAPI where
  select good k₀ hg := by
    obtain ⟨h, rfl, le⟩ := House.choose good k₀ hg
    exact ⟨h.k, le, fun _ t v => Setup.select ⟨h, t, v⟩⟩

end Optics.Select
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Optics.Select.provider
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
