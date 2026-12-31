module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Munx.Preflight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc.ControlAtlasClimate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Baseline geometry for a radar

PRS III.G1. We prepare radar geometry and the metric estimates, given a tuning
(the phase adjustment will give such tunings).

First we work with the raw geometry in the vertex chart. The principal matrix we
use there is normalized to match the affine zoom time, and on the axis exactly a
scalar multiple of Minkowski. We then change to radar coordinates. As the tuning
distorts *rates* by amounts controlled on the varying spatial scale, we
recover enough flatness even with the slow corrections to the background.

In the second part we implement the phase adjustment in each patch and check
matching in detail, obtaining `radar`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Munx

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped RealLinear Ultra.Grow Ultra.JGrow

section
open scoped VacuumCollapse.Extensions.Matrix

open WJ Ultra EAlg Stab.Laser Stab.Laser.Focus
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "M" => Mat 4 4
local notation "η" => eta 4

open Matrix

/-! ## Normalization and pullback -/

/-- Time-normalized principal matrix. -/
def nu (G : M) := (-(G⁻¹ 0 0))⁻¹ • G⁻¹

def pushMat (S G : M) := S * G * Sᵀ

theorem push_smul (S : M) (c : ℝ) (G : M) :
    pushMat S (c • G) = c • pushMat S G := by
  rw [pushMat, pushMat, Matrix.mul_smul, Matrix.smul_mul]

theorem push_mul (S T G : M) :
    pushMat (S * T) G = pushMat S (pushMat T G) := by
  simp only [pushMat, transpose_mul, Matrix.mul_assoc]

theorem pull_inv (G B : M) : (pull G B)⁻¹ = pushMat B⁻¹ G⁻¹ := by
  rw [pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev, pushMat,
    Matrix.mul_assoc, transpose_nonsing_inv]

theorem push_time {B : M} (G : M) (t : ℝ)
    (h : ∀ j, B 0 j = if j = 0 then t else 0) :
    pushMat B G 0 0 = t ^ 2 * G 0 0 := by
  simp [pushMat, Matrix.mul_apply, h]
  ring

theorem push_nu {B : M} (hB : B.det ≠ 0) {t : ℝ} (ht : t ≠ 0)
    (h : ∀ j, B 0 j = if j = 0 then t else 0) {ζ : ℝ} (hζ : ζ ≠ 0) (G : M) :
    (ζ * t)^2 • pushMat (ζ⁻¹ • B⁻¹) (nu G) = nu (pull G B) := by
  have e := push_time ((pull G B)⁻¹) t h
  rw [pull_inv, ← push_mul, mul_inv_mat hB] at e
  have u : pushMat 1 G⁻¹ = G⁻¹ := by simp [pushMat]
  rw [u] at e
  rw [nu, push_smul, nu, pull_inv, e]
  simp only [pushMat, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← mul_neg, _root_.mul_inv_rev]
  congr 1
  field_simp

theorem push_rotation {S : M} (ho : Sᵀ * S = 1)
    (h : ∀ j, S 0 j = if j = 0 then 1 else 0) :
    pushMat Sᵀ η = η := by
  let F : M := single 0 0 2
  have e : η = 1 - F := by
    ext i j
    rw [eta_apply, Matrix.sub_apply, Matrix.one_apply]
    rcases eq_or_ne i j with rfl|ne
    · by_cases e : i = 0 <;> simp [F, Matrix.single, e, Ne.symm]
      norm_num
    · have : ¬(0 = i ∧ 0 = j) := fun h => ne (h.1.symm.trans h.2)
      simp [F, Matrix.single, ne, this]
  have v : Sᵀ * F * S = F := by
    ext i j
    simp [F, Matrix.mul_apply, Matrix.single, ite_and, h]
    simp only [eq_comm]
  rw [pushMat, e, transpose_transpose, mul_sub, mul_one, sub_mul, ho, v]

/-! ## The vertex chart -/

/-- From vertex to affine zoom coordinates. -/
def align (W : Way) (i : UnitID) : X → X :=
  W.zoom i ∘ W.chart i

def orient (W : Way) (i : UnitID) : X → X :=
  W.loc i ∘ W.blow i

/-- Principal matrix in the vertex chart. -/
def native (W : Way) (i : UnitID) (z : X) :=
  W.span i ^ 2 • pushMat (jacmat (W.loc i) (W.chart i z)) (rawG W i.origin (W.chart i z))

structure Patch (W : Way) (i : UnitID) : Prop where
  good : W.Good
  has : W.has i

namespace Patch
open SmoothBranching.Extensions

variable {W : Way} {i : UnitID} (p : Patch W i) {z : X}
include p

theorem row (j) : W.turn i 0 j = if j = 0 then 1 else 0 := by
  simpa [Pi.single_apply, eq_comm] using p.good.turn_time p.has (Pi.single j 1)

theorem turn : (W.turn i)ᵀ * W.turn i = 1 ∧ W.turn i 0 = tx 1 0 := by
  refine ⟨p.good.turn_orth p.has, ?_⟩
  ext j
  rw [p.row]
  cases j using Fin.cases <;> simp

omit p in
theorem raw {b : Bool} {x : X} (g : W.Good) (hx : x ∈ Way.field) :
    rawG W b x = nu (W.met b x) := by
  have d : rad (sp x) < 0.138 := hx
  rw [rawG, Reduced.psym_decode, Way.base, Reduced.decode_encode_sliced
    (g.sliced _ (d.le.trans (by norm_num))), nu]

theorem zoom {v : X} (hv : ‖v‖ < 1) :
    zoomRaw W i v = nu (W.zoomG i v) := by
  have hx := p.good.tile_field p.has ((p.good.blow_mem_tile_iff p.has v).mpr hv.le)
  unfold zoomRaw zoomJac
  rw [raw p.good hx, Way.zoomG, ite_eq_left hv.le]
  refine push_nu (p.good.basis_det p.has) (p.good.basis_pos p.has).ne' ?_
    (p.good.ζ_pos p.has).ne' _
  intro j
  cases j using Fin.cases <;> simp [Way.basis, Way.basisMatrix]

theorem loc_range {x} (hx : x ∈ W.tile i) :
    |W.zoomTime i (x 0)| ≤ 1.2 :=
  (p.good.tile_time p.has hx).trans (by norm_num)

theorem right {x} (hx : x ∈ W.tile i) : W.chart i (W.loc i x) = x :=
  p.good.chart_loc p.has (p.loc_range hx)

omit p in
theorem here (hz : ‖z‖ < 0.21) : |z 0| ≤ 2 :=
  (norm_le_pi_norm z 0).trans (hz.le.trans (by norm_num))

variable (hz : ‖z‖ < 0.21)
include hz

theorem range : ‖align W i z‖ < 0.5 := by
  refine (p.good.chart_bound p.has (hz.le.trans (by norm_num))).trans_lt ?_
  rlinear [hz]

theorem tile : W.chart i z ∈ W.tile i :=
  (p.range hz).le.trans (by norm_num)

theorem left : W.loc i (W.chart i z) = z :=
  p.good.loc_chart p.has (here hz)

theorem orient_align : orient W i (align W i z) = z := by
  simp only [orient, align, Function.comp_apply, p.good.blow_zoom p.has, p.left hz]

theorem chart : ContDiffAt ℝ ∞ (W.chart i) z :=
  p.good.chart_cd p.has (here hz)

theorem loc : ContDiffAt ℝ ∞ (W.loc i) (W.chart i z) :=
  p.good.loc_cd p.has (p.loc_range (p.tile hz))

theorem diff_align : DifferentiableAt ℝ (align W i) z :=
  ((W.cd_zoom i).contDiffAt.comp z (p.chart hz)).differentiableAt (by simp)

theorem diff_orient : DifferentiableAt ℝ (orient W i) (align W i z) := by
  apply DifferentiableAt.comp _ _ ((W.cd_blow i).differentiable (by simp) _)
  simp only [align, Function.comp_apply, p.good.blow_zoom p.has]
  exact (p.loc hz).differentiableAt (by simp)

theorem native_eq : native W i z =
    pushMat (jacmat (orient W i) (align W i z)) (zoomRaw W i (align W i z)) := by
  have h := jacmat_comp (f := W.zoom i) (z := W.chart i z) (p.diff_orient hz)
    ((W.cd_zoom i).differentiable (by simp) _)
  have e : orient W i ∘ W.zoom i = W.loc i := by
    ext; simp [orient, p.good.blow_zoom p.has]
  rw [e, Way.jacmat_zoom] at h
  rw [native, h, push_mul, ← push_smul]
  simp only [align, zoomRaw, Function.comp_apply, p.good.blow_zoom p.has]
  rfl

theorem jac_inv :
    jacmat (orient W i) (align W i z) = (jacmat (align W i) z)⁻¹ := by
  have e : orient W i ∘ align W i =ᶠ[𝓝 z] id :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).mono fun _ h => p.orient_align h
  apply (Matrix.inv_eq_left_inv ?_).symm
  rw [← jacmat_comp (p.diff_orient hz) (p.diff_align hz),
    e.jacmat_eq, jacmat_id]

omit hz in
theorem axis {s : ℝ} (h : ‖(tx s 0 : X)‖ < 0.21) :
    ∃ c : ℝ, native W i (tx s 0) = c • η := by
  have hs : |s| ≤ 0.6 := by
    simpa using (norm_le_pi_norm (tx s 0 : X) 0).trans (h.le.trans (by norm_num))
  have e : pull (W.zoomG i (align W i _)) (jacmat (align W i) _) = η := p.good.chart_ortho p.has hs
  rw [p.native_eq h, p.zoom ((p.range h).trans (by norm_num)), nu, push_smul, p.jac_inv h,
    ← pull_inv, e, inv_eta]
  exact ⟨_, rfl⟩

end Patch

/-! ## Some jet estimates -/

section
variable {b : Budget} {δ : Hy ℝ} {x : Hy X}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem sj_stitch (hd : δ ≲[b] 1) {f g : Hy (X → E)}
    (hg : SmoothJetAt b 1 g x) (diff : SmoothJetAt b δ (fun y => f y - g y) x) :
    SmoothJetAt b 1 f x := by
  simpa only [sub_add_cancel] using (diff.mono hd).add hg

theorem sj_product (hd : δ ≲[b] 1) {A B C D : Hy (X → M)}
    (hB : SmoothJetAt b 1 B x) (hD : SmoothJetAt b 1 D x)
    (h : SmoothJetAt b δ (fun y => A y - B y) x)
    (k : SmoothJetAt b δ (fun y => C y - D y) x) :
    SmoothJetAt b δ (fun y => A y * C y - B y * D y) x := by
  suffices SmoothJetAt b δ (fun y => (A y - B y) * C y + B y * (C y - D y)) x by
    simpa only [sub_mul, mul_sub, sub_add_sub_cancel] using this
  fjgrow [h, sj_stitch hd hD k, hB, k]

theorem sj_push (hd : δ ≲[b] 1) {A B C D : Hy (X → M)}
    (hB : SmoothJetAt b 1 B x) (hD : SmoothJetAt b 1 D x)
    (h : SmoothJetAt b δ (fun y => A y - B y) x)
    (k : SmoothJetAt b δ (fun y => C y - D y) x) :
    SmoothJetAt b δ (fun y => pushMat (A y) (C y) - pushMat (B y) (D y)) x := by
  unfold pushMat
  refine sj_product hd ?_ ?_ (sj_product hd hB hD h k) ?_
  · fjgrow [hB, hD]
  · fjgrow [hB]
  · simp only [← transpose_sub]
    fjgrow [h]

theorem sj_perturb [CompleteSpace F] (hd : δ ≺[b] 1) {f : Hy (X → E)}
    {p : E} (diff : SmoothJetAt b δ (fun y => f y - p) x)
    {g : E → F} (hg : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ g z) :
    SmoothJetAt b δ (fun y => g (f y) - g p) x := by
  have c : SmoothJetAt b 1 (fun _ => p) x := by jgrow []
  have d : Near (𝓝 p) (f x) := by
    simp only [near_nhds_iff, dist_eq_norm]
    ugrow [hd, diff.val]
  refine sj_comp_sub (sj_stitch hd.bound c diff) c diff fun z hz =>
    .of_near hg (d.of_segment ?_ hz)
  exact tendsto_const_nhds

theorem nu_eta : nu η = η := by simp [nu, inv_eta, eta_apply]

theorem nu_cd : ∀ᶠ z in 𝓝 η, ContDiffAt ℝ ∞ nu z := by
  have e : ContDiffAt ℝ ⊤ nu η := by
    unfold nu
    have e : (η).det ≠ 0 := by
      rw [eta, det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by split <;> simp
    have h := contDiffAt_matrix_inv (k := ⊤) e
    refine ((((contDiffAt_pi.mp (contDiffAt_pi.mp h 0)) 0).neg.inv ?_).smul h)
    simp [inv_eta, eta_apply]
  exact (e.eventually (by simp)).mono fun _ h => h.of_le le_top

theorem sj_jac {f : Hy (X → X)} (h : SmoothJetAt b δ f x) :
    SmoothJetAt b δ (jacmat f) x :=
  JAt.pi fun _ => JAt.pi fun j => (h.pd j).apply _

theorem jac_sub {f : X → X} {S : M} {z : X}
    (h : DifferentiableAt ℝ (fun y => f y - S *ᵥ y) z) :
    jacmat (fun y => f y - S *ᵥ y) z = jacmat f z - S := by
  rw [eq_sub_iff_add_eq]
  have e := h.hasFDerivAt.add (mulVecB S).hasFDerivAt
  have u : (fun y => f y - S *ᵥ y) + ⇑(mulVecB S) = f := by
    funext y
    exact sub_add_cancel _ _
  rw [u] at e
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.add_mulVec, jacmat_mulVec, jacmat_mulVec, e.fderiv]
  rfl

theorem sj_jac_sub {f : Hy (X → X)} {S : Hy M}
    (h : SmoothJetAt b δ (fun y => f y - S *ᵥ y) x) :
    SmoothJetAt b δ (fun y => jacmat f y - S) x := by
  refine (sj_jac h).congr ?_
  filter_upwards [h.sm] with _ hc
  filter_upwards [(hc.of_le (m := 1) (by simp)).eventually (by simp)] with _ hy
  exact (jac_sub (hy.differentiableAt (by simp))).symm

end

/-! ## Native geometry -/

variable {l : Loc} {b : Bool} {P : Hy Pattern}
variable {i : Hy UnitID} {δ : Hy ℝ} {z : Hy X}

local notation "Λ" => Budget.base
local notation "β" => l.scale.sub
local notation "W" => l.site.way
local notation "S" => l.site.way.turn i
local notation "N" => native l.site.way i
local notation "σ" => align l.site.way i
local notation "τ" => orient l.site.way i

/-- Raw geometry for a packet, at infinitesimal precision `δ` in the affine zoom. -/
structure Dais (l : Loc) (i : Hy UnitID) (δ : Hy ℝ) : Prop where
  patch : Ev (Patch l.site.way i)
  fare : Way.Fare l.site.way i
  fine : Way.Fine l.site.way i δ
  tiny : δ ≺ 1

theorem dais (h : l.Climate) (hi : Ev (l.site.has i)) : ∃ d : Hy ℝ, Dais l i d := by
  obtain ⟨d, _, t, f⟩ := h.rig.fine
  refine ⟨d, ?_, h.rig.fare hi, f i hi, t⟩
  filter_upwards [h.rig.good, hi] with _ g hi using ⟨g, hi⟩

theorem slack (hz : Ev (‖z‖ ≤ 0.2)) : Ev (‖z‖ < 0.21) :=
  hz.mono fun h => h.trans_lt (by norm_num)

namespace Dais
variable (h : Dais l i δ)
include h

theorem anchored : Anchored l i where
  field _ hz := by
    filter_upwards [h.patch, slack hz] with _ p hz using p.good.tile_field p.has (p.tile hz)
  chart z hz := by
    have u := h.fare.chart (hz.mono fun h => h.trans (by norm_num))
    have v := u.sub (JAt.const u.val)
    simpa only [sub_sub_sub_cancel_right] using v

theorem zoom {v : Hy X} (hv : Ev (‖v‖ < 1)) :
    SmoothJetAt Λ δ (fun v => zoomRaw W i v - η) v := by
  have g := sj_perturb (by ugrow [h.tiny]) (h.fine.metric hv) nu_cd
  rw [nu_eta] at g
  refine g.congr ?_
  filter_upwards [h.patch, hv] with _ p hv
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with _ hy
  rw [p.zoom hy]

variable (hz : Ev (‖z‖ ≤ 0.2))
include hz

theorem range : Ev (‖σ z‖ ≤ 0.5) := by
  filter_upwards [h.patch, slack hz] with _ p hz using (p.range hz).le

theorem loc : SmoothJetAt β 1 ((W).loc i) ((W).chart i z) :=
  (h.fare.loc (h.range hz)).mono_budget l.level_le_sub

theorem diff : SmoothJetAt Λ δ (fun v => σ v - S *ᵥ v) z :=
  h.fine.chart (hz.mono fun h => h.trans (by norm_num))

theorem smooth : SmoothJetAt Λ 1 σ z :=
  sj_stitch (by ugrow [h.tiny]) (by
    change SmoothJetAt Λ 1 (fun v => S *ᵥ v) z
    fjgrow [h.fare.turn, hz]) (h.diff hz)

theorem jac : SmoothJetAt Λ δ (fun v => jacmat σ v - S) z :=
  sj_jac_sub (h.diff hz)

theorem invJac : SmoothJetAt Λ δ (fun v => jacmat τ (σ v) - Sᵀ) z :=
  (h.smooth hz).comp_left (sj_jac_sub (h.fine.loc (h.range hz)))

theorem error : SmoothJetAt Λ δ (fun v => N v - η) z := by
  have e := h.zoom ((h.range hz).mono fun h => h.trans_lt (by norm_num))
  have g := sj_push (by ugrow [h.tiny]) (by fjgrow [h.fare.turn]) (by jgrow [])
    (h.invJac hz) ((h.smooth hz).comp_left e)
  refine g.congr ?_
  filter_upwards [h.patch, slack hz] with _ p hz
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with _ hy
  rw [p.native_eq hy, push_rotation p.turn.1 p.row]

theorem regular : SmoothJetAt Λ 1 N z :=
  sj_stitch (by ugrow [h.tiny]) (by jgrow []) (h.error hz)

end Dais

/-! ## Magnified strain through order two -/

section
variable {k : Scale} {y : Hy X} {f g q : Hy (X → X)}

/-- Chart-map derivative estimates tested along `q` (for a two-step change). -/
structure Strain (k : Scale) (y : Hy X) (q f : Hy (X → X)) : Prop where
  smooth : Ev (ContDiffAt ℝ ∞ f (q y))
  slope : Soft k y 1 (grad f ∘ q)
  second : Soft k y (1 + k.a ^ 2 / rr k.K y) (hess f ∘ q)

namespace Strain

theorem jac (u : Strain k y q f) : Soft k y 1 (jacmat f ∘ q) :=
  (u.slope.map FCalc.ofMat).map FCalc.tr

theorem comp (u : Strain k y q f) (v : Strain k y (f ∘ q) g)
    (c : Ev (ContinuousAt q y)) : Strain k y q (g ∘ f) := by
  let jet : Hy (X → Jet2 X) := fun z => (j2 g (f (q z))).comp (j2 f (q z))
  have e : Ev (j2 (g ∘ f) ∘ q =ᶠ[𝓝 y] jet) := by
    filter_upwards [c, u.smooth, v.smooth] with _ c a d
    have l := a.continuousAt.comp c
    filter_upwards [c.eventually (cd_two a), l.eventually (cd_two d)]
      with z a d using j2_comp d a
  have uf := u.slope
  have vg := v.slope
  have u2 := u.second
  have v2 := v.second
  simp only [Function.comp_def] at uf vg u2 v2
  constructor
  · filter_upwards [u.smooth, v.smooth] with _ a d
    simp only [Function.comp_apply] at d
    exact d.comp _ a
  · refine Lens.replace (u := fun z => (jet z).1.2) ?_ ?_
    · simp only [jet, Jet2.comp, Jet1.comp, j2, j1]
      refine .pi fun i => .sum fun j _ => ?_
      jgrow [uf, vg]
    · exact e.mono fun ev => ev.mono fun _ h => congrArg (·.1.2) h
  · refine Lens.replace (u := fun z => (jet z).2) ?_ ?_
    · simp only [jet, Jet2.comp, j2, j1]
      refine .pi fun i => .pi fun j =>
        .add (.sum fun n _ => .sum fun m _ => ?_) (.sum fun n _ => ?_)
      · jgrow [uf, v2]
      · jgrow [u2, vg]
    · exact e.mono fun ev => ev.mono fun _ h => congrArg Prod.snd h

theorem along (u : Strain k y q f) {p : Hy (X → X)}
    (e : Ev (p =ᶠ[𝓝 y] q)) : Strain k y p f where
  smooth := by
    filter_upwards [e, u.smooth] with _ e a
    rw [e.self_of_nhds]; exact a
  slope := Lens.replace u.slope (e.mono fun e => e.fun_comp _)
  second := Lens.replace u.second (e.mono fun e => e.fun_comp _)

theorem pull (hy : ‖y‖ ≲ 1) (w : Warp k q)
    (u : Strain k (q y) id f) : Strain k y q f where
  smooth := u.smooth
  slope := w.pull hy u.slope
  second := (w.pull hy u.second).mono (by ugrow [w.width y, rr_size k y])

end Strain

end

/-! ## Centered jets -/

section
variable {b' : Budget} {A : Hy ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (X → E)} {x : Hy X}

/-- The jets cost 1 after centering. -/
abbrev Center (b : Budget) (f : Hy (X → E)) (x : Hy X) :=
  SmoothJetAt b 1 (fun v => f v - f x) x

namespace Center

theorem of_sj (h : SmoothJetAt b' 1 f x) : Center b' f x := h.sub (.const h.val)

variable (h : Center b' f x)
include h

theorem smooth : Ev (ContDiffAt ℝ ∞ f x) := by
  filter_upwards [h.sm] with _ h
  simpa only [sub_add_cancel] using h.add (contDiffAt_const (c := f x))

theorem deriv (j : Fin 4) : SmoothJetAt b' 1 (pd j f) x :=
  (h.pd j).congr (.of_forall (.of_forall fun _ => (pd_sub_const _).symm))

theorem slope : SmoothJetAt b' 1 (grad f) x :=
  .pi fun j => h.deriv j

theorem second : SmoothJetAt b' 1 (hess f) x :=
  .pi fun j => .pi fun m => (h.deriv m).pd j

end Center

variable {k : Scale} {y : Hy X} {q : Hy (X → X)}

abbrev Path (k : Scale) (y : Hy X) (f : Hy (X → E)) :=
  Soft k y 1 (fun v => f v - f y)

namespace Path

theorem of_soft (h : Soft k y 1 f) : Path k y f := h.sub (.const h.value)

variable (p : Path k y q)
include p

theorem apply (h : SmoothJetAt k.sub A f (q y)) : Soft k y A (fun v => f (q v)) := by
  apply JAt.comp_centered <;> simp only [zoom_zero] <;> assumption

theorem comp (h : Center k.sub f (q y)) : Path k y (f ∘ q) := p.apply h

theorem strain {g : Hy (X → X)} (h : Center k.sub g (q y)) : Strain k y q g where
  smooth := h.smooth
  slope := p.apply h.slope
  second := (p.apply h.second).mono (by ugrow [rr_size k y])

end Path
end

/-! ## Derivatives of a warp -/

namespace Warp

variable {k : Scale} {y : Hy X} {f : Hy (X → X)}
local notation "R" => rr k.K y
variable (u : Warp k f) (hy : ‖y‖ ≲ 1)
include u hy

theorem jac_sub {b' : Budget} {A : Hy ℝ}
    (h : Lens k b' y (A * R) (fun v => f v - v)) :
    Lens k b' y A (fun v => jacmat f v - 1) := by
  have c : Lens k b' y (A * R / R) (jacmat (fun v => f v - v)) :=
    .pi fun _ => .pi fun j =>
      (h.pd_le hz_one (rr_ne k y) (b'.of_bound (length_bound k hy)) j).apply _
  have reduced : A * R / R ≲ A := by ugrow [rr_ne k y]
  refine (c.local_eq (v := fun v => jacmat f v - 1) ?_).mono (b'.of_bound reduced)
  filter_upwards [diff u.toStraight] with _ d
  refine .of_forall fun v => ?_
  have a := Munx.jac_sub («S» := 1) (f := f) (z := v)
  simp only [one_mulVec] at a
  exact (a (d.differentiable (by simp) v)).symm

theorem tiny : ∃ e : Hy ℝ, e ≺ 1 ∧
    Clear k y e (fun v => f v - v) ∧
    Clear k y e (fun v => jacmat f v - 1) := by
  obtain ⟨e, d, h⟩ := u.near y
  exact ⟨_, d, h.mono (by ugrow [length_bound k hy]), u.jac_sub hy h⟩

theorem jrate : Soft k y (R + k.a ^ 2) (fun v => jacmat f v - 1) := by
  apply u.jac_sub hy
  exact (u.rate y).mono (by ugrow [])

theorem path : Path k y f :=
  Path.of_soft ((u.clear hy).mono_budget (Budget.base_le _))

theorem strain : Strain k y id f where
  smooth := u.close.mono fun h => h.cd.contDiffAt
  slope := by
    obtain ⟨_, d, _, h⟩ := u.tiny hy
    have g : Clear k y 1 (jacmat f) :=
      sj_stitch (by ugrow [d]) (by jgrow []) h
    have h : Clear k y 1 (grad f) := g.map FCalc.tr
    exact h.mono_budget (Budget.base_le _)
  second := by
    have h := u.rate y
    have g := h.hess hz_one (rr_ne k y) (k.sub.of_bound (length_bound k hy))
    refine (g.local_eq ?_).mono (by ugrow [rr_size k y])
    have c : Ev (ContDiffAt ℝ ∞ f y) := u.close.mono fun h => h.cd.contDiffAt
    filter_upwards [j2_sub_germ c (v := id) (.of_forall contDiffAt_id)] with _ e
    filter_upwards [e] with v e
    have d : hess id v = 0 := by
      funext i j
      have : pd j id = fun _ : X => Pi.single j 1 := funext fun _ => pd_id
      rw [hess, this, pd_const]
      rfl
    have r := congrArg Prod.snd e
    change hess f v - hess id v = _ at r
    rw [d, sub_zero] at r
    exact r

end Warp

/-! ## Local scene in radar coordinates -/

/-- Situation for local geometry estimates. -/
structure Scene (l : Loc) (i : Hy UnitID) (δ : Hy ℝ) (d : Hy Radar) (y : Hy X) : Prop
    extends Dais l i δ where
  tuning : Radar.Tuning l.scale d
  here : Ev (‖y‖ ≤ 0.15)

variable {d : Hy Radar} {y : Hy X}
local notation "k" => l.scale
local notation "a" => l.scale.a
local notation "R" => rr l.scale.K y
local notation "χ" => d.χ l.site.way i
local notation "κ" => d.κ l.site.way i
local notation "z₀" => d.back y

namespace Scene

variable (s : Scene l i δ d y)
include s

theorem back : Warp k d.back := warp_back s.tuning

theorem front : Warp k d.front := warp_front s.tuning

theorem zone : Ev (‖z₀‖ ≤ 0.2) := by
  filter_upwards [s.here, s.back.norm y] with _ h n
  rlinear [h, n]

theorem cost : ‖y‖ ≲ 1 := by ugrow [s.here]

theorem price : ‖z₀‖ ≲ 1 := by ugrow [s.zone]

theorem chart : Center β ((W).chart i) z₀ :=
  (s.anchored.path s.zone).centered

theorem path : Path k y χ :=
  (s.back.path s.cost).comp s.chart

theorem strain : Strain k y id χ :=
  (s.back.strain s.cost).comp ((s.back.path s.cost).strain s.chart)
    (.of_forall (fun [_] => continuousAt_id))

theorem continuous : Ev (ContinuousAt χ y) :=
  s.strain.smooth.mono fun h => h.continuousAt

theorem loc_back : Ev ((W).loc i ∘ χ =ᶠ[𝓝 y] d.back) := by
  filter_upwards [s.patch, s.back.close, slack s.zone] with _ p g h
  filter_upwards [(g.cd.continuous.norm.tendsto y).eventually (gt_mem_nhds h)]
    with _ h using p.left h

theorem inverse : Strain k y χ κ := by
  have u : Strain k y χ ((W).loc i) :=
    s.path.strain (Center.of_sj (s.loc s.zone))
  exact u.comp ((Strain.pull s.cost s.back (s.front.strain s.price)).along s.loc_back)
    s.continuous

theorem left : Ev (κ ∘ χ =ᶠ[𝓝 y] id) := by
  filter_upwards [s.loc_back, s.tuning.pair] with _ e p
  exact (e.fun_comp _).trans (.of_forall p.right_inv)

theorem right : Ev (χ ∘ κ =ᶠ[𝓝 (χ y)] id) := by
  filter_upwards [s.patch, s.tuning.pair, slack s.zone] with _ p q h
  have g : ‖(W).zoom i (χ y)‖ < 1 := (p.range h).trans (by norm_num)
  filter_upwards [((W).cd_zoom i).continuous.norm.continuousAt.eventually
    (gt_mem_nhds g)] with v hv
  simp only [Radar.χ, Radar.κ, Function.comp_apply, q.left_inv _]
  exact p.right hv.le

local notation "β₁" => d.β l.site.way i
local notation "J" => jacmat d.front ∘ d.back

theorem chains : Ev (∀ᶠ v in 𝓝 y,
    jacmat β₁ v = jacmat σ (d.back v) * jacmat d.back v ∧
    jacmat (d.invβ W i) (β₁ v) = (J) v * jacmat τ (σ (d.back v)) ∧
    jacmat κ (χ v) = (J) v * jacmat ((W).loc i) (χ v)) := by
  filter_upwards [s.patch, s.tuning.pair, slack s.zone] with _ p q hz
  filter_upwards [(q.back.cd.continuous.norm.tendsto y).eventually (gt_mem_nhds hz)] with v hv
  have f := q.front.cd.differentiable (by simp)
  refine ⟨jacmat_comp (p.diff_align hv) (q.back.cd.differentiable (by simp) _), ?_, ?_⟩
  · have g := jacmat_comp (f _) (p.diff_orient hv)
    rw [p.orient_align hv] at g
    exact g
  · have g := jacmat_comp (f _) ((p.loc hv).differentiableAt (by simp))
    rw [p.left hv] at g
    exact g

theorem small : ∃ e : Hy ℝ, e ≺ 1 ∧ Clear k y e (fun v => (J) v - 1) := by
  obtain ⟨e, d, _, h⟩ := s.front.tiny s.price
  exact ⟨e, d, s.back.pull s.cost h⟩

theorem read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Hy ℝ} {f : Hy (X → E)} (h : SmoothJetAt Λ A f z₀) :
    Clear k y A (fun v => f (d.back v)) := by
  apply JAt.comp_left (s.back.clear s.cost)
  simp only [zoom_zero]
  exact h

end Scene

section

theorem join₃ {x y z : Hy ℝ} (hx : x ≺ 1) (hy : y ≺ 1) (hz : z ≺ 1) :
    ∃ e : Hy ℝ, e ≺ 1 ∧ x ≲[Λ] e ∧ y ≲[Λ] e ∧ z ≲[Λ] e := by
  refine ⟨|x| + |y| + |z|, ?_⟩
  ugrow [hx, hy, hz]

variable {sc : Scale} {b' : Budget} {A B C D : Hy (X → M)}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Hy (X → E)} {m n : Hy ℝ}

theorem relax (h : Lens sc b' y m u) (g : m ≲[b'] n) : Lens sc b' y n u :=
  h.mono g

theorem lens_product (hd : δ ≲[b'] 1)
    (hB : Lens sc b' y 1 B) (hD : Lens sc b' y 1 D)
    (h : Lens sc b' y δ (fun v => A v - B v))
    (g : Lens sc b' y δ (fun v => C v - D v)) :
    Lens sc b' y δ (fun v => A v * C v - B v * D v) :=
  sj_product hd hB hD h g

theorem lens_push (hd : δ ≲[b'] 1)
    (hB : Lens sc b' y 1 B) (hD : Lens sc b' y 1 D)
    (h : Lens sc b' y δ (fun v => A v - B v))
    (g : Lens sc b' y δ (fun v => C v - D v)) :
    Lens sc b' y δ (fun v => pushMat (A v) (C v) - pushMat (B v) (D v)) :=
  sj_push hd hB hD h g

end

namespace Scene

variable (s : Scene l i δ d y)
include s

theorem view : Radar.View l i d y where
  left_inv := s.left.mono fun h => h.self_of_nhds
  cd := s.strain.smooth.and s.inverse.smooth
  grad_χ := s.strain.slope
  grad_κ := s.inverse.slope
  hess_χ := s.strain.second
  hess_κ := s.inverse.second
  tiny := by
    obtain ⟨_, h, v, g⟩ := s.back.tiny s.cost
    obtain ⟨_, q, u⟩ := s.small
    obtain ⟨e, t, hb, hf, hd⟩ := join₃ h q s.tiny
    have he : e ≲[Λ] 1 := by ugrow [t]
    have one : Clear k y 1 (fun _ => (1 : M)) := by jgrow []
    have turn := s.fare.turn
    have sm : Clear k y 1 (fun _ => S) := by jgrow [turn]
    have st : Clear k y 1 (fun _ => Sᵀ) := sm.map FCalc.tr
    refine ⟨e, t, ?_, ?_, ?_⟩
    · have r := (s.read (s.diff s.zone)).mono hd
      have m : Clear k y e (fun w => S *ᵥ (d.back w - w)) := by
        unfold Clear Lens Magnify
        fjgrow [v, hb, turn]
      have r := r.add m
      simp only [Matrix.mulVec_sub, sub_add_sub_cancel] at r
      exact r
    · have r := lens_product he sm one
        (relax (s.read (s.jac s.zone)) hd) (relax g hb)
      apply Lens.replace r
      filter_upwards [s.chains] with _ c
      filter_upwards [c] with _ c
      rw [c.1, Matrix.mul_one]
      rfl
    · have r := lens_product he one st
        (relax u hf) (relax (s.read (s.invJac s.zone)) hd)
      apply Lens.replace r
      filter_upwards [s.chains] with _ c
      filter_upwards [c] with _ c
      rw [c.2.1, Matrix.one_mul]
      rfl

end Scene

theorem Dais.globe (h : Dais l i δ) (t : Radar.Tuning k d) : Radar.Globe l i d where
  tuning := t
  turn := h.patch.mono fun p => p.turn
  view v hv := Scene.view (y := v) (δ := δ) ⟨h, t, hv⟩
  right_inv := by
    filter_upwards [t.pair, h.patch] with _ q p
    intro x hx
    simp only [Radar.χ, Radar.κ, Function.comp_apply, q.left_inv _]
    exact p.right (hx.trans (by norm_num))

/-! ## Radar flatness

Here `baseline` is the raw principal part in radar coordinates, i.e.
`native` pushed through the tuning. For axis rates, think in three steps,
starting at such a raw matrix in vertex coordinates on the axis, where
there's exact proportionality to Minkowski.

* Swing out to a spatial point, costing the radius.
* Deform by tuning pushforward.
* Include slow corrections.

For the infinitesimal estimate, the full baseline is simply infinitesimally
close to Minkowski by raw estimates and near-identity of the tuning.
-/

theorem push_one (G : M) : pushMat 1 G = G := by simp [pushMat]

theorem push_sub (B F G : M) :
    pushMat B (F - G) = pushMat B F - pushMat B G := by simp [pushMat, mul_sub, sub_mul]

def center (v : X) : X := tx (v 0) 0

theorem center_norm (v : X) : ‖center v‖ ≤ ‖v‖ := by
  simpa [center, norm_tx] using norm_le_pi_norm v 0

theorem center_diff (v : X) : v - center v = tx 0 (sp v) := by
  ext j
  cases j using Fin.cases <;> simp [center]
  rfl

/-- Project off the Minkowski line. -/
def bend (G : M) := G - (-G 0 0) • η

theorem bend_clean (G : M) (t : ℝ) : bend (G - t • η) = bend G := by
  simp [bend, eta_apply]
  module

def baseline (w : Way) (j : UnitID) (r : Radar) (v : X) :=
  pushMat (jacmat r.front (r.back v)) (native w j (r.back v))

namespace Scene

variable (s : Scene l i δ d y)
include s
local notation "J" => jacmat d.front ∘ d.back
local notation "D" => baseline l.site.way i d
local notation "line" => native l.site.way i ∘ center ∘ d.back

theorem baseline_tiny : ∃ e : Hy ℝ, e ≺ 1 ∧ Clear k y e (fun v => D v - η) := by
  obtain ⟨c, t, g⟩ := s.small
  obtain ⟨e, te, hd, hc, _⟩ := join₃ s.tiny t t
  refine ⟨e, te, ?_⟩
  have u := lens_push (by ugrow [te]) (by jgrow []) (by jgrow [])
    (relax g hc) (relax (s.read (s.error s.zone)) hd)
  simp only [push_one] at u
  exact u

theorem swing : Clear k y R (fun v => N (d.back v) - (line) v) := by
  have f := s.back.clear s.cost
  have g : Clear k y 1 (fun v => center (d.back v)) :=
    sj_tx (f.apply 0) JAt.zero
  refine sj_comp_sub f g ?_ (h := N) ?_
  · simp only [Function.comp_apply, center_diff]
    exact sj_tx JAt.zero s.back.space
  intro x seg
  simp only [zoom_zero] at seg
  apply s.regular
  filter_upwards [s.zone, seg] with _ hz e
  simpa using (convex_closedBall (0 : X) 0.2).segment_subset
    (by simpa using hz) (by simpa using (center_norm _).trans hz) e

local notation "rate" => rr l.scale.K y + l.scale.a ^ 2

theorem rate_cost : rate ≲[β] 1 := by ugrow [length_bound k s.cost, l.scale.a_sub]

theorem deformation : Soft k y rate (fun v => D v - N (d.back v)) := by
  have j : Soft k y rate (fun v => (J) v - 1) :=
    relax (s.back.pull s.cost (s.front.jrate s.price)) (by ugrow [s.back.width y, rr_size k y])
  have n : Soft k y 1 (fun v => N (d.back v)) :=
    (s.read (s.regular s.zone)).mono_budget (Budget.base_le _)
  have r := lens_push (C := fun v => N (d.back v)) s.rate_cost (by jgrow []) n j
    (by simp only [sub_self]; exact JAt.zero)
  simp only [push_one] at r
  exact r

local notation "G" => d.G l.site.way i P

variable (hi : Ev (l.site.has i ∧ b = i.origin)) (c : Pattern.Bounds l b P)
include hi c

theorem correction : Soft k y (a ^ 2) (fun v => G v - D v) := by
  have h : Soft k y (a ^ 2) (fun v => P.g (χ v) - rawG W b (χ v)) := by
    refine s.back.pull s.cost
      (u := fun z => P.g ((W).chart i z) - rawG W b ((W).chart i z)) (c.core i z₀ ?_)
    filter_upwards [s.zone, hi] with _ hz hi using ⟨hi.1, hi.2, hz⟩
  apply Lens.replace (u := fun v =>
    (W).span i ^ 2 • pushMat (jacmat κ (χ v)) (P.g (χ v) - rawG W b (χ v)))
  · have t := s.inverse.jac
    simp only [Function.comp_def] at t
    unfold Lens Magnify pushMat
    fjgrow [t, h, (s.fare.span.1.mono l.level_le_sub)]
  · filter_upwards [hi, s.chains] with _ hi c
    filter_upwards [c] with v c
    rw [push_sub, smul_sub, hi.2]
    have q := c.2.2
    congr 1
    rw [baseline, native, q, push_mul, push_smul]
    rfl

theorem offLine : Soft k y rate (fun v => G v - (line) v) := by
  have h : Soft k y rate (fun v => G v - D v) :=
    relax (s.correction hi c) (by ugrow [rr_size k y])
  have n : Soft k y rate (fun v => N (d.back v) - (line) v) :=
    ((s.swing).mono_budget (Budget.base_le _)).mono (by ugrow [rr_size k y])
  have g := (h.add s.deformation).add n
  simp only [sub_add_sub_cancel] at g
  exact g

theorem flat : Radar.Flat l P i d y where
  tiny := by
    have h := s.correction hi c
    obtain ⟨e, t, g⟩ := s.baseline_tiny
    obtain ⟨m, hm, ha, hg, _⟩ := join₃ (x := a) (by ugrow [l.scale.a_sub]) t t
    have u : Clear k y a (fun v => G v - D v) := by
      refine ⟨fun n => ⟨(h.jet n).cd, ?_⟩, h.sm_if⟩
      ugrow [(h.jet n).bound, l.scale.a_sub]
    have r := (relax u ha).add (relax g hg)
    simp only [sub_add_sub_cancel] at r
    exact ⟨m, hm, r⟩
  near := by
    apply Lens.replace (u := fun v => bend (G v - (line) v))
    · unfold bend
      jgrow [s.offLine hi c]
    · filter_upwards [s.patch, s.back.close, slack s.zone] with _ p q hz
      filter_upwards [(q.cd.continuous.norm.tendsto y).eventually (gt_mem_nhds hz)] with v hv
      obtain ⟨t, eq⟩ := p.axis ((center_norm _).trans_lt hv)
      simp only [Function.comp_apply, center, eq, bend_clean]
      rfl

end Scene

end

/-!
# Radar existence

On each focus chart we can calibrate and reach matching, including for phases.
For eikonal errors, in the core we use the flatness; further out we use both
straightening identities.
-/

open WJ Ultra EAlg Stab.Laser Stab.Laser.Focus
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

local notation "D" => Way.L

/-! ## Conical phases of the raw geometry -/

section
open Stab.Laser.Ray Stab.Laser.Polar.Reef

def half (j : Bool) : Half := if j then .back else .out

def lift (j : Bool) := signed (half j)

theorem focus {z : X} (h : ‖z‖ < 2 * D) : z ∈ dia (15 * D) := by
  have g : |z 0| ≤ ‖z‖ := norm_le_pi_norm z 0
  change |z 0| + 2 * radius z < 15 * D
  rlinear [h, radius_cap z, g, Route.len_pos]

theorem focus_max {z : X} (h : ‖z‖ < 2 * D) : z ∈ dia Way.maxT :=
  dia_mono (by norm_num [Way.maxT, Way.L]) (focus h)

theorem circle {z : X} (h : ‖z‖ < 2 * D) (r : 0 < radius z) (j : Bool) :
    lift j z ∈ Way.circle := by
  have q : sp z ≠ 0 := rad_pos_iff.mp r
  refine ⟨signed_mem _ (focus h) q, ?_⟩
  simp [lift, signed, Pnt.u, rad_smul, rad_dir q, Half.abs_sign]

def remainder (W : Way) (i : UnitID) :=
  (W.inlet i 0).c.cone.phaseRem

theorem expansion {s : Site} {i : UnitID} (p : Patch s.way i)
    (wet : ∃ f, s.way.Wet i f) (j : Bool)
    {z : X} (hz : ‖z‖ < 2 * D) (r : 0 < radius z) :
    rawPhase s i j (s.way.chart i z) - cone j z =
      radius z ^ 2 * remainder s.way i (lift j z) := by
  obtain ⟨f, wet⟩ := wet
  let c := (s.way.inlet i f).c
  change (c.cone.launch (lift j (c.toChart (s.way.zoom i (s.way.chart i z))))).t - _ =
    _ * c.cone.phaseRem _
  have m := focus_max hz
  have g : c.toChart (s.way.zoom i (s.way.chart i z)) = z :=
    (p.good.inlet_toChart p.has _ ⟨z, m, rfl⟩).trans
      (p.left (hz.trans (by norm_num [Way.L])))
  have n : lift j z ∈ Fleet.polar c.maxT :=
    signed_mem _ m (rad_pos_iff.mp r)
  have e := (p.good.inlet_core p.has wet).star.phase_expansion n
  rw [g]
  change (c.cone.launch _).t = (_ : ℝ) at e
  rw [e]
  have hs : (half j).sign = - sign j := by cases j <;> norm_num [half, sign, Half.sign]
  have rs : (lift j z).r ^ 2 = radius z ^ 2 := by
    cases j <;> simp [half, lift, signed, Pnt.r, Half.sign, radius]
  rw [rs]
  change z 0 - (half j).sign * radius z + _ - (z 0 + sign j * radius z) = _
  rw [hs, neg_mul, sub_neg_eq_add, add_sub_cancel_left]

theorem lane {s : Site} {i : UnitID} {b : Bool} (p : Patch s.way i) (hi : b = i.origin)
    {x : X} (hx : x ∈ s.way.diamond i Way.maxT) (a : Aperture s b x) :
    rawPhase s i (incoming s b x) =ᶠ[𝓝 x] s.way.phase b := by
  subst b
  obtain ⟨j, l, q, -⟩ := a
  have tile := p.good.diamond_tile p.has le_rfl hx
  obtain rfl := (p.good.tile_own p.has rfl tile q).symm
  filter_upwards [p.good.near_on q, (p.good.diamond_open p.has le_rfl).mem_nhds hx]
    with y v hy
  have e := p.good.inlet_phase v.1 hy 0
  rw [rawPhase]
  unfold Way.leg at e
  split at e
  · rename_i w
    have k := v.2.mp w
    rw [incoming, p.good.index_eq q, p.good.label_eq q, ite_eq_left k]
    exact e
  · rename_i w
    have k := v.2.not.mp w
    rw [incoming, p.good.index_eq q, p.good.label_eq q, ite_eq_right k]
    exact e

end

variable {l : Loc} {b : Bool} {P : Hy Pattern} {i : Hy UnitID}
variable {δ : Hy ℝ} {d : Hy Radar} {y : Hy X}

local notation "Λ" => Budget.base
local notation "β" => l.scale.sub
local notation "W" => l.site.way
local notation "K" => l.scale.K
local notation "k" => l.scale
local notation "a" => l.scale.a
local notation "R" => rr l.scale.K y
local notation "χ" => d.χ l.site.way i
local notation "κ" => d.κ l.site.way i
local notation "z₀" => d.back y

def pair (s : Site) (p : Pattern) (j : UnitID) : Route.Phases :=
  fun e => p.φ j e ∘ s.way.chart j

def router (s : Site) (p : Pattern) (j : UnitID) : Radar :=
  Route.radar s.K (pair s p j)

/-! ## Charge estimates -/

local notation "pp" => pair l.site P i

theorem raw_cost (h : Dais l i δ) (wet : Ev (∃ f, (W).Wet i f)) {z : Hy X}
    (hz : Ev (Route.On K z)) (j : Bool) :
    Clear k z (δ * rr K z ^ 2)
      (fun v => rawPhase l.site i j ((W).chart i v) - cone j v) := by
  have len := far_length (l := l) (hz.mono fun u => u.2)
  have bnd : Ev (‖z‖ < 2 * D) := hz.mono fun u => u.1.trans_lt (by norm_num [Way.L])
  have h1 : ‖z‖ ≲ 1 := by ugrow [bnd]
  have eq : rr K z ≲[Λ] radius z := by ugrow [len]
  have pos := len.mono And.right
  have dir := mag_dir 1 pos eq
  have rad := mag_radius 1 pos eq
  have pol : Clear k z 1 (lift j) := by
    unfold lift Ray.signed
    exact (clear_id _ h1 |>.apply 0).prodMk (by
      have b := radius_le z
      unfold radius at rad b
      jgrow [dir, rad, b, h1])
  have arm : Clear k z δ (fun v => remainder W i (lift j v)) := by
    apply pol.comp_left
    simp only [zoom_zero]
    apply h.fine.phaseRem
    filter_upwards [bnd, pos] with _ hz hp using circle hz hp j
  apply Lens.replace (u := fun v => radius v ^ 2 * remainder W i (lift j v))
  · jgrow [arm, rad, len]
  · filter_upwards [h.patch, wet, bnd, pos] with _ p wet hz hp
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz),
      continuous_radius.continuousAt.eventually (lt_mem_nhds hp)]
      with _ h r using expansion p wet j h r

theorem baseline_of_slack {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → E)} {A B : Hy ℝ} {z : Hy X}
    (h : Soft k z A f) (r : A ≺[β] B) :
    Clear k z B f := by
  refine ⟨fun n => ⟨(h.jet n).cd, ?_⟩, h.sm_if⟩
  ugrow [(h.jet n).bound, r]

variable (l b P i) in
abbrev Core := Pattern.Core l b (l.site.way.base b) P.g P i

section

variable (h : Dais l i δ) (p : Core l b P i)

include p in
theorem charge_error {z : Hy X} (hz : Ev (Route.On K z)) (j : Bool) :
    Soft k z (a ^ 2 * rr K z) (fun v => pp j v - rawPhase l.site i j ((W).chart i v)) := by
  have on := hz.mono fun g => g.1
  have far := hz.mono fun g => g.2
  have g := ((p.at_z z on).far far).phase j
  exact g.mono (by ugrow [far_length far])

include p h

theorem charges (wet : Ev (∃ f, (W).Wet i f)) : Route.Charges l pp where
  tiny z hz := by
    obtain ⟨m, t, hd, ha, _⟩ := join₃ h.tiny (y := a) (by ugrow [l.scale.a_sub]) h.tiny
    refine ⟨m, t, fun j => ?_⟩
    have cost : ‖z‖ ≲ 1 := by ugrow [hz.mono fun u => u.1]
    have u := (raw_cost h wet hz j).mono (B := m * rr K z) (by ugrow [hd, length_bound k cost])
    have g := baseline_of_slack (charge_error p hz j) (B := a * rr K z)
      (by ugrow [l.scale.a_sub, rr_ne k z, l.scale.a_pos])
    have g := (g.mono (by ugrow [ha])).add u
    simp only [sub_add_sub_cancel] at g
    exact g
  rate z hz j := by
    have g := (charge_error p hz j).mono (B := rr K z * (rr K z + a ^ 2))
      (by ugrow [rr_size k z])
    have u := ((raw_cost h wet hz j).mono_budget (Budget.base_le β))
    have g := g.add (u.mono (by ugrow [h.tiny, rr_size k z]))
    simp only [sub_add_sub_cancel] at g
    exact g

end

/-! ## The range of matching -/

abbrev Beam (l : Loc) (y : Hy X) :=
  Ev (‖y‖ ≤ Way.L / 4 ∧ FarY l.scale.K y)

namespace Beam

variable (g : Beam l y)
include g

theorem here : Ev (‖y‖ ≤ 0.15) :=
  g.mono fun v => v.1.trans (by norm_num [Way.L])

theorem far : Ev (Far K y) := by
  unfold Beam FarY at g
  unfold Far
  ugrow [g, l.scale.huge.log.one_strict, l.scale.log_pos]

theorem radius_eq : Ev (R = radius y) := (far_length g.far).mono And.left

theorem pos : Ev (0 < radius y) := (far_length g.far).mono And.right

variable (t : Radar.Tuning l.scale d)
include t

theorem zone : Ev (‖z₀‖ ≤ D) :=
  (Route.pull_zone (warp_back t) g).mono fun v => v.1.le.trans (by norm_num [Way.L])

theorem lit : Ev (Far K z₀) :=
  (Route.pull_zone (warp_back t) g).mono fun v => v.2.2

theorem length : radius z₀ ≐ R := by
  ugrow [g.radius_eq, (warp_back t).radius' y]

theorem glow (c : Core l b P i) : Pattern.Glow l b P.g P i z₀ :=
  (c.at_z z₀ (g.zone t)).far (g.lit t)

end Beam

theorem cone_zone (v : X) (j : Bool) (hv : ‖v‖ ≤ D / 4) : |cone j v| ≤ D := by
  rw [cone]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (radius_nonneg _)]
  have h : |sign j| = 1 := by cases j <;> simp [sign]
  rw [h]
  have p : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
  rlinear [hv, p, radius_cap v, Route.len_pos]

theorem trace_variation (c : Core l b P i)
    {u v : Hy ℝ} (hu : Ev (|u| ≤ D)) (hv : Ev (|v| ≤ D)) {n : Hy (V 3)}
    (hn : Ev (rad n = 1)) (j : Bool) :
    ‖P.tr i j u n - P.tr i j v n‖ ≲[β] u - v := by
  refine (variation (f := fun t => P.tr i j t n) (A := 1) ?_).trans (by ugrow [])
  intro z hz
  have h := c.trace z (sign j • n) (by
    filter_upwards [hu, hv, hn, hz] with _ hu hv hn hz
    constructor
    · exact abs_le.mpr ((convex_Icc (-D) D).segment_subset (abs_le.mp hu) (abs_le.mp hv) hz)
    · rw [rad_smul, hn]
      cases j <;> simp [sign])
  have g : SmoothJetAt β 1 (fun t => P.trace i (t, sign j • n)) z := by
    apply h.comp_centered (f := fun t => (t, sign j • n))
    simp only [Prod.mk_sub_mk, sub_self]
    exact (Encoding.offset _ _).prodMk .zero
  apply JAt.jet (s := True)
  unfold Pattern.tr
  jgrow [g]

namespace Beam
variable (g : Beam l y) (t : Radar.Tuning l.scale d) (c : Core l b P i)
variable (j : Bool)
include g t

local notation "n" => dir (sp y)
local notation "tr₀" => P.tr i j (d.back y 0) (dir (sp (d.back y)))
local notation "tr₁" => P.tr i j (cone j y) (dir (sp y))
local notation "r" => radius (d.back y)
local notation "A" => P.branch l.site b j (l.site.way.chart i (d.back y))

theorem time : z₀ 0 - cone j y ≲ R := by
  have u : Ev (|z₀ 0 - y 0| ≤ 0.001 * radius y) :=
    t.pair.mono fun p => (norm_le_pi_norm (z₀ - y) 0).trans (p.back.near _)
  unfold cone
  simp only [← sub_sub]
  ugrow [u, g.radius_eq]

omit g in
theorem change_radius : r - radius y ≲[β] R * (R + a ^ 2) := by
  have u : Ev (|r - radius y| ≤ radius (z₀ - y)) := .of_forall (abs_rad_sub_rad_le _ _)
  ugrow [u, radius_le (z₀ - y), (t.back.rate y).value]

include c

theorem turn_trace : ‖tr₀ - tr₁‖ ≲[β] R := by
  have hn : Ev (rad n = 1) := g.pos.mono fun u => rad_dir (rad_pos_iff.mp u)
  have z : Ev (|z₀ 0| ≤ D) := (g.zone t).mono fun h => (norm_le_pi_norm _ 0).trans h
  have tr := trace_variation c z (g.mono fun u => cone_zone y j u.1) hn j
  have e : Ev (‖tr₀ - tr₁‖ = ‖P.tr i j (z₀ 0) n - tr₁‖) :=
    t.pair.mono fun p => by rw [p.back.dir]
  ugrow [e, tr, g.time t j]

theorem axis : ‖radius y • A - tr₁‖ ≲[β] R + a ^ 2 := by
  have glow := g.glow t c
  have u := glow.amp.val
  simp only [Function.comp_apply, lens_zero] at u
  have est : Ev (‖radius y • A - tr₁‖ ≤
      ‖r - radius y‖ * ‖P.A ((W).chart i z₀)‖ + (‖r • A - tr₀‖ + ‖tr₀ - tr₁‖)) := by
    apply Ev.of_forall
    intro
    refine (norm_sub_le_norm_sub_add_norm_sub _ (r • A) _).trans
      (add_le_add ?_ (norm_sub_le_norm_sub_add_norm_sub _ tr₀ _))
    rw [norm_sub_rev, ← sub_smul, norm_smul]
    gcongr
    unfold Pattern.branch
    split
    · exact le_rfl
    · simp
  have h1 : ‖r - radius y‖ * ‖P.A ((W).chart i z₀)‖ ≲[β] R + a ^ 2 := by
    ugrow [change_radius (y := y) t, u, g.length t]
  have h2 : ‖r • A - tr₀‖ ≲[β] R + a ^ 2 := by
    ugrow [glow.axis j, g.length t, rr_size k y]
  ugrow [est, h1, h2, g.turn_trace t c j, rr_size k y]

end Beam

theorem from_lane (l : Loc) (b : Bool) (x : Hy X) :
    ∃ j : Bool, Ev (incoming l.site b x = j) := by
  by_cases e : Ev (incoming l.site b x = true)
  · exact ⟨_, e⟩
  · exact ⟨false, (ev_not.mpr e).mono Bool.eq_false_iff.mpr⟩

namespace Scene

variable (s : Scene l i δ d y)
include s

theorem sharp (g : Beam l y) (c : Core l b P i)
    (hi : Ev (l.site.has i ∧ b = i.origin))
    (phase : ∀ j : Bool, Ev (P.φ i j ∘ d.χ l.site.way i =ᶠ[𝓝 y] cone j)) :
    Radar.Sharp l b P i d y where
  phase := phase
  axis := g.axis s.tuning c
  carrier ap := by
    obtain ⟨j, ej⟩ := from_lane l b (χ y)
    have glow := g.glow s.tuning c
    have br : Ev (P.Φ =ᶠ[𝓝 (χ y)] P.φ i j) := by
      have u : Ev (P.Φ =ᶠ[𝓝 (χ y)] P.φ i (incoming l.site b (χ y))) :=
        glow.branch ap
      filter_upwards [u, ej] with _ u ej; rwa [ej] at u
    constructor
    · filter_upwards [br, ej, phase j, s.continuous] with _ e ej q h
      rw [ej]
      exact (e.comp_tendsto h).trans q
    have v : Soft k z₀ (a ^ 2 * radius z₀)
        (fun w => pp j w - rawPhase l.site i j ((W).chart i w)) := glow.phase j
    apply Lens.replace (relax (s.back.pull s.cost v) (by ugrow [g.length s.tuning]))
    filter_upwards [s.patch, ap, hi, g.zone s.tuning, br, ej, s.continuous]
      with _ p ap hi z e ej ct
    have m := lane (x := χ y) p hi.2 ⟨z₀, focus_max (z.trans_lt (by norm_num [Way.L])), rfl⟩ ap
    rw [ej] at m
    exact (e.sub m.symm).comp_tendsto ct

end Scene

/-! ## Eikonal errors -/

theorem pull_grad {f : X → ℝ} {g : X → X} {x : X}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    grad (f ∘ g) x = (jacmat g x)ᵀ *ᵥ grad f (g x) :=
  congrArg Prod.snd (j1_comp hf hg)

theorem null {v : X} (r : 0 < radius v) (j : Bool) :
    symb (eta 4) (grad (cone j) v) = 0 := by
  rw [grad_cone r, symb_dot_mulVec]
  change bil (eta 4) _ _ = 0
  rw [bil_eta_tx, ← rad_sq, rad_smul, rad_dir (rad_pos_iff.mp r)]
  cases j <;> norm_num [sign]

theorem core_width (h : Ev (¬FarY K y)) :
    K * R ≐[β] 1 := by
  unfold FarY at h
  ugrow [h, rr_size k y, l.scale.K_pos, l.scale.log_slim.1.mono l.scale.slim_le]

theorem core_price (h : Ev (¬FarY K y)) :
    R + a ^ 2 ≲[β] a ^ 2 / (K * R) := by
  ugrow [core_width h, l.scale.a_pow, l.scale.a_sub]

theorem core_eik (flat : Radar.Flat l P i d y)
    (h : Ev (¬FarY K y)) (r : Ev (0 < radius y)) (j : Bool) :
    symb (d.G W i P y) (grad (cone j) y) ≲[β] a ^ 2 / (K * R) := by
  suffices symb (bend (d.G W i P y)) (grad (cone j) y) ≲[β] R + a ^ 2 by
    have e : Ev (symb (bend (d.G W i P y)) (grad (cone j) y) =
        symb (d.G W i P y) (grad (cone j) y)) := by
      filter_upwards [r] with _ r
      rw [bend, symb_sub, symb_smul, null r, mul_zero, sub_zero]
    ugrow [this, e, core_price h]
  have g : ‖bend (d.G W i P y)‖ ≲[β] R + a ^ 2 := flat.near.value
  simp only [symb_dot_mulVec]
  have v : ‖grad (cone j) y‖ ≲[β] 1 := (mag_grad_cone 1 r (.refl _) j).value
  have x : SmoothJetAt β 1 (fun _ : X => grad (cone j) y) 0 := .const v
  have m : SmoothJetAt β (R + a ^ 2) (fun _ : X => bend (d.G W i P y)) 0 := .const g
  have e := (x.bilinear FCalc.dot (m.bilinear FCalc.mulVec x)).val
  change ‖grad (cone j) y ⬝ᵥ (bend (d.G W i P y) *ᵥ grad (cone j) y)‖ ≲[β] _ at e
  ugrow [e]

namespace Scene
variable (s : Scene l i δ d y)
include s

theorem descend {f g : Hy (X → ℝ)}
    (e : Ev (f ∘ χ =ᶠ[𝓝 y] g)) : Ev (f =ᶠ[𝓝 (χ y)] g ∘ κ) := by
  filter_upwards [s.view.cd, s.view.left_inv, s.right, e] with _ c j r e
  have t : Tendsto κ (𝓝 (χ y)) (𝓝 y) := by
    have v := c.2.continuousAt.tendsto
    rwa [j] at v
  exact (r.symm.fun_comp _).trans (e.comp_tendsto t)

theorem eik (g : Beam l y) (c : Core l b P i) (w : Radar.Sharp l b P i d y) (j : Bool) :
    symb (d.G W i P y) (grad (cone j) y) ≲[β] a ^ 2 / (K * R) := by
  have eq : Ev (symb (d.G W i P y) (grad (cone j) y) =
      (W).span i ^ 2 * symb (P.g (χ y)) (grad (P.φ i j) (χ y))) := by
    filter_upwards [s.descend (w.phase j), s.view.cd, s.view.left_inv, g.pos] with _ e cd h r
    have c : DifferentiableAt ℝ (cone j) (κ (χ y)) := by
      rw [h]
      exact (cd_cone (n := ∞) r j).differentiableAt (by simp)
    rw [Radar.G, symb_smul, symb_push, grad_congr e,
      pull_grad c (cd.2.differentiableAt (by simp)), h]
  have v : symb (P.g (χ y)) (grad (P.φ i j) (χ y)) ≲[β] _ :=
    (g.glow s.tuning c).eik j
  ugrow [eq, v, s.back.width y, s.fare.span.1.mono l.level_le_sub]

end Scene

theorem clear (h : Dais l i δ) (hi : Ev (l.site.has i ∧ b = i.origin))
    (c : Core l b P i) (bounds : Pattern.Bounds l b P)
    (wet : Ev (∃ f, (W).Wet i f)) :
    Radar.Clear l b P i (router l.site P i) := by
  let d' : Hy Radar := router l.site P i
  have q := charges h c wet
  have s : ∀ {v : Hy X}, Ev (‖v‖ ≤ 0.15) → Scene l i δ d' v := fun hv => ⟨h, q.tuning, hv⟩
  have sharp (v : Hy X) (hv : Beam l v) : Radar.Sharp l b P i d' v :=
    (s hv.here).sharp hv c hi (q.calibration hv)
  refine ⟨h.globe q.tuning, ?_, fun v hv => (s hv).flat hi bounds, ?_, sharp⟩
  · intro v hv
    exact ⟨_, h.tiny, h.zoom (hv.mono fun hv => hv.trans_lt (by norm_num))⟩
  intro v j hv
  have s := s (v := v) (hv.mono fun hv => hv.1.trans (by norm_num [Way.L]))
  by_cases e : Ev (FarY K v)
  · have g : Beam l v := (hv.mono And.left).and e
    exact s.eik g c (sharp v g) j
  · exact core_eik (s.flat hi bounds) (ev_not.mpr e) (hv.mono And.right) j

theorem radar (h : l.Climate) (p : Pattern.Canon l b P) (bounds : Pattern.Bounds l b P)
    (wet : ∀ j : Hy UnitID, Ev (l.site.has j) → Ev (∃ f, (W).Wet j f)) :
    Radar.All l b P (router l.site P) where
  clear j hj := by
    obtain ⟨_, q⟩ := dais h (hj.mono And.left)
    exact clear q hj (p.core j hj) bounds (wet j (hj.mono And.left))
  echo := by
    filter_upwards [h.rig.good, p.echo_phase, l.scale.K_pos, Route.pit_pos l] with _ g e m r
    have u : (W).Repeat (l.site.ticks : ℤ) := by
      have u := g.repeat_echo 1
      rw [one_mul] at u
      exact u
    intro j hj eb
    apply Route.echo m r
    intro z hz leg
    simp only [pair, Function.comp_apply, u.chart hj]
    exact e j hj eb z hz.1 hz.2 leg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Munx
