module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Ball
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Windows
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.InverseSquareRoots
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.Tropical.Matrix

/-!
# Motion and instantaneous scene geometry

The OK bounds on displacement imply positions are a global
near-identity bijection before placement by a chart. Chart motion,
material impulse, Jacobians (including abstract scenes),
and the guarded curvature term.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Filter
open scoped FastCol FastMatrix FastNormed Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

section Motion

lemma EvalParams.Lneg_lt (e : EvalParams) {n : ℕ} (hn : n ≠ 0) : e.L⁻¹ ^ n < 1 :=
  pow_lt_one₀ e.Linv_pos.le e.Linv_lt hn

/-! ## Parcel positions in reference coordinates -/

variable {e : EvalParams} {w : State}

namespace State.OK

variable (hw : w.OK e) (b : Bool)
include hw

theorem supp_x : InTube (w.x b) (3 / 4) :=
  .of_zero fun _ hp => congrArg Prod.fst ((hw.supp b).eq_zero hp)

theorem supp_N : InTube (w.N b) (3 / 4) :=
  .of_zero fun _ hp => congrArg Prod.snd ((hw.supp b).eq_zero hp)

theorem X_off {p} (hp : p ∉ tube (3 / 4)) : w.X b p = p := by
  rw [X, (hw.supp_x b).eq_zero hp, add_zero]

theorem X_period (p) : w.X b (p + asymptoticUnitVec 2) = w.X b p + asymptoticUnitVec 2 := by
  rw [X, X, (hw.bx b).periodic, add_right_comm]

theorem X_int {i} (hi : i ∈ cInt) (p) :
    w.X b (p + i • asymptoticUnitVec 2) = w.X b p + i • asymptoticUnitVec 2 := by
  rw [X, X, (hw.bx b).periodic_int hi, add_right_comm]

theorem X_norm : ∀ p q, ‖w.X b p - w.X b q‖ = ‖p - q‖ :=
  (um_perturb (e.Lneg_lt (by decide : (6 : ℕ) ≠ 0)) (hw.lip b)).1

theorem X_bij : Function.Bijective (w.X b) :=
  (um_perturb (e.Lneg_lt (by decide : (6 : ℕ) ≠ 0)) (hw.lip b)).2

theorem X_mem {s} (hs : 3 / 4 ≤ s) {p} : w.X b p ∈ tube s ↔ p ∈ tube s := by
  have hoff {p} (hp : p ∉ tube s) := hw.X_off b (fun h => hp (tube_mono hs h))
  constructor
  · intro h
    by_contra hp
    exact hp ((hoff hp) ▸ h)
  · intro h
    by_contra hp
    exact hp (by rw [(hw.X_bij b).injective (hoff hp)]; exact h)

theorem X_regular : Regular (w.X b) := RegularOn.id.add (hw.bx b).reg

theorem X_jac (p) : jacobianWithin univ (w.X b) p = 1 + jacobianWithin univ (w.x b) p := by
  rw [← jacobianWithin_id p]
  exact jacobianWithin_add differentiableAt_id ((hw.bx b).reg.atPoint.diff)

theorem dx_small (p) : ‖jacobianWithin univ (w.x b) p‖ < 1 :=
  (hw.dx b p).trans_lt (e.Lneg_lt (by decide))

theorem X_jac_close (p) : ‖jacobianWithin univ (w.X b) p - 1‖ < 1 := by
  rw [hw.X_jac, add_sub_cancel_left]
  exact hw.dx_small b p

theorem X_jac_norm (p) : ‖jacobianWithin univ (w.X b) p‖ ≤ 1 :=
  (um_eq_one (hw.X_jac_close b p)).le

theorem X_norm_det (p) : ‖(jacobianWithin univ (w.X b) p).det‖ = 1 :=
  um_eq_one (MatRules.det_near (hw.X_jac_close b p))

theorem X_inv_norm (p) : ‖(jacobianWithin univ (w.X b) p)⁻¹‖ ≤ 1 :=
  (norm_inv_matrix_unit (hw.X_norm_det b p).ge (hw.X_jac_norm b p)).trans_eq (one_pow _)

theorem X_det (p) : (jacobianWithin univ (w.X b) p).det ≠ 0 :=
  norm_ne_zero_iff.mp ((hw.X_norm_det b p).symm ▸ one_ne_zero)

end State.OK

namespace Chart

variable {Y : Bool → AsymptoticVector3 → AsymptoticVector3}

theorem motion_image (hw : w.OK e) {s} (hs : 3 / 4 ≤ s) :
    image (motion Y w) s = image Y s := by
  ext x
  rw [mem_image_iff, mem_image_iff]
  constructor
  · rintro ⟨b, p, hp, rfl⟩
    exact ⟨_, _, (hw.X_mem b hs).mpr hp, rfl⟩
  · rintro ⟨b, q, hq, rfl⟩
    obtain ⟨p, rfl⟩ := (hw.X_bij b).surjective q
    exact ⟨b, p, (hw.X_mem b hs).mp hq, rfl⟩

variable (hY : Chart Y)
include hY

theorem motion_jac (hw : w.OK e) (b p) :
    jacobianWithin univ (motion Y w b) p =
      jacobianWithin univ (Y b) (w.X b p) * jacobianWithin univ (w.X b) p :=
  jacobianWithin_comp (hY.reg b).atPoint.diff (hw.X_regular b).atPoint.diff

theorem motion_chart (hw : w.OK e) : Chart (motion Y w) where
  reg b := (hY.reg b).comp (hw.X_regular b) (fun _ _ => mem_univ _)
  periodic b p := by rw [motion, motion, hw.X_period, hY.periodic]
  inj {b b' p p'} hp hp' he := by
    obtain ⟨rfl, i, hi, h⟩ := hY.inj ((hw.X_mem b (by norm_num)).mpr hp)
      ((hw.X_mem b' (by norm_num)).mpr hp') he
    exact ⟨rfl, i, hi, (hw.X_bij b).injective (h.trans (hw.X_int b hi p).symm)⟩
  det b _ hp := by
    rw [hY.motion_jac hw, Matrix.det_mul]
    exact mul_ne_zero (hY.det b ((hw.X_mem b (by norm_num)).mpr hp)) (hw.X_det b _)

/-! ## Impulse -/

theorem jac_int (b) {i} (hi : i ∈ cInt) : Function.Periodic
    (jacobianWithin univ (Y b)) (i • asymptoticUnitVec 2) :=
  jacobianWithin_periodic (hY.periodic_int b hi)

theorem regular_jac (b) : Regular (jacobianWithin univ (Y b)) := (hY.reg b).cjac uniqueDiffOn_univ

theorem reg_invJac (b) : RegularOn (fun p => (jacobianWithin univ (Y b) p)⁻¹) (tube (17 / 20)) :=
  ((hY.regular_jac b).mono (subset_univ _)).matInv fun _ hp =>
    hY.det b (tube_mono (by norm_num) hp)

lemma mulVec_injective (b) {p} (hp : p ∈ tube (9 / 10)) :
    Function.Injective (jacobianWithin univ (Y b) p).mulVec :=
  Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hY.det b hp)))

omit hY

/-- Physical components of the pushed one-form at the labels. -/
def components (Y N : Bool → AsymptoticVector3 → AsymptoticVector3)
    (b : Bool) (p : AsymptoticVector3) :=
  ((jacobianWithin univ (Y b) p)⁻¹)ᵀ *ᵥ N b p

variable {N : Bool → AsymptoticVector3 → AsymptoticVector3}

theorem supp_components {s b} (hs : InTube (N b) s) :
    InTube (components Y N b) s :=
  .of_zero fun _ hp => by rw [components, hs.eq_zero hp, Matrix.mulVec_zero]

theorem supp_impulse' {s} (hs : ∀ b, InTube (N b) s) :
    Function.support (impulse Y N) ⊆ image Y s :=
  supp_push fun b => supp_components (hs b)

theorem impulse_off (hw : w.OK e) {x} (hx : x ∉ image Y (3 / 4)) :
    impulse Y w.N x = 0 :=
  by_contra fun h => hx (supp_impulse' hw.supp_N h)

include hY

theorem components_periodic (hw : w.OK e) (b i) (hi : i ∈ cInt) :
    Function.Periodic (components Y w.N b) (i • asymptoticUnitVec 2) := by
  intro p
  rw [components, hY.jac_int b hi, (hw.bN b).periodic_int hi, components]

theorem impulse_at (hw : w.OK e) (b) {p} (hp : p ∈ tube (17 / 20)) :
    impulse Y w.N (Y b p) = ((jacobianWithin univ (Y b) p)⁻¹)ᵀ *ᵥ w.N b p :=
  hY.push_at (hY.components_periodic hw) b hp

theorem pull_impulse (hw : w.OK e) (b) {p} (hp : p ∈ tube (17 / 20)) :
    (jacobianWithin univ (Y b) p)ᵀ *ᵥ impulse Y w.N (Y b p) = w.N b p := by
  have hd := hY.det b (tube_mono (by norm_num) hp)
  rw [hY.impulse_at hw b hp, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.transpose_one,
    Matrix.one_mulVec]

theorem bounded_impulse (hw : w.OK e) :
    Bornology.IsBounded (Function.support (impulse Y w.N)) :=
  (hY.bounded_image _).subset (supp_impulse' hw.supp_N)

theorem regular_impulse (hw : w.OK e) : Regular (impulse Y w.N) :=
  hY.regular_push
    (fun b => (hY.reg_invJac b).transpose.mulVec ((hw.bN b).reg.mono (subset_univ _)))
    (hY.components_periodic hw)
    (fun b _ hp => supp_components (hw.supp_N b) hp.2)

end Chart

end Motion

/-!
## Scene Jacobians

Banded nominal matrices and admissible state give a small
Jacobian perturbation.
-/

open scoped DiffRules MatRules

section Jac

/-! ### Adjugate -/

private lemma adj_small {Z : AsymptoticMatrix3} (h : ‖Z‖ ≤ 1) :
    ‖(1 + Z).adjugate - 1‖ ≤ ‖Z‖ := by
  have hd := MatRules.det_sub (1 + Z) 1
  rw [add_sub_cancel_left, Matrix.det_one] at hd
  have eq := Matrix.adjugate_mul (1 + Z)
  rw [mul_add, mul_one] at eq
  rw [← sub_eq_iff_eq_add.mpr eq.symm, sub_right_comm,
    ← show ∀ a : 𝓡, (a - 1) • (1 : AsymptoticMatrix3) = a • 1 - 1 by simp [sub_smul]]
  trop [h, hd]

lemma Band.adj {Z : AsymptoticVector3 → AsymptoticMatrix3} {r A} (h : Band r Z A) (ha : A ≤ 1) :
    Band r (fun p => (1 + Z p).adjugate - 1) A where
  pos := h.pos
  periodic p := by dsimp only; rw [h.periodic]
  ni := ((NearlyInternalOn.const _).add h.ni).adjugate.sub (NearlyInternalOn.const _)
  line p _ hv := ((Disc.const _).add (h.line p hv)).adjugate.sub (Disc.const _)
  bound p := (adj_small ((h.bound p).trans ha)).trans (h.bound p)

variable {e : EvalParams} {w : State}

/-! ### Composing at parcel positions -/

lemma Band.at_X {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {A} {f : AsymptoticVector3 → Y} (hf : Band e.R⁻¹ f A) (hw : w.OK e) (b) :
    Band e.R⁻¹ (fun p => f (w.X b p)) A := by
  refine hf.comp hf.pos (hw.X_regular b).ni
    (fun p => by dsimp; rw [hw.X_period, hf.periodic]) (fun p v hv => ?_)
  refine ((((Disc.const _).add (Disc.id.smul (Disc.const _))).add
    ((hw.bx b).line p hv)).sub (Disc.const _)).bdisc ?_
  intro z hz
  change ‖w.X b (p + z • v) - w.X b p‖ ≤ _
  rw [hw.X_norm, add_sub_cancel_left, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans hv

namespace Scene.OK

variable {k : Scene} (hk : k.OK e) (hw : w.OK e) (b : Bool)

include hk

lemma bA' : Band e.R⁻¹ (k.A b) e.L :=
  (hk.bA b).shrink (inv_pos.mpr e.R_pos) (by eval_bound e)

lemma bB' : Band e.R⁻¹ (k.B b) e.L :=
  (hk.bB b).shrink (inv_pos.mpr e.R_pos) (by eval_bound e)

include hw

lemma bAX : Band e.R⁻¹ (fun p => k.A b (w.X b p)) e.L :=
  (hk.bA' b).at_X hw b

lemma bBX : Band e.R⁻¹ (fun p => k.B b (w.X b p)) e.L :=
  (hk.bB' b).at_X hw b

lemma bJ : Band e.R⁻¹ (k.J w b) e.L :=
  ((hk.bAX hw b).matMul
    ((Band.const (hw.bx b).pos (norm_one (α := AsymptoticMatrix3)).le).add
      ((hw.bx b).cjac.rebind (fun p => (hw.dx_small b p).le)))).weaken (mul_one _).le

lemma bJ_sub_of {δ : ℝ}
    (hx : ∀ p, ‖w.x b p‖ ≤ e.L⁻¹ ^ 6 * δ)
    (hd : ∀ p, ‖jacobianWithin univ (w.x b) p‖ ≤ e.L⁻¹ ^ 6 * δ) :
    Band e.R⁻¹ (fun p => k.J w b p - k.A b p) (e.L⁻¹ ^ 4 * δ) := by
  have hn := (norm_nonneg _).trans (hd 0)
  have hd0 : 0 ≤ δ := nonneg_of_mul_nonneg_right hn (e.Lneg_pos 6)
  refine ((hk.bJ hw b).sub (hk.bA' b)).rebind fun p => ?_
  have hp : ‖w.X b p - p‖ ≤ e.L⁻¹ ^ 6 * δ := by simpa [State.X] using hx p
  rw [J, mul_add, mul_one, add_sub_right_comm]
  trop [e.one_lt, hd0, hp, (hk.bA b).norm_sub_le (w.X b p) p, (hk.bA b).bound (w.X b p), hd p]

/-- Improved derivative bound under an improved displacement bound
(including the gradient). -/
lemma bJ_dirDerivWithin {δ : ℝ} (hx : ∀ p, ‖w.x b p‖ ≤ e.L⁻¹ ^ 6 * δ)
    (hd : ∀ p, ‖jacobianWithin univ (w.x b) p‖ ≤ e.L⁻¹ ^ 6 * δ)
    (hr : 1 ≤ e.R * δ) (i) :
    Band e.R⁻¹ (dirDerivWithin univ (asymptoticUnitVec i) (k.J w b)) (e.L ^ 2 * (e.R * δ)) := by
  have hd0 := nonneg_of_mul_nonneg_right (zero_le_one.trans hr) e.R_pos
  have A := ((hk.bA b).dirDerivWithin_asymptoticUnitVec i).shrink (hw.bx b).pos (by eval_bound e)
  have D := (hk.bJ_sub_of hw b hx hd).dirDerivWithin_asymptoticUnitVec i
  refine ((A.weaken (by eval_bound e (And.intro hr hd0))).add
    (D.weaken (by eval_bound e hd0))).congr fun _ => ?_
  rw [(hk.bJ hw b).reg.atPoint.cdr.dirDerivWithin_sub
    ((hk.bA b).reg.atPoint.cdr), add_sub_cancel]

lemma bJ_sub : Band e.R⁻¹ (fun p => k.J w b p - k.A b p) (e.L⁻¹ ^ 4) := by
  simpa only [mul_one] using hk.bJ_sub_of hw b (δ := 1)
    (by simpa only [mul_one] using (hw.bx b).bound) (by simpa using hw.dx b)

lemma bZ : Band e.R⁻¹ (k.Z w b) (e.L⁻¹ ^ 3) :=
  ((hk.bJ_sub hw b).matMul (hk.bB' b)).weaken (by eval_bound e)

lemma bAdj : Band e.R⁻¹ (k.adj w b) (e.L⁻¹ ^ 3) :=
  (hk.bZ hw b).adj (by eval_bound e)

end Scene.OK

namespace Scene

variable (k : Scene) (hw : w.OK e) (b : Bool)
include hw

lemma J_off {p} (hp : p ∉ tube (3 / 4)) : k.J w b p = k.A b p := by
  have he : w.X b =ᶠ[𝓝 p] id :=
    (tube_closed.isOpen_compl.eventually_mem hp).mono fun _ => hw.X_off b
  rw [J, ← hw.X_jac, hw.X_off _ hp, jacobianWithin_congr he, jacobianWithin_id, mul_one]

lemma Z_off {p} (hp : p ∉ tube (3 / 4)) : k.Z w b p = 0 := by
  rw [Z, k.J_off hw _ hp, sub_self, zero_mul]

lemma adj_off {p} (hp : p ∉ tube (3 / 4)) : k.adj w b p = 0 := by
  rw [adj, k.Z_off hw _ hp, add_zero, Matrix.adjugate_one, sub_self]

end Scene

end Jac

/-!
## Scene stress

The guard ensures the denominator has unit size even where
the force is unused.
-/

variable {e : EvalParams} {k : Scene} {w : State} {F : Force}

private lemma guard_eq {x y : AsymptoticVector3} {a : 𝓡} (hy : max ‖y‖ ‖a‖ = 1)
    (h : ‖x - y‖ < 1) : max ‖x‖ ‖a‖ = 1 := by
  refine um_eq (x := (x, a)) (y := (y, a)) hy ?_
  simpa [Prod.norm_def]

lemma Force.OK.horizontal (hF : F.OK e) (b p) :
    ∃ u : AsymptoticVector3, u 2 = 0 ∧ max ‖u‖ ‖F.d b p‖ = 1 ∧ ‖F.W b p - u‖ ≤ e.L⁻¹ ^ 6 := by
  let u := F.W b p - (F.W b p 2) • asymptoticUnitVec 2
  have hu : ‖F.W b p - u‖ ≤ e.L⁻¹ ^ 6 := by
    simpa [u, norm_smul, norm_asymptoticUnitVec] using hF.thin b p
  exact ⟨u, by simp [u, asymptoticUnitVec],
    guard_eq (hF.guard b p) ((um_symm hu).trans_lt (e.Lneg_lt (by decide))), hu⟩

namespace Scene

lemma den_nonneg (k : Scene) (w : State) (F : Force) (b p) : 0 ≤ k.den w F b p :=
  add_nonneg (asymptoticVector_dot_self_nonneg _) (sq_nonneg _)

namespace OK

variable (hk : k.OK e) (hw : w.OK e) (hF : F.OK e) (b : Bool) (p : AsymptoticVector3)
include hk

/-- Horizontal test, with normalization. -/
lemma iso_horiz {v : AsymptoticVector3} (hv : v 2 = 0) :
    ‖k.h⁻¹ • (k.A b p *ᵥ v)‖ = ‖v‖ := by
  rw [norm_smul, norm_inv, hk.horiz _ _ _ hv, inv_mul_cancel_left₀
    (norm_ne_zero_iff.mpr hk.h_pos.ne')]

include hw hF

private lemma approximate {u} (hu : ‖F.W b p - u‖ ≤ e.L⁻¹ ^ 6) :
    ‖k.pushW w F b p - k.h⁻¹ • (k.A b p *ᵥ u)‖ ≤ e.L⁻¹ ^ 3 := by
  rw [pushW, ← smul_sub]
  trop [e.one_lt, hu, hk.h_inv, (hk.bJ_sub hw b).bound p, (hk.bJ hw b).bound p, (hF.bW b).bound p]

lemma guarded : max ‖k.pushW w F b p‖ ‖F.d b p‖ = 1 := by
  obtain ⟨u, hu, hg, hW⟩ := hF.horizontal b p
  refine guard_eq ?_ ((hk.approximate hw hF b p hW).trans_lt (e.Lneg_lt (by decide)))
  rwa [hk.iso_horiz _ _ hu]

lemma unit_den : ‖k.den w F b p‖ = 1 := by
  rw [den, norm_add_of_nonneg (asymptoticVector_dot_self_nonneg _) (sq_nonneg _),
    norm_dotProduct_self, norm_pow, ← Real.sqrt_eq_one, Real.sqrt_monotone.map_max,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact hk.guarded hw hF b p

lemma den_pos : 0 < k.den w F b p :=
  lt_of_le_of_ne' (k.den_nonneg ..)
    (norm_pos_iff.mp ((hk.unit_den hw hF b p).symm ▸ one_pos))

lemma bPushW : Band e.R⁻¹ (k.pushW w F b) 1 :=
  ((Band.const (hF.bW b).pos hk.h_inv).smul ((hk.bJ hw b).mulVec (hF.bW b))).rebind
    (fun p => (le_max_left ..).trans_eq (hk.guarded hw hF b p))

lemma bDen : Band e.R⁻¹ (k.den w F b) 1 := by
  unfold den
  simp only [sq]
  have hu := hk.bPushW hw hF b
  exact ((hu.dot hu).add ((hF.bd b).mul (hF.bd b))).weaken (one_mul _).le

lemma bDir : Band e.R⁻¹ (k.dir w F b) 1 := by
  have hd := hk.bDen hw hF b
  have hs : Band e.R⁻¹ (fun p => (csqrt (k.den w F b p))⁻¹) 1 := {
    pos := hd.pos
    periodic := hd.periodic.comp (fun x => (csqrt x)⁻¹)
    ni := hd.ni.csqrt.inv fun _ _ => (csqrt_pos.mpr (hk.den_pos hw hF b _)).ne'
    line := fun p _ hv => (invcsqrt_bdisc (hd.line p hv)
      (fun _ _ => ⟨k.den_nonneg .., hk.unit_den hw hF b _⟩)).disc
    bound := fun p => by
      rw [norm_inv, norm_csqrt (k.den_nonneg ..), hk.unit_den hw hF, Real.sqrt_one, inv_one]
  }
  exact (hs.smul (hk.bPushW hw hF b)).weaken (one_mul _).le

lemma bStress : Band e.R⁻¹ (k.stress w F b) (e.L * e.R) :=
  (((hk.bJ hw b).transpose.mulVec ((hk.bDir hw hF b).cjac.mulVec (hF.bW b))).weaken
    (by eval_bound e)).congr (fun _ => by rw [stress, jacobianWithin_mulVec])

lemma den_near (v : AsymptoticVector3) (d : 𝓡) (hv : v 2 = 0) (hd : max ‖v‖ ‖d‖ = 1) :
    ‖k.den w F b p - k.baseDen b p v d‖ ≤
      max (e.L⁻¹ ^ 3) (max ‖F.W b p - v‖ ‖F.d b p - d‖) := by
  set M := max (e.L⁻¹ ^ 3) (max ‖F.W b p - v‖ ‖F.d b p - d‖)
  have he : e.L⁻¹ ^ 3 ≤ M := le_max_left ..
  obtain ⟨u, hu, _, hW⟩ := hF.horizontal b p
  have h := hk.approximate hw hF b p hW
  have huv : ‖u - v‖ ≤ M := by
    exact um_trans (um_symm (hW.trans (le_trans (by eval_bound e) he)))
      ((le_max_left ..).trans (le_max_right ..))
  let y := k.h⁻¹ • (k.A b p *ᵥ v)
  let x := k.pushW w F b p
  have hy : ‖y‖ ≤ 1 := (hk.iso_horiz _ _ hv).trans_le ((le_max_left ..).trans_eq hd)
  have hx : ‖x‖ ≤ 1 := (hk.bPushW hw hF b).bound p
  have hxy : ‖x - y‖ ≤ M := by
    refine um_trans (h.trans he) ?_
    unfold y
    rw [← smul_sub, ← Matrix.mulVec_sub, hk.iso_horiz _ _ (by simp [hu, hv])]
    exact huv
  change ‖(x ⬝ᵥ x + _) - (y ⬝ᵥ y + _)‖ ≤ _
  simp only [sq]
  trop [e.one_lt, hx, hy, hd, hxy, (hF.bd b).bound p]

end OK
end Scene

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
