module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Graph of the brightness solver

The equation for the brightness/stress pair, in graph form, is
`A k u = feed k` where `k` contains launch data and coefficient fields
(characteristic velocities, rate, kernel). The left-hand side contains
launch trace, transport derivative, and discrepancy in the stress moment.
The dependence of `A` on the coefficients is affine with linear part
`L`.

This file sets up the operators and their equations, and their forward and
inverse estimates. It also treats dependence of the coefficients on the
seed, up to secant and quadratic estimates.

For taking arbitrarily high-order differences it is convenient that the
equation is set up on raw types but the linearity is genuine, not
conditional on regularity. For this purpose extend derivative and integral
linearly off their domains. The extensions have no influence on the equations
on the domains where we need estimates.

We then combine the operator and coefficient estimates to obtain
linearization, stability and quadratic estimates for the output.
The metric conditions on top of the seed regularity are as for
`Air` in `Norms`.

This is part of the proof of regularity for the gas rendering map
(cf. V.C1.4–1.5).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Damping.Driver EAlg MeasureTheory Function

abbrev Co := Pt × ℝ × Ten ℝ
abbrev Coeff := Launch × (Pt → Co)
abbrev Ans := Light × Tensor
abbrev Triple := Launch × Light × Tensor

/-! ## Linear extensions -/

section Free

theorem extend_linear {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] (P : E → Prop) (f : E → F)
    (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x + y) ∧ f (x + y) = f x + f y)
    (hs : ∀ (r : ℝ) x, P x → P (r • x) ∧ f (r • x) = r • f x) :
    ∃ L : E →ₗ[ℝ] F, ∀ x, P x → L x = f x := by
  let S : Submodule ℝ E :=
    { carrier := {x | P x}
      add_mem' := fun hx hy => (ha _ _ hx hy).1
      zero_mem' := hz
      smul_mem' := fun r _ hx => (hs r _ hx).1 }
  let I : S →ₗ[ℝ] F :=
    { toFun := fun x => f x
      map_add' := fun x y => (ha x y x.2 y.2).2
      map_smul' := fun r x => (hs r x x.2).2 }
  obtain ⟨L, h⟩ := I.exists_extend
  exact ⟨L, fun x hx => DFunLike.congr_fun h ⟨x, hx⟩⟩

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem exists_freeD (x : E) :
    ∃ L : (E → F) →ₗ[ℝ] E →L[ℝ] F, ∀ f, DifferentiableAt ℝ f x → L f = fderiv ℝ f x :=
  extend_linear _ _ (differentiableAt_const _)
    (fun _ _ hf hg => ⟨hf.add hg, fderiv_add hf hg⟩)
    (fun r _ hf => ⟨hf.const_smul r, fderiv_const_smul hf r⟩)

def freeD (x : E) : (E → F) →ₗ[ℝ] E →L[ℝ] F :=
  (exists_freeD x).choose

theorem freeD_eq {x : E} {f : E → F} (hf : DifferentiableAt ℝ f x) :
    freeD x f = fderiv ℝ f x :=
  (exists_freeD x).choose_spec f hf

abbrev Slice := V 3 → Ten ℝ

theorem exists_freeI :
    ∃ L : Slice →ₗ[ℝ] Ten ℝ, ∀ f, Integrable f → L f = ∫ p, f p :=
  extend_linear _ _ (integrable_zero ..)
    (fun _ _ hf hg => ⟨hf.add hg, integral_add hf hg⟩)
    (fun r f hf => ⟨hf.smul r, integral_smul r f⟩)

def freeI : Slice →ₗ[ℝ] Ten ℝ :=
  exists_freeI.choose

theorem freeI_eq {f : Slice} (hf : Integrable f) : freeI f = ∫ p, f p :=
  exists_freeI.choose_spec f hf

end Free

/-! ## Operators -/

def fluxD (z : Pt) : Light →ₗ[ℝ] Pt →L[ℝ] ℝ :=
  if z.1 = 0 then 0 else
  (freeD z).comp
    ({ toFun := uncurry, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Light →ₗ[ℝ] (Pt → ℝ))

/-- Transport in the equation. -/
def tr : Coeff →ₗ[ℝ] Light →ₗ[ℝ] Light :=
  LinearMap.mk₂ ℝ
    (fun k U x p =>
      fluxD (x,p) U (scale (rad x) (k.2 (x,p)).1) - (k.2 (x,p)).2.1 * U x p)
    (by intros; funext x p; simp [add_mul]; abel)
    (by intros; funext x p; simp; ring)
    (by intros; funext x p; simp [mul_add]; abel)
    (by intros; funext x p; simp; ring)

/-- Phase density of the stress. -/
def dens : Coeff →ₗ[ℝ] Light →ₗ[ℝ] (V 4 → Slice) :=
  LinearMap.mk₂ ℝ (fun k U x p => U x p • (k.2 (x,p)).2.2)
    (by intros; funext x p; exact smul_add ..)
    (by intros; funext x p; exact smul_comm ..)
    (by intros; funext x p; exact add_smul ..)
    (by intro c k U; funext x p; exact smul_assoc c (U x p) (k.2 (x,p)).2.2)

/-- Stress moment. -/
def moment : Coeff →ₗ[ℝ] Light →ₗ[ℝ] Tensor :=
  LinearMap.mk₂ ℝ (fun k U x => freeI (dens k U x))
    (by intros; funext x; simp)
    (by intros; funext x; simp)
    (by intros; funext x; simp)
    (by intros; funext x; simp)

def trace : Light →ₗ[ℝ] Launch where
  toFun U y := U (tx 0 y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left side of the equation. -/
def A (k : Coeff) : Ans →ₗ[ℝ] Triple where
  toFun u := (trace u.1, tr k u.1, u.2 - moment k u.1)
  map_add' u v := by simp [add_sub_add_comm]
  map_smul' c u := by simp [smul_sub]

/-- Right side. -/
def feed : Coeff →ₗ[ℝ] Triple where
  toFun k := (k.1, 0, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Coefficient action (linear part of `A`). -/
def L : Coeff →ₗ[ℝ] Ans →ₗ[ℝ] Triple :=
  LinearMap.mk₂ ℝ (fun k u => (0, tr k u.1, - moment k u.1))
    (by simp [neg_add, -neg_add_rev]) (by simp) (by simp [neg_add, -neg_add_rev]) (by simp)

/-- Effective right-hand side (for the linearized equation or a secant equation). -/
def eff (u : Ans) : Coeff →ₗ[ℝ] Triple := feed - L.flip u

section Algebra

variable {k k' dk dk' : Coeff} {u u' v v' : Ans}

theorem A_apply (k : Coeff) (u : Ans) :
    A k u = (trace u.1, tr k u.1, u.2 - moment k u.1) := rfl

theorem feed_apply (k : Coeff) : feed k = (k.1, 0, 0) := rfl

theorem L_apply (k : Coeff) (u : Ans) :
    L k u = (0, tr k u.1, - moment k u.1) := rfl

theorem eff_apply (u : Ans) (k : Coeff) : eff u k = feed k - L k u := rfl

theorem eff_eq (u : Ans) (k : Coeff) :
    eff u k = (k.1, - tr k u.1, moment k u.1) := by
  simp [eff_apply, L_apply, feed_apply]

theorem A_change (k k' : Coeff) (u : Ans) :
    A k' u = A k u + L (k' - k) u := by
  simp [A_apply, L_apply]
  exact sub_eq_add_neg ..

/-- Divided difference identity. -/
theorem A_delta (s : ℝ) (k k' : Coeff) (u u' : Ans) :
    A k' (s • (u' - u)) =
      s • (A k' u' - A k u) - L (s • (k' - k)) u := by
  rw [map_smul, map_sub, A_change k k' u, ← sub_sub, smul_sub, map_smul]
  rfl

theorem A_sub (k k' : Coeff) (u u' : Ans) :
    A k' (u' - u) = (A k' u' - A k u) - L (k' - k) u := by
  rw [map_sub, A_change k k' u, sub_sub]

theorem A_secant (h : A k u = feed k) (h' : A k' u' = feed k') :
    A k' (u' - u) = eff u (k' - k) := by
  rw [A_sub k, h', h, eff_apply, map_sub feed]

theorem A_quad (h : A k u = feed k) (h' : A k' u' = feed k')
    (hd : A k v = eff u dk) :
    A k' (u' - u - v) =
      eff u (k' - k - dk) - L (k' - k) v := by
  rw [map_sub, A_secant h h', A_change k k' v, hd, ← sub_sub, ← map_sub]

theorem A_d_secant (hd : A k v = eff u dk) (hd' : A k' v' = eff u' dk') :
    A k' (v' - v) =
      eff u (dk' - dk) - L dk' (u' - u) - L (k' - k) v := by
  have he : eff u' dk' = eff u dk' - L dk' (u' - u) := by
    rw [eff_apply, eff_apply, map_sub, sub_sub_sub_cancel_right]
  rw [A_sub k, hd', hd, he, sub_right_comm (eff u dk'), ← map_sub]

end Algebra

/-! ## Interpreting the equation -/

def Lit (U : Light) : Prop := (phaseGauge 2 1).mem U

structure Admissible (u : Ans) : Prop where
  lit : Lit u.1
  zero_at : u.2 0 = 0

section Apply
variable {k : Coeff} {u v : Ans} {U : Light} {x : V 4} {p : V 3} {z : Pt}

protected theorem Admissible.zero : Admissible 0 := ⟨⟨0, phaseGauge_valid.zero⟩, rfl⟩

protected theorem Admissible.add (h : Admissible u) (h' : Admissible v) :
    Admissible (u + v) :=
  ⟨phaseGauge_valid.add_mem h.lit h'.lit, by simp [h.zero_at, h'.zero_at]⟩

protected theorem Admissible.sub (h : Admissible u) (h' : Admissible v) :
    Admissible (u - v) :=
  ⟨phaseGauge_valid.sub_mem h.lit h'.lit, by simp [h.zero_at, h'.zero_at]⟩

protected theorem Admissible.smul (h : Admissible u) (s : ℝ) :
    Admissible (s • u) :=
  ⟨phaseGauge_valid.smul_mem s h.lit, by simp [h.zero_at]⟩

namespace Lit

variable (h : Lit U)
include h

theorem phase : IsPhase 2 1 U := let ⟨_, hu⟩ := h; hu.1

theorem diff (hx : z.1 ≠ 0) : DifferentiableAt ℝ (uncurry U) z :=
  (h.phase.contDiffAt hx).differentiableAt (by simp)

theorem shape : Shape 2 U := .of_mem h

theorem trace_shape : Shape 2 (trace U) :=
  ⟨show U (tx 0 0) = _ by simpa using h.phase.at_zero, fun _ => h.shape.profile _⟩

theorem flux (hx : z.1 ≠ 0) : fluxD z U = fderiv ℝ (uncurry U) z := by
  rw [fluxD, ite_eq_right hx]
  exact freeD_eq (h.diff hx)

theorem tr_eq (hx : x ≠ 0) :
    tr k U x p =
      fderiv ℝ (uncurry U) (x,p) (scale (rad x) (k.2 (x,p)).1) -
        (k.2 (x,p)).2.1 * U x p := by
  rw [← h.flux hx]
  rfl

theorem tr_zero : tr k U 0 = 0 := by
  funext p
  change fluxD (0,p) U _ - _ * U 0 p = 0
  simp [fluxD, h.phase.at_zero]

theorem dark (hp : p ∉ shell) : U x p = 0 :=
  eq_zero_off_shell (by decide) (h.shape.profile _) hp

theorem tr_dark (hp : p ∉ shell) : tr k U x p = 0 := by
  by_cases hx : x = 0
  · simp [hx, h.tr_zero]
  rw [h.tr_eq hx, (off_shell (by decide) h.shape.profile hp).fderiv_eq, h.dark hp]
  simp

theorem tr_nil : tr k U x 0 = 0 :=
  h.tr_dark fun hp => ne_zero_of_mem_shell hp rfl

end Lit
theorem dens_apply (k : Coeff) (U : Light) (x p) :
    dens k U x p = U x p • (k.2 (x,p)).2.2 := rfl

theorem moment_apply (k : Coeff) (U : Light) (x) :
    moment k U x = freeI (dens k U x) := rfl

theorem Lit.dens_dark (h : Lit U) (hp : p ∉ shell) : dens k U x p = 0 := by
  rw [dens_apply, h.dark hp, zero_smul]

theorem Lit.dens_zero (h : Lit U) : dens k U 0 = 0 := by
  ext p : 1
  simp [dens_apply, h.phase.at_zero]

theorem Lit.moment_zero (h : Lit U) : moment k U 0 = 0 := by
  rw [moment_apply, h.dens_zero, map_zero]

def Clear (k : Coeff) : Prop := ∀ z ∈ Driver.shell, ContinuousAt k.2 z

theorem Clear.integrable (h : Clear k) (hu : Lit U) (x : V 4) :
    Integrable (dens k U x) := by
  by_cases hx : x = 0
  · rw [hx, hu.dens_zero]
    exact integrable_zero ..
  have hc : Continuous (dens k U x) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p ∈ shell
    · exact (((hu.diff hx).continuousAt).smul (h _ (wide_shell hx hp)).snd.snd).comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
    · exact continuousAt_const.congr (isClosed_shell.isOpen_compl.eventually_mem hp |>.mono
        fun _ h => (hu.dens_dark h).symm)
  exact hc.integrable_of_hasCompactSupport (.of_support_subset_isCompact
    isCompact_shell (fun _ hp => by_contra fun h => hp (hu.dens_dark h)))

theorem Clear.moment_eq (h : Clear k) (hu : Lit U) (x : V 4) :
    moment k U x = ∫ p, dens k U x p :=
  freeI_eq (h.integrable hu x)

/-- The transport part of the graph agrees with actual transport. -/
structure Runs (k : Coeff) (g : Tensor) : Prop where
  eq {U : Light} : Lit U → ∀ {x p}, x ≠ 0 → p ≠ 0 → transport (met g) U x p = tr k U x p
  shape {U : Light} : Lit U → Shape 2 (tr k U)

variable {g : Tensor}

theorem Runs.sol (h : Runs k g) (hu : Lit U) : SolWith g (trace U) (tr k U) U :=
  ⟨hu, fun _ => rfl, fun _ _ => h.eq hu⟩

theorem Runs.tr_sol (h : Runs k g) {B F} (hu : SolWith g B F U) (hf : Shape 2 F) :
    tr k U = F := by
  have hul : Lit U := hu.reg
  funext x
  by_cases hx : x = 0
  · subst x
    exact hul.tr_zero.trans hf.1.symm
  funext p
  by_cases hp : p = 0
  · subst p
    rw [hul.tr_nil]
    exact (eq_zero_off_shell (by decide) (hf.profile _) fun hp => ne_zero_of_mem_shell hp rfl).symm
  rw [← h.eq hul hx hp, hu.forced x p hx hp]

theorem Runs.unique {C} (h : Runs k g) (hb : Barrier g C) (hu : Admissible u)
    (hv : Admissible v) (he : A k u = A k v) : u = v := by
  have ht : trace u.1 = trace v.1 := congrArg Prod.fst he
  have hf : tr k u.1 = tr k v.1 := congrArg (fun w => w.2.1) he
  have hs : u.2 - moment k u.1 = v.2 - moment k v.1 := congrArg (fun w => w.2.2) he
  have ha := h.sol hu.lit
  rw [ht, hf] at ha
  have hl := hb.unique ha (h.sol hv.lit)
  rw [hl] at hs
  exact Prod.ext hl (sub_left_inj.mp hs)

end Apply

/-! ## Estimates -/

structure KBound (a : Band) (j : ℕ) (c : Cost) (k : Hy Coeff) : Prop where
  launch : PBound a j c k.1
  co ⦃z : Hy Pt⦄ : Ev (z ∈ Driver.shell) →
    JetAt a.b j (c.val z.1) (fun v => k.2 (pc a.B z v)) 0

structure OBound (a : Band) (j : ℕ) (c : Cost) (u : Hy Ans) : Prop where
  adm : Ev (Admissible u)
  bright : PBound a j c u.1
  stress : XBound a j c u.2

structure ZBound (a : Band) (j : ℕ) (c : Cost) (w : Hy Triple) : Prop where
  launch : PBound a j c w.1
  force : PBound a j c w.2.1
  stress : XBound a j c w.2.2

section Estimates
variable {a : Band} {i j : ℕ} {c d e : Cost} {r : Hy ℝ}
  {k : Hy Coeff} {u v : Hy Ans} {w w' : Hy Triple}

theorem KBound.lower (h : KBound a j c k) (hi : i ≤ j) : KBound a i c k :=
  ⟨h.launch.lower hi, fun _ hz => (h.co hz).of_le (.of_forall hi)⟩

theorem KBound.smaller (h : KBound a j c k) (hd : c.Smaller a d) : KBound a j d k :=
  ⟨h.launch.smaller hd, fun _ hz => (h.co hz).mono (hd _)⟩

theorem KBound.clear (h : KBound a j c k) : Ev (Clear k) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hz => filter_all _ =>
    ((cd_pc_iff (¡hz).1 (¡a.pos).ne').mp ¡((h.co hz).cd)).continuousAt

theorem KBound.feed (h : KBound a j c k) : ZBound a j c (feed k) :=
  ⟨h.launch, .zero, .zero⟩

theorem OBound.lower (h : OBound a j c u) (hi : i ≤ j) : OBound a i c u :=
  ⟨h.adm, h.bright.lower hi, h.stress.lower hi⟩

theorem OBound.smaller (h : OBound a j c u) (hd : c.Smaller a d) : OBound a j d u :=
  ⟨h.adm, h.bright.smaller hd, h.stress.smaller hd⟩

theorem OBound.congr (h : OBound a j c u) (he : Ev (u = v)) : OBound a j c v :=
  ⟨by filter_upwards [he, h.adm] with i hi hu; rwa [← hi],
   h.bright.congr (he.mono (congrArg Prod.fst)), h.stress.congr (he.mono (congrArg Prod.snd))⟩

protected theorem OBound.add (h : OBound a j c u) (hv : OBound a j c v) :
    OBound a j c (u + v) :=
  ⟨filter_all _ => (¡h.adm).add ¡hv.adm, h.bright.add hv.bright, h.stress.add hv.stress⟩

theorem OBound.to_gauge (h : OBound a j (flat r) u) :
    u ≲g[a.b, outG j] r * a.B ^ j :=
  out_iff.mpr ⟨h.bright.to_gauge (h.adm.mono fun h => h.lit.shape),
    h.stress.to_gauge (h.adm.mono Admissible.zero_at)⟩

theorem OBound.gauge (h : OBound a j (flat r) u) (hs : a.Soft) :
    u ≲g[a.b, outG j] r :=
  h.to_gauge.trans (.mul_right .rfl (hs.pow j))

theorem ZBound.lower (h : ZBound a j c w) (hi : i ≤ j) : ZBound a i c w :=
  ⟨h.launch.lower hi, h.force.lower hi, h.stress.lower hi⟩

theorem ZBound.smaller (h : ZBound a j c w) (hd : c.Smaller a d) : ZBound a j d w :=
  ⟨h.launch.smaller hd, h.force.smaller hd, h.stress.smaller hd⟩

theorem ZBound.congr (h : ZBound a j c w) (he : Ev (w = w')) : ZBound a j c w' :=
  ⟨h.launch.congr (he.mono (congrArg Prod.fst)), h.force.congr (he.mono fun h => congrArg (·.2.1) h),
   h.stress.congr (he.mono fun h => congrArg (·.2.2) h)⟩

protected theorem ZBound.sub (h : ZBound a j c w) (h' : ZBound a j c w') :
    ZBound a j c (w - w') :=
  ⟨h.launch.sub h'.launch, h.force.sub h'.force, h.stress.sub h'.stress⟩

theorem Cost.Product.comm (h : c.Product a d e) : d.Product a c e :=
  fun _ _ => .trans (.of_ev_eq (.of_forall (mul_comm ..))) (h _)

theorem cost_pay : c.Smaller a (c.scale a.B) := by
  intro n x
  have hb : 1 ≲[a.b] a.B := .of_le (.of_forall zero_le_one) a.ge_one
  exact .trans (.of_ev_eq (.of_forall (mul_one _).symm)) (.mul .rfl hb)

/-! ### Integrating the moment -/

section Integrate
variable {F : Hy (V 4 → Slice)}

theorem PBound.compact_integral (h : PBound a j c F) :
    XBound a j c (fun x => ∫ p in shell, F x p) := by
  intro x hx
  refine (JetAt.setIntegral_compact' (K := shell) (.of_forall (by intro; exact isCompact_shell))
    (A := c.val x) ?_ ?_).mono (.mul_right .rfl (.const _))
  · intro p _
    filter_upwards [hx, a.pos, (h (x,p) hx).cd] with i hx hb hj
    refine ContDiffAt.comp (g := uncurry F) (f := fun v : Pt => (xc a.B x v.1, v.2)) _
      ?_ ((xc_cd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    rw [xc_zero]
    exact (cd_pc_iff hx hb.ne').mp hj
  · intro p _
    refine (jet_pull_zero (h (x,p) hx) (ContinuousLinearMap.inl ℝ _ _)).congr
      (.of_forall (Eventually.of_forall fun v => ?_))
    simp [pc, uncurry]

/-- To establish a phase bound for a field vanishing off the shell. -/
theorem phase_on_shell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → V 3 → E)} (hs : Ev (∀ x p, p ∉ shell → f x p = 0))
    (h : ∀ z : Hy Pt, Ev (z ∈ Driver.shell) →
      JetAt a.b j (c.val z.1) (fun v => uncurry f (pc a.B z v)) 0) :
    PBound a j c f := by
  intro z hx
  by_cases hp : Ev (z.2 ∈ shell)
  · exact h _ (filter_all _ => wide_shell ¡hx ¡hp)
  refine JetAt.zero.congr ?_
  filter_upwards [hs, ev_not.mpr hp] with i hs hp
  exact (pc_tendsto.snd_nhds.eventually (isClosed_shell.isOpen_compl.eventually_mem hp)).mono
    (fun _ hy => hs _ _ hy)

end Integrate

variable {U : Hy Light}

theorem bound_dens (hk : KBound a j c k) (hl : Ev (Lit U)) (hu : PBound a j d U)
    (hp : c.Product a d e) : PBound a j e (dens k U) :=
  phase_on_shell (filter_all _ => fun _ _ => (¡hl).dens_dark) fun z hz =>
    ((hu z (hz.mono fun h => h.1)).smul (hk.co hz).snd.snd (.const _)).mono (hp.comm _)

theorem bound_moment (hk : KBound a j c k) (hl : Ev (Lit U)) (hu : PBound a j d U)
    (hp : c.Product a d e) : XBound a j e (moment k U) := by
  refine (bound_dens hk hl hu hp).compact_integral.congr ?_
  filter_upwards [hl, hk.clear] with i hu hk
  funext x
  rw [hk.moment_eq hu]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => hu.dens_dark)

/-- Inverse estimate: on admissible pairs, control of the equation
left-hand side implies control of the pair at the same cost. -/
theorem inverse [GasAPI] {g : Hy Tensor} (hg : Air a j g) (hr : Ev (Runs k g))
    (hk : KBound a j 1 k) (hu : Ev (Admissible u)) (h : ZBound a j c (A k u)) :
    OBound a j c u := by
  have hl := hu.mono Admissible.lit
  have hb : PBound a j c u.1 := hg.estimate
    (filter_all _ => (¡hr).sol ¡hl)
    ⟨hl.mono Lit.trace_shape, h.launch⟩
    ⟨filter_all _ => (¡hr).shape ¡hl, h.force⟩
  exact ⟨hu, hb, (h.stress.add (bound_moment hk hl hb .one_left)).congr
    (.of_forall (sub_add_cancel ..))⟩

/-! ### Transport action -/

theorem chart_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Pt → F} {B : ℝ} {z v : Pt} (hf : DifferentiableAt ℝ f (pc B z v))
    (hz : z.1 ≠ 0) (hB : B ≠ 0) (y : Pt) :
    fderiv ℝ f (pc B z v) (scale (rad (pc B z v).1) y) =
    B • fderiv ℝ (fun w => f (pc B z w)) v
      (scale (rad (pc B z v).1 / rad z.1) y) := by
  rw [← Function.comp_def f, (hf.hasFDerivAt.comp v (pc_deriv v)).fderiv,
    ContinuousLinearMap.comp_apply, smul_apply,
    map_smul, smul_inv_smul₀ hB]
  simp [scale_apply, smul_smul, mul_div_cancel₀ _ (rad_pos_iff.mpr hz).ne']

theorem bound_tr (hk : KBound a j c k) (hl : Ev (Lit U)) (hu : PBound a (j+1) d U)
    (hp : c.Product a d e) : PBound a j (e.scale a.B) (tr k U) := by
  refine phase_on_shell (filter_all _ => fun _ _ => (¡hl).tr_dark) fun z hz => ?_
  have hx : Ev (z.1 ≠ 0) := hz.mono fun h => h.1
  have hh := hu z hx
  have hc := hk.co hz
  have hv : JetAt a.b j (c.val z.1) (fun v =>
      scale (rad (pc a.B z v).1 / rad z.1) (k.2 (pc a.B z v)).1) 0 :=
    (((jet_fst (jet_rad_ratio hx a.ge_one)).smul hc.fst.fst (.const _)).mono
      (.of_ev_eq (.of_forall (one_mul _)))).prodMk hc.fst.snd
  have hd := ((hh.fderiv.clm_apply hv (.const _)).mono (hp.comm _)).const_smul (.refl a.B)
  refine ((hd.mono (.of_ev_eq (.of_forall (mul_comm ..)))).sub
    ((hc.snd.fst.mul (hh.of_le (.of_forall j.le_succ)) (.const _)).mono
      ((hp _).trans (cost_pay _)))).congr ?_
  filter_upwards [hx, a.pos, hl] with i hx hb hl
  filter_upwards [pc_tendsto.fst_nhds.eventually (eventually_ne_nhds hx)] with v hv
  exact (hl.tr_eq hv).trans (congrArg (· - _) (chart_deriv (hl.diff hv) hx hb.ne' _))

theorem KBound.act (hk : KBound a j c k) (hu : OBound a (j+1) d u)
    (hp : c.Product a d e) : ZBound a j (e.scale a.B) (L k u) :=
  let hl := hu.adm.mono Admissible.lit
  ⟨.zero, bound_tr hk hl hu.bright hp,
   ((bound_moment hk hl (hu.bright.lower j.le_succ) hp).smaller cost_pay).neg⟩

theorem KBound.act_soft (hk : KBound a j c k) (hs : a.Soft) (hu : OBound a (j+1) d u)
    (hp : c.Product a d e) : ZBound a j e (L k u) :=
  (hk.act hu hp).smaller (Cost.scale_small hs)

theorem KBound.effective (hk : KBound a j c k) (hu : OBound a (j+1) 1 u) :
    ZBound a j (c.scale a.B) (eff u k) :=
  (hk.feed.smaller cost_pay).sub (hk.act hu .one_right)

theorem KBound.effective_soft (hk : KBound a j c k) (hs : a.Soft) (hu : OBound a (j+1) 1 u) :
    ZBound a j c (eff u k) :=
  (hk.effective hu).smaller (Cost.scale_small hs)

end Estimates

/-! ## Coefficients as functions of the seed -/

abbrev Packet := Ten ℝ × (Fin 4 → Ten ℝ)

/-- Metric value and cylindrical first derivatives. -/
def pack (x : V 4) : Tensor →ₗ[ℝ] Packet where
  toFun g := (g x, fun i => rad x • freeD x g (Pi.single i 1))
  map_add' _ _ := Prod.ext rfl (by funext i; simp [smul_add])
  map_smul' r _ := Prod.ext rfl (by funext i; simp [smul_comm (rad x) r])

abbrev Mark := Packet × Pt

def mark (g : Tensor) (z : Pt) : Mark :=
  (pack z.1 g, dir z.1, z.2)

def dMark (z : Pt) : Tensor →ₗ[ℝ] Mark :=
  (pack z.1).prod 0

theorem mark_sub (g g' : Tensor) (z : Pt) :
    mark g' z - mark g z = dMark z (g' - g) :=
  Prod.ext (map_sub _ _ _).symm (sub_self _)

def grids (q : Packet) (i : Fin 4) := mat (q.2 i)

/-- The smooth map assembling all three coefficients. -/
def readCo (y : Mark) : Co :=
  ((Bichar.tang (mat y.1.1) y.2.2,
    turn (mat y.1.1) (grids y.1) y.2.2),
   Gas.rate (mat y.1.1) (grids y.1) y.2.1 y.2.2,
   kernelTen y.1.1 y.2.2)

theorem cd_readCo {y : Mark} (hs : Sliced (mat y.1.1)) (hp : y.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ readCo y := by
  have hm : ContDiffAt ℝ ∞ (fun y => mat y.1.1) y :=
    mat.contDiff.contDiffAt.comp _ contDiffAt_fst.fst
  have hj : ContDiffAt ℝ ∞ (fun y => grids y.1) y :=
    contDiffAt_pi.mpr fun i => mat.contDiff.contDiffAt.comp _
      (contDiffAt_pi.mp contDiffAt_fst.snd i)
  exact ((contDiffAt_tang hm contDiffAt_snd.snd hs hp).prodMk
    (cd_turn hm hj contDiffAt_snd.snd hs hp)).prodMk
    ((cd_rate hm hj contDiffAt_snd.fst contDiffAt_snd.snd hs hp).prodMk
      (cd_kernelTen contDiffAt_fst.fst contDiffAt_snd.snd hs le_rfl))

def coeff (ℓ : ℕ) (d : Seed) : Coeff :=
  (input ℓ d.2, fun z => readCo (mark d.1 z))

def dCoeff (ℓ : ℕ) (d : Seed) : Seed →ₗ[ℝ] Coeff where
  toFun e := (dInput ℓ d.2 e.2, fun z =>
    fderiv ℝ readCo (mark d.1 z) (dMark z e.1))
  map_add' e f := Prod.ext (by simp [dInput]; split <;> simp [mul_add, smul_add])
    (by funext; simp)
  map_smul' r e := Prod.ext (by simp [dInput]; split <;> simp [smul_comm (2:ℝ) r])
    (by funext; simp)

section Exact
variable {ℓ : ℕ} {x : V 4} {p : V 3} {z : Pt} {g : Tensor}
  {d e : Seed} {U : Light}

theorem pack_eq (h : DifferentiableAt ℝ g x) (i : Fin 4) :
    (pack x g).2 i = rpd i g x := by
  rw [rpd, pd, ← freeD_eq h]
  rfl

theorem grids_eq (h : DifferentiableAt ℝ g x) :
    grids (pack x g) = jet (met g) x := by
  funext i
  rw [grids, pack_eq h, jet, rpd, map_smul]
  have de : fderiv ℝ (met g) x = mat.comp (fderiv ℝ g x) :=
    (mat.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  rw [pd, pd, de]
  rfl

theorem coeff_co (h : DifferentiableAt ℝ d.1 x) (p : V 3) :
    (coeff ℓ d).2 (x,p) =
      ((Bichar.tang (met d.1 x) p, turn (met d.1 x) (jet (met d.1) x) p),
        Driver.rate d.1 (x,p), kernelTen (d.1 x) p) := by
  rw [Driver.rate, ← grids_eq h]
  rfl

theorem transport_eq (h : DifferentiableAt ℝ d.1 x) (hu : Lit U) (hx : x ≠ 0) :
    tr (coeff ℓ d) U x = transport (met d.1) U x := by
  funext p
  rw [hu.tr_eq hx, coeff_co h]
  rfl

theorem coeff_runs (h : ∀ x, x ≠ 0 → DifferentiableAt ℝ d.1 x) :
    Runs (coeff ℓ d) d.1 where
  eq hu _ _ hx _ := congrFun (transport_eq (h _ hx) hu hx).symm _
  shape hu := .mk' hu.tr_zero (fun x hx => by
    rw [transport_eq (h _ hx) hu hx]
    exact transport_profile _ (Eventually.of_forall hu.shape.profile) fun _ _ => hu.diff hx)

private theorem radial_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x

theorem mark_add_smul (g h : Tensor) (z : Pt) (t : ℝ) :
    mark (g + t • h) z = mark g z + t • dMark z h := by
  rw [← sub_eq_iff_eq_add', mark_sub, add_sub_cancel_left, map_smul]

theorem coeff_deriv (hs : Sliced (met d.1 z.1)) (hp : z.2 ≠ 0) :
    HasDerivAt (fun t : ℝ => (coeff ℓ (d + t • e)).2 z) ((dCoeff ℓ d e).2 z) 0 := by
  have hc : DifferentiableAt ℝ readCo (mark d.1 z) :=
    (cd_readCo (y := mark d.1 z) hs hp).differentiableAt (by simp)
  change HasDerivAt (fun t : ℝ => readCo (mark (d.1 + t • e.1) z)) _ 0
  simp only [mark_add_smul]
  have h : HasFDerivAt readCo (fderiv ℝ readCo (mark d.1 z)) (mark d.1 z + (0:ℝ) • dMark z e.1) :=
    by simpa using hc.hasFDerivAt
  exact h.comp_hasDerivAt 0 (radial_deriv ..)

theorem tr_deriv (hs : Sliced (met d.1 x)) (hu : Lit U) :
    HasDerivAt (fun t : ℝ => tr (coeff ℓ (d + t • e)) U x p)
      (tr (dCoeff ℓ d e) U x p) 0 := by
  by_cases hp : p = 0
  · subst p
    simpa only [hu.tr_nil] using hasDerivAt_const (0:ℝ) (0:ℝ)
  have hc := coeff_deriv (z := (x,p)) (e := e) (ℓ := ℓ) hs hp
  have hv := hasFDerivAt_fst.comp_hasDerivAt 0 hc
  have hr := hasFDerivAt_fst.comp_hasDerivAt 0 (hasFDerivAt_snd.comp_hasDerivAt 0 hc)
  exact (((fluxD (x,p) U).comp (scale (rad x))).hasFDerivAt.comp_hasDerivAt 0 hv).sub
    (hr.mul_const (U x p))

def Regular (g : Tensor) : Prop := ∀ x, x ≠ 0 → DifferentiableAt ℝ g x

theorem Regular.add_smul {h : Tensor} (hg : Regular g) (hh : Regular h) (t : ℝ) :
    Regular (g + t • h) :=
  fun _ hx => (hg _ hx).add ((hh _ hx).const_smul t)

structure Background (d : Seed) : Prop where
  regular : Regular d.1
  sliced : ∀ x, x ≠ 0 → Sliced (met d.1 x)

namespace Background
variable (h : Background d)
include h

theorem runs : Runs (coeff ℓ d) d.1 := coeff_runs h.regular

theorem force_eq (hu : Lit U) (he : Regular e.1) :
    dForceLight d.1 U e.1 = -tr (dCoeff ℓ d e) U := by
  funext x p
  by_cases hx : x = 0
  · subst x
    simp [dForceLight, puncture, hu.tr_zero]
  by_cases hp : p = 0
  · subst p
    simp [dForceLight, puncture, hx, hu.tr_nil]
  rw [dForceLight_apply _ _ _ hx hp]
  have eq (t : ℝ) := (coeff_runs (d := d + t • e) (ℓ := ℓ)
    (h.regular.add_smul he t)).eq hu hx hp
  simp only [Prod.fst_add, Prod.smul_fst] at eq
  simp only [eq, (tr_deriv (h.sliced _ hx) hu).deriv, Pi.neg_apply]

theorem shape_tr (hu : Lit U) (he : Regular e.1) :
    Shape 2 (tr (dCoeff ℓ d e) U) := by
  refine .mk' hu.tr_zero (fun x hx p => ?_)
  have hd (p : V 3) := tr_deriv (e := e) (ℓ := ℓ) (p := p) (h.sliced _ hx) hu
  refine (hd p).unique (((hd (dir p)).const_mul _).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_))
  exact ((coeff_runs (d := d + t • e) (h.regular.add_smul he t)).shape hu).profile x p

theorem shape_force (ℓ : ℕ) (hu : Lit U) (he : Regular e.1) :
    Shape 2 (dForceLight d.1 U e.1) := by
  rw [h.force_eq (ℓ := ℓ) hu he, ← zero_sub]
  exact Shape.zero.sub (h.shape_tr hu he)

theorem dkernel (hx : x ≠ 0) (hp : p ≠ 0) :
    ((dCoeff ℓ d e).2 (x,p)).2.2 = dKernelTen (d.1 x) p (e.1 x) := by
  have hd := hasFDerivAt_snd.comp_hasDerivAt 0 (hasFDerivAt_snd.comp_hasDerivAt 0
    (coeff_deriv (e := e) (ℓ := ℓ) (z := (x,p)) (h.sliced _ hx) hp))
  let f := fun G => kernelTen G p
  have hc : ContDiffAt ℝ ∞ f (d.1 x) :=
    cd_kernelTen contDiffAt_id contDiffAt_const (h.sliced _ hx) le_rfl
  have hf : HasFDerivAt f (fderiv ℝ f (d.1 x)) (d.1 x + (0:ℝ) • e.1 x) := by
    simpa using (hc.differentiableAt (by simp)).hasFDerivAt
  exact hd.unique (hf.comp_hasDerivAt 0 (radial_deriv (d.1 x) (e.1 x)))

theorem dens_d (hu : Lit U) (hx : x ≠ 0) :
    dens (dCoeff ℓ d e) U x p = U x p • dKernelTen (d.1 x) p (e.1 x) := by
  rw [dens_apply]
  by_cases hp : p ∈ shell
  · rw [h.dkernel hx (ne_zero_of_mem_shell hp)]
  · simp [hu.dark hp]

end Background

theorem Clear.stress (hc : Clear (coeff ℓ d)) (hu : Lit U) :
    stressOf d.1 U = moment (coeff ℓ d) U := by
  funext x
  by_cases hx : x = 0
  · subst x
    rw [stressOf_at_zero, hu.moment_zero]
  rw [stressOf_apply _ _ hx, hc.moment_eq hu]
  rfl

theorem Background.stress {V : Light} (h : Background d) (hu : Lit U) (hv : Lit V)
    (hc : Clear (coeff ℓ d)) (hd : Clear (dCoeff ℓ d e)) :
    dStressOf d.1 U e.1 V = moment (coeff ℓ d) V + moment (dCoeff ℓ d e) U := by
  funext x
  by_cases hx : x = 0
  · subst x
    simp [hu.moment_zero, hv.moment_zero]
  rw [dStressOf_apply _ _ _ _ hx, Pi.add_apply, hc.moment_eq hv, hd.moment_eq hu,
    ← integral_add (hc.integrable hv _) (hd.integrable hu _)]
  simp only [h.dens_d hu hx]
  rfl

/-- The output as a point on the graph. -/
structure Trip (ℓ : ℕ) (d : Seed) : Prop where
  adm : Admissible (output ℓ d)
  equation : A (coeff ℓ d) (output ℓ d) = feed (coeff ℓ d)

/-- Linearized output as a tangent vector. -/
structure Variation (ℓ : ℕ) (d e : Seed) : Prop where
  adm : Admissible (dOutput ℓ d e)
  equation : A (coeff ℓ d) (dOutput ℓ d e) = eff (output ℓ d) (dCoeff ℓ d e)
  linearization :
    SolWith d.1 (dInput ℓ d.2 e.2) (dForceLight d.1 (output ℓ d).1 e.1) (dOutput ℓ d e).1

theorem Background.trip (h : Background d) (hc : Clear (coeff ℓ d))
    (hs : Sol d.1 (input ℓ d.2) (output ℓ d).1) :
    Trip ℓ d :=
  ⟨⟨hs.reg, stressField_at_zero ..⟩, Prod.ext (funext hs.trace)
    (Prod.ext (h.runs.tr_sol hs .zero) (sub_eq_zero.mpr (hc.stress hs.reg)))⟩

theorem Background.variation (h : Background d) (ht : Trip ℓ d) (he : Regular e.1)
    (hc : Clear (coeff ℓ d)) (hd : Clear (dCoeff ℓ d e))
    (hs : SolWith d.1 (dInput ℓ d.2 e.2) (dForceLight d.1 (output ℓ d).1 e.1) (dOutput ℓ d e).1) :
    Variation ℓ d e := by
  refine ⟨⟨hs.reg, dStress_at_zero ..⟩, ?_, hs⟩
  rw [eff_eq, A_apply]
  exact Prod.ext (funext hs.trace) (Prod.ext
    ((h.runs.tr_sol hs (h.shape_force ℓ ht.adm.lit he)).trans (h.force_eq ht.adm.lit he))
    (sub_eq_iff_eq_add'.mpr (h.stress ht.adm.lit hs.reg hc hd)))

end Exact

/-! ## Compact range and global extension -/

theorem compact_range {I X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {s : Set X} (hs : IsOpen s) (P : Hy (I → Prop)) (f : Hy (I → X))
    (h : ∀ i : Hy I, Ev (P i) → ∃ x ∈ s, Near (𝓝 x) (f i)) :
    ∃ K : Set X, K ⊆ s ∧ IsCompact K ∧ Ev (∀ i, P i → f i ∈ K) := by
  have := hs.locallyCompactSpace
  let K := CompactExhaustion.choice s
  obtain ⟨n, hn⟩ := uniformize (fun n i => P i → f i ∈ Subtype.val '' K n)
    (.of_forall (fun _ _ _ h ha hp => image_mono (K.subset h) (ha hp))) (fun i => by
      by_cases hp : Ev (P i)
      · obtain ⟨x, hx, h⟩ := h i hp
        obtain ⟨n, hn⟩ := K.exists_mem_nhds ⟨x,hx⟩
        exact ⟨n, ev_imp.mpr fun _ => h
          (hs.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hn)⟩
      · exact ⟨0, ev_imp.mpr fun hi => (hp hi).elim⟩)
  exact ⟨_, image_subset_iff.mpr (fun x _ => x.2),
    (K.isCompact n).image continuous_subtype_val, hn⟩

def sliced : Set (Ten ℝ) := {G | Sliced (mat G)}

theorem open_sliced : IsOpen sliced := by
  have h := isOpen_sliced.preimage mat.continuous
  simpa only [sliced, preimage_ofPred_eq, isSymm_mat, true_implies] using h

def Holds (K : Set (Ten ℝ)) (g : Hy Tensor) : Prop :=
  Ev (∀ x, x ≠ 0 → g x ∈ K)

theorem compact_sliced {g : Hy Tensor} (hm : Modeled Base g) :
    ∃ K : Set (Ten ℝ), K ⊆ sliced ∧ IsCompact K ∧ Holds K g :=
  compact_range open_sliced (· ≠ 0) g fun _ hx => (modeled_point hm hx).1

private def safeMark (K : Set (Ten ℝ)) : Set Mark :=
  {y | y.1.1 ∈ K} ∩ {y | 1/5 ≤ rad y.2.2}

structure Reader (K : Set (Ten ℝ)) (f : Mark → Co) : Prop where
  cd : ContDiff ℝ ∞ f
  eq ⦃y : Mark⦄ : y.1.1 ∈ K → 1/5 ≤ rad y.2.2 → f =ᶠ[𝓝 y] readCo

theorem reader {K : Set (Ten ℝ)} (hk : IsCompact K) (hs : K ⊆ sliced) :
    ∃ f, Reader K f := by
  let W : Set Mark := {y | y.1.1 ∈ sliced} ∩ {y | y.2.2 ≠ 0}
  have hc : IsClosed (safeMark K) := (hk.isClosed.preimage continuous_fst.fst).inter
    (isClosed_Ici.preimage (continuous_rad.comp continuous_snd.snd))
  have ho : IsOpen W := (open_sliced.preimage continuous_fst.fst).inter
    (isOpen_ne_fun continuous_snd.snd continuous_const)
  obtain ⟨f, hf, he⟩ := PDE.exists_global_contDiff le_rfl hc ho
    (fun _ hy => ⟨hs hy.1, rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hy.2)⟩)
    (fun _ hy => (cd_readCo hy.1 hy.2).contDiffWithinAt)
  exact ⟨f, hf, fun y hy hp => he y ⟨hy,hp⟩⟩

theorem reader_pair {g g' : Hy Tensor} (h : Modeled Base g) (h' : Modeled Base g') :
    ∃ K f, Reader K f ∧ Holds K g ∧ Holds K g' := by
  obtain ⟨K, ks, kc, kh⟩ := compact_sliced h
  obtain ⟨J, js, jc, jh⟩ := compact_sliced h'
  obtain ⟨f, hf⟩ := reader (kc.union jc) (union_subset ks js)
  exact ⟨_, f, hf, Ev.mono kh (fun h x hx => Or.inl (h x hx)),
    Ev.mono jh (fun h x hx => Or.inr (h x hx))⟩

/-! ## Jet calculus for comparing two inputs -/

section Heated

open scoped FastInstances.Normed

variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {b : Budget} {j : ℕ} {x y : Hy (X → E)} {r : Hy ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem chord_cd {f : E → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (chord f) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_chord (fun _ _ => by simpa using hf.contDiffAt) (by simp)

omit [FiniteDimensional ℝ E] in
theorem chord_sub {f : E → F} (hf : ContDiff ℝ ∞ f) (x y : E) :
    chord f (x,y) (x - y) = f x - f y :=
  chord_apply_sub fun _ _ => (hf.of_le (by simp)).contDiffAt

omit [FiniteDimensional ℝ F] in
theorem hot {f : E → F} (hf : ContDiff ℝ ∞ f) (hx : JetAt Budget.base j 1 x 0) :
    JetAt b j 1 (fun v => f (x v)) 0 :=
  jet_after hf (jet_up hx) (Budget.bound_base.mp hx.val)

theorem hot_sub {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hx : JetAt Budget.base j 1 x 0) (hy : JetAt Budget.base j 1 y 0)
    (hd : JetAt b j r (fun v => y v - x v) 0) :
    JetAt b j r (fun v => f (y v) - f (x v)) 0 :=
  (((hot (chord_cd hf) (hy.prodMk hx)).clm_apply hd (.const _)).mono
    (.of_ev_eq (.of_forall (one_mul _)))).congr (.of_forall
      (Eventually.of_forall fun _ => (chord_sub hf _ _).symm))

theorem hot_quad {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hx : JetAt Budget.base j 1 x 0) (hy : JetAt Budget.base j 1 y 0)
    (hd : JetAt b j r (fun v => y v - x v) 0) :
    JetAt b j (r * r) (fun v => f (y v) - f (x v) - fderiv ℝ f (x v) (y v - x v)) 0 := by
  have hc := hot_sub (chord_cd hf) (hx.prodMk hx) (hy.prodMk hx)
    ((hd.prodMk JetAt.zero).congr (.of_forall (Eventually.of_forall
      fun _ => Prod.ext rfl (sub_self _))))
  refine (hc.clm_apply hd (.const _)).congr ?_
  exact .of_forall (Eventually.of_forall fun _ => by
    beta_reduce
    rw [sub_apply, chord_sub hf, chord_diag])

end Heated

variable {i j ℓ : ℕ} {a : Band} {c c' c'' : Cost}
  {d d' e : Hy Seed} {g : Hy Tensor} {z : Hy Pt}

def cloud (a : Band) (z : Hy Pt) (g : Hy Tensor) : Hy (Pt → Mark) :=
  fun v => mark g (pc a.B z v)

def dCloud (a : Band) (z : Hy Pt) : Hy (Tensor →ₗ[ℝ] (Pt → Mark)) :=
  LinearMap.pi (fun v => dMark (pc a.B z v))

theorem Deep.pack (h : Deep a j c g) :
    XBound a j c (fun x => pack x g) := by
  intro x hx
  refine (h.field x hx).prodMk (JetAt.pi (fun i => (h.partials i x hx).congr ?_))
  filter_upwards [h.isCd, hx] with u hd hx
  exact (xc_tendsto.eventually (eventually_ne_nhds hx)).mono fun _ hy =>
    pack_eq ((hd.contDiffAt hy).differentiableAt (by simp)) _

theorem Deep.dCloud (h : Deep a j c g) (hx : Ev (z.1 ≠ 0)) :
    JetAt a.b j (c.val z.1) (dCloud a z g) 0 :=
  (h.pack.lift z hx).prodMk JetAt.zero

theorem air_cloud (h : Air a j g) (hz : Ev (z ∈ Driver.shell)) :
    JetAt Budget.base j 1 (cloud a z g) 0 := by
  let a' : Band := ⟨.base, a.B, a.ge_one⟩
  have h' : Air a' j g := ⟨h.modeled, h.tame⟩
  have hx : Ev (z.1 ≠ 0) := hz.mono fun h => h.1
  have hp : ‖z.2‖ ≲[Budget.base] 1 := .trans (.of_le (.of_forall (norm_nonneg _))
    (filter_all _ => (norm_le_rad _).trans (¡hz).2.2)) (.const _)
  exact (h'.deep.pack.lift z hx).prodMk ((dir_bound (a := a')).lift z hx |>.prodMk
    (jet_snd (jet_step (.id hp) a.ge_one)))

variable {K : Set (Ten ℝ)} {f : Mark → Co}

/-- Agreement of coefficients including Fréchet derivatives. -/
theorem reader_agree (hf : Reader K f) (hk : Holds K g) (hz : Ev (z ∈ Driver.shell)) :
    Ev (∀ᶠ v in 𝓝 (0 : Pt), f =ᶠ[𝓝 (cloud a z g v)] readCo) := by
  filter_upwards [hk, hz] with u hk hz
  have t := pc_tendsto (B := a.B) (z := z)
  refine ((t.fst_nhds.eventually (eventually_ne_nhds hz.1)).and
    (t.snd_nhds.eventually (continuous_rad.continuousAt.eventually
      (lt_mem_nhds (lt_of_lt_of_le (show (1:ℝ)/5 < 1/4 by norm_num) hz.2.1))))).mono ?_
  exact fun _ h => hf.eq (hk _ h.1) h.2.le

theorem reader_co (hf : Reader K f) (hk : Holds K d.1) (hz : Ev (z ∈ Driver.shell)) :
    Ev ((fun v => (coeff ℓ d).2 (pc a.B z v)) =ᶠ[𝓝 0]
      fun v => f (cloud a z d.1 v)) :=
  filter_all _ => (¡(reader_agree (a := a) hf hk hz)).mono fun _ h => h.eq_of_nhds.symm

theorem reader_d (hf : Reader K f) (hk : Holds K d.1) (hz : Ev (z ∈ Driver.shell)) :
    Ev ((fun v => (dCoeff ℓ d e).2 (pc a.B z v)) =ᶠ[𝓝 0]
      fun v => fderiv ℝ f (cloud a z d.1 v) (dCloud a z e.1 v)) :=
  filter_all _ => (¡(reader_agree (a := a) hf hk hz)).mono fun _ h =>
    DFunLike.congr_fun h.fderiv_eq.symm _

theorem cloud_sub [UIdx] {g' : Hy Tensor} (v : Pt) :
    cloud a z g' v - cloud a z g v = dCloud a z (g' - g) v :=
  mark_sub ..

theorem Deep.cloud_sub {g' : Hy Tensor} (h : Deep a j c (g' - g)) (hx : Ev (z.1 ≠ 0)) :
    JetAt a.b j (c.val z.1) (fun v => cloud a z g' v - cloud a z g v) 0 :=
  (h.dCloud hx).congr (.of_forall (Eventually.of_forall Cabin.cloud_sub))

/-! ### The launch slot -/

theorem input_mem {B : Launch} (hℓ : ℓ = 1 ∨ ℓ = 2) (hb : (phaseGauge ℓ j).mem B) :
    (phaseGauge 2 j).mem (input ℓ B) := by
  rcases hℓ with rfl | rfl
  · obtain ⟨_, h⟩ := hb
    rw [input, ite_eq_left rfl, sq]
    exact ⟨_, PhaseBall.mul h h⟩
  · exact hb

theorem dInput_mem {B H : Launch} (hℓ : ℓ = 1 ∨ ℓ = 2)
    (hb : (phaseGauge ℓ j).mem B) (hh : (phaseGauge ℓ j).mem H) :
    (phaseGauge 2 j).mem (dInput ℓ B H) := by
  rcases hℓ with rfl | rfl
  · obtain ⟨_, h⟩ := hb
    obtain ⟨_, g⟩ := hh
    exact phaseGauge_valid.smul_mem 2 ⟨_, PhaseBall.mul h g⟩
  · exact hh

namespace PBound

variable {B B' H : Hy Launch}

protected theorem mul (h : PBound a j c B) (g : PBound a j c' H) (hp : c.Product a c' c'') :
    PBound a j c'' (B * H) :=
  fun _ hz => ((h _ hz).mul (g _ hz) (.const _)).mono (hp _)

protected theorem twice (h : PBound a j c B) : PBound a j c ((2:ℝ) • B) :=
  (h.add h).congr (.of_forall (two_smul ℝ B).symm)

protected theorem input (h : PBound a j 1 B) : PBound a j 1 (input ℓ B) := by
  by_cases he : ℓ = 1
  · simpa only [Gas.input, ite_eq_left he, sq] using h.mul h .one_left
  · simpa only [Gas.input, ite_eq_right he]

protected theorem dInput (h : PBound a j 1 B) (g : PBound a j c H) :
    PBound a j c (dInput ℓ B H) := by
  by_cases he : ℓ = 1
  · simpa only [Gas.dInput, ite_eq_left he] using (h.mul g .one_left).twice
  · simpa only [Gas.dInput, ite_eq_right he]

theorem input_sub (h : PBound a j 1 B) (h' : PBound a j 1 B') (g : PBound a j c (B' - B)) :
    PBound a j c (Gas.input ℓ B' - Gas.input ℓ B) := by
  by_cases he : ℓ = 1
  · exact ((h'.add h).mul g .one_left).congr (.of_forall (by
      intro
      rw [Gas.input, Gas.input, ite_eq_left he, ite_eq_left he]
      ring))
  · simpa only [Gas.input, ite_eq_right he]

theorem dInput_sub (h : PBound a j c (B' - B)) (g : PBound a j c' H)
    (hp : c.Product a c' c'') :
    PBound a j c'' (Gas.dInput ℓ B' H - Gas.dInput ℓ B H) := by
  by_cases he : ℓ = 1
  · simpa only [Gas.dInput, ite_eq_left he, sub_mul, smul_sub] using (h.mul g hp).twice
  · simp only [Gas.dInput, ite_eq_right he, sub_self]
    exact .zero

theorem input_quad (h : PBound a j c (B' - B)) (hp : c.Product a c c') :
    PBound a j c' (Gas.input ℓ B' - Gas.input ℓ B - Gas.dInput ℓ B (B' - B)) := by
  by_cases he : ℓ = 1
  · exact (h.mul h hp).congr (.of_forall (by
      intro
      simp only [Gas.input, Gas.dInput, ite_eq_left he, two_smul]
      ring))
  · simp only [Gas.input, Gas.dInput, ite_eq_right he, sub_self]
    exact .zero

end PBound

/-! ### Coefficient estimates -/

structure Prep (a : Band) (j : ℕ) (c : Cost) (d : Hy Seed) : Prop where
  metric : Deep a j c d.1
  launch : PBound a j c d.2

structure Weather (a : Band) (j : ℕ) (d : Hy Seed) : Prop where
  air : Air a j d.1
  launch : PBound a j 1 d.2

theorem Prep.lower (h : Prep a j c d) (hi : i ≤ j) : Prep a i c d :=
  ⟨h.metric.lower hi, h.launch.lower hi⟩

namespace Weather
variable (h : Weather a j d)
include h

theorem prep : Prep a j 1 d := ⟨h.air.deep, h.launch⟩

theorem lower (hi : i ≤ j) : Weather a i d :=
  ⟨h.air.lower hi, h.launch.lower hi⟩

theorem base : Modeled Base d.1 := modeled_base h.air.modeled

theorem main : KBound a j 1 (coeff ℓ d) := by
  obtain ⟨_, _, hf, hk, -⟩ := reader_pair h.base h.base
  exact ⟨h.launch.input, fun _ hz =>
    (hot hf.cd (air_cloud h.air hz)).congr (reader_co hf hk hz)⟩

theorem slope (he : Prep a j c e) : KBound a j c (dCoeff ℓ d e) := by
  obtain ⟨_, _, hf, hk, -⟩ := reader_pair h.base h.base
  exact ⟨h.launch.dInput he.launch, fun _ hz =>
    (((hot (hf.cd.fderiv_right (by simp)) (air_cloud h.air hz)).clm_apply
      (he.metric.dCloud (hz.mono fun h => h.1)) (.const _)).mono
        (.of_ev_eq (.of_forall (one_mul _)))).congr (reader_d hf hk hz)⟩

theorem lip (h' : Weather a j d') (hd : Prep a j c (d' - d)) :
    KBound a j c (coeff ℓ d' - coeff ℓ d) := by
  obtain ⟨_, _, hf, hk, hk'⟩ := reader_pair h.base h'.base
  refine ⟨h.launch.input_sub h'.launch hd.launch, fun z hz =>
    (hot_sub hf.cd (air_cloud h.air hz) (air_cloud h'.air hz)
      (Deep.cloud_sub hd.metric (hz.mono fun h => h.1))).congr ?_⟩
  exact filter_all _ => (¡(reader_co (d := d') (a := a) (ℓ := ℓ) hf hk' hz)).sub
    ¡(reader_co (d := d) (a := a) (ℓ := ℓ) hf hk hz)

theorem quad (h' : Weather a j d') (hd : Prep a j c (d' - d))
    (hp : c.Product a c c') :
    KBound a j c' (coeff ℓ d' - coeff ℓ d - dCoeff ℓ d (d' - d)) := by
  obtain ⟨_, _, hf, hk, hk'⟩ := reader_pair h.base h'.base
  refine ⟨PBound.input_quad (B := d.2) (B' := d'.2) hd.launch hp, fun z hz =>
    ((hot_quad hf.cd (air_cloud h.air hz) (air_cloud h'.air hz)
      (Deep.cloud_sub hd.metric (hz.mono fun h => h.1))).mono (hp _)).congr ?_⟩
  simp only [cloud_sub]
  exact filter_all _ => ((¡(reader_co (d := d') (a := a) (ℓ := ℓ) hf hk' hz)).sub
    ¡(reader_co (d := d) (a := a) (ℓ := ℓ) hf hk hz)).sub
    ¡(reader_d (ℓ := ℓ) hf hk hz)

theorem slope_lip (h' : Weather a j d') (hd : Prep a j c (d' - d)) (he : Prep a j c' e)
    (hp : c.Product a c' c'') :
    KBound a j c'' (dCoeff ℓ d' e - dCoeff ℓ d e) := by
  obtain ⟨_, _, hf, hk, hk'⟩ := reader_pair h.base h'.base
  refine ⟨hd.launch.dInput_sub he.launch hp, fun z hz => ?_⟩
  have hx := hz.mono fun h => h.1
  refine (((hot_sub (hf.cd.fderiv_right (by simp)) (air_cloud h.air hz)
    (air_cloud h'.air hz) (Deep.cloud_sub hd.metric hx)).clm_apply (he.metric.dCloud hx)
      (.const _)).mono (hp _)).congr ?_
  simp only [sub_apply]
  exact filter_all _ => (¡(reader_d (ℓ := ℓ) hf hk' hz)).sub ¡(reader_d (ℓ := ℓ) hf hk hz)

end Weather

/-! ## Thermal regime

`Safe` seeds are the regime of qualitative conclusions. Inputs need not
be close; even there we have derivative identities. To control finite
differences through order `j`, we additionally need bounds and modeling
as in `Weather`; this is the thermal regime.

We continue to reason in the absolute ultrapower.
-/

/-- Soft band with any prescribed large frequency. -/
theorem soft_band (B : Hy ℝ) (hb : Ev (1 ≤ B)) : ∃ a : Band, a.Soft ∧ (@a.B) = (@B) := by
  refine ⟨⟨Budget.poly 0 B, B, hb⟩, (Budget.bound_one _).mpr ⟨1, .const _, ?_⟩, rfl⟩
  change Ev (|B| ≤ max 2 B ^ (1 : ℝ))
  filter_upwards [hb] with i hi
  rw [Real.rpow_one, abs_of_pos (one_pos.trans_le hi)]
  exact le_max_right ..

theorem soft_pair {X : Type*} [AddCommGroup X] [Module ℝ X] {p : Gauge X}
    {x y : Hy X} (hp : p.Valid) (hx : Ev (p.mem x)) (hy : Ev (p.mem y)) :
    ∃ a : Band, a.Soft ∧ x ≲g[p] a.B ∧ y ≲g[p] a.B := by
  obtain ⟨r, hr⟩ := ev_exists.mp hx
  obtain ⟨s, hs⟩ := ev_exists.mp hy
  obtain ⟨a, ha, he⟩ := soft_band (max (max r s) 1) (.of_forall (le_max_right ..))
  refine ⟨a, ha, ?_⟩
  rw [he]
  exact ⟨.of_ball (filter_all _ => hp.mono ¡hr (le_max_of_le_left (le_max_left ..))),
    .of_ball (filter_all _ => hp.mono ¡hs (le_max_of_le_left (le_max_right ..)))⟩

variable {k : ℕ} {r : Hy ℝ}

theorem soft_bound {X : Type*} {p : Gauge X} {x : Hy X} (ha : a.Soft) (hx : x ≲g[p] a.B) :
    x ≲g[a.b, p] 1 :=
  (hx.mono (Budget.base_le _)).trans ha

theorem Prep.of_src (hd : d ≲g[a.b, srcG ℓ (j+1)] r) :
    Prep a j (flat r) d :=
  ⟨.of_gauge (src_fst hd), .of_gauge (src_snd (lower_src hd j.le_succ))⟩

theorem Weather.of_soft (hm : Modeled (Gentle j) d.1) (ha : a.Soft)
    (hd : d ≲g[srcG ℓ (j+1)] a.B) : Weather a j d :=
  ⟨Air.of_top hm (src_fst hd), (Prep.of_src (soft_bound ha hd)).launch⟩

def Loaded (ℓ : ℕ) (d : Hy Seed) : Prop := Ev ((srcG ℓ 8).mem d)

structure Safe (ℓ : ℕ) (d : Hy Seed) : Prop where
  kind : ℓ = 1 ∨ ℓ = 2
  modeled : Modeled (Gentle 8) d.1
  loaded : Loaded ℓ d

structure Thermal (a : Band) (j ℓ : ℕ) (d : Hy Seed) : Prop
    extends Safe ℓ d, Weather a j d

theorem Thermal.lower (h : Thermal a j ℓ d) (hi : i ≤ j) : Thermal a i ℓ d :=
  ⟨h.toSafe, h.toWeather.lower hi⟩

theorem safe_of_higher (hℓ : ℓ = 1 ∨ ℓ = 2) (hm : Modeled (Gentle j) d.1)
    (hd : Ev ((srcG ℓ j).mem d)) (hj : 8 ≤ j) : Safe ℓ d :=
  ⟨hℓ, lower_modeled hm hj, filter_all _ => (¡hd).imp fun _ => srcG_lower hj⟩

theorem thermal_of_soft (hℓ : ℓ = 1 ∨ ℓ = 2) (hm : Modeled (Gentle j) d.1) (ha : a.Soft)
    (hd : d ≲g[srcG ℓ j] a.B) (hj : 8 ≤ j) (hi : i+1 ≤ j) :
    Thermal a i ℓ d :=
  ⟨safe_of_higher hℓ hm hd.mem hj,
   Weather.of_soft (lower_modeled hm (by omega)) ha (lower_src hd hi)⟩

theorem thermal (h : Gate ℓ j d) : Thermal plain (j+7) ℓ d :=
  thermal_of_soft h.kind h.modeled plain_soft h.src (by omega) le_rfl

namespace Loaded

protected theorem add (hd : Loaded ℓ d) (he : Loaded ℓ e) : Loaded ℓ (d + e) :=
  filter_all _ => srcG_valid.add_mem ¡hd ¡he

protected theorem sub (hd : Loaded ℓ d) (he : Loaded ℓ e) : Loaded ℓ (d - e) :=
  filter_all _ => srcG_valid.sub_mem ¡hd ¡he

protected theorem smul (hd : Loaded ℓ d) (t : Hy ℝ) : Loaded ℓ (t • d) :=
  filter_all _ => srcG_valid.smul_mem t ¡hd

theorem launch (hd : Loaded ℓ d) : Ev ((phaseGauge ℓ 1).mem d.2) :=
  filter_all _ => phase_mem_lower (srcG_mem.mp ¡hd).2 (by decide)

theorem regular (hd : Loaded ℓ d) : Ev (Regular d.1) := by
  filter_upwards [hd] with i hi
  obtain ⟨_, hg⟩ := (srcG_mem.mp hi).1
  exact fun _ hx => (hg.1.contDiffAt hx).differentiableAt (by simp)

end Loaded

variable [GasAPI]

theorem Safe.background (h : Safe ℓ d) : Ev (Background d) :=
  filter_all _ => ⟨¡h.loaded.regular,
    (¡(driver_sound.ready (modeled_base h.modeled))).base.good⟩

omit [GasAPI] in
theorem Safe.weather (h : Safe ℓ d) : ∃ a, Weather a 1 d :=
  let ⟨_, ha, hd, _⟩ := soft_pair srcG_valid h.loaded h.loaded
  ⟨_, Weather.of_soft (lower_modeled h.modeled (by decide)) ha (lower_src hd (by decide))⟩

theorem Safe.sol (h : Safe ℓ d) :
    Ev (Sol d.1 (input ℓ d.2) (output ℓ d).1) :=
  let ⟨_, w⟩ := h.weather
  w.air.solve (filter_all _ => input_mem h.kind ¡h.loaded.launch)
    (F := 0) (.of_forall ⟨0, phaseGauge_valid.zero⟩)

theorem Safe.trip (h : Safe ℓ d) : Ev (Trip ℓ d) :=
  let ⟨_, w⟩ := h.weather
  filter_all _ => (¡h.background).trip ¡w.main.clear ¡h.sol

theorem Thermal.back (h : Thermal a j ℓ d) {u : Hy Ans}
    (hu : Ev (Admissible u)) (hz : ZBound a j c (A (coeff ℓ d) u)) :
    OBound a j c u :=
  inverse h.air (filter_all _ => (¡h.background).runs) h.main hu hz

theorem Thermal.out (h : Thermal a j ℓ d) :
    OBound a j 1 (output ℓ d) :=
  h.back (h.trip.mono Trip.adm)
    (h.main.feed.congr (filter_all _ => (¡h.trip).equation.symm))

theorem Safe.variation (h : Safe ℓ d) (he : Loaded ℓ e) :
    Ev (Variation ℓ d e) := by
  obtain ⟨a, ha, hd, hd'⟩ := soft_pair srcG_valid h.loaded he
  have t : Thermal a 2 ℓ d := thermal_of_soft h.kind h.modeled ha hd le_rfl (by decide)
  have t₁ := t.lower (show 1 ≤ 2 by decide)
  have hk : KBound a 1 1 (dCoeff ℓ d e) :=
    t₁.slope (Prep.of_src (soft_bound ha (lower_src hd' (by decide))))
  have hl := h.trip.mono fun ht => ht.adm.lit
  have hp := ((hk.act_soft ha t.out .one_left).force.neg.congr
    (filter_all _ => ((¡h.background).force_eq ¡hl ¡he.regular).symm)).mem
      (filter_all _ => (¡h.background).shape_force ℓ ¡hl ¡he.regular)
  have hs := t₁.air.solve (filter_all _ => dInput_mem h.kind ¡h.loaded.launch ¡he.launch) hp
  exact filter_all _ => (¡h.background).variation ¡h.trip ¡he.regular ¡t₁.main.clear ¡hk.clear ¡hs

/-! ## Finite differences

The derivative losses come from applying transport actions. For
instance to estimate the quadratic error at order `j` we need the
linearized output at order `j+1`, hence the original output at order
`j+2`.
-/

namespace Thermal

theorem secant (h : Thermal a (j+1) ℓ d) (h' : Thermal a (j+1) ℓ d')
    (hd : Prep a j c (d' - d)) :
    OBound a j (c.scale a.B) (output ℓ d' - output ℓ d) :=
  let t := h.lower j.le_succ
  let t' := h'.lower j.le_succ
  t'.back (filter_all _ => (¡h'.trip).adm.sub (¡h.trip).adm)
    (((t.lip t'.toWeather hd).effective h.out).congr
      (filter_all _ => (A_secant (¡h.trip).equation (¡h'.trip).equation).symm))

variable (hs : a.Soft)
include hs

theorem sub (h : Thermal a (j+1) ℓ d) (h' : Thermal a (j+1) ℓ d')
    (hd : Prep a j c (d' - d)) :
    OBound a j c (output ℓ d' - output ℓ d) :=
  (h.secant h' hd).smaller (Cost.scale_small hs)

theorem d_out (h : Thermal a (j+1) ℓ d) (he : Loaded ℓ e) (hp : Prep a j c e) :
    OBound a j c (dOutput ℓ d e) :=
  let t := h.lower j.le_succ
  let v := h.variation he
  t.back (v.mono Variation.adm)
    (((t.slope hp).effective_soft hs h.out).congr (filter_all _ => (¡v).equation.symm))

theorem error_bound (h : Thermal a (j+2) ℓ d) (h' : Thermal a (j+2) ℓ d')
    (hd : Prep a (j+1) c (d' - d)) (hp : c.Product a c c') :
    OBound a j c' (output ℓ d' - output ℓ d - dOutput ℓ d (d' - d)) :=
  let t₁ := h.lower (j+1).le_succ
  let t := t₁.lower j.le_succ
  let t' := h'.lower (show j ≤ j+2 by omega)
  let he := h'.loaded.sub h.loaded
  let v := h.variation he
  let hd₀ := hd.lower j.le_succ
  t'.back (filter_all _ => ((¡h'.trip).adm.sub (¡h.trip).adm).sub (¡v).adm)
    ((((t.quad t'.toWeather hd₀ hp).effective_soft hs t₁.out).sub
      ((t.lip t'.toWeather hd₀).act_soft hs (h.d_out hs he hd) hp)).congr
        (filter_all _ => (A_quad (¡h.trip).equation (¡h'.trip).equation (¡v).equation).symm))

theorem d_sub (h : Thermal a (j+2) ℓ d) (h' : Thermal a (j+2) ℓ d')
    (hd : Prep a (j+1) c (d' - d)) (he : Loaded ℓ e) (hv : Prep a (j+1) c' e)
    (hp : c.Product a c' c'') :
    OBound a j c'' (dOutput ℓ d' e - dOutput ℓ d e) := by
  have t₁ := h.lower (j+1).le_succ
  have t := t₁.lower j.le_succ
  have t' := h'.lower (show j ≤ j+2 by omega)
  have hd₀ := hd.lower j.le_succ
  have hv₀ := hv.lower j.le_succ
  have v := h.variation he
  have v' := h'.variation he
  have hx := (t.slope_lip (ℓ := ℓ) t'.toWeather hd₀ hv₀ hp).effective_soft hs t₁.out
  have hy := (t'.slope (ℓ := ℓ) hv₀).act_soft hs (h.sub hs h' hd) hp.comm
  have hz := (t.lip (ℓ := ℓ) t'.toWeather hd₀).act_soft hs (h.d_out hs he hv) hp
  exact t'.back (filter_all _ => (¡v').adm.sub (¡v).adm)
    (((hx.sub hy).sub hz).congr (filter_all _ => (A_d_secant (¡v).equation (¡v').equation).symm))

end Thermal

namespace Safe

variable (h : Safe ℓ d)
include h

private theorem eq_d (he : Loaded ℓ e) {v : Hy Ans} (hv : Ev (Admissible v))
    (hz : Ev (A (coeff ℓ d) v = eff (output ℓ d) (dCoeff ℓ d e))) :
    Ev (dOutput ℓ d e = v) :=
  let ⟨_, hb⟩ := barrier h.modeled
  have var := h.variation he
  filter_all _ => (¡h.background).runs.unique ¡hb (¡var).adm ¡hv
    ((¡var).equation.trans (¡hz).symm)

theorem d_add {w : Hy Seed} (he : Loaded ℓ e) (hw : Loaded ℓ w) :
    Ev (dOutput ℓ d (e + w) = dOutput ℓ d e + dOutput ℓ d w) := by
  have u := h.variation he
  have v := h.variation hw
  apply h.eq_d (he.add hw) (filter_all _ => (¡u).adm.add (¡v).adm)
  filter_upwards [u, v] with i u v
  rw [map_add, u.equation, v.equation, map_add, map_add]

theorem d_smul (he : Loaded ℓ e) (t : Hy ℝ) :
    Ev (dOutput ℓ d (t • e) = t • dOutput ℓ d e) := by
  have u := h.variation he
  apply h.eq_d (he.smul t) (filter_all _ => (¡u).adm.smul t)
  filter_upwards [u] with i u
  rw [map_smul, u.equation, map_smul, map_smul]

end Safe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin
