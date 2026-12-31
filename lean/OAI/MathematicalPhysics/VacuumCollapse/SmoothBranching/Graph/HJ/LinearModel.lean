module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Problem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.CharInv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Gain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowC
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Characteristic regularity; mixed maps in the linear model

The limiting Hamiltonian after height scaling; see `Problem`. The mixed
maps have a simple formula in terms of the angular backward flow
and the gain of the scalar transport ODE.

We compute this by solving the HJ equation with affine initial data. Indeed,
the characteristic starting at `(x₀,z₀,p₀)` is captured by the solution
with initial height `z₀ + τ⁻¹ p₀(x − x₀)`. Its height and momentum at
time `t` can be read off explicitly by the product rule.

`Good.seam` verifies the solver's quantitative hypotheses from finite
bunching tests on the gain and angular derivative, provided the
slope scale `τ` is sufficiently small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FastInstances FastInstances.Normed

/-! ## Regularity consequences for the characteristic field -/

open SmoothBranching.Extensions

open Set _root_.Filter
open scoped Topology _root_.ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "P" => X →L[ℝ] ℝ
local notation "Y" => ℝ × P
local notation "Z" => X × Y
local notation "Q" => ℝ × Z

section
variable [FiniteDimensional ℝ X] {m n : ℕ∞ω}

namespace Char

lemma eq_of_dual {x y : X} (h : ∀ p : P, p x = p y) : x = y :=
  (Module.evalEquiv ℝ X).injective
    (LinearMap.ext fun p => h (LinearMap.toContinuousLinearMap p))

private lemma smooth_linear {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (r : ℝ) x, f (r • x) = r • f x) :
    ContDiff ℝ n f :=
  let v : E →ₗ[ℝ] F := ⟨⟨f, ha⟩, hs⟩
  (LinearMap.toContinuousLinearMap v).contDiff

lemma vector_contDiff : ContDiff ℝ n (vector (X := X)) := by
  have ha (l l' : P →L[ℝ] ℝ) : vector (l + l') = vector l + vector l' := by
    refine eq_of_dual fun p => ?_
    rw [map_add, vector_eval, vector_eval, vector_eval]
    rfl
  have hs (r : ℝ) (l : P →L[ℝ] ℝ) : vector (r • l) = r • vector l := by
    refine eq_of_dual fun p => ?_
    rw [map_smul, vector_eval, vector_eval]
    rfl
  exact smooth_linear _ ha hs

private lemma velocity_contDiff (τ : ℝ) :
    ContDiff ℝ n fun a : Q × ℝ × (Q →L[ℝ] ℝ) =>
      velocity τ a.1.2.2.2 a.2.1 a.2.2 := by
  have hp : ContDiff ℝ n (fun a : Q × ℝ × (Q →L[ℝ] ℝ) => a.1.2.2.2) :=
    contDiff_fst.snd.snd.snd
  have hd : ContDiff ℝ n (fun a : Q × ℝ × (Q →L[ℝ] ℝ) => a.2.2) := contDiff_snd.snd
  unfold velocity
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact (vector_contDiff.comp
      (hd.clm_comp (contDiff_const (c := injP)))).const_smul (-τ)
  · exact contDiff_snd.fst.sub (hd.clm_apply (injP.contDiff.comp hp))
  · exact ((hd.clm_comp (contDiff_const (c := injX))).const_smul τ).add
      ((hd.clm_apply (contDiff_const (c := (0, 0, 1, 0)))).smul hp)

end Char

variable {ι : Type*} {l : Filter ι}

theorem char_tendsCAt (τ : ℝ) {H : ι → Q → ℝ} {H₀ : Q → ℝ} {q : Q}
    (h : TendsCAt n l H H₀ q) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i => char τ (H i)) (char τ H₀) q :=
  (tendsCAt_id.prodMk ((h.of_le (le_self_add.trans hm)).prodMk (h.fderiv_right hm))).andThen
    (Char.velocity_contDiff τ).contDiffAt.tendsCAt

theorem char_contDiffAt (τ : ℝ) {H : Q → ℝ} {q : Q}
    (h : ContDiffAt ℝ n H q) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (char τ H) q :=
  (char_tendsCAt τ (l := (⊤ : Filter Unit)) h.tendsCAt hm).contDiffAt

theorem char_contDiff (τ : ℝ) {H : Q → ℝ}
    (h : ContDiff ℝ n H) (hm : m + 1 ≤ n) : ContDiff ℝ m (char τ H) :=
  contDiff_iff_contDiffAt.mpr fun _ => char_contDiffAt τ h.contDiffAt hm

theorem char_slowCAt (τ : ℝ) {t : ι → ℝ} {H : ι → Q → ℝ} {H₀ : Q → ℝ} {q : Q}
    (h : SlowCAt l t H q) (hc : TendsCAt 1 l H H₀ q) :
    SlowCAt l t (fun i => char τ (H i)) q :=
  (slowCAt_id.prodMk (h.prodMk h.fderiv_right)).andThen
    (tendsto_snd.prodMk_nhds (hc.tendsto.prodMk_nhds
      (hc.fderiv_right (m := 0) (by decide)).tendsto))
    (Char.velocity_contDiff τ).slowCAt

end

/-! ## Linear model -/

namespace Linear

open Mixed

section
variable (B : ℝ × X → X) (a : ℝ × X → ℝ) (τ : ℝ)

/-- The linear model Hamiltonian. -/
def ham (q : Q) : ℝ :=
  a (q.1, q.2.1) * q.2.2.1 - τ⁻¹ * q.2.2.2 (B (q.1, q.2.1))

/-- Angular foot point at time zero. -/
def foot (t : ℝ) (x : X) : X :=
  (odeC B).flow t x 0

structure Good : Prop where
  base : ContDiff ℝ 3 B
  coeff : ContDiff ℝ 3 a
  frozen : ∀ t x, 8 ≤ ‖x‖ → B (t, x) = 0

private def height (x₀ : X) (y : Y) (q : ℝ × X) : ℝ :=
  gain B a 0 q.1 q.2 * (y.1 + τ⁻¹ * y.2 (foot B q.1 q.2 - x₀))

private def sectionOf (u : ℝ × X → ℝ) (q : ℝ × X) : Y :=
  (u q, τ • fderiv ℝ (fun x => u (q.1, x)) q.2)

/-- Mixed fiber map in the model. -/
def fiber (t : ℝ) (x : X) (y : Y) : Y :=
  (gain B a 0 t x * y.1,
    gain B a 0 t x • y.2.comp (fderiv ℝ (foot B t) x)
      + (τ * y.1) • fderiv ℝ (gain B a 0 t) x)

variable [FiniteDimensional ℝ X]

def field : Q → Z :=
  char τ (ham B a τ)

def problem (J : ℕ) (T : ℝ) (cap : Set X) (H : ℕ → Q → ℝ) : Problem X :=
  ⟨J, T, cap, field B a τ, τ, H⟩

end

variable {B : ℝ × X → X} {a : ℝ × X → ℝ} {τ : ℝ}

/-! ## Calculus -/

private lemma section_sol {u : ℝ × X → ℝ} {q : ℝ × X}
    (hτ : τ ≠ 0) (hu : DifferentiableAt ℝ u q)
    (hd : fderiv ℝ u q (1, B q) = a q * u q) :
    SolAt τ (ham B a τ) (sectionOf τ u) q := by
  have dx (x) : τ⁻¹ * (sectionOf τ u q).2 x = fderiv ℝ u q (0, x) := by
    change τ⁻¹ * (τ * _) = _
    rw [inv_mul_cancel_left₀ hτ]
    exact (((Push.const q.2 x q.1).prod (Push.id _ _)).through (Push.of_diff hu _)).eq
  have dt : fderiv ℝ u q (1, 0) = a q * u q - fderiv ℝ u q (0, B q) := by
    rw [← hd, ← map_sub]
    simp
  refine hu.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext ?_)
  rintro ⟨t, x⟩
  change fderiv ℝ u q (t, x) =
    (a q * u q - τ⁻¹ * (sectionOf τ u q).2 (B q)) * t + τ⁻¹ * (sectionOf τ u q).2 x
  rw [dx, dx, ← dt, mul_comm _ t, ← smul_eq_mul, ← map_smul, ← map_add]
  simp

lemma ham_cd {n : ℕ∞ω} (hB : ContDiff ℝ n B) (ha : ContDiff ℝ n a) (τ : ℝ) :
    ContDiff ℝ n (ham B a τ) :=
  ((ha.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul contDiff_snd.snd.fst).sub
    (contDiff_const.mul (contDiff_snd.snd.snd.clm_apply
      (hB.comp (contDiff_fst.prodMk contDiff_snd.fst))))

private lemma cd_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ × X → E}
    (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 2 (fun q : ℝ × X => fderiv ℝ (fun x => u (q.1, x)) q.2) := by
  refine ContDiff.fderiv (m := 3) ?_ contDiff_snd (by decide)
  exact hu.comp (contDiff_fst.fst.prodMk contDiff_snd)

private lemma section_cd {u : ℝ × X → ℝ} (hu : ContDiff ℝ 3 u) (τ : ℝ) :
    ContDiff ℝ 2 (sectionOf τ u) :=
  (hu.of_le (by decide)).prodMk ((cd_dx hu).const_smul τ)

variable [FiniteDimensional ℝ X]

namespace Good

variable (h : Good B a)
include h

omit [FiniteDimensional ℝ X] in
private lemma ham_diff (τ : ℝ) : Differentiable ℝ (ham B a τ) :=
  (ham_cd h.base h.coeff τ).differentiable (by decide)

lemma field_cd (τ : ℝ) : ContDiff ℝ 1 (field B a τ) :=
  char_contDiff τ (ham_cd h.base h.coeff τ) (by decide)

lemma field_fst (hτ : τ ≠ 0) (t : ℝ) (x : X) (y : Y) :
    (field B a τ (t, x, y)).1 = B (t, x) := by
  refine Char.eq_of_dual fun p => ?_
  have e : fderiv ℝ (ham B a τ) (t, x, y) (0, 0, 0, p) =
      0 - τ⁻¹ * p (B (t, x)) := by
    have i := (Push.const y.2 p t).prod ((Push.const y.2 p x).prod
      ((Push.const y.2 p y.1).prod (Push.id ..)))
    exact (i.through (Push.of_diff (h.ham_diff τ (t, x, y)) _)).unique
      ((Push.const _ _ (a (t, x) * y.1)).sub
        (((Push.id y.2 p).apply_const (B (t, x))).const_mul _))
  rw [field, char_p, e, zero_sub, neg_mul_neg, mul_inv_cancel_left₀ hτ]

lemma lives (s : ℝ) (x : X) (t : ℝ) : (odeC B).Lives s x t :=
  lives_of_compact (h.base.of_le (by decide))
    (fun u y hy => h.frozen u y (not_lt.mp fun hc =>
      hy (mem_closedBall_zero_iff.mpr hc.le)))
    (isCompact_closedBall 0 8) s x t

lemma foot_cd : ContDiff ℝ 3 (fun q : ℝ × X => foot B q.1 q.2) := by
  have f : ContDiff ℝ 3 (odeC B).flowMap :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      (odeC_good B).contDiffAt_flowMap (h.lives ..) (by decide) (by decide)
        (fun _ _ => h.base.contDiffAt)
  exact f.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))

lemma gain_cd : ContDiff ℝ 3 (fun q : ℝ × X => gain B a 0 q.1 q.2) := by
  have g : ContDiff ℝ 3 (fun q : ℝ × ℝ × X => gain B a q.1 q.2.1 q.2.2) :=
    contDiff_iff_contDiffAt.mpr fun _ => gain_contDiffAt (by decide) (h.lives ..)
      (fun _ _ => h.base.contDiffAt) (fun _ _ => h.coeff.contDiffAt)
  exact g.comp (contDiff_const.prodMk contDiff_id)

private lemma height_cd (τ : ℝ) (x₀ : X) (y : Y) :
    ContDiff ℝ 3 (height B a τ x₀ y) :=
  h.gain_cd.mul (contDiff_const.add (contDiff_const.mul
    (y.2.contDiff.comp (h.foot_cd.sub contDiff_const))))

private lemma height_sol (hτ : τ ≠ 0) (x₀ : X) (y : Y) (t : ℝ) (x : X) :
    SolAt τ (ham B a τ) (sectionOf τ (height B a τ x₀ y)) (t, x) := by
  have hd := (h.height_cd τ x₀ y).differentiable (by decide) (t, x)
  refine section_sol hτ hd ?_

  let γ := (odeC B).flow t x
  have eq : γ t = x := Evolution.flow_self ..
  have hp : HasDerivAt (fun s => (s, γ s)) (1, B (t, x)) t :=
    (hasDerivAt_id' t).prodMk (eq ▸ ((odeC_good B).hasDerivAt (h.lives t x t)))
  let u := height B a τ x₀ y
  have du : HasFDerivAt u (fderiv ℝ u (t, x)) ((fun s => (s, γ s)) t) := by
    dsimp only
    rw [eq]
    exact hd.hasFDerivAt
  apply (du.comp_hasDerivAt t hp).unique
  change HasDerivAt (fun s => u (s, γ s)) _ t
  let z := y.1 + τ⁻¹ * y.2 (foot B t x - x₀)
  have eu : (fun s => u (s, γ s)) = fun s => gain B a 0 s (γ s) * z := by
    funext s
    have e : foot B s (γ s) = foot B t x :=
      (odeC_good B).flow_flow (h.lives ..) (h.lives ..)
    simp only [u, height, e, z]
  have dg : HasDerivAt (fun s => gain B a 0 s (γ s))
      (gain B a 0 t (γ t) * a (t, γ t)) t :=
    gain_deriv (h.lives ..) (h.lives ..) (fun _ _ => h.coeff.continuous.continuousAt)
  rw [eq, mul_comm] at dg
  change HasDerivAt _ (a (t, x) * (gain B a 0 t x * z)) t
  rw [eu, ← mul_assoc]
  exact dg.mul_const z

/-! ## Characteristic flow -/

private lemma section_fiber (hτ : τ ≠ 0) (t : ℝ) (x : X) (y : Y) :
    sectionOf τ (height B a τ (foot B t x) y) (t, x) = fiber B a τ t x y := by
  have df : DifferentiableAt ℝ (foot B t) x :=
    ((h.foot_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)) x
  have dg : DifferentiableAt ℝ (gain B a 0 t) x :=
    ((h.gain_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)) x
  let z (w) := y.1 + τ⁻¹ * y.2 (foot B t w - foot B t x)
  have ez : z x = y.1 := by simp [z]
  have dz : HasFDerivAt z (τ⁻¹ • y.2.comp (fderiv ℝ (foot B t) x)) x :=
    ((y.2.hasFDerivAt.comp x (df.hasFDerivAt.sub_const _)).const_mul τ⁻¹).const_add _
  have d := dg.hasFDerivAt.mul dz
  refine Prod.ext (congrArg (gain B a 0 t x * ·) ez) ?_
  change τ • fderiv ℝ ((gain B a 0 t) * z) x = _ + _
  rw [d.fderiv, ez, smul_add, smul_comm τ, smul_inv_smul₀ hτ, smul_smul]

omit [FiniteDimensional ℝ X] h in
lemma fiber_zero (τ : ℝ) (x : X) (y : Y) : fiber B a τ 0 x y = y := by
  have ef : foot B 0 = id := funext fun _ => Evolution.flow_self ..
  have eg : gain B a 0 0 = Function.const X 1 := funext fun _ => gain_self ..
  rw [fiber, gain_self, ef, eg, fderiv_id, fderiv_const]
  simp

variable (hτ : τ ≠ 0)
include hτ

lemma char_flow (x₀ : X) (y : Y) (t : ℝ) :
    (odeC (field B a τ)).Lives 0 (x₀, y) t ∧
    (odeC (field B a τ)).flow 0 (x₀, y) t =
      ((odeC B).flow 0 x₀ t, fiber B a τ t ((odeC B).flow 0 x₀ t) y) := by
  let γ := (odeC B).flow 0 x₀
  let u := sectionOf τ (height B a τ x₀ y)
  let z (s) := (γ s, u (s, γ s))
  have hu : ContDiff ℝ 2 u := section_cd (h.height_cd ..) τ
  have eu (s) : u (s, γ s) = fiber B a τ s (γ s) y := by
    have e : foot B s (γ s) = x₀ := (odeC_good B).flow_back (h.lives ..)
    unfold u
    rw [← e]
    exact h.section_fiber hτ s (γ s) y
  have ez : z 0 = (x₀, y) :=
    Prod.ext (Evolution.flow_self ..) ((eu 0).trans (fiber_zero ..))

  have sol : (odeC (field B a τ)).Sol z univ := by
    intro s _
    let v := field B a τ (s, z s)
    have dx : HasDerivAt γ v.1 s :=
      (show v.1 = B (s, γ s) from h.field_fst hτ ..) ▸
        (odeC_good B).hasDerivAt (h.lives ..)
    have eq : fderiv ℝ u (s, γ s) (1, v.1) = v.2 :=
      SolAt.deriv_char hτ (h.ham_diff τ _) hu.contDiffAt
        (Eventually.of_forall (fun _ => h.height_sol hτ ..))
    have du : DifferentiableAt ℝ u ((fun r => (r, γ r)) s) :=
      hu.differentiable (by decide) _
    have dz : HasDerivAt (fun r => u (r, γ r)) v.2 s := by
      rw [← eq]
      exact du.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk dx)
    exact ⟨(h.field_cd τ).contDiffAt, (dx.prodMk dz).hasDerivWithinAt⟩

  rw [← ez]
  let good := odeC_good (field B a τ)
  exact ⟨good.lives_of_sol isPreconnected_univ sol (mem_univ 0) (mem_univ t),
    (good.eq_of_sol isPreconnected_univ sol (mem_univ 0) (mem_univ t)).trans
      (Prod.ext rfl (eu t))⟩

lemma flow_fst (x₀ : X) (y : Y) (t : ℝ) :
    ((odeC (field B a τ)).flow 0 (x₀, y) t).1 = (odeC B).flow 0 x₀ t :=
  congrArg Prod.fst (h.char_flow hτ x₀ y t).2

private lemma valid (t : ℝ) (x : X) (y : Y) :
    Valid (field B a τ) (t, x, y) ∧
      mixX (field B a τ) (t, x, y) = foot B t x := by
  have hr : Root (field B a τ) (t, x, y) (foot B t x) :=
    ⟨(h.char_flow hτ ..).1,
      (h.flow_fst hτ ..).trans ((odeC_good B).flow_back (h.lives ..))⟩
  have hv : Valid (field B a τ) (t, x, y) := by
    refine valid_of_single _ hr (fun x₀ hr₀ => ?_)
    have e : (odeC B).flow 0 x₀ t = x := (h.flow_fst hτ x₀ y t).symm.trans hr₀.2
    rw [← e]
    exact ((odeC_good B).flow_back (h.lives ..)).symm
  exact ⟨hv, (hv.unique hr).symm⟩

lemma mixX_eq (t : ℝ) (x : X) (y : Y) : mixX (field B a τ) (t, x, y) = foot B t x :=
  (h.valid hτ t x y).2

lemma mixY_eq (t : ℝ) (x : X) (y : Y) : mixY (field B a τ) (t, x, y) = fiber B a τ t x y := by
  rw [mixY, h.mixX_eq hτ, (h.char_flow hτ ..).2]
  have e : (odeC B).flow 0 (foot B t x) t = x := (odeC_good B).flow_back (h.lives ..)
  rw [e]

theorem model : Model (field B a τ) where
  complete t z := (h.char_flow hτ ..).1
  frozen q hq := (h.field_fst hτ ..).trans (h.frozen _ _ hq)
  valid q := (h.valid hτ ..).1
  indep t x y := (h.mixX_eq hτ ..).trans (h.mixX_eq hτ ..).symm
  smooth := by
    have e : mixX (field B a τ) = fun q => foot B q.1 q.2.1 :=
      funext fun _ => h.mixX_eq hτ ..
    rw [e]
    exact (h.foot_cd.of_le (by decide)).comp (contDiff_fst.prodMk contDiff_snd.fst)

lemma mixY_cd : ContDiff ℝ 1 (mixY (field B a τ)) := by
  have f (q : Q) :
      ContDiffAt ℝ 1 (odeC (field B a τ)).flowMap
        (0, (mixX (field B a τ) q, q.2.2), q.1) :=
    odeC_contDiffAt_flowMap ((h.model hτ).complete ..)
  let g (q : Q) := ((0 : ℝ), (mixX (field B a τ) q, q.2.2), q.1)
  have hg : ContDiff ℝ 1 g :=
    contDiff_const.prodMk (((h.model hτ).smooth.prodMk contDiff_snd.snd).prodMk contDiff_fst)
  exact contDiff_iff_contDiffAt.mpr fun q =>
    (ContDiffAt.comp (f := g) q (f q) hg.contDiffAt).snd

/-! ## Directional formulas and estimates -/

lemma d_mixX (t : ℝ) (x : X) (y : Y) (w : X) :
    fderiv ℝ (mixX (field B a τ)) (t, x, y) (0, w, 0) = fderiv ℝ (foot B t) x w :=
  ((((Push.const _ _ t).prod ((Push.id x w).prod (Push.const _ _ y))).through
    (Push.of_diff (((h.model hτ).smooth.differentiable one_ne_zero) _) _)).congr
      (Eventually.of_forall fun z => (h.mixX_eq hτ t z y).symm)).eq.symm

omit [FiniteDimensional ℝ X] h hτ in
private lemma push_fiber (t : ℝ) (x : X) (y w : Y) :
    Push y w (fiber B a τ t x) (fiber B a τ t x w) := by
  let q : P →L[ℝ] P := (ContinuousLinearMap.compL ℝ X X ℝ).flip (fderiv ℝ (foot B t) x)
  let e := (τ • ContinuousLinearMap.fst ℝ ℝ P).smulRight (fderiv ℝ (gain B a 0 t) x)
  exact ((Push.id y w).fst.const_mul (gain B a 0 t x)).prod
    ((((Push.id y w).snd.map_clm q).const_smul (gain B a 0 t x)).add (Push.clm y w e))

lemma d_mixY (t : ℝ) (x : X) (y w : Y) :
    fderiv ℝ (mixY (field B a τ)) (t, x, y) (0, 0, w) = fiber B a τ t x w :=
  (((Push.const _ _ t).prod ((Push.const _ _ x).prod (Push.id y w))).through
    (Push.of_diff (((h.mixY_cd hτ).differentiable one_ne_zero) _) _)).unique_congr
      (push_fiber t x y w) (Eventually.of_forall (h.mixY_eq hτ t x))

omit [FiniteDimensional ℝ X] h hτ in
private lemma fiber_bound (t : ℝ) (x : X) (y : Y) (hy : ‖y‖ ≤ 1) :
    ‖(fiber B a τ t x y).1‖ ≤ gain B a 0 t x ∧
    ‖(fiber B a τ t x y).2‖ ≤ gain B a 0 t x * ‖fderiv ℝ (foot B t) x‖ +
      ‖τ‖ * ‖fderiv ℝ (gain B a 0 t) x‖ := by
  have hp := (gain_pos B a 0 t x).le
  obtain ⟨hy₁, hy₂⟩ := max_le_iff.mp hy
  dsimp only [fiber]
  constructor
  · rw [norm_mul, Real.norm_of_nonneg hp]
    exact mul_le_of_le_one_right hp hy₁
  · refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left
        ((y.2.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hy₂)) hp
    · rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) hy₁) (norm_nonneg _)

lemma backNorm (J : ℕ) (T : ℝ) (cap : Set X) (H : ℕ → Q → ℝ) (x : X) (y : Y) :
    (problem B a τ J T cap H).backNorm x y = ‖fderiv ℝ (foot B T) x‖ := by
  unfold Problem.backNorm
  exact congrArg norm (ContinuousLinearMap.ext (h.d_mixX hτ T x y))

lemma fiberNorm (J : ℕ) (T : ℝ) (cap : Set X) (H : ℕ → Q → ℝ) (x : X) (y : Y) :
    (problem B a τ J T cap H).fiberNorm x y ≤ max (gain B a 0 T x)
      (gain B a 0 T x * ‖fderiv ℝ (foot B T) x‖ + ‖τ‖ * ‖fderiv ℝ (gain B a 0 T) x‖) := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm
    ((gain_pos ..).le.trans (le_max_left ..)) (fun w hw => ?_)
  change ‖fderiv ℝ (mixY (field B a τ)) (T, x, y) (0, 0, w)‖ ≤ _
  rw [h.d_mixY hτ, Prod.norm_def]
  exact max_le_max (fiber_bound T x w hw.le).1 (fiber_bound T x w hw.le).2

end Good

/-! ## Choice of momentum scale -/

/-- The seam hypotheses of `Problem.Valid`. -/
structure Seams (p : Problem X) : Prop where
  triangular : Model p.model
  bunch : ∀ x, ‖x‖ ≤ 10 → ∀ y, ‖y‖ ≤ 1 →
    ∀ j ∈ Icc 1 (p.J + 1), p.fiberNorm x y * (2 * p.backNorm x y) ^ j < 1 / 4
  momentum : ∀ x, ‖x‖ ≤ 10 → ∀ y, ‖y‖ ≤ 1 →
    ‖(mixY p.model (p.T, x, y)).2‖ < 1
  pin : ∀ x ∈ p.cap, ∀ y, ‖y‖ ≤ 1 →
    mixX p.model (p.T, x, y) ∈ interior p.cap ∧ 2 * p.backNorm x y < 1

namespace Good

private lemma numeric {m d e : ℝ} {J : ℕ}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (he : e < min m (1 / 4))
    (hb : ∀ j ∈ Icc 1 (J + 2), m * (2 * d) ^ j < 1 / 32) :
    m * d + e < 1 ∧
      ∀ j ∈ Icc 1 (J + 1), max m (m * d + e) * (2 * d) ^ j < 1 / 4 := by
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp he
  constructor
  · have := hb 1 ⟨le_rfl, by omega⟩
    rw [pow_one] at this
    linarith only [this, he₂]
  · rintro j ⟨hj, hj'⟩
    have h1 := hb j ⟨hj, by omega⟩
    have h2 := hb (j + 1) ⟨by omega, by omega⟩
    rw [pow_succ] at h2
    have hl : max m (m * d + e) ≤ m * d + m :=
      max_le (le_add_of_nonneg_left (mul_nonneg hm hd)) (by gcongr)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl (by positivity)) ?_
    linarith only [h1, h2]

private lemma small_scale (h : Good B a) (T : ℝ) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall 0 10,
      ‖τ‖ * ‖fderiv ℝ (gain B a 0 T) x‖ < min (gain B a 0 T x) (1 / 4) := by
  have hg : ContDiff ℝ 3 (gain B a 0 T) :=
    h.gain_cd.comp (contDiff_const.prodMk contDiff_id)
  have hl : Continuous (fun q : ℝ × X => ‖q.1‖ * ‖fderiv ℝ (gain B a 0 T) q.2‖) :=
    continuous_fst.norm.mul (((hg.continuous_fderiv (by decide)).comp continuous_snd).norm)
  have hr : Continuous (fun q : ℝ × X => min (gain B a 0 T q.2) (1 / 4)) :=
    (hg.continuous.comp continuous_snd).min continuous_const
  refine (isCompact_closedBall 0 10).eventually_all (fun x _ => ?_)
  rw [← nhds_prod_eq]
  refine (isOpen_lt hl hr).mem_nhds ?_
  simpa only [mem_ofPred_eq, norm_zero, zero_mul] using
    lt_min (gain_pos B a 0 T x) (by norm_num : (0 : ℝ) < 1 / 4)

theorem seam_of_small (h : Good B a) (J : ℕ) (T : ℝ) (cap : Set X)
    (hbunch : ∀ x, ‖x‖ ≤ 10 → ∀ j ∈ Icc 1 (J + 2),
      gain B a 0 T x * (2 * ‖fderiv ℝ (foot B T) x‖) ^ j < 1 / 32)
    (hpin : ∀ x ∈ cap, foot B T x ∈ interior cap ∧ 2 * ‖fderiv ℝ (foot B T) x‖ < 1)
    (hn : τ ≠ 0) (he : ∀ x ∈ Metric.closedBall 0 10,
      ‖τ‖ * ‖fderiv ℝ (gain B a 0 T) x‖ < min (gain B a 0 T x) (1 / 4)) :
    ∀ H, Seams (problem B a τ J T cap H) := by
  have hp x hx := numeric (gain_pos ..).le (norm_nonneg _)
    (he x (mem_closedBall_zero_iff.mpr hx)) (hbunch x hx)
  refine fun H => ⟨h.model hn, ?_, ?_, ?_⟩
  · intro x hx y _ j hj
    rw [h.backNorm hn]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (h.fiberNorm hn ..) (by positivity)) ((hp x hx).2 j hj)
  · intro x hx y hy
    change ‖(mixY (field B a τ) (T, x, y)).2‖ < 1
    rw [h.mixY_eq hn]
    exact lt_of_le_of_lt (fiber_bound T x y hy).2 (hp x hx).1
  · intro x hx y _
    rw [h.backNorm hn]
    exact ⟨(h.mixX_eq hn T x y).symm ▸ (hpin x hx).1, (hpin x hx).2⟩

theorem seam (h : Good B a) (J : ℕ) (T : ℝ) (cap : Set X)
    (hbunch : ∀ x, ‖x‖ ≤ 10 → ∀ j ∈ Icc 1 (J + 2),
      gain B a 0 T x * (2 * ‖fderiv ℝ (foot B T) x‖) ^ j < 1 / 32)
    (hpin : ∀ x ∈ cap, foot B T x ∈ interior cap ∧ 2 * ‖fderiv ℝ (foot B T) x‖ < 1) :
    ∀ᶠ τ in 𝓝[>] 0, ∀ H, Seams (problem B a τ J T cap H) := by
  filter_upwards [self_mem_nhdsWithin, (h.small_scale T).filter_mono nhdsWithin_le_nhds]
    with τ hτ he
  exact h.seam_of_small J T cap hbunch hpin (ne_of_gt hτ) he

end Good
end Linear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ
