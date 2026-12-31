module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Level

/-!
# Advancing exterior source accuracy

At a given power we have source coefficients (functions of log). We plan
to play games to cancel this source and advance to the next power (or
next stage within a power).

The games are played separately at sample log values. Wins yield solutions
of mean/phase/wave equations on these sources. We will use these to advance
our expansion (change our history). Here, we show such equations at one log
value become an `Action`, and combining Action at all sample log values
leads to an accuracy gain.

No games notation in this file.

Contents:

* calculations at a fixed site, notably the wave cross term in a pinned
  linearization. This is the extra *one order* of accuracy required due
  to phase feedback;
* circle means;
* control of increments, mirroring the power counting on histories by
  actual asymptotic powers at zero;
* signals: the deleted residuals;
* secant, stability, interpolation and initial values for the sources;
* detecting changes in the sources due to log-polynomial increments;
  see `Sends`;
* row actions;
* initiating, copying and mixing histories.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Motion

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open WJ EAlg
open scoped Matrix Matrix.Norms.Elementwise ContDiff Real Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section Sensor

section Model
open scoped FastInstances.Normed

/-! ## The pointwise model -/

abbrev Color := Ten ℝ × ℝ

-- Cache a large instance tree.

@[reducible] local instance (priority := 1002) : NormedAddCommGroup DelArgs := by infer_instance
@[reducible] local instance (priority := 1002) : NormedSpace ℝ DelArgs := by infer_instance

/-- Both components of the deleted residual. -/
def color (a : DelArgs) : Color := (Bank.qform.Del a, Bank.Eik a)

def speed (a : DelArgs) : DelArgs →L[ℝ] Color :=
  (Bank.qform.dDel a).prod (Bank.dEik a)

local notation "G" => Ten ℝ

/-- Chamber focus point determined by the Cartesian point. -/
def aim (x : V 4) : V 4 := getAt (chart x) x

variable (s : Site) (x : V 4)

structure Target : Prop where
  carrier : ContDiffAt ℝ ∞ s.carrier x
  put : putAt (chart x) (aim x) = x
  here : s.mint.Here (chart x) (aim x)

def param := s.mint.par (chart x) (aim x)
def cov : Cov := jCov (s.carrier ∘ putAt (chart x)) (aim x)
def base : Bank.Param × Jet2 G := (param s x, 0)
def localOp := s.mint.localOp (chart x) (aim x)

def model (a : Fast G) : DelArgs := ((0, base s x), cov s x, a)

/-- Raw arguments. -/
def center : DelArgs := model s x 0

def heat (b : ℝ) : DelArgs := ((b^4, 0), 0)

def flash : Jet1 G →L[ℝ] G := (localOp s x).transportL (cov s x)
def duo : Fast G →L[ℝ] Fast G →L[ℝ] G :=
  Bank.qform.cross (param s x, 0) (cov s x).1
def quad : Fast G → G := Bank.qform.fastQuad (param s x, 0) (cov s x).1

def ground : ℝ :=
  symb (Bank.qform.a (param s x, 0)) (cov s x).1

def angleJet (v : WaveFn) (x : V 4) (θ : ℝ) : Fast G :=
  jFast (fun z => v (putAt (chart x) z.1, z.2)) (aim x, θ)

def cross (a v : WaveFn) (θ : ℝ) : G :=
  duo s x (angleJet a x θ) (angleJet v x θ)

/-- The ordinary response to one input. -/
def response (u : Film) (θ : ℝ) : Color :=
  (s.Lin u.g u.β u.j x + s.W u.v (x, θ), s.D u.p x + s.drift u.g x)

def scan [Bank.API] (θ : ℝ) : Film →ₗ[ℝ] DelArgs :=
  Film.scan (chart x) (aim x, θ)

def shot [Bank.API] (θ b : ℝ) (u : Film) : DelArgs :=
  center s x + heat b + scan x θ u

namespace Target
variable {s x} (h : Target s x)
include h

lemma W {v : WaveFn} {θ : ℝ} (hv : ContDiffAt ℝ ∞ v (x, θ)) :
    s.W v (x, θ) = flash s x (angleJet v x θ).2.1 := by
  have hd : ContDiffAt ℝ 2 v (putAt (chart x) (aim x), θ) := by
    rw [h.put]; exact hv.of_le (by decide)
  rw [angleJet, dTheta_jFast hd]
  rfl

section

variable {v : WaveFn}
variable (hv : ∀ θ, ContDiffAt ℝ ∞ v (x, θ))
include hv

private theorem cd (θ : ℝ) :
    ContDiffAt ℝ 2 (fun z => v (putAt (chart x) z.1, z.2)) (aim x, θ) :=
  ((h.put.symm ▸ hv θ : ContDiffAt ℝ ∞ v (putAt (chart x) (aim x), θ)).comp
    (aim x, θ) (contDiff_put_fast (chart x)).contDiffAt).of_le (by decide)

lemma W_mean (hp : ∀ᶠ y in 𝓝 x, Function.Periodic (fun θ => v (y, θ)) (2 * π)) :
    average (fun θ => s.W v (x, θ)) = 0 := by
  have hp' : ∀ᶠ y in 𝓝 (aim x),
      Function.Periodic (fun θ => v (putAt (chart x) y, θ)) (2 * π) :=
    ((contDiff_putAt _).continuous.tendsto (aim x)).eventually (by rwa [h.put])
  have hc := (continuous_jFast (cd h hv)).snd.fst
  rw [funext fun θ => h.W (hv θ)]
  refine (average_eq ((flash s x).continuous.comp hc)).trans
    ((circleMean_clm _ hc).trans ?_)
  rw [circleMean_jFast (cd h hv) hp', map_zero]

lemma cross_mean {a : WaveFn} (ha : ∀ θ, ContDiffAt ℝ ∞ a (x, θ)) :
    average (cross s x a v) = s.crossAvg a v x :=
  average_eq (((duo s x).continuous.comp (continuous_jFast (cd h ha))).clm_apply
    (continuous_jFast (cd h hv)))

end

/-! ## Linear scan -/

variable [Bank.API]
variable {u : Film} {θ : ℝ}

lemma scan_eq (hu : u.Clean x θ) :
    scan x θ u = u.dargs (chart x) (aim x, θ) :=
  Film.scan_apply (by dsimp; rwa [h.put])

lemma args (hu : u.Clean x θ) (b : ℝ) :
    u.args s (chart x) b (aim x, θ) = shot s x θ b u := by
  have hp : ContDiffAt ℝ ∞ s.carrier (putAt (chart x) (aim x)) :=
    h.put.symm ▸ h.carrier
  rw [u.args_split (z := (aim x, θ)) hp (by dsimp; rwa [h.put]), Film.args_zero,
      shot, h.scan_eq hu]
  simp only [center, model, heat, Prod.mk_add_mk, zero_add, add_zero]
  rfl

lemma scan_wave {v : WaveFn} (hv : ContDiffAt ℝ ∞ v (x, θ)) :
    scan x θ (Film.wave v) = (0, 0, angleJet v x θ) := by
  rw [h.scan_eq (show (Film.wave v).Clean x θ from
    ⟨contDiffAt_const, contDiffAt_const, hv, contDiffAt_const, contDiffAt_const⟩)]
  rw [Film.wave, Film.dargs, Film.g_mk, Film.p_mk, Film.v_mk, Film.β_mk, Film.j_mk, neg_zero]
  rw [Bank.dargs, Bank.dp_zero]
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (reads_j2.zero _))) (Prod.ext (jCov_zero _) rfl)

/-! ## Law at raw arguments -/

lemma sound : Bank.Sound (param s x) 0 :=
  h.here.laws.sound

lemma smooth : Bank.qform.Smooth (param s x, 0) := h.sound.smooth

lemma color_model (a : Fast G) (b : ℝ) :
    color (model s x (b • a)) =
      (b • flash s x a.2.1 + b^2 • quad s x a, ground s x) := by
  refine Prod.ext ((Bank.qform.Del_zero_smul (base s x) (cov s x) a h.smooth b).trans ?_) rfl
  have hr : (Bank.qform.form 1).resid (base s x) = 0 := h.here.laws.raw_resid
  rw [hr, zero_add]
  rfl

lemma cdColor : ContDiffAt ℝ ∞ color (center s x) :=
  (Bank.qform.cd_Del_zero (base s x) (cov s x) 0 h.smooth).prodMk (Bank.Eik_cd h.smooth)

private lemma drift_dp (g : Fabric) (β : Cmd) (τ : Fabric) :
    fderiv ℝ Bank.qform.a (param s x, 0) (Bank.dp (chart x) β τ (aim x), g x) =
      fderiv ℝ Bank.qform.a (param s x, 0) (0, g x) := by
  have hs : Bank.Sound (s.mint.par (chart x) (aim x)) 0 := h.sound
  simpa only [Bank.Mint.param_zero, param] using Bank.Mint.d_a_param hs 0 0 β τ (g x)

private lemma drift_D (p : PhaseFn) :
    2 * bil (Bank.qform.a (param s x, 0)) (cov s x).1
      (grad (p ∘ putAt (chart x)) (aim x)) = s.D p x := by
  have hsym := h.sound.a_symm.eq
  let a := Bank.qform.a (param s x, 0)
  change _ = - (-((a + aᵀ) *ᵥ (cov s x).1) ⬝ᵥ _)
  change aᵀ = a at hsym
  rw [hsym, Matrix.add_mulVec, neg_dotProduct, neg_neg, add_dotProduct, two_mul, bil]
  rw [dot_mv, hsym]
  rfl

lemma speed_scan (hu : u.Clean x θ) :
    speed (center s x) (scan x θ u) = response s x u θ := by
  rw [h.scan_eq hu]
  apply Prod.ext
  · refine (Bank.qform.dDel_origin (base s x) (cov s x) _ h.smooth).trans ?_
    refine congrArg₂ (· + ·) ?_ (h.W hu.v).symm
    exact (h.here.laws.baseLin (u := u.g) (β := u.β)
      (by rw [h.put]; exact hu.g) (by rw [h.put]; exact hu.β) (-u.j)).trans
      (congrArg _ h.put)
  · refine (Bank.dEik_eq (j := center s x) h.sound _).trans ?_
    refine congrArg₂ (· + ·) (drift_D h u.p) ?_
    change symb (fderiv ℝ Bank.qform.a (param s x, 0)
      (Bank.dp (chart x) u.β (-u.j) (aim x), u.g (putAt (chart x) (aim x)))) (cov s x).1 = _
    rw [h.put, drift_dp h]
    rfl

lemma speed_fast (a v : Fast G) :
    speed (model s x a) (0, 0, v) =
      (flash s x v.2.1 + duo s x a v, 0) := by
  refine Prod.ext (Bank.qform.dDel_fast (base s x) (cov s x) a v h.smooth) ?_
  refine (Bank.dEik_eq (j := model s x a) h.sound (0, 0, v)).trans ?_
  change 2 * bil _ _ 0 + symb (fderiv ℝ Bank.qform.a (param s x, 0) 0) _ = 0
  rw [bil, Matrix.mulVec_zero, dotProduct_zero, mul_zero, zero_add, map_zero,
    ← symbL_apply, map_zero]

lemma speed_wave (a v : WaveFn) (hv : ContDiffAt ℝ ∞ v (x, θ)) (b : ℝ) :
    speed (model s x (b • angleJet a x θ)) (scan x θ (Film.wave v)) =
      (s.W v (x, θ) + b • cross s x a v θ, 0) := by
  rw [h.scan_wave hv, h.speed_fast, map_smul, h.W hv]
  rfl

end Target

lemma deriv {a : DelArgs} (h : DifferentiableAt ℝ color a) :
    fderiv ℝ color a = speed a :=
  h.fst.fderiv_prodMk h.snd

/-! ## Order control -/

section

variable {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

/-- History (possibly function-valued) whose every linear reading
has at least the given order, up to logarithmic factors. -/
def Depth (n : ℕ) (u : ℝ → A) : Prop :=
  ∀ ⦃E : Type⦄ [NormedAddCommGroup E] [NormedSpace ℝ E] (L : A →ₗ[ℝ] E),
    Weak n fun b => L (u b)

variable {n m : ℕ} {u v : ℝ → A}

lemma Depth.map (hu : Depth n u) (L : A →ₗ[ℝ] B) : Depth n (fun b => L (u b)) :=
  fun _ _ _ P => hu (P.comp L)

lemma Depth.zero : Depth n (0 : ℝ → A) := by
  intro _ _ _ L
  simp only [Pi.zero_apply, map_zero]
  exact Weak.zero

lemma Depth.mono (hu : Depth n u) (hm : m ≤ n) : Depth m u :=
  fun _ _ _ L => (hu L).mono hm

lemma Depth.add (hu : Depth n u) (hv : Depth n v) : Depth n (u + v) := by
  intro _ _ _ L
  simp only [Pi.add_apply, map_add]
  exact (hu L).add (hv L)

def term (n : ℕ) (p : ℝ → ℝ) (b : ℝ) : ℝ := b^n * p (Real.log b)

lemma term_weak {p : ℝ → ℝ} {d : ℕ} (hp : P1 d p) : Weak n (term n p) := by
  have h : Weak n (fun b : ℝ => b^n) := by simpa only [mul_one] using Weak.id.pow n
  exact h.mul hp.weak_log

lemma Depth.term_const {p : ℝ → ℝ} {d : ℕ} (hp : P1 d p) (a : A) :
    Depth n (fun b => term n p b • a) := by
  intro _ _ _ L
  simp only [map_smul]
  exact (term_weak hp).smul (.const _)

lemma Depth.apply {u : ℝ → Duo A} (hu : Depth n u) (i : Bool) :
    Depth n (fun b => u b i) :=
  hu.map (LinearMap.proj i)

end

variable {n m : ℕ}

lemma heat_weak : Weak 4 heat :=
  ((Weak.id.pow 4).prodMk Weak.zero).prodMk Weak.zero

/-- Approach the raw arguments. -/
def Rises (a : ℝ → DelArgs) : Prop :=
  Weak 1 (fun b => a b - center s x)

lemma rises_center : Rises s x (fun _ => center s x) := by
  simp only [Rises, sub_self]
  exact Weak.zero

lemma rises_model (v : Fast G) : Rises s x (fun b => model s x (b • v)) := by
  simp only [Rises, center, model, Prod.mk_sub_mk, sub_self, sub_zero]
  exact Weak.zero.prodMk (Weak.zero.prodMk (Weak.id.smul (.const v)))

variable [Bank.API]

lemma shot_add (θ b : ℝ) (u v : Film) :
    shot s x θ b (u + v) = shot s x θ b u + scan x θ v := by
  rw [shot, shot, map_add, ← add_assoc]

lemma shot_sub (θ b : ℝ) (u v : Film) :
    shot s x θ b u - shot s x θ b v = scan x θ (u - v) := by
  rw [shot, shot, add_sub_add_left_eq_sub, map_sub]

lemma Depth.rises {u : ℝ → Film} (hu : Depth 1 u) (θ : ℝ) :
    Rises s x (fun b => shot s x θ b (u b)) := by
  simp only [Rises, shot, add_assoc, add_sub_cancel_left]
  exact (heat_weak.mono (by decide)).add (hu _)

namespace Target
variable {s x} (h : Target s x)
include h
variable {a a' v : ℝ → DelArgs}

/-- The secant compares to speed at the center. -/
lemma secant {u v : ℝ → Film} (hu : Depth 1 u) (hv : Depth n v)
    (hn : 1 ≤ n) (θ : ℝ) :
    Weak (n+1) fun b =>
      color (shot s x θ b (u b + v b)) - color (shot s x θ b (u b)) -
        speed (center s x) (scan x θ (v b)) := by
  have hr := (hu.add (hv.mono hn)).rises s x θ
  have hd : Weak n (fun b => shot s x θ b ((u + v) b) - shot s x θ b (u b)) := by
    simp only [shot_sub, Pi.add_apply, add_sub_cancel_left]
    exact hv _
  simpa only [deriv (h.cdColor.differentiableAt (by simp)), shot_sub, Pi.add_apply,
    add_sub_cancel_left] using hd.comp_sub_remainder h.cdColor hr (hu.rises s x θ)

private lemma speed_eq (ha : Rises s x a) :
    ∀ᶠ b in 𝓝[≠] 0, fderiv ℝ color (a b) = speed (a b) := by
  filter_upwards [(Weak.tendsto_of_sub ha).eventually
    ((h.cdColor.of_le (show 1 ≤ _ by simp)).eventually (by decide))]
  exact fun _ hd => deriv (hd.differentiableAt (by decide))

lemma speed_change (ha : Rises s x a) (ha' : Rises s x a')
    (hd : Weak m (fun b => a b - a' b)) (hv : Weak n v) :
    Weak (n+m) (fun b => speed (a b) (v b) - speed (a' b) (v b)) := by
  rw [add_comm]
  apply (hd.tangent_congr h.cdColor ha ha' hv).congr
  filter_upwards [h.speed_eq ha, h.speed_eq ha'] with b hb hb'
  rw [hb, hb']

lemma speed_raw (ha : Rises s x a) (hv : Weak n v) :
    Weak (n+1) (fun b => speed (a b) (v b) - speed (center s x) (v b)) :=
  h.speed_change ha (rises_center s x) ha hv

lemma speed_weak (ha : Rises s x a) (hv : Weak n v) :
    Weak n (fun b => speed (a b) (v b)) := by
  simpa only [sub_add_cancel] using
    ((h.speed_raw ha hv).mono n.le_succ).add (hv.clm (speed (center s x)))

variable {θ : ℝ} {Γ : WaveFn}

lemma shot_wave (hΓ : ContDiffAt ℝ ∞ Γ (x, θ)) (b : ℝ) :
    shot s x θ b (b • Film.wave Γ) =
      heat b + model s x (b • angleJet Γ x θ) := by
  rw [shot, map_smul, h.scan_wave hΓ, add_comm (center s x), add_assoc]
  simp only [model, center, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]

lemma color_wave (hΓ : ContDiffAt ℝ ∞ Γ (x, θ)) :
    Weak 4 fun b =>
      color (shot s x θ b (b • Film.wave Γ)) -
        (b • s.W Γ (x, θ) + b^2 • quad s x (angleJet Γ x θ), ground s x) := by
  simp only [h.W hΓ, ← h.color_model]
  have hr : Depth 1 (fun b : ℝ => b • Film.wave Γ) := by
    intro _ _ _ L
    simp only [map_smul]
    exact Weak.id.smul (.const _)
  apply Weak.comp_sub _ h.cdColor (hr.rises s x θ) (rises_model s x _)
  simp only [h.shot_wave hΓ, add_sub_cancel_right]
  exact heat_weak

/-- One extra order in comparing a pinned response. -/
lemma pinned {bg : ℝ → Film} (hΓ : ContDiffAt ℝ ∞ Γ (x, θ))
    (hd : Depth 1 bg)
    (hg : Depth 2 fun b => bg b - b • Film.wave Γ)
    {v : WaveFn} (hv : ContDiffAt ℝ ∞ v (x, θ))
    {p : ℝ → ℝ} {d : ℕ} (hp : P1 d p) (n : ℕ) :
    Weak (n+2) fun b =>
      speed (shot s x θ b (bg b)) (scan x θ (term n p b • Film.wave v)) -
        (term n p b • (s.W v (x, θ), (0 : ℝ)) +
          term (n+1) p b • (cross s x Γ v θ, 0)) := by
  have err : Weak 2 fun b =>
      shot s x θ b (bg b) - model s x (b • angleJet Γ x θ) := by
    have hw : Weak 2 fun b =>
        shot s x θ b (bg b) - shot s x θ b (b • Film.wave Γ) := by
      simp only [shot_sub]
      exact hg _
    have hf := hw.add (heat_weak.mono (by decide))
    simpa only [h.shot_wave hΓ, sub_add_eq_sub_sub, sub_right_comm (shot ..) (heat _),
      sub_add_cancel] using hf
  apply (h.speed_change (hd.rises s x θ) (rises_model s x _) err
      (Depth.term_const hp (Film.wave v) (scan x θ))).congr
  refine Filter.Eventually.of_forall fun b => ?_
  dsimp only
  rw [map_smul, map_smul, map_smul, h.speed_wave Γ v hv]
  simp only [term, Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, smul_add,
    smul_smul, pow_succ, mul_right_comm (b^n) _ b]

end Target

end Model

/-! ## Signals -/

structure Studio (s : Site) : Prop where
  target : ∀ x ∈ s.exterior, Target s x

abbrev Clear (s : Site) (u : Film) : Prop :=
  ∀ x ∈ s.exterior, ∀ θ, u.Clean x θ

def Plays (s : Site) (v : WaveFn) : Prop :=
  ∀ x ∈ s.exterior, ∀ᶠ y in 𝓝 x, Function.Periodic (fun θ => v (y, θ)) (2 * π)

/-- Residual at each channel, point and angle. -/
abbrev Signal := Bool → V 4 → ℝ → Color

-- Cache a large instance tree.

@[reducible] local instance (priority := 1002) : AddCommGroup View := by infer_instance
@[reducible] local instance (priority := 1002) : AddCommMonoid View := by infer_instance
@[reducible] local instance (priority := 1002) : Module ℝ View := by infer_instance
@[reducible] local instance (priority := 1002) : AddCommGroup Signal := by infer_instance
@[reducible] local instance (priority := 1002) : AddCommMonoid Signal := by infer_instance
@[reducible] local instance (priority := 1002) : Module ℝ Signal := by infer_instance

def Soft (s : Site) (n : ℕ) (f : ℝ → Signal) : Prop :=
  ∀ (i : Bool), ∀ x ∈ s.exterior, ∀ θ, Weak n (fun b => f b i x θ)

variable (h : Head)

def post : Duo Film →ₗ[ℝ] Signal where
  toFun u i x _ := (h.post (knob u) i x, 0)
  map_add' := by intros; funext i x θ; rw [map_add, map_add]; exact Prod.ext rfl (add_zero _).symm
  map_smul' := by
    intros; funext i x θ; rw [map_smul, map_smul]
    exact Prod.ext rfl (smul_zero _).symm

def outlet : Duo Film →ₗ[ℝ] Signal := if h.linear then post h else 0

def load : Signal := fun i x _ => (h.force i x, 0)

/-- Expected signal change to leading order. -/
def front (u : Duo Film) : Signal :=
  (fun i x θ => response h.site x (u i) θ) - outlet h u

def echo (s : Site) (Γ : WaveFn) (v : Duo WaveFn) : Signal :=
  fun i x θ => (cross s x Γ (v i) θ, 0)

section

variable [Bank.API]

def basepoint (b : ℝ) (bg : Film) (x : V 4) (θ : ℝ) : DelArgs :=
  if h.linear then shot h.site x θ b bg else center h.site x

def speedMap (b : ℝ) (bg : Film) : Duo Film →ₗ[ℝ] Signal where
  toFun u i x θ := speed (basepoint h b bg x θ) (scan x θ (u i))
  map_add' := by intros; funext i x θ; rw [Pi.add_apply, map_add, map_add]; rfl
  map_smul' := by intros; funext i x θ; rw [Pi.smul_apply, map_smul, map_smul]; rfl

def tilt (bg : ℝ → Film) : (ℝ → Duo Film) →ₗ[ℝ] (ℝ → Signal) where
  toFun u b := (speedMap h b (bg b) - outlet h) (u b)
  map_add' := by intros; funext b; rw [Pi.add_apply, map_add]; rfl
  map_smul' := by intros; funext b; rw [Pi.smul_apply, map_smul]; rfl

lemma tilt_apply (bg : ℝ → Film) (u : ℝ → Duo Film) (b : ℝ) (i : Bool) (x : V 4) (θ : ℝ) :
    tilt h bg u b i x θ =
      speed (basepoint h b (bg b) x θ) (scan x θ (u b i)) - outlet h (u b) i x θ := rfl

/-- Deleted residuals read using linear scans (at angle zero for phase). -/
def samples (bg : ℝ → Film) (u : ℝ → Duo Film) (b : ℝ) : Signal :=
  if h.linear then tilt h bg u b - b^4 • load h else
    fun i x θ => color (shot h.site x θ b (u b i))

variable {n : ℕ} {bg : ℝ → Film} {u v : ℝ → Duo Film}

/-- The signals give the actual readings. -/
lemma samples_wave (b : ℝ) (i : Bool) {x : V 4} (hx : Target h.site x) (θ : ℝ)
    (hg : (bg b).Clean x θ) (hu : (u b i).Clean x θ) :
    (samples h bg u b i x θ).1 = h.wave (chart x) b (bg b) (u b) i (aim x, θ) := by
  by_cases hl : h.linear
  · simp only [samples, hl, ↓reduceIte, Pi.sub_apply, tilt_apply, basepoint, outlet, Head.wave,
      hx.args hg b, ← hx.scan_eq hu, hx.put, Prod.fst_sub, Pi.add_apply]
    exact (sub_right_comm ..).trans (sub_add_eq_sub_sub ..).symm
  · rw [samples, ite_eq_right hl, Head.wave, ite_eq_right hl, hx.args hu]
    rfl

lemma samples_phase (b : ℝ) (i : Bool) {x : V 4} (hx : Target h.site x)
    (hg : (bg b).Clean x 0) (hu : (u b i).Clean x 0) :
    (samples h bg u b i x 0).2 = h.phase (chart x) b (bg b) (u b) i (aim x) := by
  by_cases hl : h.linear
  · simp only [samples, hl, ↓reduceIte, Pi.sub_apply, tilt_apply, basepoint, outlet, Head.phase,
      hx.args hg b, ← hx.scan_eq hu, Prod.snd_sub]
    change _ - 0 - b^4 • (0 : ℝ) = _
    rw [smul_zero, sub_zero, sub_zero]
    rfl
  · rw [samples, ite_eq_right hl, Head.phase, ite_eq_right hl, hx.args hu]
    rfl

lemma samples_secant (hs : Studio h.site) (hn : 1 ≤ n)
    (hu : ¬h.linear → Depth 1 u) (hv : ¬h.linear → Depth n v) :
    Soft h.site (n+1) (samples h bg (u + v) - samples h bg u - tilt h bg v) := by
  intro i x hx θ
  by_cases hl : h.linear
  · simp only [samples, hl, ↓reduceIte, Pi.sub_apply, map_add, Pi.add_apply, sub_sub_sub_cancel_right,
      add_sub_cancel_left, sub_self]
    exact Weak.zero
  · simp only [samples, ite_eq_right hl, Pi.sub_apply, tilt_apply, outlet, basepoint, LinearMap.zero_apply,
      Pi.zero_apply, sub_zero]
    exact (hs.target x hx).secant ((hu hl).apply i) ((hv hl).apply i) hn θ

lemma rises_base (hd : Depth 1 bg) (x : V 4) (θ : ℝ) :
    Rises h.site x (fun b => basepoint h b (bg b) x θ) := by
  by_cases hl : h.linear
  · simpa only [basepoint, ite_eq_left hl] using hd.rises h.site x θ
  · simpa only [basepoint, ite_eq_right hl] using rises_center h.site x

lemma tilt_soft (hs : Studio h.site) (hd : Depth 1 bg) (hu : Depth n u) :
    Soft h.site n (tilt h bg u) := by
  intro i x hx θ
  simp only [tilt_apply]
  apply ((hs.target x hx).speed_weak (rises_base h hd x θ) ((hu.apply i) _)).sub
  exact (((hu.map (outlet h)).map (LinearMap.proj i)).map (LinearMap.proj x)) (LinearMap.proj θ)

lemma tilt_front (hs : Studio h.site) (hd : Depth 1 bg)
    {a : Duo Film} (ha : ∀ i, Clear h.site (a i))
    {p : ℝ → ℝ} {d : ℕ} (hp : P1 d p) (n : ℕ) :
    Soft h.site (n+1) (tilt h bg (fun b => term n p b • a) -
      fun b => term n p b • front h a) := by
  intro i x hx θ
  simp only [Pi.sub_apply, tilt_apply, front, smul_sub, map_smul, Pi.smul_apply, sub_sub_sub_cancel_right]
  have hw := (hs.target x hx).speed_raw (rises_base h hd x θ)
    (Depth.term_const (n := n) hp (a i) (scan x θ))
  simpa only [map_smul, (hs.target x hx).speed_scan (ha i x hx θ)] using hw

end

/-- Signal from a pure wave at first order of response. -/
def beam (s : Site) (v : Duo WaveFn) : Signal := fun i x θ => (s.W (v i) (x, θ), 0)

lemma outlet_wave (v : Duo WaveFn) : outlet h (fun i => Film.wave (v i)) = 0 := by
  unfold outlet
  split
  · funext i x θ
    exact Prod.ext (congrArg (fun f : Duo Fabric => f i x) (map_zero h.post)) rfl
  exact rfl

abbrev Ringing (s : Site) (v : WaveFn) : Prop :=
  ∀ x ∈ s.exterior, ∀ θ, ContDiffAt ℝ ∞ v (x, θ)

lemma tilt_pinned [Bank.API] (hl : h.linear) (hs : Studio h.site)
    {bg : ℝ → Film} (hd : Depth 1 bg)
    {Γ : WaveFn} (hΓ : Ringing h.site Γ) (hg : Depth 2 fun b => bg b - b • Film.wave Γ)
    {v : Duo WaveFn} (hv : ∀ i, Ringing h.site (v i))
    {p : ℝ → ℝ} {d : ℕ} (hp : P1 d p) (n : ℕ) :
    Soft h.site (n+2)
      (tilt h bg (fun b => term n p b • (fun i => Film.wave (v i))) -
        fun b => term n p b • beam h.site v + term (n+1) p b • echo h.site Γ v) := by
  intro i x hx θ
  simp only [Pi.sub_apply, tilt_apply, basepoint, ite_eq_left hl]
  apply ((hs.target x hx).pinned (hΓ x hx θ) hd hg (hv i x hx θ) hp n).congr
  refine Filter.Eventually.of_forall fun b => ?_
  dsimp only
  rw [map_smul (outlet h), outlet_wave, smul_zero, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, sub_zero]
  rfl

lemma Target.speed_wave_raw [Bank.API] {s : Site} {x : V 4} {θ : ℝ}
    (hx : Target s x) {v : WaveFn} (hv : ContDiffAt ℝ ∞ v (x, θ)) :
    speed (center s x) (scan x θ (Film.wave v)) = (s.W v (x, θ), 0) := by
  simpa only [center, zero_smul, add_zero] using hx.speed_wave v v hv 0

lemma tilt_beam [Bank.API] (hs : Studio h.site)
    {bg : ℝ → Film} (hd : Depth 1 bg)
    {v : Duo WaveFn} (hv : ∀ i, Ringing h.site (v i))
    {p : ℝ → ℝ} {d : ℕ} (hp : P1 d p) (n : ℕ) :
    Soft h.site (n+1) (tilt h bg (fun b => term n p b • (fun i => Film.wave (v i))) -
      fun b => term n p b • beam h.site v) := by
  intro i x hx θ
  simp only [Pi.sub_apply, tilt_apply, map_smul, outlet_wave, smul_zero, Pi.zero_apply, sub_zero,
    Pi.smul_apply]
  have hw := (hs.target x hx).speed_raw (rises_base h hd x θ)
    (Depth.term_const (n := n) hp (Film.wave (v i)) (scan x θ))
  simpa only [map_smul, (hs.target x hx).speed_wave_raw (hv i x hx θ), beam] using hw

def groundSignal (s : Site) : Signal := fun _ x _ => (0, ground s x)
def stressSignal (s : Site) (Γ : WaveFn) : Signal :=
  fun _ x θ => (quad s x (angleJet Γ x θ), 0)

lemma samples_kick [Bank.API] (hl : ¬h.linear) (hs : Studio h.site)
    {Γ : WaveFn} (hΓ : Ringing h.site Γ) :
    Soft h.site 4 (samples h 0 (kick Γ) -
      fun b => groundSignal h.site + b • beam h.site (fun _ => Γ) + b^2 • stressSignal h.site Γ) := by
  intro i x hx θ
  simp only [samples, ite_eq_right hl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    groundSignal, beam, stressSignal, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add]
  exact (hs.target x hx).color_wave (hΓ x hx θ)

lemma samples_linear_zero [Bank.API] (hl : h.linear) (bg : ℝ → Film) :
    samples h bg 0 = fun b => -(b^4 • load h) := by
  funext b
  rw [samples, ite_eq_left hl, (tilt h bg).map_zero, Pi.zero_apply, zero_sub]

/-! ## Signals to views -/

section

def parse (s : Site) (f : Signal) (i : Bool) : View :=
  separate s (fun z => (f i z.1 z.2).1) (fun x => (f i x 0).2)

def analyze (s : Site) : Signal →ₗ[ℝ] Duo View where
  toFun := parse s
  map_add' f g := by
    have h (i x) : average (fun θ => ((f+g) i x θ).1) =
        average (fun θ => (f i x θ).1) + average (fun θ => (g i x θ).1) :=
      (average (E := Ten ℝ)).map_add _ _
    funext i
    simp only [Pi.add_apply, Prod.fst_add] at h
    simp only [parse, separate, Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, h]
    refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
    all_goals simp only [Pi.add_apply]
    all_goals split
    all_goals first | rfl | exact (add_zero _).symm | exact add_sub_add_comm ..
  map_smul' t f := by
    have h (i x) : average (fun θ => ((t • f) i x θ).1) =
        t • average (fun θ => (f i x θ).1) :=
      (average (E := Ten ℝ)).map_smul _ _
    funext i
    simp only [Pi.smul_apply, Prod.smul_fst] at h
    simp only [parse, separate, Pi.smul_apply, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
      Prod.smul_mk, h]
    refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
    all_goals simp only [Pi.smul_apply]
    all_goals split
    all_goals first | rfl | exact (smul_zero _).symm | exact (smul_sub ..).symm

variable {s : Site}

lemma separate_congr {a b : WaveFn} {p q : PhaseFn}
    (ha : ∀ x ∈ s.exterior, ∀ θ, a (x, θ) = b (x, θ))
    (hp : ∀ x ∈ s.exterior, p x = q x) :
    separate s a p = separate s b q := by
  simp only [separate]
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun ⟨x,θ⟩ => ?_))
  all_goals dsimp only; split
  all_goals try rfl
  · exact congrArg _ (funext (ha x ‹_›))
  · exact hp x ‹_›
  · exact congrArg₂ (· - ·) (ha x ‹_› _) (congrArg _ (funext (ha x ‹_›)))

lemma analyze_congr {f g : Signal}
    (e : ∀ (i : Bool), ∀ x ∈ s.exterior, ∀ θ, f i x θ = g i x θ) :
    analyze s f = analyze s g :=
  funext fun i => by
    change parse s f i = parse s g i
    unfold parse
    apply separate_congr
    · exact fun x hx θ => congrArg Prod.fst (e i x hx θ)
    · exact fun x hx => congrArg Prod.snd (e i x hx 0)

variable {x : V 4}

lemma analyze_mean (hx : x ∈ s.exterior) (f : Signal) (i : Bool) :
    (analyze s f i).1 x = average (fun θ => (f i x θ).1) :=
  ite_eq_left hx
lemma analyze_out (hx : x ∉ s.exterior) (f : Signal) (i : Bool) :
    (analyze s f i).1 x = 0 :=
  ite_eq_right hx
lemma analyze_phase (hx : x ∈ s.exterior) (f : Signal) (i : Bool) :
    (analyze s f i).2.1 x = (f i x 0).2 :=
  ite_eq_left hx
lemma analyze_wave (hx : x ∈ s.exterior) (f : Signal) (i : Bool) (θ : ℝ) :
    (analyze s f i).2.2 (x, θ) = (f i x θ).1 - (analyze s f i).1 x := by
  rw [analyze_mean hx]
  exact ite_eq_left hx

lemma calm (hx : x ∈ s.exterior) {f : Signal} {i : Bool} {a : Ten ℝ}
    (he : ∀ θ, (f i x θ).1 = a) :
    (analyze s f i).1 x = a ∧ ∀ θ, (analyze s f i).2.2 (x, θ) = 0 := by
  have hm : (analyze s f i).1 x = a := by rw [analyze_mean hx, funext he, average_const]
  exact ⟨hm, fun θ => by rw [analyze_wave hx, hm, he, sub_self]⟩

lemma beam_read (hs : Studio s) (hx : x ∈ s.exterior) {v : Duo WaveFn} {i : Bool}
    (hc : Ringing s (v i)) (hp : Plays s (v i)) :
    (analyze s (beam s v) i).1 x = 0 ∧ (analyze s (beam s v) i).2.1 x = 0 ∧
      ∀ θ, (analyze s (beam s v) i).2.2 (x, θ) = s.W (v i) (x, θ) := by
  have hm := (analyze_mean hx (beam s v) i).trans ((hs.target x hx).W_mean (hc x hx) (hp x hx))
  exact ⟨hm, analyze_phase hx _ _, fun θ => by rw [analyze_wave hx, hm, sub_zero]; rfl⟩

lemma echo_read (hs : Studio s) (hx : x ∈ s.exterior) {v : Duo WaveFn} {Γ : WaveFn} {i : Bool}
    (hΓ : Ringing s Γ) (hc : Ringing s (v i)) :
    (analyze s (echo s Γ v) i).1 x = s.crossAvg Γ (v i) x ∧
      (analyze s (echo s Γ v) i).2.1 x = 0 :=
  ⟨(analyze_mean hx _ _).trans ((hs.target x hx).cross_mean (hc x hx) (hΓ x hx)),
    analyze_phase hx _ _⟩

lemma front_apply (a : Duo Film) (i : Bool) (θ : ℝ) :
    front h a i x θ =
      (h.site.Lin (a i).g (a i).β (a i).j x + h.site.W (a i).v (x, θ) -
        (if h.linear then h.post (knob a) i x else 0),
        h.site.D (a i).p x + h.site.drift (a i).g x) := by
  unfold front outlet
  split <;> exact Prod.ext rfl (sub_zero _)

lemma Target.W_zero (hx : Target s x) (θ : ℝ) : s.W 0 (x, θ) = 0 := by
  rw [hx.W (v := 0) contDiffAt_const, angleJet]
  change flash s x (jFast (0 : WaveFn) (aim x, θ)).2.1 = _
  rw [jFast_zero]
  exact map_zero _

lemma front_phase (hx : x ∈ h.site.exterior) (a : Duo Film) (i : Bool) :
    (analyze h.site (front h a) i).2.1 x = h.site.D (a i).p x + h.site.drift (a i).g x := by
  rw [analyze_phase hx, front_apply]

lemma front_calm (hs : Studio h.site) (hx : x ∈ h.site.exterior)
    {a : Duo Film} {i : Bool} (ha : (a i).v = 0) :
    (analyze h.site (front h a) i).1 x =
      h.site.Lin (a i).g (a i).β (a i).j x - (if h.linear then h.post (knob a) i x else 0) ∧
    ∀ θ, (analyze h.site (front h a) i).2.2 (x, θ) = 0 :=
  calm hx fun θ => by rw [front_apply, ha, (hs.target x hx).W_zero, add_zero]

end

/-! ## Mixing -/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable [Bank.API]

set_option synthInstance.maxSize 1024

private lemma shot_reps {g : Grid P} {u : P → ℝ → Duo Film} (hr : g.Reps u)
    (s : Site) (x : V 4) (θ : ℝ) (i : Bool) :
    g.Reps (fun p b => shot s x θ b (u p b i)) :=
  Grid.Reps.pi fun b => (Grid.Reps.const _).add (((hr.apply b).apply i).map _)

lemma samples_mix (hl : ¬h.linear) (hs : Studio h.site)
    {g G : Grid P} {n : ℕ} {u v : P → ℝ → Duo Film}
    (hg : g.Next n G) (hn : 1 ≤ n)
    (hr : g.Reps u) (hs' : G.Reps v)
    (hu : ∀ i, Depth 1 (u (g.node i)))
    (hv : ∀ i, Depth n (v (G.node i) - u (G.node i)))
    (p : P) :
    Soft h.site (n+1) (samples h 0 (v p) - G.mix (fun i => samples h 0 (v (G.node i))) p) := by
  intro i x hx θ
  simp only [Pi.sub_apply, Grid.mix_apply, samples, ite_eq_right hl]
  apply hg.smooth_reps hn (hs.target x hx).cdColor (shot_reps hr h.site x θ i)
    (shot_reps hs' h.site x θ i)
  · intro j
    exact ((hu j).apply i).rises _ _ _
  · intro j
    simp only [shot_sub]
    exact (hv j).apply i _

end

lemma samples_origin [Bank.API] (hl : ¬h.linear) (hs : Studio h.site)
    (b : ℝ) (i : Bool) {x : V 4} (hx : x ∈ h.site.exterior) (θ : ℝ) :
    samples h 0 0 b i x θ = groundSignal h.site i x θ := by
  rw [samples, ite_eq_right hl, shot, Pi.zero_apply, Pi.zero_apply, map_zero, add_zero]
  have e : center h.site x + heat b =
      ((b^4, base h.site x), cov h.site x, 0) := by
    simp only [center, model, heat, Prod.mk_add_mk, add_zero, zero_add]
  rw [e]
  exact Prod.ext
    ((Bank.qform.Del_no_amp ..).trans (hs.target x hx).here.laws.raw_resid) rfl

section

/-! ## Detecting source coefficients -/

def collect (k : ℕ) : (ℝ → Signal) →ₗ[ℝ] ℝ → Signal where
  toFun f t i x θ := cf k (fun b => f b i x θ) t
  map_add' := by
    intro f g
    funext t i x θ
    exact congrFun ((cf k).map_add _ _) t
  map_smul' := by
    intro r f
    funext t i x θ
    exact congrFun ((cf k).map_smul r _) t

def detect (s : Site) (k : ℕ) : (ℝ → Signal) →ₗ[ℝ] ℝ → Duo View :=
  ((analyze s).compLeft ℝ).comp (collect k)

lemma detect_apply (s : Site) (k : ℕ) (f : ℝ → Signal) (t : ℝ) :
    detect s k f t = analyze s (collect k f t) := rfl

/-- A single-order contribution. -/
def single {E : Type*} [Zero E] (m k : ℕ) (x : E) : E := if k = m then x else 0

variable {k n d : ℕ} {s : Site}

lemma detect_soft {f : ℝ → Signal} (hf : Soft s n f) (hk : k < n) :
    detect s k f = 0 := by
  funext t
  rw [detect_apply, Pi.zero_apply, ← (analyze s).map_zero]
  exact analyze_congr fun i x hx θ => congrFun (cf_weak ((hf i x hx θ).mono hk)) t

lemma detect_congr {f g : ℝ → Signal} (hf : Soft s n (f - g)) (hk : k < n) :
    detect s k f = detect s k g :=
  sub_eq_zero.mp (((detect s k).map_sub f g).symm.trans (detect_soft hf hk))

lemma detect_term (s : Site) (n k : ℕ) {p : ℝ → ℝ} (hp : P1 d p) (f : Signal) (t : ℝ) :
    detect s k (fun b => term n p b • f) t = p t • single n k (analyze s f) := by
  simp only [single, term, mul_smul, detect_apply]
  split
  · subst k
    rw [← map_smul]
    exact analyze_congr fun i x _ θ => congrFun (cf_monomial n (hp.smul_const (f i x θ))) t
  · rw [smul_zero, ← (analyze s).map_zero]
    exact analyze_congr fun i x _ θ =>
      congrFun (cf_monomial_zero (Ne.symm ‹_›) (hp.smul_const (f i x θ))) t

lemma detect_pow (s : Site) (n k : ℕ) (f : Signal) (t : ℝ) :
    detect s k (fun b => b^n • f) t = single n k (analyze s f) := by
  simpa only [term, mul_one, one_smul] using detect_term s n k (P1.const (d := 0) 1) f t

lemma detect_const (s : Site) (k : ℕ) (f : Signal) (t : ℝ) :
    detect s k (fun _ => f) t = single 0 k (analyze s f) := by
  simpa only [pow_zero, one_smul] using detect_pow s 0 k f t

/-- Clean data approaching zero. -/
structure Stock (s : Site) (bg : ℝ → Film) (u : ℝ → Duo Film) : Prop where
  depth : Depth 1 u
  clear : ∀ b i, Clear s (u b i)
  back : Depth 1 bg
  glass : ∀ b, Clear s (bg b)

variable {bg : ℝ → Film} {u v : ℝ → Duo Film}

lemma stock_zero (s : Site) : Stock s 0 0 :=
  ⟨.zero, fun _ _ x _ θ => .zero x θ, .zero, fun _ x _ θ => .zero x θ⟩

lemma depth_kick (Γ : WaveFn) : Depth 1 (kick Γ) := by
  intro _ _ _ L
  change Weak _ (fun b : ℝ => L (b • (fun _ => Film.wave Γ)))
  simp only [map_smul]
  exact Weak.id.smul (.const _)

lemma stock_kick {Γ : WaveFn} (hΓ : Ringing s Γ) : Stock s 0 (kick Γ) := by
  refine { stock_zero s with depth := depth_kick _, clear := fun b _ x hx θ => .smul ?_ b }
  exact ⟨contDiffAt_const, contDiffAt_const, hΓ x hx θ, contDiffAt_const, contDiffAt_const⟩

variable [Bank.API]

lemma detect_samples (hs : Studio h.site) (hu : Stock h.site bg u) (k : ℕ) :
    detect h.site k (samples h bg u) = h.source k bg u := by
  funext t i
  change parse h.site (collect k (samples h bg u) t) i = _
  unfold parse Head.source
  apply separate_congr
  · intro x hx θ
    let f b := samples h bg u b i x θ
    change (cf k f t).1 = _
    refine (congrFun (cf_map k (LinearMap.fst ℝ _ _) f) t).symm.trans ?_
    exact congrArg (fun g => cf k g t) (funext fun b =>
      samples_wave h b i (hs.target x hx) θ (hu.glass b x hx θ) (hu.clear b i x hx θ))
  · intro x hx
    let f b := samples h bg u b i x 0
    change (cf k f t).2 = _
    refine (congrFun (cf_map k (LinearMap.snd ℝ _ _) f) t).symm.trans ?_
    exact congrArg (fun g => cf k g t) (funext fun b =>
      samples_phase h b i (hs.target x hx) (hu.glass b x hx 0) (hu.clear b i x hx 0))

/-! ## Changes of source -/

def impact (k : ℕ) (bg : ℝ → Film) : (ℝ → Duo Film) →ₗ[ℝ] ℝ → Duo View :=
  (detect h.site k).comp (tilt h bg)

lemma source_secant (hs : Studio h.site)
    (hn : 1 ≤ n) (hk : k ≤ n)
    (hu : Stock h.site bg u) (hv : Stock h.site bg (u + v))
    (hd : ¬h.linear → Depth n v) :
    h.source k bg (u + v) = h.source k bg u + impact h k bg v := by
  have e := detect_soft (samples_secant h hs hn (fun _ => hu.depth) hd (bg := bg))
    (Nat.lt_succ_iff.mpr hk)
  rw [LinearMap.map_sub, LinearMap.map_sub, detect_samples h hs hu, detect_samples h hs hv,
    ← sub_add_eq_sub_sub, sub_eq_zero] at e
  exact e

lemma source_stable (hs : Studio h.site) (hk : k < n)
    (hu : Stock h.site bg u) (hv : Stock h.site bg v) (hd : Depth n (v - u)) :
    h.source k bg v = h.source k bg u := by
  have e : u + (v - u) = v := add_sub_cancel ..
  have hi : impact h k bg (v - u) = 0 := detect_soft (tilt_soft h hs hu.back hd) hk
  rw [← e, source_secant h hs (Nat.one_le_iff_ne_zero.mpr (by omega)) hk.le hu (by rwa [e])
    (fun _ => hd), hi, add_zero]

lemma source_mix {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hl : ¬h.linear) (hs : Studio h.site)
    {g G : Grid P} {u v : P → ℝ → Duo Film}
    (hg : g.Next n G) (hn : 1 ≤ n) (hk : k ≤ n)
    (hr : g.Reps u) (hr' : G.Reps v)
    (hu : ∀ i, Depth 1 (u (g.node i)))
    (hd : ∀ i, Depth n (v (G.node i) - u (G.node i)))
    (hv : ∀ i, Stock h.site 0 (v (G.node i)))
    (p : P) (hp : Stock h.site 0 (v p)) :
    h.source k 0 (v p) = G.mix (fun i => h.source k 0 (v (G.node i))) p := by
  rw [← detect_samples h hs hp,
    detect_congr (samples_mix h hl hs hg hn hr hr' hu hd p) (Nat.lt_succ_iff.mpr hk),
    Grid.map_mix]
  simp only [detect_samples h hs (hv _)]

lemma source_kick (hl : ¬h.linear) (hs : Studio h.site)
    {Γ : WaveFn} (hΓ : Ringing h.site Γ)
    (hk : k < 4) (t : ℝ) :
    h.source k 0 (kick Γ) t =
      single 0 k (analyze h.site (groundSignal h.site)) +
      single 1 k (analyze h.site (beam h.site (fun _ => Γ))) +
      single 2 k (analyze h.site (stressSignal h.site Γ)) := by
  rw [← detect_samples h hs (stock_kick hΓ), detect_congr (samples_kick h hl hs hΓ) hk]
  rw [← detect_const _ _ _ t, ← detect_pow _ _ _ _ t, ← detect_pow _ _ _ _ t,
      ← Pi.add_apply, ← LinearMap.map_add]
  simp only [pow_one]
  exact congrFun ((detect h.site k).map_add _ _) t

lemma source_origin (hl : ¬h.linear) (hs : Studio h.site) (k : ℕ) (t : ℝ) :
    h.source k 0 0 t = single 0 k (analyze h.site (groundSignal h.site)) := by
  rw [← detect_samples h hs (stock_zero _), ← detect_const _ _ _ t]
  apply congrFun
  apply detect_congr _ (Nat.lt_succ_self k)
  intro i x hx θ
  simp only [Pi.sub_apply, samples_origin h hl hs _ _ hx, sub_self]
  exact Weak.zero

lemma source_linear_zero (hl : h.linear) (hs : Studio h.site) (hu : Stock h.site bg 0)
    (k : ℕ) (t : ℝ) :
    h.source k bg 0 t = -single 4 k (analyze h.site (load h)) := by
  rw [← detect_samples h hs hu, samples_linear_zero h hl, ← detect_pow _ _ _ _ t]
  exact congrFun ((detect h.site k).map_neg _) t

omit [Bank.API] in
lemma source_channel (hl : ¬h.linear) {i j : Bool} (e : ∀ b, u b i = v b j)
    (bg : ℝ → Film) (k : ℕ) (t : ℝ) :
    h.source k bg u t i = h.source k bg v t j := by
  unfold Head.source Head.waveCf Head.wave Head.phaseCf Head.phase
  simp only [ite_eq_right hl, e]

end

/-! ## Masking -/

structure Mask where
  mean : Set (V 4)
  phase : Set (V 4)
  wave : Set (V 4)

namespace Mask

def cut (M : Mask) : Duo View →ₗ[ℝ] Duo View where
  toFun f i :=
    (M.mean.indicator (f i).1,
      M.phase.indicator (f i).2.1,
      (Prod.fst ⁻¹' M.wave).indicator (f i).2.2)
  map_add' _ _ := funext fun _ =>
    Prod.ext (Set.indicator_add ..) (Prod.ext (Set.indicator_add ..) (Set.indicator_add ..))
  map_smul' r _ := funext fun _ =>
    Prod.ext (Set.indicator_const_smul _ r _)
      (Prod.ext (Set.indicator_const_smul _ r _) (Set.indicator_const_smul _ r _))

variable {M : Mask} {a b : Duo View}

lemma equal
    (hm : ∀ i, ∀ x ∈ M.mean, (a i).1 x = (b i).1 x)
    (hp : ∀ i, ∀ x ∈ M.phase, (a i).2.1 x = (b i).2.1 x)
    (hw : ∀ i, ∀ x ∈ M.wave, ∀ θ, (a i).2.2 (x, θ) = (b i).2.2 (x, θ)) :
    M.cut a = M.cut b := funext fun i =>
  Prod.ext (Set.indicator_congr (hm i)) (Prod.ext (Set.indicator_congr (hp i))
    (Set.indicator_congr fun _z hz => hw i _ hz _))

lemma zero
    (hm : ∀ i, ∀ x ∈ M.mean, (a i).1 x = 0)
    (hp : ∀ i, ∀ x ∈ M.phase, (a i).2.1 x = 0)
    (hw : ∀ i, ∀ x ∈ M.wave, ∀ θ, (a i).2.2 (x, θ) = 0) :
    M.cut a = 0 :=
  (equal (b := 0) hm hp hw).trans M.cut.map_zero

variable {x : V 4}

lemma cut_mean (hx : x ∈ M.mean) (a : Duo View) (i : Bool) :
    (M.cut a i).1 x = (a i).1 x :=
  Set.indicator_of_mem hx _
lemma cut_phase (hx : x ∈ M.phase) (a : Duo View) (i : Bool) :
    (M.cut a i).2.1 x = (a i).2.1 x :=
  Set.indicator_of_mem hx _
lemma cut_wave (hx : x ∈ M.wave) (a : Duo View) (i : Bool) (θ : ℝ) :
    (M.cut a i).2.2 (x, θ) = (a i).2.2 (x, θ) :=
  Set.indicator_of_mem (show (x, θ) ∈ Prod.fst ⁻¹' M.wave from hx) _

end Mask

/-! ## Sending -/

def weigh (p : ℝ → ℝ) (u : ℝ → Duo Film) (b : ℝ) : Duo Film :=
  p (Real.log b) • u b

variable [Bank.API]

/-- An increment sends a specified change to the layer being read. To enable
mixing in log, we allow arbitrary polynomial weighting on input (requiring
the same weighting on output).

The change is measured with `impact`. When stock and depth conditions are
met, this measures the actual change of source (`source_secant`). Here, to
keep the algebra simple, no regularity is assumed. -/
def Sends (bg : ℝ → Film) (k : ℕ) (M : Mask) (u : ℝ → Duo Film) (q : ℝ → Duo View) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃p : ℝ → ℝ⦄, P1 d p → ∀ t, M.cut (impact h k bg (weigh p u) t) = p t • M.cut (q t)

namespace Sends

variable {h} {bg : ℝ → Film} {k n d : ℕ} {M : Mask}
  {u v : ℝ → Duo Film} {q r : ℝ → Duo View}

lemma congr (hu : Sends h bg k M u q) (e : ∀ t, M.cut (q t) = M.cut (r t)) :
    Sends h bg k M u r :=
  fun _ _ hp t => by rw [hu hp, e]

lemma read (hu : Sends h bg k M u q) (t : ℝ) :
    M.cut (impact h k bg u t) = M.cut (q t) := by
  have e : weigh (fun _ => 1) u = u := funext fun _ => one_smul ..
  simpa only [e, one_smul] using hu (P1.const (d := 0) 1) t

lemma zero : Sends h bg k M 0 0 := by
  intro _ p _ t
  have e : weigh p 0 = 0 := funext fun _ => smul_zero _
  rw [e, map_zero, Pi.zero_apply, map_zero, smul_zero]

lemma add (hu : Sends h bg k M u q) (hv : Sends h bg k M v r) :
    Sends h bg k M (u + v) (q + r) := by
  intro _ p hp t
  have e : weigh p (u + v) = weigh p u + weigh p v := funext fun _ => smul_add ..
  rw [e, map_add, Pi.add_apply, map_add, hu hp, hv hp, Pi.add_apply, map_add, smul_add]

lemma mix (hq : P1 d q) {u : Fin (d+1) → ℝ → Duo Film}
    (hu : ∀ j, Sends h bg k M (u j) (fun _ => q j.val)) :
    Sends h bg k M (logmix u) q := by
  intro _ p hp t
  have e : weigh p (logmix u) = ∑ j, weigh (fun a => p a * P1.pw d j.val a) (u j) := by
    funext b
    simp only [weigh, logmix, pmix, Finset.sum_apply, Finset.smul_sum, smul_smul]
  rw [e, map_sum, Finset.sum_apply, map_sum, ← pmix_eq hq t, map_pmix, pmix, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  exact hu j (hp.mul (P1.pw_poly (Nat.lt_succ_iff.mp j.isLt))) t

omit [Bank.API] in
lemma weigh_raise (p : ℝ → ℝ) (n : ℕ) (a : Duo Film) :
    weigh p (raise n a) = fun b => term n p b • a := by
  funext b
  rw [weigh, raise, term, smul_smul, mul_comm]

lemma focus (hs : Studio h.site) (hd : Depth 1 bg) (hk : k ≤ n)
    {a : Duo Film} (ha : ∀ i, Clear h.site (a i)) :
    Sends h bg k M (raise n a)
      (fun _ => single n k (analyze h.site (front h a))) := by
  intro _ p hp t
  rw [impact, LinearMap.comp_apply, weigh_raise,
    detect_congr (tilt_front h hs hd ha hp n) (Nat.lt_succ_iff.mpr hk), detect_term _ _ _ hp,
    map_smul]

lemma wave (hs : Studio h.site) (hd : Depth 1 bg) (hk : k ≤ n)
    {v : Duo WaveFn} (hv : ∀ i, Ringing h.site (v i)) :
    Sends h bg k M (raise n (spin v))
      (fun _ => single n k (analyze h.site (beam h.site v))) := by
  intro _ p hp t
  unfold spin
  rw [impact, LinearMap.comp_apply, weigh_raise,
    detect_congr (tilt_beam h hs hd hv hp n) (Nat.lt_succ_iff.mpr hk), detect_term _ _ _ hp,
    map_smul]

lemma pinned (hl : h.linear) (hs : Studio h.site) (hd : Depth 1 bg)
    {Γ : WaveFn} (hΓ : Ringing h.site Γ) (hg : Depth 2 fun b => bg b - b • Film.wave Γ)
    (hn : 1 ≤ n) (hk : k ≤ n)
    {v : Duo WaveFn} (hv : ∀ i, Ringing h.site (v i)) :
    Sends h bg k M (raise (n-1) (spin v))
      (fun _ => single (n-1) k (analyze h.site (beam h.site v)) +
        single n k (analyze h.site (echo h.site Γ v))) := by
  intro _ p hp t
  unfold spin
  rw [impact, LinearMap.comp_apply, weigh_raise,
    detect_congr (tilt_pinned h hl hs hd hΓ hg hv hp (n-1)) (by omega), Nat.sub_add_cancel hn,
    ← M.cut.map_smul, smul_add, ← detect_term _ _ _ hp, ← detect_term _ _ _ hp,
    ← Pi.add_apply, ← LinearMap.map_add]
  rfl

end Sends

end Sensor

variable {n m k : ℕ} {s : Site} {h : Head}
variable {bg : ℝ → Film} {u v : ℝ → Duo Film}
variable {Γ : WaveFn} {S : Duo View}

/-! ## Masks and accuracy -/

structure Dim (s : Site) (S : Duo View) : Prop where
  mean (i : Bool) : ∀ x ∈ s.exterior, (S i).1 x = 0
  phase (i : Bool) : ∀ x ∈ s.aperture, (S i).2.1 x = 0

def Still (s : Site) (S : Duo View) : Prop :=
  ∀ i, ∀ x ∈ s.young, ∀ θ, (S i).2.2 (x, θ) = 0

def mask (s : Site) (n m k : ℕ) : Mask where
  mean := {x ∈ s.exterior | k < n}
  phase := {x ∈ s.aperture | k < n}
  wave := {x ∈ s.young | k < m}

lemma masked
    (hd : k < n → Dim s S) (hw : k < m → Still s S) :
    (mask s n m k).cut S = 0 :=
  Mask.zero
    (fun i x hx => (hd hx.2).mean i x hx.1)
    (fun i x hx => (hd hx.2).phase i x hx.1)
    (fun i x hx => hw hx.2 i x hx.1)

lemma dim_mask (e : (mask s n m k).cut S = 0) (hk : k < n) : Dim s S :=
  ⟨fun i _ hx => by rw [← Mask.cut_mean (M := mask s n m k) ⟨hx,hk⟩, e]; rfl,
    fun i _ hx => by rw [← Mask.cut_phase (M := mask s n m k) ⟨hx,hk⟩, e]; rfl⟩

lemma still_mask (e : (mask s n m k).cut S = 0) (hk : k < m) : Still s S :=
  fun i _ hx θ => by rw [← Mask.cut_wave (M := mask s n m k) ⟨hx,hk⟩, e]; rfl

/-- Internal version of accuracy. -/
structure Exact (h : Head) (n m : ℕ) (bg : ℝ → Film) (u : ℝ → Duo Film) : Prop where
  dim {k : ℕ} : k < n → ∀ t, Dim h.site (h.source k bg u t)
  still {k : ℕ} : k < m → ∀ t, Still h.site (h.source k bg u t)

lemma Exact.masked (hu : Exact h n m bg u) (k : ℕ) (t : ℝ) :
    (mask h.site n m k).cut (h.source k bg u t) = 0 :=
  Motion.masked (fun hk => hu.dim hk t) fun hk => hu.still hk t

lemma exact_mask
    (hu : ∀ k, k < max n m → ∀ t, (mask h.site n m k).cut (h.source k bg u t) = 0) :
    Exact h n m bg u :=
  ⟨fun hk t => dim_mask (hu _ (hk.trans_le (le_max_left ..)) t) hk,
    fun hk t => still_mask (hu _ (hk.trans_le (le_max_right ..)) t) hk⟩

lemma Exact.weaken {n' m' : ℕ}
    (hu : Exact h n m bg u) (hn : n' ≤ n) (hm : m' ≤ m) :
    Exact h n' m' bg u :=
  ⟨fun hk => hu.dim (hk.trans_le hn), fun hk => hu.still (hk.trans_le hm)⟩

lemma Exact.mean (hu : Exact h n m bg u) (hk : k < n) (t : ℝ) (i : Bool) :
    (h.source k bg u t i).1 = 0 := by
  funext x
  by_cases hx : x ∈ h.site.exterior
  · exact (hu.dim hk t).mean i x hx
  exact ite_eq_right hx

lemma accuracy {w : Theater} {r : Ask} {bg : Hist Film} {u : Hist (Duo Film)} :
    Accuracy w r n m bg u ↔ Ev (Exact (head w r) n m bg u) := by
  constructor
  · intro hu
    have hd : Ev (∀ k < n, ∀ t, Dim w.site (source w r k bg u t)) := by
      refine (Filter.eventually_all_finite (Set.finite_Iio n)).mpr fun k hk => ?_
      filter_upwards [hu.mean k hk, hu.phase k hk] with _ hm hp t
      exact ⟨fun i x _ => congrFun (hm t i) x, hp t⟩
    have hw : Ev (∀ k < m, ∀ t, Still w.site (source w r k bg u t)) :=
      (Filter.eventually_all_finite (Set.finite_Iio m)).mpr hu.wave
    filter_upwards [hd,hw] with _ hd hw using ⟨hd _,hw _⟩
  · exact fun hu =>
      ⟨fun _ hk => hu.mono fun h => h.mean hk,
        fun _ hk => hu.mono fun h t => (h.dim hk t).phase,
        fun _ hk => hu.mono fun h => h.still hk⟩

/-! ## Row actions -/

structure Tone (s : Site) (v : WaveFn) : Prop where
  ring : Ringing s v
  play : Plays s v

section

variable [Bank.API]

/-- This increment sends −S at order n and zero at all lower orders,
each masked for the desired accuracy (n+1,m). We'll use m = n or n+1. -/
def Action (h : Head) (bg : ℝ → Film) (n m : ℕ) (S : Duo View) (u : ℝ → Duo Film) : Prop :=
  ∀ k, k ≤ n →
    Sends h bg k (mask h.site (n+1) m k) u (fun _ => single n k (-S))

namespace Action

lemma idle (hd : Dim h.site S) (hw : n < m → Still h.site S) :
    Action h bg n m S 0 := by
  intro k _
  refine Sends.zero.congr fun _ => ?_
  rw [Pi.zero_apply, map_zero, single]
  split
  · subst k
    rw [map_neg, masked (fun _ => hd) hw, neg_zero]
  · rw [map_zero]

lemma const_mix {d : ℕ} {u : Fin (d+1) → ℝ → Duo Film}
    (hu : ∀ j, Action h bg n m S (u j)) :
    Action h bg n m S (logmix u) :=
  fun k hk => Sends.mix (P1.const _) fun j => hu j k hk

variable (hs : Studio h.site) (hd : Depth 1 bg)
include hs hd

lemma drive (hm : Dim h.site S)
    {w : Duo WaveFn} (hw : ∀ i, Tone h.site (w i))
    (he : ∀ i, ∀ x ∈ h.site.young, ∀ θ, h.site.W (w i) (x, θ) = -(S i).2.2 (x, θ)) :
    Action h bg n m S (raise n (spin w)) := by
  intro k hk
  refine (Sends.wave hs hd hk (fun i => (hw i).ring)).congr fun _ => ?_
  simp only [single]
  split
  · have r (i x) (hx : x ∈ h.site.exterior) :=
      beam_read hs hx (i := i) (hw i).ring (hw i).play
    exact Mask.equal
      (fun i x hx => (r i x hx.1).1.trans (neg_eq_zero.mpr (hm.mean i x hx.1)).symm)
      (fun i x hx => (r i x hx.1.1).2.1.trans (neg_eq_zero.mpr (hm.phase i x hx.1)).symm)
      (fun i x hx θ => ((r i x hx.1.1).2.2 θ).trans (he i x hx.1 θ))
  · rfl

lemma serve (hm : Dim h.site S) (hf : Still h.site S)
    {w : Duo WaveFn} (hw : ∀ i, Tone h.site (w i))
    (he : ∀ i, ∀ x ∈ h.site.young, ∀ θ, h.site.W (w i) (x, θ) = 0) :
    Action h bg n m S (raise n (spin w)) :=
  drive hs hd hm hw fun i x hx θ =>
    (he i x hx θ).trans (neg_eq_zero.mpr (hf i x hx θ)).symm

variable {a : Duo Film} (ha : ∀ i, Clear h.site (a i)) (hb : ∀ i, (a i).v = 0)
    (hp : ∀ i, ∀ x ∈ h.site.aperture, h.site.D (a i).p x + h.site.drift (a i).g x = -(S i).2.1 x)
include ha hb hp

lemma free (hf : n < m → Still h.site S) (hq : knob a = 0)
    (hm : ∀ i, ∀ x ∈ h.site.exterior, h.site.Lin (a i).g (a i).β (a i).j x = -(S i).1 x) :
    Action h bg n m S (raise n a) := by
  intro k hk
  refine (Sends.focus hs hd hk ha).congr fun _ => ?_
  simp only [single]
  split
  · subst k
    apply Mask.equal
    · intro i x hx
      rw [(front_calm h hs hx.1 (hb i)).1, hq, map_zero, Pi.zero_apply, Pi.zero_apply,
        ite_self, sub_zero]
      exact hm i x hx.1
    · exact fun i x hx => (front_phase h hx.1.1 a i).trans (hp i x hx.1)
    · exact fun i x hx θ => ((front_calm h hs hx.1.1 (hb i)).2 θ).trans
        (neg_eq_zero.mpr (hf hx.2 i x hx.1 θ)).symm
  · rfl

lemma pin (hl : h.linear) (hn : 1 ≤ n)
    (hΓ : Ringing h.site Γ) (hg : Depth 2 fun b => bg b - b • Film.wave Γ)
    {w : Duo WaveFn} (hw : ∀ i, Tone h.site (w i))
    (he : ∀ i, ∀ x ∈ h.site.young, ∀ θ, h.site.W (w i) (x, θ) = 0)
    (hm : ∀ i, ∀ x ∈ h.site.exterior,
      h.site.Lin (a i).g (a i).β (a i).j x - h.post (knob a) i x +
        h.site.crossAvg Γ (w i) x = -(S i).1 x) :
    Action h bg n n S (raise n a + raise (n-1) (spin w)) := by
  intro k hk
  refine ((Sends.focus hs hd hk ha).add
    (Sends.pinned hl hs hd hΓ hg hn hk (fun i => (hw i).ring))).congr fun _ => ?_
  have hz : (mask h.site (n+1) n k).cut
      (single (n-1) k (analyze h.site (beam h.site w))) = 0 := by
    rw [single]
    split
    · have r (i x) (hx : x ∈ h.site.exterior) := beam_read hs hx (i := i) (hw i).ring (hw i).play
      exact Mask.zero
        (fun i x hx => (r i x hx.1).1)
        (fun i x hx => (r i x hx.1.1).2.1)
        (fun i x hx θ => ((r i x hx.1.1).2.2 θ).trans (he i x hx.1 θ))
    · exact map_zero _
  rw [Pi.add_apply, map_add, map_add, hz, zero_add, ← map_add]
  simp only [single]
  split
  · subst k
    apply Mask.equal
    · intro i x hx
      rw [Pi.add_apply, Prod.fst_add, Pi.add_apply, (front_calm h hs hx.1 (hb i)).1, ite_eq_left hl,
        (echo_read hs hx.1 hΓ (hw i).ring).1]
      exact hm i x hx.1
    · intro i x hx
      rw [Pi.add_apply, Prod.snd_add, Prod.fst_add, Pi.add_apply, front_phase h hx.1.1,
        (echo_read hs hx.1.1 hΓ (hw i).ring).2, add_zero]
      exact hp i x hx.1
    · exact fun _ _ hx => (lt_irrefl _ hx.2).elim
  · rw [add_zero]

end Action

/-- The pin action can itself be interpolated (in that game we get a family
of partners for a common mean/phase row). -/
lemma Action.sweep {a : Duo Film} {d : ℕ} {w : Fin (d+1) → Duo Film}
    (hw : ∀ j, Action h bg n n S (raise n a + raise (n-1) (w j))) :
    Action h bg n n S (raise n a + Optic.sweep (n-1) w) := by
  have e : (logmix fun j => raise n a + raise (n-1) (w j)) =
      raise n a + Optic.sweep (n-1) w := by
    funext b
    simp only [logmix, Optic.sweep, Pi.add_apply, pmix_add, pmix_const]
  rw [← e]
  exact Action.const_mix hw

lemma update {M : Mask} {q : ℝ → Duo View} {d : ℕ} {δ : Fin (d+1) → ℝ → Duo Film}
    (hs : Studio h.site) (hn : 1 ≤ n) (hk : k ≤ n)
    (hu : Stock h.site bg u) (hv : Stock h.site bg (u + logmix δ))
    (hd : ¬h.linear → Depth n (logmix δ))
    (hq : P1 d q) (he : ∀ j, Sends h bg k M (δ j) (fun _ => q j.val)) (t : ℝ) :
    M.cut (h.source k bg (u + logmix δ) t) = M.cut (h.source k bg u t) + M.cut (q t) := by
  rw [source_secant h hs hn hk hu hv hd, Pi.add_apply, map_add, (Sends.mix hq he).read]

/-- At each node we have an action for the source there. Thus at all logs
we can specify exactly the change in the coefficient being read; hence
accuracy advances. -/
lemma advance {d : ℕ} {δ : Fin (d+1) → ℝ → Duo Film}
    (hs : Studio h.site) (hn : 1 ≤ n) (hm : m ≤ n+1)
    (hu : Stock h.site bg u) (hv : Stock h.site bg (u + logmix δ))
    (hd : ¬h.linear → Depth n (logmix δ))
    (ha : Exact h n n bg u) (hp : P1 d (h.source n bg u))
    (he : ∀ j : Fin (d+1), Action h bg n m (h.source n bg u j.val) (δ j)) :
    Exact h (n+1) m bg (u + logmix δ) := by
  refine exact_mask fun k hk t => ?_
  have hkn : k ≤ n := by omega
  have hq : P1 d (fun t => single n k (-(h.source n bg u t))) := by
    by_cases e : k = n
    · simpa only [single, ite_eq_left e] using hp.neg
    · simp only [single, ite_eq_right e]
      exact P1.const _
  rw [update hs hn hkn hu hv hd hq (fun j => he j k hkn), single]
  split
  · subst k
    rw [map_neg, add_neg_cancel]
  · have hlt : k < n := by omega
    rw [map_zero, add_zero]
    exact masked (fun _ => ha.dim hlt t) fun _ => ha.still hlt t

omit [Bank.API] in
lemma drift_zero (s : Site) (x : V 4) : s.drift 0 x = 0 := by
  change symb (fderiv ℝ Bank.qform.a (param s x,0) 0) _ = 0
  rw [map_zero, ← symbL_apply, map_zero]

/-- A pure phase step (needed separately). -/
lemma advance_phase {d : ℕ} (p : Fin (d+1) → Duo PhaseFn)
    (hs : Studio h.site) (hn : 1 ≤ n)
    (hu : Stock h.site bg u) (hv : Stock h.site bg v)
    (hd : Depth n (v-u)) (hq : P1 d (h.source n bg u))
    (hp : ∀ j i, ∀ x ∈ h.site.exterior, ContDiffAt ℝ ∞ (p j i) x)
    (he : ∀ j i, ∀ x ∈ h.site.aperture,
      h.site.D (p j i) x = -(h.source n bg u j.val i).2.1 x)
    (e : v = u + sweep n fun j i => Film.mk 0 (p j i) 0 0 0 0) (t : ℝ) (i : Bool) :
    ∀ x ∈ h.site.aperture, (h.source n bg v t i).2.1 x = 0 := by
  let a j i := Film.mk 0 (p j i) 0 0 0 0
  change v = u + logmix fun j => raise n (a j) at e
  subst v
  rw [add_sub_cancel_left] at hd
  let M : Mask := ⟨∅, h.site.aperture, ∅⟩
  have sends (j : Fin (d+1)) :
      Sends h bg n M (raise n (a j)) (fun _ => -(h.source n bg u j.val)) := by
    have ha : ∀ i, Clear h.site (a j i) :=
      fun _ x hx _ =>
        ⟨contDiffAt_const, hp _ _ x hx, contDiffAt_const, contDiffAt_const, contDiffAt_const⟩
    refine (Sends.focus hs hu.back le_rfl ha).congr fun _ => ?_
    rw [single, ite_eq_left rfl]
    refine Mask.equal (fun _ _ hx => False.elim hx) (fun b x hx => ?_) (fun _ _ hx => False.elim hx)
    rw [front_phase h hx.1, show (a j b).g = 0 from rfl, drift_zero, add_zero]
    exact he _ _ _ hx
  intro x hx
  rw [← Mask.cut_phase (M := M) hx,
    update hs hn le_rfl hu hv (fun _ => hd) hq.neg sends, map_neg, add_neg_cancel]
  rfl

end

/-! ## Initiation -/

abbrev raw (s : Site) (x : V 4) := s.mint.base (chart x) (aim x)
abbrev ξ (s : Site) (x : V 4) := (cov s x).1

structure Pan (s : Site) : Prop extends Studio s where
  field : ∀ x ∈ s.exterior, aim x ∈ Way.field
  open_exterior : IsOpen s.exterior
  young : s.young ⊆ s.aperture
  null : ∀ x ∈ s.aperture, symb (Reduced.psym (raw s x)) (ξ s x) = 0

structure Burst (s : Site) (Γ : WaveFn) : Prop extends Tone s Γ where
  solve : ∀ x ∈ s.young, ∀ θ, s.W Γ (x, θ) = 0
  disk : ∀ x ∈ s.young, ∃ A : Ten ℂ,
    (∀ θ, Γ (x, θ) = carrier 1 A θ) ∧
    circular (raw s x) (ξ s x) (cmul (s.mint.T (chart x) (aim x)) A)

section

variable [Bank.API]

lemma Pan.ground_zero (hs : Pan s) {x : V 4} (hx : x ∈ s.aperture) :
    ground s x = 0 := by
  rw [ground, param, (hs.target x hx.1).here.laws.a, ← symbL_apply, map_smul, symbL_apply]
  rw [hs.null x hx, smul_zero]

lemma stress_still (hs : Pan s) (hΓ : Burst s Γ) :
    Still s (analyze s (stressSignal s Γ)) := by
  intro i x hx θ
  obtain ⟨A,ha,hc⟩ := hΓ.disk x hx
  have ht := hs.target x hx.1
  let v : WaveFn := fun z => Γ (putAt (chart x) z.1, z.2)
  have he (t) : v (aim x, t) = carrier 1 A t := by simp only [v, ht.put, ha]
  have hd (t) : ContDiffAt ℝ 2 v (aim x, t) :=
    ((hΓ.ring _ (ht.put.symm ▸ hx.1) t).comp (aim x, t)
      (contDiff_put_fast (chart x)).contDiffAt).of_le (by decide)
  exact (calm hx.1 fun t => ht.here.wave_fastQuad (hs.null x (hs.young hx)) hc he t (hd t)).2 θ

omit [Bank.API] in
lemma single_mask (a : ℕ)
    (hd : a < n → Dim s S) (hw : a < m → Still s S) (k : ℕ) :
    (mask s n m k).cut (single a k S) = 0 := by
  rw [single]
  split
  · subst k; exact masked hd hw
  · exact map_zero _

lemma ground_mask (hs : Pan s) (n m k : ℕ) :
    (mask s n m k).cut (single 0 k (analyze s (groundSignal s))) = 0 :=
  single_mask 0
    (fun _ => ⟨fun _ _ hx => (calm hx fun _ => rfl).1,
      fun _ _ hx => (analyze_phase hx.1 _ _).trans (hs.ground_zero hx)⟩)
    (fun _ _ _ hx => (calm hx.1 (a := 0) fun _ => rfl).2) k

omit [Bank.API] in
lemma beam_mask (hs : Studio s) (hΓ : Burst s Γ) (n m k : ℕ) :
    (mask s n m k).cut (single 1 k (analyze s (beam s (fun _ => Γ)))) = 0 := by
  have r (i x) (hx : x ∈ s.exterior) :=
    beam_read hs hx (v := fun _ => Γ) (i := i) hΓ.ring hΓ.play
  exact single_mask 1
    (fun _ => ⟨fun _ _ hx => (r _ _ hx).1, fun _ _ hx => (r _ _ hx.1).2.1⟩)
    (fun _ i x hx t => ((r i x hx.1).2.2 t).trans (hΓ.solve x hx t)) k

lemma exact_kick (hl : ¬h.linear) (hs : Pan h.site) (hΓ : Burst h.site Γ) :
    Exact h 2 3 0 (kick Γ) := by
  refine exact_mask fun k hk t => ?_
  rw [source_kick h hl hs.toStudio hΓ.ring (by omega),
    map_add, map_add, ground_mask hs, beam_mask hs.toStudio hΓ, zero_add, zero_add]
  exact single_mask 2 (fun hn => (lt_irrefl _ hn).elim) (fun _ => stress_still hs hΓ) k

lemma exact_origin (hl : ¬h.linear) (hs : Pan h.site) (n m : ℕ) :
    Exact h n m 0 0 :=
  exact_mask fun _ _ _ => by rw [source_origin h hl hs.toStudio, ground_mask hs]

lemma exact_linear (hl : h.linear) (hs : Studio h.site) (hu : Stock h.site bg 0) :
    Exact h 4 4 bg 0 := by
  refine exact_mask fun k hk t => ?_
  rw [source_linear_zero h hl hs hu, single, ite_eq_right (by omega), neg_zero, map_zero]

lemma unforced (hl : h.linear) (hs : Studio h.site) (hu : Stock h.site bg 0)
    (hf : h.force = 0) (k : ℕ) :
    h.source k bg 0 = 0 := by
  funext t
  have he : load h = 0 := by unfold load; rw [hf]; rfl
  rw [source_linear_zero h hl hs hu, he, map_zero, single, ite_self, neg_zero]
  rfl

end

/-! ## Copying and mixing -/

lemma Exact.copy (hu : Exact h n m bg u) (hl : ¬h.linear)
    {i : Bool} (e : ∀ b j, v b j = u b i) : Exact h n m bg v :=
  ⟨fun hk t =>
    ⟨fun j => by rw [source_channel h hl (fun b => e b j)]; exact (hu.dim hk t).mean i,
      fun j => by rw [source_channel h hl (fun b => e b j)]; exact (hu.dim hk t).phase i⟩,
    fun hk t j => by rw [source_channel h hl (fun b => e b j)]; exact hu.still hk t i⟩

lemma exact_mix [Bank.API]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hl : ¬h.linear) (hs : Studio h.site)
    {g G : Grid P} {u v : P → ℝ → Duo Film}
    (hg : g.Next n G) (hn : 1 ≤ n)
    (hr : g.Reps u) (hr' : G.Reps v)
    (hu : ∀ i, Depth 1 (u (g.node i)))
    (hd : ∀ i, Depth n (v (G.node i) - u (G.node i)))
    (hv : ∀ i, Stock h.site 0 (v (G.node i)))
    (he : ∀ i, Exact h (n+1) (n+1) 0 (v (G.node i)))
    (p : P) (hp : Stock h.site 0 (v p)) :
    Exact h (n+1) (n+1) 0 (v p) := by
  refine exact_mask fun k hk t => ?_
  rw [source_mix h hl hs hg hn (by omega) hr hr' hu hd hv p hp, Grid.mix_apply, Grid.map_mix]
  simp only [(he _).masked, Grid.mix_const]

/-! ## Getting depth from shifts -/

lemma depth {w : Theater} {r : Ask} {u : Hist (Duo Film)} (hu : Shift w r n @u) :
    Ev (Depth n u) := by
  induction hu with
  | zero => exact Ev.of_forall (by intro _; exact Depth.zero)
  | @mono m _ p a hm hp _ =>
    refine Ev.of_forall ?_
    intro _
    have h := (Depth.term_const (n := m) hp a).mono hm
    simpa only [term, mul_smul] using h
  | add _ _ hx hy =>
    filter_upwards [hx,hy] with _ hx hy using hx.add hy
  | congr _ e hx =>
    filter_upwards [e,hx] with _ e hx using e ▸ hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Motion
