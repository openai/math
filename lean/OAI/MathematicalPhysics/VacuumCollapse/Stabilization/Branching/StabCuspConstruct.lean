module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Assembling the cusp engine

The boundedness, regularity and cancellation statements for the engine
will come later. Here we construct it from any implementation of the
slot field on readouts. We keep this last piece as an argument; then
the algebra and ODEs of the slots, and the analytic properties of playback,
can be largely developed separately.

For definiteness outside the regular domains some linear operations
are extended by choosing Hamel complements. In particular, a completely
arbitrary tape is played back after first projecting onto tapes that obey
our growth condition. These nonconstructive choices have no effect on
playback under the actual growth and regularity hypotheses.

See Hc4, V.F2.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace Cusp
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}

/-- Implementation of the slot vector field. -/
class Factory where
  map {θ : Turf} : Readout θ → Slots θ

class FactoryAPI [Factory] : Prop where
  smooth {θ : Turf} (hθ : θ.Valid) {a : Readout θ} (ha : a.Fine) :
    ContDiffAt ℝ ∞ Factory.map a
  frame {θ : Turf} (hθ : θ.Valid) {a : Readout θ} (ha : a.Fine)
      (hd : θ.a ≤ depth θ) :
    (Factory.map a).frame = (a.low hd).vel

/-- Record the implementation-dependent slot equation inside the
constructed engine. -/
class Made [Factory] [Engine] : Prop where
  cook {θ : Turf} (a : Readout θ) : cook a = Factory.map a

namespace Build

/-! Algebraic projections and extensions -/

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

variable (p : Submodule ℝ E)

lemma exists_peel :
    ∃ L : E →ₗ[ℝ] E, (∀ x, L x ∈ p) ∧ ∀ x ∈ p, L x = x := by
  obtain ⟨L, h⟩ := (LinearMap.id : p →ₗ[ℝ] p).exists_extend
  exact ⟨p.subtype.comp L, fun x => (L x).property,
    fun x hx => congrArg Subtype.val (DFunLike.congr_fun h (⟨x, hx⟩ : p))⟩

/-- Noncanonical linear projection, via an algebraic complement. -/
def peel := (exists_peel p).choose

lemma peel_mem (x : E) : peel p x ∈ p := (exists_peel p).choose_spec.1 x

lemma peel_eq {x : E} (hx : x ∈ p) : peel p x = x := (exists_peel p).choose_spec.2 _ hx

variable (f : E → F)
  (ha : ∀ x y, x ∈ p → y ∈ p → f (x + y) = f x + f y)
  (hs : ∀ (c : ℝ) x, x ∈ p → f (c • x) = c • f x)

def prolong : E →ₗ[ℝ] F where
  toFun x := f (peel p x)
  map_add' x y := by rw [map_add]; exact ha _ _ (peel_mem ..) (peel_mem ..)
  map_smul' c x := by rw [map_smul]; exact hs _ _ (peel_mem ..)

lemma prolong_apply {x : E} (hx : x ∈ p) : prolong p f ha hs x = f x :=
  congrArg f (peel_eq p hx)

end

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def diffSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) : Submodule ℝ (E → F) where
  carrier := {f | DifferentiableAt ℝ f x}
  zero_mem' := differentiableAt_const _
  add_mem' := DifferentiableAt.add
  smul_mem' c f h := DifferentiableAt.const_smul (show DifferentiableAt ℝ f x from h) c

def Deriv (x : E) : (E → F) →ₗ[ℝ] E →L[ℝ] F :=
  prolong (diffSpace F x) (fun f => fderiv ℝ f x)
    (fun _ _ hf hg => fderiv_add hf hg)
    (fun c _ hf => fderiv_const_smul hf c)

lemma Deriv_eq {f : E → F} {x : E} (h : DifferentiableAt ℝ f x) :
    Deriv x f = fderiv ℝ f x :=
  prolong_apply _ _ _ _ (show f ∈ diffSpace F x from h)

def sumSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (ℤ → E) where
  carrier := {f | Summable f}
  zero_mem' := summable_zero
  add_mem' := Summable.add
  smul_mem' c f h := Summable.const_smul c (show Summable f from h)

def Total : (ℤ → E) →ₗ[ℝ] E :=
  prolong (sumSpace E) (fun f => ∑' j, f j)
    (fun _ _ hf hg => Summable.tsum_add hf hg)
    (fun c _ hf => Summable.tsum_const_smul c hf)

lemma Total_eq {f : ℤ → E} (h : Summable f) :
    Total f = ∑' j, f j :=
  prolong_apply _ _ _ _ (show f ∈ sumSpace E from h)

end

/-! Slot implementation and Eulerian differential. -/

def good (θ : Turf) (n : ℕ) (x : V 4) : Submodule ℝ (Input θ) where
  carrier := {v | ContDiffAt ℝ n v.g x}
  zero_mem' := show ContDiffAt ℝ n (fun _ => (0 : Aux)) x from contDiffAt_const
  add_mem' := fun {f g} h k => show ContDiffAt ℝ n (fun y => f.g y + g.g y) x from ContDiffAt.add h k
  smul_mem' c f h := show ContDiffAt ℝ n (fun y => c • f.g y) x from
    (show ContDiffAt ℝ n (fun _ => c) x from contDiffAt_const).smul (show ContDiffAt ℝ n f.g x from h)

private lemma stepAdd {n} (a : Jar (Fin 4) (n + 1) Aux) (v w) :
    a.step (v + w) = a.step v + a.step w := by
  simp [Jar.step, add_smul, Finset.sum_add_distrib]

private lemma stepSmul {n} (a : Jar (Fin 4) (n + 1) Aux) (c : ℝ) (v) :
    a.step (c • v) = c • a.step v := by
  simp [Jar.step, mul_smul, Finset.smul_sum]

/-- Extend the differential of the lens read in the input. -/
def dlook (i : Input θ) (n : ℕ) (t : ℝ) : Input θ →ₗ[ℝ] Lens θ n :=
  prolong (good θ n (i.tip t)) (fun v => i.dlens v n t)
    (by
      intro v w hv hw
      have add := Jar.jar_add (x := i.tip t) (n := n) (f := v.g) (g := w.g) hv hw
      change jar _ (v + w).g _ = _ at add
      have pt : ((v + w).frame t).pt 0 = _ := Input.lin_pt.map_add (v.frame t) (w.frame t)
      unfold Input.dlens
      dsimp only
      rw [add, pt, stepAdd, add_add_add_comm]
      rfl)
    (by
      intro c v _
      have smul := Jar.jar_smul (x := i.tip t) (n := n) (f := v.g) c
      change jar _ (c • v).g _ = _ at smul
      have pt : ((c • v).frame t).pt 0 = _ := Input.lin_pt.map_smul c (v.frame t)
      unfold Input.dlens
      dsimp only
      rw [smul, pt, stepSmul, ← smul_add]
      rfl)

lemma dlook_eq (i : Input θ) (n : ℕ) (t : ℝ)
    {v} (h : v ∈ good θ n (i.tip t)) :
    dlook i n t v = i.dlens v n t :=
  prolong_apply _ _ _ _ h

/-! Preparing playback. -/

def FedSpace (θ : Turf) (P : ℝ) : Submodule ℝ (ℤ → Page) where
  carrier := {p | Fed θ P p}
  zero_mem' := fed_zero
  add_mem' := by
    rintro p q ⟨R, hR, c, h⟩ ⟨S, hS, d, k⟩
    exact ⟨max R S, lt_max_of_lt_left hR, c + d, (tape_valid ..).add
      (tape_mono h hR (le_max_left ..) le_rfl) (tape_mono k hS (le_max_right ..) le_rfl)⟩
  smul_mem' := by
    rintro a p ⟨R, hR, c, h⟩
    exact ⟨R, hR, _, (tape_valid ..).smul a h⟩

/-- First clip onto the class with controlled growth, uniformly in
all other parameters. -/
def clip (θ : Turf) (P : ℝ) : (ℤ → Page) →ₗ[ℝ] (ℤ → Page) :=
  peel (FedSpace θ P)

lemma clip_fed {P} (p) : Fed θ P (clip θ P p) :=
  peel_mem (FedSpace θ P) _

lemma clip_eq {P p} (hp : Fed θ P p) : clip θ P p = p :=
  peel_eq (FedSpace θ P) hp

def flashLin (θ : Turf) (cut o : ℝ) : Page →ₗ[ℝ] Sample θ → Ten ℝ where
  toFun := flash θ cut o
  map_add' p q := by
    funext z
    simp [flash, View.strike, View.spot, hit, smul_add]
  map_smul' c p := by
    funext z
    simp [flash, View.strike, View.spot, hit, smul_comm _ c]

lemma flash_add (θ : Turf) (cut o : ℝ) (p q : Page) :
    flash θ cut o (p + q) = flash θ cut o p + flash θ cut o q :=
  map_add (flashLin ..) p q

lemma flash_smul (θ : Turf) (cut o c : ℝ) (p : Page) :
    flash θ cut o (c • p) = c • flash θ cut o p :=
  map_smul (flashLin ..) c p

def foldPos (z : Sample θ) : Sample θ := (tx (z.1 0) (PDE.reduce (sp z.1)), z.2)

/-- Mix all the page responses, at fixed values of the view. Smoothness
and estimates will be proved on good views; the definition by linear
extension keeps strict linearity on the nose even on bad views. -/
def mix (θ : Turf) (cut P : ℝ) : (ℤ → Page) →ₗ[ℝ] Sample θ → Ten ℝ where
  toFun p z := Total (fun j : ℤ => flash θ cut (j * P) (clip θ P p j) (foldPos z))
  map_add' p q := by
    funext z
    simp only [(clip ..).map_add, Pi.add_apply, flash_add, ← Total.map_add]
    rfl
  map_smul' c p := by
    funext z
    simp only [(clip ..).map_smul, Pi.smul_apply, flash_smul, RingHom.id_apply, ← Total.map_smul]
    rfl

def mixPlay (i : Input θ) (cut P : ℝ) :
    (ℤ → Page) →ₗ[ℝ] Ground (Ten ℝ) where
  toFun p t x := mix θ cut P p (i.sample t x)
  map_add' p q := funext fun _ => funext fun _ => congrFun (map_add (mix ..) p q) _
  map_smul' c p := funext fun _ => funext fun _ => congrFun (map_smul (mix ..) c p) _

/-- Differentiate with an instantaneous variation. With good views,
this will be an actual derivative. -/
def δmix (i : Input θ) (cut P : ℝ) (t : ℝ) (x : V 3) :
    (ℤ → Page) →ₗ[ℝ] Input θ →ₗ[ℝ] Ten ℝ where
  toFun p :=
    let L : Input θ →ₗ[ℝ] Sample θ := LinearMap.prod 0 ((i.lin_dview t).mk' _)
    (Deriv (i.sample t x) (mix θ cut P p)).toLinearMap.comp L
  map_add' p q := by simp only [map_add]; rfl
  map_smul' c p := by simp only [map_smul]; rfl

def δmixPlay (i : Input θ) (cut P : ℝ) :
    Input θ →ₗ[ℝ] (ℤ → Page) →ₗ[ℝ] Ground (Ten ℝ) where
  toFun v := {
    toFun := fun p t x => δmix i cut P t x p v
    map_add' := fun _ _ => funext fun _ => funext fun _ => by simp
    map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp }
  map_add' v w := LinearMap.ext fun p => funext fun t => funext fun x => map_add (δmix i cut P t x p) v w
  map_smul' c v := LinearMap.ext fun p => funext fun t => funext fun x => map_smul (δmix i cut P t x p) c v

class Mixing [Engine] : Prop where
  play {θ : Turf} (i : Input θ) (cut P : ℝ) : i.play cut P = mixPlay i cut P
  dplay {θ : Turf} (i : Input θ) (cut P : ℝ) : i.dplay₁ cut P = δmixPlay i cut P

/-! ## Assembly -/

variable [Factory]

@[instance_reducible] def engine : Engine where
  field {θ} i t := Factory.map (i.lens (depth θ) t)
  dfield {θ} i := LinearMap.pi fun t =>
    (fderiv ℝ Factory.map (i.lens (depth θ) t)).toLinearMap.comp (dlook i (depth θ) t)
  play := mixPlay
  dplay := δmixPlay

theorem mixing : @Mixing engine :=
  @Mixing.mk engine (fun _ _ _ => rfl) (fun _ _ _ => rfl)

attribute [local instance] engine

private lemma cook_eq : cook (θ := θ) = Factory.map := by
  funext a
  change Factory.map ((a.model 0).lens _ _) = _
  rw [Lens.lens_model]

theorem made : Made := ⟨fun _ => congrFun cook_eq _⟩

end Build

/-! A parameter derivative for any smooth map of lens variables. -/

lemma Input.lens_apply_var {i v : Input θ} {n : ℕ} {t} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Lens θ n → E}
    (hf : DifferentiableAt ℝ f (i.lens n t))
    (hi : ContDiffAt ℝ (n + 1 : ℕ) i.g (i.tip t))
    (hv : ContDiffAt ℝ n v.g (i.tip t)) :
    HasDerivAt (fun c : ℝ => f ((i + c • v).lens n t))
      (fderiv ℝ f (i.lens n t) (i.dlens v n t)) 0 := by
  let y := fun c : ℝ => (i + c • v).lens n t
  rw [show i.lens n t = y 0 from by simp [y]] at hf ⊢
  exact hf.hasFDerivAt.comp_hasDerivAt _ (lens_var hi hv)

lemma Input.Class.other {k T} {v : Input θ} (hv : v.Class k T) (i : Input θ) {t} (ht : t ∈ T) :
    ContDiffAt ℝ k v.g (i.tip t) :=
  (hv.s.at ht).prodMk (hv.u.at ht)

lemma head_le_depth (hθ : θ.Valid) : θ.a ≤ depth θ := by
  unfold depth N
  upar at hθ.tower

lemma depth_lt_buffer (hθ : θ.Valid) : depth θ < buffer θ := by
  unfold depth buffer N
  upar at hθ.tower

namespace Build

attribute [local instance] engine

variable [Factory]

private lemma delta {i v : Input θ} {t}
    (hv : ContDiffAt ℝ (depth θ) v.g (i.tip t)) :
    i.dfield v t = fderiv ℝ Factory.map (i.lens (depth θ) t) (i.dlens v (depth θ) t) := by
  change fderiv ℝ Factory.map (i.lens (depth θ) t) (dlook i (depth θ) t v) = _
  rw [dlook_eq _ _ _ hv]

variable [FactoryAPI]

/-- Frame formula on static jets. -/
private lemma map_frame (hθ : θ.Valid) (hd : θ.a ≤ depth θ)
    {i : Input θ} (t : ℝ) (h : (i.view t).Fine) :
    (i.field t).frame = (i.lens θ.a t).vel := by
  have ha : (i.lens (depth θ) t).Fine := by rwa [Lens.Fine, Input.view_lens]
  exact FactoryAPI.frame hθ ha hd

private def proj : Slots θ →L[ℝ] Slot θ.a :=
  ContinuousLinearMap.fst ℝ _ _

/-- Recover the implementation-independent slot field properties.
In particular, the frame equation goes through its own low-order
read; identify differentials by testing along a line in input space,
without having to differentiate a truncation map explicitly. -/
theorem locator [AlignAPI] : LocatorAPI where
  field _ _ := by rw [cook_eq]; rfl
  dfield hv := by rw [cook_eq]; exact delta hv
  smooth hθ _ ha := by rw [cook_eq]; exact FactoryAPI.smooth hθ ha
  frame hθ _ _ h _ ht := (map_frame hθ (head_le_depth hθ) _ (h.toFine.view ht)).trans
    (AlignAPI.vel hθ h ht).1
  dframe {θ} hθ {i v} _ h hv {t} ht := by
    have hd := head_le_depth hθ
    have hb := depth_lt_buffer hθ
    have hb' := hd.trans_lt hb
    have ha := h.toFine.lens (n := depth θ) ht
    let g := fun c : ℝ => (i + c • v).field t
    have hvg := (hv.of_le hb.le).other i ht
    have hfg := (h.reg.of_le (Nat.succ_le_of_lt hb)).tip ht
    have dg : HasDerivAt g (i.dfield v t) 0 := by
      rw [delta hvg]
      exact Input.lens_apply_var
        ((FactoryAPI.smooth hθ ha).differentiableAt (by simp)) hfg hvg
    have fine : ∀ᶠ c : ℝ in 𝓝 0, ((i + c • v).view t).Fine := by
      have a0 : ((i + (0 : ℝ) • v).lens (depth θ) t).Fine := by simpa using ha
      have dc := Lens.viewL.continuous.continuousAt.comp (Input.lens_var hfg hvg).continuousAt
      filter_upwards [dc.eventually a0.eventually] with c he
      rw [← Input.view_lens (n := depth θ)]
      exact he
    rw [← AlignAPI.dvel hθ h hv ht]
    have dv := Input.lens_apply_var
      ((AlignAPI.cd_vel hθ (h.toFine.lens ht)).differentiableAt (by simp))
      ((h.reg.of_le (Nat.succ_le_of_lt hb')).tip ht)
      ((hv.of_le hb'.le).other i ht)
    refine (proj.hasFDerivAt.comp_hasDerivAt _ dg).unique (dv.congr_of_eventuallyEq ?_)
    exact fine.mono (fun _ hx => map_frame hθ hd t hx)

end Build

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.Build.engine Stabilization.Branching.Cusp.Build.mixing
  Stabilization.Branching.Cusp.Build.made Stabilization.Branching.Cusp.Build.locator

namespace Build

section
variable [Engine] [Mixing]

lemma emit_eq (θ : Turf) (cut P) : emit θ cut P = mix θ cut P := by
  apply LinearMap.ext
  intro p
  funext z
  change z.2.static.play cut P p _ _ = _
  rw [Mixing.play]
  have hw (t) : z.2.static.view t = z.2 := rfl
  change mix _ _ _ p (_, z.2.static.view _) = _
  rw [hw, tx_sp]

lemma play (i : Input θ) (cut P p t x) :
    i.play cut P p t x = emit θ cut P p (tx t x, i.view t) := by
  rw [Mixing.play, emit_eq]
  rfl

lemma emit_clip (cut P p) : emit θ cut P (clip θ P p) = emit θ cut P p := by
  rw [emit_eq]; funext z
  unfold mix
  simp only [LinearMap.coe_mk, AddHom.coe_mk, clip_eq (clip_fed _)]

end

end Build

/-!
## Repetition algebra

Under a minimal analytic premise about summability (and first derivatives
for statements about linearization), obtain the shift and fold identities
of playback.
-/

namespace Build

open scoped SmoothBranching.Weyl.Fast SchwartzMap

lemma size_dilate_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : V 3) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(V 3, E), size k (dilate a f) ≤ C * size k f := by
  let L := (dilation a).toContinuousLinearMap
  let K := (dilation a).symm.toContinuousLinearMap
  let p := max ‖K‖ 1
  let q := max ‖L‖ 1
  have hp : 1 ≤ p := le_max_right ..
  have hq : 1 ≤ q := le_max_right ..
  have C : 0 ≤ p ^ k * q ^ k := by positivity
  refine ⟨_, C, fun f => size_le (mul_nonneg C (size_nonneg ..)) ?_⟩
  intro i hi j hj x
  have hx : ‖x‖ ≤ p * ‖L x‖ :=
    calc
      _ = ‖K (L x)‖ := congrArg norm ((dilation a).symm_apply_apply x).symm
      _ ≤ _ := (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  change _ * ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (f := ⇑f) f.smooth' _ (mod_cast le_top)]
  calc
    _ ≤ (p * ‖L x‖) ^ i * (‖iteratedFDeriv ℝ j f (L x)‖ * ‖L‖ ^ j) :=
      mul_le_mul (by gcongr)
        ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans (by simp))
        (norm_nonneg _) (by positivity)
    _ = (p ^ i * ‖L‖ ^ j) * (‖L x‖ ^ i * ‖iteratedFDeriv ℝ j f (L x)‖) := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul (pow_le_pow_right₀ hp hi)
        ((pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) j).trans (pow_le_pow_right₀ hq hj))
        (by positivity) (by positivity))
      (le_size hi hj _ _) (by positivity) C

lemma size_star_bound (θ : Turf) (r : Rates) (Δ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, size k (Cusp.star θ r Δ f) ≤ C * size k f := by
  let h := Real.exp (-(θ.L * (Δ * r.κ)))
  let a := Δ • r.speed
  let A := r.msg (-Δ)
  obtain ⟨C, hC, hc⟩ := size_dilate_bound (E := Fin 2 → ℝ) a k
  refine ⟨‖h‖ * (C * (Fintype.card (Fin 2) * ‖A‖)), by positivity, fun f => ?_⟩
  change size k (h • dilate a (Weyl.mat A f)) ≤ _
  rw [map_smul_eq_mul, mul_assoc ‖h‖, mul_assoc C]
  exact mul_le_mul_of_nonneg_left ((hc _).trans (mul_le_mul_of_nonneg_left (size_mat ..) hC))
    (norm_nonneg _)

end Build

lemma Fed.fold {P p} (hp : Fed θ P p) (r : Rates) (n : ℕ) :
    Fed θ (n * P) (Cusp.fold θ r P n p) := by
  obtain ⟨R, hR, c, h⟩ := hp
  obtain ⟨S, hS, hin⟩ := fold_in θ P r n hR
  choose C hC hstar using fun j : ℕ => Build.size_star_bound θ r (j * P) (θ.S ^ 4)
  let d (j : ℕ) := c * Real.exp (|(0.001 : ℝ)| * |(j : ℝ) * P|)
  refine ⟨S, hS, ∑ j ∈ Finset.range n, C j * d j, fun i => ⟨hin p (fun j => (h j).1) i, ?_⟩⟩
  rw [fold_apply, Finset.sum_mul]
  refine (size_sum ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc]
  refine (hstar j _).trans (mul_le_mul_of_nonneg_left ?_ (hC j))
  simpa only [d, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_left_comm (n : ℝ) (i : ℝ)]
    using (tape_shift h j (n * i)).2

lemma width_le (hθ : θ.Valid) : width θ ≤ θ.L := by
  unfold width N
  upar at hθ.tower

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame.Rates.Valid.vol {a} {r : Rates} (h : r.Valid a) (Δ) :
    r.vol Δ = Real.exp (r.drift * (-Δ)) := by
  rw [Rates.vol, ← Real.exp_mul, ← h.κ_mul_m']
  congr 1
  ring

namespace Build

open scoped SmoothBranching.Weyl.Fast

lemma act_star (W : Word) (hW : W.depth ≤ θ.L)
    (r : Rates) (Δ : ℝ) (p : Page) :
    W.act (Dv θ.L (Cusp.star θ r Δ p)) =
      Real.exp (r.drift * (-Δ)) • dilate (Δ • r.speed)
        ((r.moveIn Δ W).act (Dv θ.L p)) := by
  have hm := mom_Dv θ.L p
  rw [dv_star, WOp.act_dilate _ _ ((hm.mono hW).mat _),
    Rates.moveIn_def, WOp.act_mul (hm.mono (by simpa using hW)), WOp.act_C,
    Rates.msg, mat_smul, map_smul, map_smul]

/-- Dilation covariance, including the TT matrix convention. This
justifies finite folding before even summing the full series. -/
lemma flash_star (hθ : θ.Valid) (cut o Δ) {z : Sample θ}
    (hv : z.2.r.Valid θ.a) (p : Page) :
    flash θ cut o (Cusp.star θ z.2.r Δ p) z =
      flash θ cut (Δ + o) p z := by
  let r := z.2.r
  let W := z.2.center
  let d := o - z.1 0
  let y := z.2.frame.inv (sp z.1)
  have hw : (r.moveIn d W).depth ≤ θ.L := by
    rw [Rates.depth_moveIn]
    exact z.2.depth_center.trans (width_le hθ)
  have hvol : r.vol (Δ + d) = r.vol d * Real.exp (r.drift * (-Δ)) := by
    rw [hv.vol, hv.vol, ← Real.exp_add]
    congr 1
    ring
  have hd : dilation (Δ • r.speed) (r.dil d * y) = r.dil (Δ + d) * y := by
    rw [Rates.dil_add, mul_assoc]
    rfl
  unfold flash View.strike View.spot hit
  rw [show Δ + o - z.1 0 = Δ + d from add_sub_assoc ..]
  rw [act_star _ hw, smul_apply, dilate_apply,
    ← r.moveIn_add, hd, hvol, smul_smul, mul_assoc]

/-- Minimal analytic input to the repetition algebra. -/
structure Sounds [Engine] (θ : Turf) (cut : ℝ) : Prop where
  series {P} (hP : 0 < P) {p} (hp : Fed θ P p)
    {z : Sample θ} (hw : z.2.Well cut) :
    HasSum (fun j : ℤ => flash θ cut (j * P) (p j) (foldPos z)) (emit θ cut P p z)
  diff {P} (hP : 0 < P) (p) {z : Sample θ} (hw : z.2.Well cut) :
    DifferentiableAt ℝ (emit θ cut P p) z

namespace Sounds

variable [Engine] {cut P : ℝ} {p dp : ℤ → Page}

lemma shift_key (h : Sounds θ cut) (hP : 0 < P)
    (hp : Fed θ P p) (j : ℤ) (t x) {w : View θ} (hw : w.Well cut) :
    emit θ cut P (fun k => p (k + j)) (tx t x, w) =
      emit θ cut P p (tx (t + j * P) x, w) := by
  rw [← (h.series hP (hp.shift j) (z := (tx t x, w)) hw).tsum_eq,
    ← (h.series hP hp (z := (tx (t + j * P) x, w)) hw).tsum_eq]
  nth_rw 2 [← Equiv.tsum_eq (Equiv.addRight j)]
  apply tsum_congr
  intro k
  simp [flash, foldPos, add_mul]

lemma fold_key (h : Sounds θ cut) (hθ : θ.Valid) (hP : 0 < P)
    (hp : Fed θ P p) {n : ℕ} (hn : 0 < n) {z : Sample θ} (hw : z.2.Well cut) :
    emit θ cut (n * P) (fold θ z.2.r P n p) z = emit θ cut P p z := by
  have := NeZero.of_pos hn
  let e := (Int.divModEquiv n).symm
  have a := e.hasSum_iff.mpr (h.series hP hp hw)
  rw [← (h.series (by positivity : 0 < n * P) (hp.fold z.2.r n) hw).tsum_eq,
    ← a.tsum_eq, a.summable.tsum_prod]
  apply tsum_congr
  intro i
  rw [fold_apply, ← Fin.sum_univ_eq_sum_range, tsum_fintype]
  change (flashLin θ cut _ (∑ j : Fin n, _)) _ = _
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change flash _ _ (i * (n * P)) (Cusp.star _ (foldPos z).2.r _ _) _ =
    flash _ _ (↑(i * n + (j : ℕ) : ℤ) * P) (p (i * n + (j : ℕ))) _
  rw [flash_star hθ _ _ _ (z := foldPos z) hw.bright.valid,
    Int.cast_add, add_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    mul_assoc, add_comm, mul_comm i]

variable [Mixing]

lemma dplay (h : Sounds θ cut) (hP : 0 < P) (p dp) {i v : Input θ}
    {t} (hw : (i.view t).Well cut) (x) :
    i.dplay v cut P p dp t x =
      fderiv ℝ (emit θ cut P p) (tx t x, i.view t) (0, i.dview v t) +
      emit θ cut P dp (tx t x, i.view t) := by
  rw [Input.dplay, Pi.add_apply, Pi.add_apply, play, Mixing.dplay]
  rw [← Deriv_eq (h.diff hP p (z := (tx t x, i.view t)) hw), emit_eq]
  rfl

omit [Mixing] in
private lemma d (h : Sounds θ cut) (hP : 0 < P) (p) (z : V 4)
    {w : View θ} (hw : w.Well cut) (v : View θ) :
    HasDerivAt (fun c : ℝ => emit θ cut P p (z, w + c • v))
      (fderiv ℝ (emit θ cut P p) (z, w) (0, v)) 0 := by
  let g := fun c : ℝ => (z, w + c • v)
  have hg : HasDerivAt g (0, v) 0 :=
    (hasDerivAt_const _ _).prodMk (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w)
  have hf := h.diff hP p (z := (z, w)) hw
  rw [show (z, w) = g 0 from by simp [g]] at hf ⊢
  exact hf.hasFDerivAt.comp_hasDerivAt _ hg

omit [Engine] [Mixing] in
private lemma ev {w : View θ} (hw : w.Well cut) (v : View θ) :
    ∀ᶠ c : ℝ in 𝓝 0, (w + c • v : View θ).Well cut := by
  have h : ContinuousAt (fun c : ℝ => w + c • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  apply h.eventually (p := fun w => w.Well cut)
  simpa using hw.eventually

lemma shift (h : Sounds θ cut) (hP : 0 < P)
    (hp : Fed θ P p) (j : ℤ)
    {i : Input θ} {t} (hw : (i.view (t + j * P)).Well cut) :
    (i.shift (j * P)).play cut P (fun k => p (k + j)) t = i.play cut P p (t + j * P) := by
  funext x
  rw [play, play, Input.view_shift, h.shift_key hP hp j _ _ hw]

lemma dshift (h : Sounds θ cut) (hP : 0 < P)
    (hp : Fed θ P p) (hd : Fed θ P dp) (j : ℤ)
    {i v : Input θ} {t} (hw : (i.view (t + j * P)).Well cut) :
    (i.shift (j * P)).dplay (v.shift (j * P)) cut P (fun k => p (k + j)) (fun k => dp (k + j)) t =
      i.dplay v cut P p dp (t + j * P) := by
  funext x
  rw [h.dplay hP _ _ (by rwa [Input.view_shift]), h.dplay hP _ _ hw,
    Input.view_shift, Input.dview_shift, h.shift_key hP hd j _ _ hw]
  exact congrArg (· + _) ((h.d hP _ _ hw _).unique
    ((h.d hP _ _ hw _).congr_of_eventuallyEq
      ((ev hw _).mono (fun _ hw => h.shift_key hP hp j _ _ hw))))

lemma play_fold (h : Sounds θ cut) (hθ : θ.Valid) (hP : 0 < P)
    {n : ℕ} (hn : 0 < n) (hp : Fed θ P p)
    {i : Input θ} {t} (hw : (i.view t).Well cut) :
    i.play cut (n * P) (fold θ i.r P n p) t = i.play cut P p t := by
  funext x
  rw [play, play]
  rw [show i.r = ((tx t x, i.view t) : Sample θ).2.r from rfl]
  exact h.fold_key hθ hP hp hn (z := (tx t x, i.view t)) hw

lemma dplay_fold (h : Sounds θ cut) (hθ : θ.Valid) (hP : 0 < P)
    {n : ℕ} (hn : 0 < n) (hp : Fed θ P p) (hd : Fed θ P dp)
    {i v : Input θ} {t} (hw : (i.view t).Well cut) (hr : v.r = 0) :
    i.dplay v cut (n * P) (fold θ i.r P n p) (fold θ i.r P n dp) t = i.dplay v cut P p dp t := by
  funext x
  rw [h.dplay (by positivity) _ _ hw, h.dplay hP _ _ hw]
  refine congrArg₂ (·+·) ?_ ?_
  swap
  · rw [show i.r = ((tx t x, i.view t) : Sample θ).2.r from rfl]
    exact h.fold_key hθ hP hd hn (z := (tx t x, i.view t)) hw
  refine (h.d (by positivity) _ _ hw _).unique
    ((h.d hP _ _ hw _).congr_of_eventuallyEq ?_)
  filter_upwards [ev hw (i.dview v t)] with c hw
  have hc : (i.view t + c • i.dview v t : View θ).r = i.r := by
    change i.r + c • v.r = _
    simp [hr]
  rw [show i.r = ((tx t x, i.view t + c • i.dview v t) : Sample θ).2.r from hc.symm]
  exact h.fold_key hθ hP hp hn (z := (tx t x, i.view t + c • i.dview v t)) hw

end Sounds
end Build
end Cusp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
