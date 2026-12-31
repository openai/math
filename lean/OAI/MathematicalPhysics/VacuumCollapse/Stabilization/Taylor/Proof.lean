module

public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Taylor.Model
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeDaisy
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Taylor

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Taylor rules and estimates

* From box estimates to continuity and second-order expansions.
* Wave and constraint systems; through clipping.
* Constraint along nonlinear paths.
* Low-order constraint estimate.

Proofs towards `API`; additional `gauge_est_low`.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped ENat ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

section Estimate

/-!
## Taylor estimates from cubical estimates

It suffices to provide box estimates and the ordinary rules. In
particular, the second variation is Lipschitz in the base field
(one-dimensional box). We then apply mean value twice: once for the
first variation and then for a secant.

No completion, extension or differentiability on a function space
is needed. The `Iso` gauge is given by norm tests on finite linear
combinations of evaluations, so pointwise derivative statements suffice.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Mean value -/

private def Slope (T : Set ℝ) (f f' : ℝ → Ground E) : Prop :=
  ∀ a, ∀ t ∈ T, ∀ x, HasDerivAt (fun b => f b t x) (f' a t x) a

private theorem mean {T : Set ℝ} {k : ℕ} {r : ℝ} {f f' : ℝ → Ground E}
    (h : Slope T f f') (hf : ∀ a ∈ Icc 0 1, Iso k T (f' a) r) :
    Iso k T (f 1 - f 0) r := by
  refine ⟨(hf 0 (left_mem_Icc.mpr zero_le_one)).1, fun b hd x ha hx => ?_⟩
  let test (g : Ground E) := cdif b.axes (g.uncurry x)
  change ‖cdif b.axes ((f 1).uncurry x - (f 0).uncurry x)‖ ≤ _
  rw [cdif_sub]
  refine norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun a => test (f a)) (f' := fun a => test (f' a)) (fun a _ => ?_)
    (fun a ha' => (hf a (Ico_subset_Icc_self ha')).2 b hd x ha hx)
  apply HasDerivAt.hasDerivWithinAt
  apply HasDerivAt.fun_sum
  intro s hs
  exact (h a ((vertex s x) 0) (hx.vertex (Finset.mem_powerset.mp hs))
    (sp (vertex s x))).const_smul ((-1 : ℤ) ^ (b.axes \ s).card)

variable {k : ℕ} {T : Hy (Set ℝ)}

private theorem mean_bound (f f' : Hy (ℝ → Ground E)) (h : Ev (Slope T f f'))
    {δ : Hy ℝ} (hf : ∀ a : Hy ℝ, a ≲ 1 → f' a ≲g[Iso k T] δ) :
    f 1 - f 0 ≲g[Iso k T] δ := by
  obtain ⟨r, hr, _, he⟩ := Iso_evValid.uniform_const (fun a => a ∈ Icc 0 1)
    f' δ (fun a ha => hf a (bound_one_iff.mpr ⟨1, ha.mono fun ha =>
      (abs_of_nonneg ha.1).trans_le ha.2⟩))
  exact ⟨r, (h.and he).mono (fun h => mean h.1 h.2), hr⟩

/-! ### From boxes to points -/

variable {s s' : Hy Scene} {u u' v w : Hy U} {a ε δ : Hy ℝ}
variable {F : Scene → U → Ground E} {d : Scene → U → U → Ground E}
variable {d2 : Scene → U → U → U → Ground E}

set_option synthInstance.maxSize 2048 in -- instance for `Sheet`
private theorem stage_mix (hs : Stage k T s) {b : Hy Box} (hd : Std 0 b.dim) :
    Wiring.Mix .base b k s.setup s where
  dim := hd
  keys := Ev.of_forall fun _ => Setup.Keys.refl _
  shape := hs.shape.mono fun h _ _ => h
  size := Budget.bound_base.mpr hs.size
  score := hs.score.const_box Wiring.score_ev b

private theorem input_const (hu : Input k T u a) {b : Hy Box} : BoxInput k T b u a :=
  ⟨hu.cd.mono (fun h _ _ => h), hu.iso.const_box Iso_evValid b⟩

private theorem dim_singleton {b : Hy Box} (h : Ev (b.axes = {0})) : Std 0 b.dim :=
  (Std.const 1).congr (h.mono fun h => by simp [Box.dim, h])

set_option synthInstance.maxSize 2048 in -- instance for `Sheet`
theorem stage_vine (hs : NearStage k T s s') :
    ∀ᶠ b : Hy Box in buds .base, Wiring.Mix .base b k s.setup (daisy s s') := by
  have hv : ∀ᶠ b : Hy Box in buds .base, (daisy s s').sheet ≲g[(Score (k+1)).box b] 1 :=
    Wiring.score_ev.vine (x := (daisy s s').sheet) hs.base.score hs.diff
  filter_upwards [eventually_bud .base, hv] with b hb hv
  exact ⟨dim_singleton hb.axes,
    (ev_at_singleton hb.axes).mpr ⟨.of_forall (Setup.Keys.refl _), hs.keys⟩,
    (ev_at_singleton hb.axes).mpr ⟨hs.base.shape, hs.shape'⟩,
    Budget.bound_base.mpr hs.base.size, hv⟩

private theorem input_vine (hu : NearInput k T u u' a) :
    ∀ᶠ b : Hy Box in buds .base, BoxInput k T b (daisy u u') a := by
  filter_upwards [eventually_bud .base, Iso_evValid.vine_daisy hu.base.iso hu.diff] with b hb hv
  exact ⟨(ev_at_singleton hb.axes).mpr ⟨hu.base.cd, hu.cd'⟩, hv⟩

section

variable (boxes : ∀ {b : Hy Box} {base : Hy Setup} {s : HC Scene},
  Wiring.Mix .base b k base s → Ev (Wiring.Time base.span T) → BoxBounds k T b s F d d2)
include boxes

private theorem near (hs : NearStage k T s s') : NearBounds k T s s' F d d2 := by
  have H := (eventually_bud .base).and (stage_vine hs)
  constructor
  · intro u u' hu
    obtain ⟨b, ⟨hb, hm⟩, hu⟩ := (H.and (input_vine hu)).exists
    exact ((boxes hm hs.base.time).value hu).sub_bud Iso_evValid hb
  · intro u u' v v' a hu hv
    obtain ⟨b, ⟨hb, hm⟩, hu, hv⟩ := (H.and ((input_vine hu).and (input_vine hv))).exists
    exact ((boxes hm hs.base.time).first hu hv).sub_bud Iso_evValid hb
  · intro u u' v v' w w' a c hu hv hw
    obtain ⟨b, ⟨hb, hm⟩, hu, hv, hw⟩ :=
      (H.and ((input_vine hu).and ((input_vine hv).and (input_vine hw)))).exists
    exact ((boxes hm hs.base.time).second hu hv hw).sub_bud Iso_evValid hb

omit boxes in
private theorem edge (hε : ε ≲ 1) (h : Ev (ε ≠ 0)) :
    ∃ b : Hy Box, Ev (b.axes = {0}) ∧
      (ε ≲[.base] b.len 0) ∧ (b.len 0 ≲[.base] ε) := by
  rcases ev_or.mp (Ev.of_forall (le_total |ε| 1)) with h' | h'
  · have : Ev (∃ b : Box, b.axes = {0} ∧ b.len 0 = |ε|) := by
      filter_upwards [h, h'] with i hi hi'
      exact ⟨⟨{0}, fun _ => |ε|, fun _ => abs_pos.mpr hi, fun _ => hi'⟩, rfl, rfl⟩
    obtain ⟨b, hb⟩ := ev_exists.mp this
    have he : Ev (|ε| = |b.len 0|) := hb.mono fun hb => by rw [hb.2, abs_abs]
    exact ⟨b, hb.mono (fun hb => hb.1), .of_abs_le (he.mono Eq.le), .of_abs_le (he.mono Eq.ge)⟩
  · exact ⟨⟨{0}, fun _ => 1, fun _ => zero_lt_one, fun _ => le_rfl⟩, .of_forall rfl,
      Budget.bound_base.mpr hε, (show 1 ≲[.base] ε from
        .of_abs_le (h'.mono fun h => (abs_one (α := ℝ)).trans_le h))⟩

variable (rules : Rules univ F d d2) (hs : Stage k T s)
include rules hs

omit boxes rules in
private theorem shape1 : Ev (Shape 1 s) :=
  hs.shape.mono fun h => h.of_le (by simp)

omit boxes rules in
private theorem based (hu : Input k T u 1) : Ev (Based univ T s u) := by
  filter_upwards [shape1 hs, hs.time, hu.cd] with _ hs ht hu
  exact .clip hs ht hu

private theorem lip (hu : Input k T u 1) (hu' : Input k T u' 1)
    (hd : u' - u ≲g[Iso (k+2) T] ε) (hε : ε ≲ 1)
    (hv : Input k T v a) (hw : Input k T w δ) :
    d2 s u' v w - d2 s u v w ≲g[Iso k T] a * δ * ε := by
  rcases ev_or.mp (Ev.of_forall (em (ε = 0))) with h | h
  · have he : ε ≲[.base] 0 := .of_abs_le (h.mono fun h => by rw [h])
    have ee : Ev (EqOn u u' T) := by
      filter_upwards [Iso_evValid.zero_iff.mp (hd.trans he)] with i he
      intro t ht
      funext x
      have hv := norm_le_zero_iff.mp (Iso_eval he ht x)
      exact (sub_eq_zero.mp hv).symm
    refine Iso_evValid.zero.iso_congr ?_
    filter_upwards [shape1 hs, hs.time, hu.cd, hu'.cd, ee, hv.cd, hw.cd] with
      i hs ht hu hu' ee hv hw
    intro t ht'
    exact (sub_eq_zero.mpr
      (rules.congr2 hs ht ⟨hu, hu', ee⟩ (.refl hv) (.refl hw) ht').symm).symm
  · obtain ⟨b, hb, h₁, h₂⟩ := edge hε h
    have hd' : u' - u ≲g[Iso (k+2) T] 1 * b.len 0 := by simpa using hd.trans h₁
    have hbox : BoxInput k T b (daisy u u') 1 :=
      ⟨(ev_at_singleton hb).mpr ⟨hu.cd, hu'.cd⟩,
        (Iso_evValid.box_singleton_iff hb).mpr ⟨hu.iso, hd'⟩⟩
    have H := boxes (stage_mix hs (dim_singleton hb)) hs.time
    exact ((Iso_evValid.box_singleton_iff hb).mp
      (H.second hbox (input_const hv) (input_const hw))).2.trans
        ((Budget.Bound.refl _).mul h₂)

/-! ### Taylor estimates -/

omit boxes rules hs in
private theorem slide (g : U → E) (u v : U) (r : ℝ) {g' : E}
    (h : HasDerivAt (fun b : ℝ => g (u + r • v + b • v)) g' 0) :
    HasDerivAt (fun b : ℝ => g (u + b • v)) g' r := by
  rw [← sub_self r] at h
  simpa only [add_assoc, ← add_smul, add_sub_cancel] using h.comp_sub_const r r

omit boxes rules hs in
private theorem slope_id (r : ℝ) (x : E) :
    HasDerivAt (fun b : ℝ => b • x) x r := by
  simpa only [one_smul] using (hasDerivAt_id' r).smul_const x

private theorem tangent (hu : Input k T u 1) (hv : Input k T v ε) (hw : Input k T w a)
    (hε : ε ≲ 1) :
    d s (u+v) w - d s u w - d2 s u v w ≲g[Iso k T] ε^2 * a := by
  let p : Hy (ℝ → Ground E) := fun r => d s (u + r • v) w - r • d2 s u v w
  let p' : Hy (ℝ → Ground E) := fun r => d2 s (u + r • v) v w - d2 s u v w
  simp only [show ∀ x y : ℝ, x^2 * y = x * y * x from fun x y => by rw [sq, mul_right_comm]]
  refine (mean_bound p p' ?_ ?_).congr (.of_forall ?_)
  · filter_upwards [based hs hu, hv.cd, hw.cd] with i hb hv hw
    intro r t ht x
    have hb' := Based.clip hb.shape hb.time (hb.cd.add (hv.smul r))
    exact (slide (fun y => d s y w t x) u v r
      ((rules.atBase hb').line2 hv hw ht x)).sub (slope_id _ _)
  · intro r hr
    have h := hv.smul_one hr
    exact lip boxes rules hs hu (hu.add (h.trans hε)) (by simpa using h.iso) hε hv hw
  · intro
    simp only [p, one_smul, zero_smul, sub_zero, add_zero]
    exact sub_right_comm ..

omit boxes rules hs in
private theorem slope_sq (r : ℝ) (x : E) :
    HasDerivAt (fun b : ℝ => (b^2 / 2) • x) (r • x) r := by
  simpa using ((hasDerivAt_pow 2 r).div_const 2).smul_const x

omit boxes hs in
private theorem secant_slope {T : Set ℝ} {s : Scene} {u w z : U}
    (hb : Based univ T s u) (hw : w.Class 2 T) (hz : z.Class 2 T) :
    Slope T
      (fun r => F s (u+w + r • z) - r • d s u z -
        (r • d2 s u w z + (r^2 / 2) • d2 s u z z))
      (fun r => d s (u + (w + r • z)) z - d s u z - d2 s u (w + r • z) z) := by
  intro r t ht x
  have hb' := Based.clip hb.shape hb.time ((hb.cd.add hw).add (hz.smul r))
  simp only [Pi.sub_apply]
  rw [← add_assoc, (rules.atBase hb).d2_add_left hw (hz.smul r) hz ht,
    Pi.add_apply, (rules.atBase hb).d2_smul_left hz hz r ht]
  exact ((slide (fun y => F s y t x) (u+w) z r
    ((rules.atBase hb').line hz ht x)).sub (slope_id _ _)).sub
      ((slope_id _ _).add (slope_sq _ _))

private theorem secant (hu : Input k T u 1) (hv : Input k T v ε) (hw : Input k T w ε)
    (hd : v - w ≲g[Iso (k+2) T] δ) (hε : ε ≲ 1) :
    F s (u+v) - F s (u+w) - d s u (v-w) -
      (1/2 : ℝ) • d2 s u (v+w) (v-w) ≲g[Iso k T] ε^2 * δ := by
  have hb := based hs hu
  have hz : Input k T (v-w) δ := ⟨(hv.sub hw).cd, hd⟩
  have slope := (hb.and (hw.cd.and hz.cd)).mono fun h => secant_slope rules h.1 h.2.1 h.2.2
  refine (mean_bound _ _ slope ?_).iso_congr ?_
  · intro r hr
    exact tangent boxes rules hs hu (hw.add ((hv.sub hw).smul_one hr)) hz hε
  · filter_upwards [hb, hv.cd, hw.cd] with i hb hv hw
    intro t ht
    simp only [one_smul, zero_smul, sq, mul_zero, zero_div,
      add_zero, sub_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    rw [add_assoc, add_sub_cancel, (rules.atBase hb).d2_add_left hv hw (hv.sub hw) ht,
      (rules.atBase hb).d2_sub_left hv hw (hv.sub hw) ht, Pi.add_apply, Pi.sub_apply]
    module

private theorem point : PointBounds k T s F d d2 := by
  obtain ⟨b, hb⟩ := (eventually_bud .base).exists
  have h := boxes (stage_mix hs (dim_singleton hb.axes)) hs.time
  refine
    { value := fun hu => (h.value (input_const hu)).of_const_box
      first := fun hu hv => (h.first (input_const hu) (input_const hv)).of_const_box
      second := fun hu hv hw =>
        (h.second (input_const hu) (input_const hv) (input_const hw)).of_const_box
      secant := secant boxes rules hs
      tangent := tangent boxes rules hs
      linear := ?_ }
  intro u v ε hu hv he
  have h₁ := secant boxes rules hs hu hv Input.zero (δ := 1)
    (by simpa using (hv.trans he).iso) he
  simp only [add_zero, sub_zero, mul_one, sq] at h₁
  have hq : d2 s u v v ≲g[Iso k T] ε * ε :=
    (h.second (input_const hu) (input_const hv) (input_const hv)).of_const_box
  have h₂ := Iso_evValid.smul (Budget.bound_base.mpr (.const (1/2))) hq
  simp only [one_mul] at h₂
  simpa only [sub_add_cancel, sq] using Iso_evValid.add h₁ h₂

end

theorem estimates_of_box (rules : Rules univ F d d2)
    (boxes : ∀ {k : ℕ} {T : Hy (Set ℝ)} {b : Hy Box} {base : Hy Setup} {s : HC Scene},
      Wiring.Mix .base b k base s → Ev (Wiring.Time base.span T) → BoxBounds k T b s F d d2) :
    Estimates F d d2 where
  box := boxes
  near := near boxes
  point := point boxes rules

end Estimate

section Clip

/-!
## Actual and clipped operators
-/

local notation "X" => Vec ℝ
open Stabilization.Branching.EAlg.Reduced (Param)

open Filter Topology

variable [ClipAPI]

namespace Model

theorem regular_clip (γ : ℕ) : Regular univ (clip γ) :=
  fun _ _ _ => (ClipAPI.C_cd γ).contDiffAt

theorem wave_clip (γ : ℕ) : (wave (clip γ)).Smooth univ where
  regular := regular_clip γ
  cd _ _ _ := (ClipAPI.resid_cd γ).contDiffAt

theorem gauge_clip (γ : ℕ) : (gauge (clip γ)).Smooth univ where
  regular := regular_clip γ
  cd _ _ _ := (ClipAPI.C_cd γ).contDiffAt

private theorem exists_clip {q : G} (h : Reduced.Good q) : ∃ γ, Safe γ q := by
  simpa using (ClipAPI.eventually_safe (K := {q}) isCompact_singleton (by simpa)).exists

theorem regular_actual : Regular {q | Reduced.Good q} orthodox := by
  intro p j hj
  change ContDiffAt ℝ ∞ Reduced.C (p, j)
  obtain ⟨γ, h⟩ := exists_clip (q := j.1) hj
  exact (ClipAPI.C_cd γ).contDiffAt.congr_of_eventuallyEq (ClipAPI.C_eq (z := (p, j)) h).symm

theorem wave_actual : (wave orthodox).Smooth {q | Reduced.Good q} where
  regular := regular_actual
  cd p j hj := by
    change ContDiffAt ℝ ∞ Reduced.form.resid (p, j)
    obtain ⟨γ, h⟩ := exists_clip (q := j.1.1) hj
    exact (ClipAPI.resid_cd γ).contDiffAt.congr_of_eventuallyEq
      (ClipAPI.resid_eq (z := (p, j)) h).symm

theorem gauge_actual : (gauge orthodox).Smooth {q | Reduced.Good q} where
  regular := regular_actual
  cd p j hj := regular_actual p j.1 hj

end Model

theorem wave (γ : ℕ) : Rules univ (clip γ).eval (clip γ).deval (clip γ).d2eval :=
  (Model.wave_clip γ).rules

theorem gauge (γ : ℕ) : Rules univ (clip γ).Cfull (clip γ).dCfull (clip γ).d2Cfull :=
  (Model.gauge_clip γ).rules

theorem wave_est [Wiring.API] (γ : ℕ) :
    Estimates (clip γ).eval (clip γ).deval (clip γ).d2eval :=
  estimates_of_box (wave γ) fun mix ht =>
    Model.box (M := Model.wave (clip γ)) ⟨mix, ht, ClipAPI.C_cd γ⟩ (ClipAPI.resid_cd γ)

theorem gauge_est [Wiring.API] (γ : ℕ) :
    Estimates (clip γ).Cfull (clip γ).dCfull (clip γ).d2Cfull :=
  estimates_of_box (gauge γ) fun mix ht =>
    Model.box (M := Model.gauge (clip γ)) ⟨mix, ht, ClipAPI.C_cd γ⟩ (ClipAPI.C_cd γ)

theorem clip_d2env {γ : ℕ} {s : Scene} {u : U}
    (h : ∀ z ∈ s.setup.sensors, Safe γ (u.uncurry z))
    (v w : U) : (clip γ).d2env s u v w = orthodox.d2env s u v w := by
  have he : s.setup.readC ((clip γ).d2localC s u v w) =
      s.setup.readC (orthodox.d2localC s u v w) := by
    funext n
    refine s.setup.readC_congr fun z hz => ?_
    have hh := ClipAPI.C_eq (z := (s.envBase.uncurry z, u.j1.uncurry z)) (h z hz.2)
    simp only [Doctrine.d2localC, uncurry] at hh ⊢
    rw [hh.fderiv.fderiv_eq]
    rfl
  unfold Doctrine.d2env Doctrine.d2signals
  rw [he]

theorem clip_eq {γ : ℕ} {s : Scene} {u : U}
    (h : ∀ z ∈ s.setup.sensors, Safe γ (u.uncurry z))
    (v w : U) {t x} (hx : Safe γ (u t x)) :
    (clip γ).d2eval s u v w t x = s.d2F u v w t x ∧
    (clip γ).d2Cfull s u v w t x = s.d2C u v w t x := by
  have hc := ClipAPI.matchClip h
  have hF := ClipAPI.resid_eq (z := s.state u t x) hx
  have hC := ClipAPI.C_eq (z := (s.env u t x, u.j1 t x)) hx
  constructor
  · unfold Doctrine.d2eval Doctrine.denv
    rw [hc.state, hc.denv, hc.denv, clip_d2env h, hF.fderiv.fderiv_eq, hF.fderiv_eq]
    rfl
  · unfold Doctrine.d2Cfull Doctrine.denv
    rw [hc.env, hc.denv, hc.denv, clip_d2env h, hC.fderiv.fderiv_eq, hC.fderiv_eq]
    rfl

end Clip

section Path

/-!
## Constraint variation on nonlinear paths

Unlike the estimates we cannot assume a global bound at positive parameter
distance. We use local C² in the parameter-spacetime variables; this is
enough to commute the variation with first derivatives near the base.
The feedback integrals are handled by the same path slope lemma as before.
-/

local notation "X" => Vec ℝ
open Stabilization.Branching.EAlg.Reduced (Param)

open Filter Topology

namespace Joint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "P" => ℝ × V 4

def diff (e : P) (f : P → E) (p : P) : E := fderiv ℝ f p e

def var (f : ℝ → Ground E) (r : ℝ) : Ground E :=
  fun t x => diff (1, 0) (fun p => (f p.1).uncurry p.2) (r, tx t x)

section

variable {f : P → E} {p : P}

theorem diff_cd (h : ContDiffAt ℝ 2 f p) (e : P) :
    ContDiffAt ℝ 1 (diff e f) p :=
  (h.fderiv_right (by decide)).clm_apply contDiffAt_const

theorem diff_eq (h : ContDiffAt ℝ 2 f p) (e e' : P) :
    diff e (diff e' f) p = fderiv ℝ (fderiv ℝ f) p e e' := by
  have hd := ((h.fderiv_right (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  unfold diff
  rw [(hd.clm_apply (hasFDerivAt_const e' p)).fderiv]
  simp

theorem diff_comm (h : ContDiffAt ℝ 2 f p) (e e' : P) :
    diff e (diff e' f) p = diff e' (diff e f) p := by
  rw [diff_eq h, diff_eq h]
  exact h.isSymmSndFDerivAt (by simp) _ _

theorem time (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun a => f (a, p.2)) (diff (1, 0) f p) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2))

theorem space (h : DifferentiableAt ℝ f p) (i : Fin 4) :
    pd i (fun z => f (p.1, z)) p.2 = diff (0, Pi.single i 1) f p := by
  have hp := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have he := (h.hasFDerivAt.comp p.2 hp).fderiv
  exact congrArg (fun g => g (Pi.single i 1)) he

end

def joint (f : ℝ → Ground E) (p : P) : E := (f p.1).uncurry p.2

theorem var_joint (f : ℝ → Ground E) :
    joint (var f) = diff (1, 0) (joint f) := by
  funext p
  simp [joint, var, Ground.uncurry]
  rfl

variable {f : ℝ → Ground E} {p : P}

theorem j_cd {m : ℕ} (h : ContDiffAt ℝ (m+1) (joint f) p) :
    ContDiffAt ℝ m (joint fun a => (f a).j1) p := by
  have he : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (joint f) q := by
    filter_upwards [h.eventually (by rw [← Nat.cast_add_one]; exact_mod_cast
      (show (↑(m+1) : ℕ∞) ≠ ⊤ from WithTop.coe_ne_top))] with q hq
    exact hq.differentiableAt (by simp)
  unfold joint
  simp only [Ground.uncurry_j1, WJ.j1]
  refine (h.of_le (by simp)).prodMk (contDiffAt_pi.mpr fun i => ?_)
  have hd : ContDiffAt ℝ m (diff (0, Pi.single i 1) (joint f)) p :=
    (h.fderiv_right le_rfl).clm_apply contDiffAt_const
  exact hd.congr_of_eventuallyEq (he.mono fun _ hq => space hq i)

theorem slope (h : ContDiffAt ℝ 2 (joint f) p) :
    HasDerivAt (fun a => (f a).uncurry p.2) ((var f p.1).uncurry p.2) p.1 := by
  change HasDerivAt _ (joint (var f) p) p.1
  rw [var_joint]
  exact time (h.differentiableAt (by decide))

theorem j_path {r z} (h : ContDiffAt ℝ 2 (joint f) (r, z)) :
    PathNear (fun a => (f a).j1) (fun a => (var f a).j1) r z := by
  filter_upwards [h.eventually (by decide)] with p h
  have hv : ContDiffAt ℝ 1 (joint (var f)) p := by rw [var_joint]; exact diff_cd h _
  refine ⟨(j_cd (m := 1) h).continuousAt, (j_cd (m := 0) hv).continuousAt, ?_⟩
  simp only [Ground.uncurry_j1, WJ.j1]
  refine (slope h).prodMk (hasDerivAt_pi.mpr fun i => ?_)
  have he : grad (var f p.1).uncurry p.2 i =
      diff (0, Pi.single i 1) (joint (var f)) p :=
    space (hv.differentiableAt one_ne_zero) i
  rw [he, var_joint, diff_comm h]
  refine (time ((diff_cd h _).differentiableAt one_ne_zero)).congr_of_eventuallyEq ?_
  have ht : Tendsto (fun a => (a, p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (h.eventually (by decide))] with a ha
  exact space (ha.differentiableAt (by decide)) i

end Joint

theorem actuator_diff {s : Scene} (hs : Shape 2 s)
    {r : ℝ} {z : V 4} {m : ℝ → Signals ℝ} {m' : Signals ℝ}
    (h : Signals.HasSlope (slabNo s.setup.span (z 0)) m m' r) :
    DifferentiableAt ℝ (fun p : ℝ × V 4 => (s.act (m p.1)).uncurry p.2) (r, z) := by
  obtain ⟨pad, hp, ht⟩ := hs.timed
  simp only [Scene.act_eq_push, uncurry, push]
  refine DifferentiableAt.fun_sum fun i _ => ?_
  let n := slabNo s.setup.span (z 0)
  have hd : DifferentiableAt ℝ (fun a => s.setup.pack (m a) n i) r := by
    unfold Setup.pack Setup.weave weaveTwo
    split_ifs
    · exact (h.x _).differentiableAt
    · exact (h.c _).differentiableAt
    · exact (h.a _).differentiableAt
    · exact h.scale.differentiableAt
  have ha := ((hs.smooth.actuator (k := 1) i).cd.contDiffAt (x := z)).differentiableAt (by decide)
  refine ((hd.comp (f := Prod.fst) (r, z) differentiableAt_fst).smul
    (ha.comp (f := Prod.snd) (r, z) differentiableAt_snd)).congr_of_eventuallyEq ?_
  have hc : Tendsto (fun p => p.2 0) (𝓝 (r, z)) (𝓝 (z 0)) :=
    ((continuous_apply 0).comp continuous_snd).tendsto _
  by_cases hl : n * s.setup.span < z 0
  · filter_upwards [hc.eventually (eventually_slabNo hs.span_pos hl)] with p he
    simp only [he]
    rfl
  · have hh := (sub_nonpos.mpr (le_of_not_gt hl)).trans (half_pos hs.span_pos).le
    have he := (ht.actuator hs.span_pos hp i).eventually_zero hs.span_pos hp hh
    filter_upwards [hc.eventually he] with p he
    simp only [Pi.smul_apply', Function.comp_apply, uncurry, he, Pi.zero_apply, smul_zero]

theorem gauge_path [ClipAPI] {s : Scene} (hs : Shape 2 s)
    {f : ℝ → U} {r : ℝ} {v : U}
    (h : ∀ z, ContDiffAt ℝ 2 (Joint.joint f) (r, z))
    (hg : ∀ z, Reduced.Good ((f r).uncurry z))
    (hv : ∀ z, HasDerivAt (fun a => (f a).uncurry z) (v.uncurry z) r)
    (z : V 4) :
    DifferentiableAt ℝ (fun p : ℝ × V 4 => (s.C (f p.1)).uncurry p.2) (r, z) ∧
    HasDerivAt (fun a => (s.C (f a)).uncurry z) ((s.dC (f r) v).uncurry z) r := by
  have heq : v = Joint.var f r := by
    funext t x
    simpa [Ground.uncurry] using (hv (tx t x)).unique (Joint.slope (h (tx t x)))
  subst v
  have hp : orthodox.PathOK s (s.probe (slabNo s.setup.span (z 0))) f (Joint.var f) r :=
    ⟨fun y _ => Joint.j_path (h y),
     fun y _ => (Model.regular_actual _ ((f r).j1.uncurry y) (hg y)).of_le (by decide)⟩
  have hs1 := (hs.of_le (j := 1) (by decide)).smooth
  let P (a : ℝ) (y : V 4) := ((s.env (f a)).uncurry y, (f a).j1.uncurry y)
  have hc : DifferentiableAt ℝ orthodox.C (P r z) :=
    (Model.regular_actual _ ((f r).j1.uncurry z) (hg z)).differentiableAt (by decide)
  constructor
  · have hb := ((hs.smooth.envBase (k := 1)).cd.contDiffAt (x := z)).differentiableAt (by decide)
    have ha := actuator_diff (z := z) hs (hp.signals hs1)
    have hj := (Joint.j_cd (m := 1) (h z)).differentiableAt (by decide)
    have hd : DifferentiableAt ℝ (fun p : ℝ × V 4 => P p.1 p.2) (r, z) :=
      ((hb.comp (f := Prod.snd) (r, z) differentiableAt_snd).add ha).prodMk hj
    exact hc.comp (f := fun p : ℝ × V 4 => P p.1 p.2) (r, z) hd
  · have hd : HasDerivAt (fun a => P a z)
        ((orthodox.denv s (f r) (Joint.var f r)).uncurry z,
          (Joint.var f r).j1.uncurry z) r :=
      (hp.env hs1 (sp z)).prodMk (mem_of_mem_nhds (Joint.j_path (h z))).2.2
    exact hc.hasFDerivAt.comp_hasDerivAt _ hd

end Path

section Low

/-! ## Low-order continuity of the gauge -/

open Stabilization.Branching.Ha.Wiring

variable [ClipAPI] [Wiring.API] {k : ℕ} {T : Hy (Set ℝ)}

public theorem gauge_box_low {base : Hy Setup} {b : Hy Box} {s : HC Scene}
    (mix : Mix .base b k base s) (ht : Ev (Time base.span T)) {u : HC U}
    (h : Ev (b.At (u.Class 1 T))) (hu : u ≲g[(Iso (k+1) T).box b] 1) (γ : ℕ) :
    (clip γ).Cfull s u ≲g[(Iso k T).box b] 1 := by
  have hj := hu.box_iso_j1 h (ht.mono fun h => h.len)
  have touch : Touch .base b {z | z 0 ∈ T} u 1 :=
    ⟨h.mono (fun h _ hi z hz => (h hi).at hz), fun _ hz => box_value hj hz⟩
  have smooth := ClipAPI.C_cd γ
  have ready := CReady.of_smooth smooth Cover.full mix.envBase_safe touch.j1.safeValues
  exact BoxSize.comp ((mix.env ready touch ht).box_iso_prod hj) mix.dim smooth

public theorem gauge_est_low {s s' : Hy Scene} (hs : NearStage k T s s')
    {u u' : Hy U} (h : Ev (u.Class 1 T)) (h' : Ev (u'.Class 1 T))
    (hu : u ≲g[Iso (k+1) T] 1) (hd : u' - u ≺₀g[Iso (k+1) T] 1) (γ : ℕ) :
    (clip γ).Cfull s' u' - (clip γ).Cfull s u ≺₀g[Iso k T] 1 := by
  obtain ⟨b, ⟨hb, mix⟩, hv⟩ := (((eventually_bud .base).and (stage_vine hs)).and
    (Iso_evValid.vine_daisy hu hd)).exists
  exact (gauge_box_low mix hs.base.time (u := daisy u u')
    ((ev_at_singleton hb.axes).mpr ⟨h, h'⟩)
    hv γ).sub_bud Iso_evValid hb

end Low

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Taylor
