module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiListen
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspAlign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.TwistAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiResidue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoom
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamMotion
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Rerecord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Listen

open scoped Names

open_stabilization_methods

/-!
# Formal render operator

Hg6.3 through the comparison between a seam-kernel candidate and
the formal render operator. Neither a differentiability assertion nor
a rank count here. See `Stab.Phi.Listen` for the statements.

* `SlotUniqueness`: the periodic uniqueness clause (we actually prove
  uniqueness at any unit twist).
* `ColumnAPI`: tape columns and the related affine rule.
* `ListenAPI`: field columns (together with the tape columns giving
  the formal render derivative).

First, solve the normalized twisted slot equations, including the
rate variation at twist one. Use uniqueness in the frame system
and in casting the remaining slots; this also gives existence by
invertibility of a finite-dimensional seam system. Then, to build
the columns, we want

  P response = (P - F') field, with cusp prescribed.

We use reset (`push`) for P; the right hand side is represented
by `echo` on the chamber. Apply the general lift solver after the
crucial high residual estimate on the cusp variation.
As in Hg6.3, this is done even at twist one, without continuing
a nonlinear solution.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Set Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Branching.Cusp SmoothBranching.Cusp
open scoped ENat ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast
sb_fix_matrix

variable {θ : Turf}
local notation "Film" => Ground (Ten ℝ)

-- Instance paths for the larger linear maps

attribute [local instance 1003] AddCommGroup.toAddCommMonoid
@[reducible] local instance (priority := 1004) : AddCommGroup Film := inferInstance
@[reducible] local instance (priority := 1004) : Module ℝ Film := inferInstance

/-! ## Slots -/

section Slots

def rateL : Input θ →ₗ[ℝ] Rates := ⟨⟨Input.r, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def frameL : Input θ →ₗ[ℝ] (ℝ → Slot θ.a) := ⟨⟨Input.frame, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def waveL : Input θ →ₗ[ℝ] (ℝ → WaveSlots θ) := ⟨⟨Input.wave, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def normL : Input θ →ₗ[ℝ] Rates where
  toFun i := (i.frame 0).norms
  map_add' _ _ := Slot.lin_norms.map_add _ _
  map_smul' _ _ := Slot.lin_norms.map_smul _ _

open Classical in
def clamp (z : ℂ) : Input θ →ₗ[ℝ] Rates := if z = 1 then normL else rateL

theorem ext {i j : Input θ} (r : i.r = j.r) (s : i.s = j.s) (u : i.u = j.u) (q : i.q = j.q) :
    i = j := Prod.ext r (Prod.ext s (Prod.ext u q))

variable [Engine] {τ : Take θ} {z : ℂ}

/-- Normalized twisted solution for a field v. Does not require
any wave equation or gauge bounds on v. -/
structure Harmony (τ : Take θ) (z : ℂ) (v : Cx Film) (i : Cx (Input θ)) : Prop where
  s (w) : (i w).s = 0
  u (w) : (i w).u = v w
  twist : Input.Twist τ.P z i
  clamp (w) : clamp z (i w) = 0
  law (w) : τ.tip.DLaw (i w) univ

theorem dsub {i j : Input θ} (h : τ.tip.DLaw i univ) (g : τ.tip.DLaw j univ) :
    τ.tip.DLaw (i - j) univ := by
  intro t ht
  rw [map_sub]
  exact (h t ht).sub (g t ht)

/-! ## Vanishing of the normalized homogeneous kernel -/

variable {i j : Cx (Input θ)} {v : Cx Film}

theorem Harmony.sub (a : Harmony τ z v i) (b : Harmony τ z v j) :
    Harmony τ z 0 (i - j) where
  s w := sub_eq_zero.mpr ((a.s w).trans (b.s w).symm)
  u w := sub_eq_zero.mpr ((a.u w).trans (b.u w).symm)
  twist w := congrArg₂ (· - ·) (a.twist w) (b.twist w)
  clamp w := by rw [Cx.sub_apply, map_sub, a.clamp, b.clamp, sub_self]
  law w := dsub (a.law w) (b.law w)

section

variable (h : τ.Live ⊤)
include h

theorem zero_response [ReadingAPI] : Response τ.P τ.I τ.rates τ.frame 0 0 0 := by
  have hd := frame_variation (r := fun _ => τ.rates) (g := fun _ => τ.I)
    (s := fun _ => τ.frame) (y := 0) (k := 0) (.of_forall fun _ => h.aligned)
    (fun _ => ((h.aligned.facts.cd.of_le (by decide)).comp contDiff_snd).contDiffAt)
    (fun t => ((h.aligned.good t).cd.of_le (Nat.cast_le.mpr (Nat.le_succ (θ.a + 1)))).comp (f := Prod.snd)
        ((0 : ℝ), (τ.frame t).pt t) contDiffAt_snd)
    (fun _ => .of_forall fun _ => hasDerivAt_const ..)
    (hasDerivAt_const ..)
  simpa only [deriv_const] using! hd

variable [LocatorAPI] [ReadingAPI] [TwistAPI]

theorem frame_zero (hz : ‖z‖ = 1) (a : Harmony τ z 0 i) (w : ℂ) :
    (i w).r = 0 ∧ (i w).frame = 0 := by
  have hd w t : HasDerivAt (i w).frame
      (lin τ.I τ.rates t (τ.frame t) 0 (i w).r ((i w).frame t)) t := by
    have hu : (i w).u = 0 := a.u w
    have hc : (i w).Class (buffer θ) univ := ⟨by rw [a.s]; exact .zero, by rw [hu]; exact .zero⟩
    have dm : τ.tip.dmet (i w) = 0 := by
      funext x; rw [Input.dmet, hu]; exact map_zero _
    rw [← dm]
    exact (a.law w).dframed h.reg.baseReg hc h.valid t trivial
  have hp w : (i w).frame τ.P = (i (w * z)).frame 0 := by
    rw [← a.twist]
    change _ = (i w).frame (0 + τ.P)
    rw [zero_add]
  by_cases he : z = 1
  · subst z
    have hw := hp w
    rw [mul_one] at hw
    refine ⟨(zero_response h).rate_unique hw (hd w),
      (zero_response h).unique hw (hd w) ?_⟩
    have hn := a.clamp w
    rw [clamp, ite_eq_left rfl] at hn
    exact hn.trans (normL.map_zero).symm
  · have hr y : (i y).r = 0 := by
      have hy := a.clamp y
      rw [clamp, ite_eq_right he] at hy
      exact hy
    have hf : Cx.map frameL i = 0 := by
      by_contra hn
      obtain ⟨_, hc⟩ := twist_ker h.aligned hn hp (fun y t => by
        have := hd y t
        rw [hr y] at this
        exact this)
      exact unit_nonresonant hz he _ hc
    exact ⟨hr w, DFunLike.congr_fun hf w⟩

variable [CastAPI]

theorem vanish (hz : ‖z‖ = 1) (a : Harmony τ z 0 i) : i = 0 := by
  have he w : (i w).setWave 0 = 0 := by
    obtain ⟨hr, hf⟩ := frame_zero h hz a w
    exact ext hr (a.s w) (a.u w) (funext fun t => Prod.ext (congrFun hf t) rfl)
  have hd : τ.tip.DLamp 0 univ := ⟨.zero, fun _ _ => contDiffAt_const,
    Input.DLaw.zero.dframed h.reg.baseReg .zero h.valid⟩
  have hm : Real.exp (-τ.tip.margin * τ.P) ≤ ‖z‖ := by
    have hr : 0 < τ.tip.r.κ := h.aligned.valid.κ_pos
    have : 0 < θ.α := by upar at h.valid.tower
    have hx : 0 ≤ τ.tip.margin := by unfold Input.margin; positivity
    rw [hz, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg hx h.pos.le
  have hw : Cx.map waveL i = 0 := by
    refine (CastAPI.ccast h.valid (Rerecord.prepared h) h.law hm (v := 0)
      (fun _ => hd) (fun _ => rfl)).unique ?_ ⟨fun _ _ => rfl, fun _ => Input.DLaw.zero⟩
    refine ⟨fun w t => congrArg (fun j => j.wave t) (a.twist w), fun w => ?_⟩
    change τ.tip.DLaw ((0 : Input θ).setWave (i w).wave) univ
    rw [← he w]
    exact a.law w
  refine Cx.ext fun w => ?_
  have hw' : (i w).wave = 0 := DFunLike.congr_fun hw w
  exact (congrArg (i w).setWave hw').trans (he w)

theorem unique (hz : ‖z‖ = 1) (a : Harmony τ z v i) (b : Harmony τ z v j) : i = j :=
  sub_eq_zero.mp (vanish h hz (a.sub b))

theorem trivial_real (i : Input θ) (hs : i.s = 0) (hu : i.u = 0)
    (hp : i.shift τ.P = i) (hn : normL i = 0) (hl : τ.tip.DLaw i univ) :
    i = 0 := by
  have hc : Harmony τ 1 0 (Cx.single i) := by
    refine ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
    · rw [Cx.single_apply]
      exact show w.re • i.s = 0 by rw [hs, smul_zero]
    · rw [Cx.single_apply]
      exact show w.re • i.u = 0 by rw [hu, smul_zero]
    · rw [mul_one, Cx.single_apply]
      exact congrArg (w.re • ·) hp
    · rw [Cx.single_apply, clamp, ite_eq_left rfl, map_smul, hn, smul_zero]
    · rw [Cx.single_apply]
      exact hl.smul _
  rw [← Cx.single_re i, vanish h (by simp) hc]
  rfl

omit h in
public theorem slot_uniqueness : SlotUniqueness where
  periodic {θ τ s t} h _ _ _ _ hl hl' hp hp' hu hn := by
    have he : s.tip = t.tip :=
      sub_eq_zero.mp (trivial_real h (s.tip - t.tip)
        (sub_eq_zero.mpr rfl) (sub_eq_zero.mpr hu)
        (congrArg₂ (· - ·) hp.shift_eq hp'.shift_eq)
        (by rw [map_sub]; exact sub_eq_zero.mpr hn)
        (dsub hl hl'))
    exact ⟨congrArg Input.r he, congrArg Input.q he⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Listen.slot_uniqueness

/-! ## The slot initial value problem -/

abbrev Start (θ : Turf) := Rates × Slots θ

def key : Input θ →ₗ[ℝ] Film × Start θ where
  toFun i := (i.u, i.r, i.q 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def runs (τ : Take θ) : Submodule ℝ (Input θ) where
  carrier := {i | i.s = 0 ∧ τ.tip.DLaw i univ}
  zero_mem' := ⟨rfl, .zero⟩
  add_mem' h g := ⟨(congrArg₂ (· + ·) h.1 g.1).trans (add_zero _), h.2.add g.2⟩
  smul_mem' c _ h := ⟨(congrArg (c • ·) h.1).trans (smul_zero _), h.2.smul c⟩

def start (τ : Take θ) : Film × Start θ →ₗ[ℝ] Input θ :=
  Green.factorOn (· ∈ runs τ) key .id

section
variable (h : τ.Live ⊤)
include h

theorem dep : τ.tip.Class (depth θ + 1) univ := by
  apply h.reg.base.of_le
  unfold depth buffer N
  upar at h.valid.tower

variable [FlowAPI]

theorem restore (i : Input θ) (hs : i.s = 0) (hl : τ.tip.DLaw i univ) :
    start τ (i.u, i.r, i.q 0) = i := by
  refine Green.factorOn_apply (runs τ) key .id ?_ (x := i) ⟨hs, hl⟩
  rintro j ⟨hs, hl⟩ hj
  have hu : j.u = 0 := congrArg Prod.fst hj
  have hr : j.r = 0 := congrArg Prod.fst (congrArg Prod.snd hj)
  have hq : j.q 0 = 0 := congrArg Prod.snd (congrArg Prod.snd hj)
  have hz : j.setQ 0 = 0 := ext hr hs hu rfl
  refine ext hr hs hu (funext fun t => ?_)
  exact FlowAPI.linear_unique h.valid .univ h.reg.toFine (dep h)
    (h.slots.of_le (Nat.zero_le _)) (mem_univ (0 : ℝ)) (v := j) hl
    (g := 0) (f := j.q) (by rw [hz]; exact .zero) hq (mem_univ t)

end

structure Ran (τ : Take θ) (v : Film) (x : Start θ) (i : Input θ) : Prop where
  s : i.s = 0
  u : i.u = v
  r : i.r = x.1
  q : i.q 0 = x.2
  law : τ.tip.DLaw i univ

theorem ran [FlowAPI] (h : τ.Live ⊤) {v : Film} (hv : v.Class (depth θ) univ)
    (x : Start θ) : Ran τ v x (start τ (v, x)) := by
  let j : Input θ := (x.1, 0, v, 0)
  obtain ⟨q, hq, hl, _⟩ := FlowAPI.linear h.valid .univ (k := 0) h.reg.toFine
    (by simpa using dep h) (h.slots.of_le (Nat.zero_le _))
    (v := j) (by rw [zero_add]; exact ⟨.zero, hv⟩)
    (mem_univ (0 : ℝ)) x.2
  have he : start τ (v, x.1, q 0) = j.setQ q := restore h (j.setQ q) rfl hl
  rw [hq, Prod.mk.eta] at he
  rw [he]
  exact ⟨rfl, rfl, rfl, hq, hl⟩

def cstart (τ : Take θ) : Cx Film × Cx (Start θ) →ₗ[ℂ] Cx (Input θ) where
  toFun x := Cx.ofLinear ((start τ).comp (x.1.toLinear.prod x.2.toLinear))
  map_add' x y := Cx.ext fun w => (start τ).map_add (x.1 w, x.2 w) (y.1 w, y.2 w)
  map_smul' _ _ := rfl

/-! ## Solving at a unit twist

Always use the four rate unknowns also in the nonperiodic case, with
the normalization clamp then just setting these rates to zero.
-/

def read (z : ℂ) (P : ℝ) : Input θ →ₗ[ℝ] Start θ :=
  (clamp z).prod ⟨⟨fun i => i.q P, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def seam (τ : Take θ) (z : ℂ) : Cx (Input θ) →ₗ[ℂ] Cx (Start θ) :=
  Cx.map (read z τ.P) - z • Cx.map ((0 : Input θ →ₗ[ℝ] Rates).prod
    ⟨⟨fun i => i.q 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩)

omit [Engine] in
theorem seam_apply (i : Cx (Input θ)) (w : ℂ) :
    seam τ z i w = (clamp z (i w), (i w).q τ.P - (i (w * z)).q 0) :=
  Prod.ext (sub_zero _) rfl

def defect (τ : Take θ) (z : ℂ) : Cx Film × Cx (Start θ) →ₗ[ℂ] Cx (Start θ) :=
  (seam τ z).comp (cstart τ)

def closeMap (τ : Take θ) (z : ℂ) : Cx (Start θ) →ₗ[ℂ] Cx (Start θ) :=
  Classical.epsilon fun A => ∀ x, defect τ z (0, A x) = x

def tune (τ : Take θ) (z : ℂ) : Cx Film →ₗ[ℂ] Cx (Start θ) :=
  (closeMap τ z).comp (- (defect τ z).comp (LinearMap.inl ..))

def slots (τ : Take θ) (z : ℂ) : Cx Film →ₗ[ℂ] Cx (Input θ) :=
  (cstart τ).comp (LinearMap.id.prod (tune τ z))

section
variable [LocatorAPI] [FlowAPI] (h : τ.Live ⊤)
include h

omit [FlowAPI] in
theorem translate {i : Input θ} (hl : τ.tip.DLaw i univ) (hi : i.Class (depth θ) univ) :
    τ.tip.DLaw (i.shift τ.P) univ := by
  intro t _
  have he := τ.tip.dfield_shift i τ.P t ((hi.s.at trivial).prodMk (hi.u.at trivial))
  rw [h.periodic.shift_eq] at he
  rw [he]
  exact (hl _ trivial).comp_add_const _ _

-- A zero seam defect gives a fully twisted solution: uniqueness
-- for the IVP identifies the shift with multiplication by z.

theorem fit {x : Cx (Start θ)}
    (hv : ∀ w, (v w).Class (depth θ) univ)
    (ht : v.Twist τ.P z)
    (hi : ∀ w, Ran τ (v w) (x w) (i w))
    (hd : seam τ z i = 0) :
    Harmony τ z v i := by
  have he w := DFunLike.congr_fun hd w
  simp only [seam_apply, Cx.zero_apply] at he
  have hc w : clamp z (i w) = 0 := congrArg Prod.fst (he w)
  refine ⟨fun w => (hi w).s, fun w => (hi w).u, fun w => ?_, hc, fun w => (hi w).law⟩
  have ha : (i w).Class (depth θ) univ := ⟨by rw [(hi w).s]; exact .zero, by rw [(hi w).u]; exact hv w⟩
  have hs : ((i w).shift τ.P).s = 0 := funext fun _ => congrFun (hi w).s _
  refine (restore h _ hs (translate h (hi w).law ha)).symm.trans ?_
  refine Eq.trans ?_ (restore h _ (hi (w * z)).s (hi (w * z)).law)
  apply congrArg (start τ)
  refine Prod.ext (funext fun t => ?_) (Prod.ext ?_ ?_)
  · change (i w).u _ = _
    rw [(hi w).u, (hi (w * z)).u]
    exact ht w t
  · change (i w).r = (i (w * z)).r
    by_cases hz : z = 1
    · rw [hz, mul_one]
    · simp only [clamp, ite_eq_right hz] at hc
      exact (hc w).trans (hc _).symm
  · change (i w).q (0 + τ.P) = _
    rw [zero_add]
    exact sub_eq_zero.mp (congrArg Prod.snd (he w))

omit [LocatorAPI] in
theorem ran_c (hv : ∀ w, (v w).Class (depth θ) univ) (x : Cx (Start θ)) (w) :
    Ran τ (v w) (x w) (cstart τ (v, x) w) :=
  ran h (hv w) (x w)

variable [ReadingAPI] [TwistAPI] [CastAPI] (hz : ‖z‖ = 1)
include hz

theorem no_ker (x : Cx (Start θ)) (hd : defect τ z (0, x) = 0) : x = 0 := by
  have hc (w) : ((0 : Cx Film) w).Class (depth θ) univ := .zero
  have hr := ran_c h hc x
  have hi := vanish h hz (fit h hc (fun _ _ => rfl) hr hd)
  refine Cx.ext fun w => Prod.ext ((hr w).r.symm.trans ?_) ((hr w).q.symm.trans ?_)
  all_goals rw [hi]; rfl

theorem closes (x) : defect τ z (0, closeMap τ z x) = x := by
  let L := (defect τ z).comp (LinearMap.inr ..)
  have hL : Function.Injective L := (injective_iff_map_eq_zero _).mpr (no_ker h hz)
  let E := LinearEquiv.ofBijective L ⟨hL, LinearMap.injective_iff_surjective.mp hL⟩
  exact (Classical.epsilon_spec
    (show ∃ A : Cx (Start θ) →ₗ[ℂ] Cx (Start θ), ∀ x, defect τ z (0, A x) = x
      from ⟨E.symm.toLinearMap, E.apply_symm_apply⟩)) x

theorem harmony (hv : ∀ w, (v w).Class (depth θ) univ) (ht : v.Twist τ.P z) :
    Harmony τ z v (slots τ z v) := by
  refine fit h hv ht (ran_c h hv (tune τ z v)) ?_
  change defect τ z (v, tune τ z v) = 0
  have hu : defect τ z (0, tune τ z v) = -defect τ z (v, 0) := closes h hz _
  rw [show (v, tune τ z v) = (v, 0) + (0, tune τ z v) from
    Prod.ext (add_zero _).symm (zero_add _).symm, map_add, hu, add_neg_cancel]

end

end Slots

open Branching.Ground SmoothBranching.Ground SmoothBranching.Gauge Phi
/-! ## Slot estimates

Fixed base τ and twist z; inputs themselves can be hyperreal, for
the uniform estimate in `Listens`. Solve for slots

* on the fundamental interval (real IVP);
* with the right seed so that the solution twists (complex, finite
  dimensional);
* then also globally, moving the argument a period at a time in the
  zeroth-order bound and bootstrapping.
-/

section Loads

variable [Engine] {τ : Take θ} {z : ℂ} (h : τ.Live ⊤)
local notation "B" => Box.unit ∅

include h

theorem stock : Sized .base B univ (1 + buffer θ) 1 τ.tip 1 := by
  have hu := Iso_valid.bound_const (Rerecord.u_iso h)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (ofNorm_valid.bound_const ⟨_, le_rfl⟩).const_box ofNorm_valid.evValid B
  · exact (Iso_valid.bound_const (Rerecord.s_iso h le_top)).const_box Iso_evValid B
  · exact (hu.iso_of_le (by unfold buffer N Turf.xt; upar at h.valid.tower)).const_box Iso_evValid B
  · obtain ⟨r, hr⟩ := Rerecord.q_mem h
    have hv := (ofNorm_valid (E := Slots θ)).cube (k := 1) (s := univ (α := ℝ))
    exact (hv.bound_const ⟨r, cube_of_le hr (by unfold Turf.xt; upar at h.valid.tower)⟩).const_box hv.evValid B

variable [RegAPI] {v : Hy Film} {r : Hy ℝ}

theorem pitch (hv : v ≲g[Low θ θ.xlo univ] r) :
    v ≲g[Iso (1 + buffer θ) univ] r := by
  refine (hv.ws_of_le ?_ ?_).ws_rg.rg_iso
  all_goals simp only [buffer, N, Turf.xt, Turf.xlo]; upar at h.valid.tower

theorem timbre (hv : v ≲g[Low θ θ.xlo univ] r) :
    Ev (v.Class (buffer θ) univ) := by
  have hi := pitch h hv
  rw [add_comm] at hi
  filter_upwards [hi.mem] with _ ⟨_, hi⟩
  exact Iso_class hi isOpen_univ

omit [RegAPI] [Engine] h in
theorem short : depth θ ≤ buffer θ := by
  unfold depth buffer
  omega

variable {i : Hy (Input θ)} {y : Hy (Start θ)}

structure Playing (τ : Take θ) (i : Hy (Input θ)) (r : Hy ℝ) : Prop where
  regular : Ev (i.Class (buffer θ) univ)
  load : Load .base B univ (1 + buffer θ) i r
  law : Ev (τ.tip.DLaw i univ)
  seed : i.q 0 ≲g[ofNorm] r

variable [FlowAPI]

theorem playing (hv : v ≲g[Low θ θ.xlo univ] r) (hy : y ≲g[ofNorm] r) :
    Playing τ (start τ (v, y)) r := by
  have hr : Ev (Ran τ v y (start τ (v, y))) :=
    (timbre h hv).mono fun a => ran h (a.of_le short) y
  refine ⟨?_, ⟨?_, ?_, ?_⟩, hr.mono (fun a => a.law), ?_⟩
  · filter_upwards [hr, timbre h hv] with _ a b
    exact ⟨by rw [a.s]; exact .zero, by rw [a.u]; exact b⟩
  · apply GBound.const_box _ ofNorm_valid.evValid
    refine hy.map ?_
    filter_upwards [hr] with _ a
    intro c hc
    rw [a.r]; exact (le_max_left ..).trans hc
  · exact (Iso_evValid.zero.congr (hr.mono fun a => a.s.symm)).const_box Iso_evValid B
  · exact ((pitch h hv).congr (hr.mono fun a => a.u.symm)).const_box Iso_evValid B
  · refine hy.map ?_
    filter_upwards [hr] with _ a
    intro c hc
    rw [a.q]; exact (le_max_right ..).trans hc

section
omit [RegAPI] [FlowAPI]

theorem Playing.local_cube [SolveBoxAPI] (a : Playing τ i r) :
    i.q ≲g[ofNorm.cube 2 (Icc 0 τ.P)] r := by
  have hs := subset_univ (Icc 0 τ.P)
  refine (SolveBoxAPI.linear h.valid (.of_forall (by simp [Box.dim])) (.Icc h.pos)
    isCompact_Icc ((Rerecord.sleeve h B).mono hs).focused ?_ ((stock h).mono hs) ?_ ?_
    (a.load.mono hs) ?_ (s := 0) (.of_forall (left_mem_Icc.mpr h.pos.le))
    (a.seed.const_box ofNorm_valid.evValid B)).of_const_box
  · exact .of_forall fun _ => h.reg.base.mono hs
  · exact .of_forall fun _ t _ => (h.slots t trivial).continuousAt.continuousWithinAt
  · exact a.regular.mono fun b _ _ => b.mono hs
  · exact a.law.mono fun b _ _ => b.mono hs

theorem Playing.boot [FieldBoxAPI] (a : Playing τ i r)
    (hq : i.q ≲g[ofNorm.cube 0 univ] r) :
    i.q ≲g[ofNorm.cube 2 univ] r := by
  refine (FieldBoxAPI.dboot h.valid (.of_forall (by simp [Box.dim])) .univ
    (Rerecord.sleeve h B).focused (.of_forall fun _ => h.reg.base) (stock h)
    (a.regular.mono fun b _ _ => b)
    ⟨a.load, hq.const_box (ofNorm_valid.cube _ _).evValid B⟩ ?_ ?_).of_const_box
  · exact a.law.mono fun b _ _ t ht => (b t ht).differentiableAt
  · refine ((ofNorm_valid.cube _ _).evValid.box B).zero.box_congr ?_
    exact a.law.mono fun b _ _ => funext fun t => (sub_eq_zero.mpr (b t trivial).deriv).symm

omit [Engine] h

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {x : Hy (Cx E)} {p : Gauge E}

theorem probe (hx : x ≲g[p.cx] r) (w : ℂ) :
    x w ≲g[p] r :=
  hx.map_constant ‖w‖ (.of_forall fun hx => (mul_comm _ ‖w‖) ▸ cx_apply hx w)

-- Combine bounds for the two real components to estimate the whole.

theorem stereo (hp : p.Valid) (hx : ∀ w : ℂ, x w ≲g[p] r) :
    x ≲g[p.cx] r := by
  obtain ⟨a, ha, ha'⟩ := hx 1
  obtain ⟨b, hb, hb'⟩ := hx (-Complex.I)
  refine ⟨a + b, ?_, ?_⟩
  · filter_upwards [ha, hb] with _ ua ub
    rw [← Cx.pair_self x]
    exact hp.cx_pair ua ub
  · exact ha'.add hb'

end

end

omit h [RegAPI] [Engine] [FlowAPI] in
theorem stereo_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : Hy (Cx E)}
    (L : Cx E →ₗ[ℝ] E) (hx : x ≲g[ofNorm.cx] r) :
    L x ≲g[ofNorm] r := by
  let G := (L.comp Cx.pairEquiv.symm.toLinearMap).toContinuousLinearMap
  refine hx.map_constant ‖G‖ (.of_forall fun hs => ?_)
  rw [← Cx.pairEquiv.symm_apply_apply x]
  exact G.le_of_opNorm_le_of_le le_rfl (max_le (ofNorm_valid.cx_re hs) (ofNorm_valid.cx_im hs))

variable [SolveBoxAPI] {x : Hy (Cx Film)}

-- With seed zero, how badly do the slots miss at the seam?

theorem defect_price (hx : x ≲g[testGauge θ] r) (z : ℂ) :
    defect τ z (x, 0) ≲g[ofNorm.cx] r := by
  let i : Hy (Cx (Input θ)) := cstart τ (x, 0)
  have hr w : Ev (Ran τ (x w) 0 (i w)) :=
    (timbre h (probe hx w)).mono fun a => ran h (a.of_le short) 0
  refine stereo ofNorm_valid (fun w => ?_)
  have hp : Playing τ (i w) r := playing h (probe hx w) ofNorm_valid.evValid.zero
  refine (hp.local_cube h).map ?_
  filter_upwards [hr w, hr (w * z)] with _ hw hv
  intro c hc
  have hi : clamp z (i w) = 0 := by
    unfold clamp
    split
    · change ((i w).q 0).1.norms = 0
      rw [hw.q]
      exact Slot.lin_norms.map_zero
    · exact hw.r
  have hv' : (i (w * z)).q 0 = 0 := hv.q
  change ‖seam τ z i w‖ ≤ c
  rw [seam_apply, hi, hv', sub_zero]
  exact max_le (by simpa using (ofNorm_valid.cube _ _).nonneg hc)
    (cube_apply hc (right_mem_Icc.mpr h.pos.le))

theorem plays (hx : x ≲g[testGauge θ] r) (z w : ℂ) :
    Playing τ (slots τ z x w) r := by
  have hy : tune τ z x w ≲g[ofNorm] r :=
    stereo_map ((Cx.probe w).comp ((closeMap τ z).restrictScalars ℝ))
      (ofNorm_valid.cx.evValid.neg (defect_price h hx z))
  exact playing h (probe hx w) hy

variable [FieldBoxAPI]

theorem playback (hx : x ≲g[testGauge θ] r) (hz : ‖z‖ = 1)
    (ht : Ev (Input.Twist τ.P z (slots τ z x))) (w : ℂ) :
    (slots τ z x w).q ≲g[ofNorm.cube 2 univ] r := by
  let F : Hy (Cx (ℝ → Slots θ)) :=
    Cx.map (⟨⟨Input.q, fun _ _ => rfl⟩, fun _ _ => rfl⟩) (slots τ z x)
  have hc : F ≲g[(ofNorm.cube 2 (Icc 0 τ.P)).cx] r :=
    stereo (ofNorm_valid.cube _ _) (fun y => (plays h hx z y).local_cube h)
  refine (plays h hx z w).boot h (hc.map_constant ‖w‖ ?_)
  filter_upwards [ht] with _ ht
  intro c hc
  let good (t : ℝ) := ∀ y : ℂ, ‖F y t‖ ≤ c * ‖y‖
  have hp : Function.Periodic good τ.P := by
    intro t
    have hs y : F y (t + τ.P) = F (y * z) t := congrArg (fun i => i.q t) (ht y)
    apply propext
    constructor
    · intro hg y
      have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
      simpa only [hs, div_mul_cancel₀ _ hne, norm_div, hz, div_one] using hg (y/z)
    · intro hg y
      rw [hs]
      simpa only [norm_mul, hz, mul_one] using hg (y * z)
  have hr := hp.image_Icc h.pos 0
  rw [zero_add] at hr
  rw [cube_zero_iff, mul_comm]
  refine ⟨mul_nonneg hc.1 (norm_nonneg _), fun t _ => ?_⟩
  obtain ⟨s, hs, hst⟩ := hr.superset (mem_range_self (f := good) t)
  have : good t := hst ▸ (show good s from fun y => cube_apply (cx_apply hc y) hs)
  exact this w

end Loads

/-! ## Lifting a force with a prescribed cusp

`receive` is a common receiver: whenever there is a sufficiently
regular lift for (force, cusp) this operator gives it. Uses only a
weak form of landing (a weaker level for w-S suffices). The graph
construction saves repeated linearity and uniqueness arguments.
-/

section Relay

variable [Engine] {p : Props} {τ : Take θ}

structure Received (p : Props) (τ : Take θ) (f S w : Film) : Prop where
  smooth : w.Class 1 univ
  canon : Canon w
  low : (Low θ θ.xlo univ).mem w
  clean : (Wave ((θ.S : ℝ) + 50) univ).mem (w - S)
  fit (t : ℝ) : EqOn (τ.push p w t) (f t) Ha.ki

def graph (p : Props) (τ : Take θ) : Submodule ℝ ((Film × Film) × Film) where
  carrier := {x | Received p τ x.1.1 x.1.2 x.2}
  zero_mem' := by
    change Received p τ 0 0 0
    refine ⟨.zero, ⟨fun _ _ => .zero, ?_⟩, WS_valid.zero_mem,
      by rw [sub_self]; exact Wave_valid.zero_mem, by simp [EqOn]⟩
    intro t _
    have : (0 : Film).dt t = 0 := by ext x; simp [dt]
    rw [this]; exact ⟨Ha.Shop.fits_zero, Ha.Shop.fits_zero⟩
  add_mem' := by
    rintro ⟨⟨f, S⟩, w⟩ ⟨⟨f', S'⟩, w'⟩ ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩
    change Received p τ (f + f') (S + S') (w + w')
    refine ⟨a.add a', ⟨fun t ht => (b.1 t ht).add (b'.1 t ht), ?_⟩, WS_valid.add_mem c c', ?_, ?_⟩
    · intro t ht
      rw [a.dt_add a' ht]
      exact ⟨(b.2 t ht).1.add (b'.2 t ht).1, (b.2 t ht).2.add (b'.2 t ht).2⟩
    · rw [add_sub_add_comm]; exact Wave_valid.add_mem d d'
    · intro t
      rw [map_add]
      exact fun _ hx => congrArg₂ (· + ·) (e t hx) (e' t hx)
  smul_mem' := by
    rintro r ⟨⟨f, S⟩, w⟩ ⟨a, b, c, d, e⟩
    change Received p τ (r • f) (r • S) (r • w)
    refine ⟨a.smul r, ⟨fun t ht => fun x k => congrArg (r • ·) (b.1 t ht x k), ?_⟩, WS_valid.smul_mem r c, ?_, ?_⟩
    · intro t ht
      rw [a.dt_smul r ht]
      exact ⟨(b.2 t ht).1.smul _, (b.2 t ht).2.smul _⟩
    · rw [← smul_sub]; exact Wave_valid.smul_mem r d
    · intro t
      rw [map_smul]
      exact fun _ hx => congrArg (r • ·) (e t hx)

def receive (p : Props) (τ : Take θ) : Film × Film →ₗ[ℝ] Film :=
  Green.factorOn (· ∈ graph p τ) (LinearMap.fst ..) (LinearMap.snd ..)

variable [LiftAPI] (a : Admits p τ)
include a

theorem received {f S w : Film} (h : Received p τ f S w) :
    receive p τ (f, S) = w := by
  refine Green.factorOn_apply (graph p τ) (LinearMap.fst ..) (LinearMap.snd ..) ?_
    (x := ((f, S), w)) h
  rintro ⟨z, v⟩ hv (rfl : z = 0)
  change Received p τ 0 0 v at hv
  exact LiftAPI.unique a hv.canon hv.low (by simpa using hv.clean) hv.fit

theorem landed {k} (l : Level θ k) {f S w} (h : Landed p τ k f S w) :
    receive p τ (f, S) = w := by
  have hv := a.basic.valid
  refine received a ⟨h.smooth.of_le (by decide), h.canon, ?_, ?_, h.fit⟩
  · obtain ⟨r, hr⟩ := h.plus
    refine ⟨r, WS_of_le hr ?_ (Nat.le_succ _)⟩
    rcases l with rfl | rfl <;> simp only [Turf.xlo, Turf.xhi, Turf.cash] <;> upar at hv.tower
  · obtain ⟨r, hr⟩ := h.crown
    exact ⟨r, Wave_of_le hr (by unfold Turf.crown; upar at hv.tower)⟩

def out (p : Props) (τ : Take θ) (f S : Cx Film) : Cx Film :=
  Cx.ofLinear ((receive p τ).comp (f.toLinear.prod S.toLinear))

/-- Feed a force map and cusp map to the receiver. -/
def send {E : Type} [AddCommGroup E] [Module ℂ E]
    (p : Props) (τ : Take θ) (f S : E →ₗ[ℂ] Cx Film) :
    E →ₗ[ℂ] Cx Film where
  toFun x := out p τ (f x) (S x)
  map_add' x y := by
    rw [map_add, map_add]
    exact Cx.ext fun w => (receive p τ).map_add (f x w, S x w) (f y w, S y w)
  map_smul' c x := by
    rw [map_smul, map_smul]
    rfl

theorem out_twist {k z} (l : Level θ k) {f S : Cx Film}
    (hf : f.Twist τ.P z) (hS : S.Twist τ.P z)
    (hw : ∀ w, Landed p τ k (f w) (S w) (receive p τ (f w, S w))) :
    (out p τ f S).Twist τ.P z := by
  intro w t
  have h := landed a l (LiftAPI.shift a l (hw w))
  rw [funext (hf w), funext (hS w)] at h
  exact congrFun h.symm t

theorem life {k} (l : Level θ k) {f S : Hy Film} {r : Hy ℝ}
    (h : ∃ w : Hy Film, Ev (Landed p τ k f S w) ∧ w ≲g[Plus θ k univ] r) :
    Ev (Landed p τ k f S (receive p τ (f, S))) ∧ receive p τ (f, S) ≲g[Plus θ k univ] r := by
  obtain ⟨_, h, b⟩ := h
  exact ⟨h.mono fun g => by rw [landed a l g]; exact g, b.congr (h.mono fun g => (landed a l g).symm)⟩

end Relay

/-! ## Tape columns

Send force zero, cusp given by playing the twisted tape. `rise`
packages the application of the lift estimate for both kinds of
columns; it is used later also for field columns.
-/

section Tapes

open scoped SmoothBranching.Weyl.Fast

local notation "B" => Box.unit ∅

variable {p : Props} {τ : Take θ} {z : ℂ} {x : Cx Page}

def reel (z : ℂ) : Cx Page →ₗ[ℂ] Cx (ℤ → Page) :=
  (Cx.map Drive.tape).comp (Drive.wind z)

theorem wrap (h : CxAllowed x) (w) : Page.Wrap (x w) :=
  let ⟨_, hR, h⟩ := h; ⟨_, hR, h w⟩

theorem spool (τ : Take θ) (hx : CxAllowed x) (hz : ‖z‖ = 1) (w : ℂ) :
    PassTape .base B τ 0 1 (reel z x w) ∧ Fed θ τ.P (reel z x w) := by
  obtain ⟨R, hR, r, hr⟩ := Page.wrap_cx (wrap hx) (θ.S ^ 4)
  have h : Cusp.tape θ τ.P 0 R (reel z x w) (r * ‖w‖) := by
    intro j
    simpa [norm_zpow, hz] using! cx_apply hr (w * z ^ j)
  have hv := tape_valid θ τ.P 0 R
  refine ⟨⟨⟨le_rfl, by positivity⟩, _, R, .of_forall (fun _ => rfl), hR,
    (hv.bound_const ⟨_, h⟩).const_box hv.evValid B⟩,
    R, hR, _, tape_mono h hR le_rfl (by norm_num)⟩

variable [Engine]

def screen (τ : Take θ) (z : ℂ) : Cx Page →ₗ[ℂ] Cx Film :=
  (Cx.map τ.pass).comp (reel z)

variable (a : Admits p τ)
include a

theorem spin [EmitAPI] (hx : CxAllowed x) (hz : ‖z‖ = 1) :
    (screen τ z x).Twist τ.P z := by
  intro w t
  have ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have roll : (fun k => reel z x w (k + 1)) = reel z x (w * z) := by
    funext k
    change x (w * z ^ (k + 1)) = x (w * z * z ^ k)
    rw [zpow_add₀ ne, zpow_one, mul_assoc, mul_comm _ z]
  have ht := EmitAPI.shift a.basic.valid a.basic.pos (spool τ hx hz w).2 1
    (a.basic.reg.toWell.view (t := t + _) trivial)
  rw [Int.cast_one, one_mul, a.basic.periodic.shift_eq, roll] at ht
  exact ht.symm

variable [LiftAPI]

theorem rise {k} (l : Level θ k) {f S v g : Hy Film} {r : Hy ℝ}
    (hf : f ≲g[Good θ k univ] r) (hs : Shine θ .base B univ 0 r S)
    (hv : v ≲g[Wave 20 univ] r)
    (hg : Ev (∀ t, EqOn ((τ.push p v - g) t) (f t) Ha.shopI.out))
    (hr : (τ.mach p).op (v - S) - g ≲g[Ha.shopI.force ((θ.crown : ℝ) + 20) univ] r) :
    Ev (Landed p τ k f S (receive p τ (f, S))) ∧ receive p τ (f, S) ≲g[Plus θ k univ] r := by
  refine life a l (LiftAPI.lands a l hf ?_ ?_ hv hg hr)
  · exact hs.regular.mono fun h => @h ⟨∅⟩ (Finset.empty_subset _)
  · have h : mins θ k ≤ reach θ 0 0 := by
      rcases l with rfl | rfl <;> simp only [mins, Turf.cash, Turf.xhi, Turf.xlo, reach] <;>
        upar at a.basic.valid.tower
    exact (hs.level 0 (.of_forall (by simp [Box.dim]))).of_const_box.map
      (.of_forall fun _ hy => Wave_of_le hy h)

variable [StackAPI] [ResidueAPI]

theorem tape_lands (hx : CxAllowed x) (hz : ‖z‖ = 1) (w) :
    Landed p τ θ.xhi 0 (screen τ z x w) (receive p τ (0, screen τ z x w)) := by
  have hs := StackAPI.stack a.trial a.basic
  obtain ⟨hc, hr⟩ := ResidueAPI.cusp hs.toCloth .univ hs.seat (spool τ hx hz w).1
  refine ev_const.mp (rise a (.inr rfl) WS_valid.evValid.zero hc Wave_valid.evValid.zero
    (g := 0) (.of_forall (by simp [EqOn])) ?_).1
  have h : (θ.crown : ℝ) + 20 ≤ roof θ + 1 := by
    unfold Turf.crown roof
    upar at a.basic.valid.tower
  simp only [zero_sub, sub_zero, map_neg]
  exact Ha.Shop.force_valid.evValid.neg (hr.of_const_box.map
    (.of_forall fun _ hy => Ha.Shop.force_of_le hy h))

variable [EmitAPI]

theorem tape_solution (hx : CxAllowed x) (hz : ‖z‖ = 1) :
    TapeSolution p τ z x (column p τ z x) := by
  unfold column
  refine Classical.epsilon_spec (show ∃ K : Cx Page →ₗ[ℂ] Cx Film,
    ∀ y, CxAllowed y → TapeSolution p τ z y (K y) from ?_) x hx
  refine ⟨send p τ 0 (screen τ z), fun y hy => ⟨?_, tape_lands a hy hz⟩⟩
  exact out_twist a (.inr rfl) (f := 0) (fun _ _ => rfl) (spin a hy hz) (tape_lands a hy hz)

variable [PhiAPI]

omit a in
public theorem columns : ColumnAPI where
  solution ha hz hx := tape_solution ha hx hz
  affine {θ p τ x} a hx w := by
    let σ := { τ with tape := τ.tape + x w }
    have b : Admits p σ := by
      obtain ⟨_, c⟩ := a.check
      exact ⟨⟨{ a.basic.toLive with foot := a.basic.foot }, Page.Wrap.add a.basic.tape (wrap hx w)⟩,
        ⟨_, c.nonneg, c.len, c.ready, c.decay, c.tropical⟩, a.low⟩
    have hs : σ.cusp = τ.cusp + cuspField τ 1 x w := by
      simp only [cuspField, one_zpow, mul_one]
      exact (τ.pass).map_add (fun _ => τ.tape) (fun _ => x w)
    have hc : Charge θ τ.P 0 := ⟨fun _ => rfl, fun _ _ => .zero, Iso_valid.zero_mem⟩
    have h : Landed p τ θ.xhi (τ.message p + 0) σ.cusp (phi p σ 0) := by
      have hb := (PhiAPI.value b hc).toLanded
      exact ⟨hb.smooth, hb.canon, hb.wave, hb.plus, hb.crown, hb.fit⟩
    rw [← landed a (.inr rfl) h, ← landed a (.inr rfl) (PhiAPI.value a hc).toLanded,
      ← landed a (.inr rfl) ((tape_solution a hx norm_one).lands w), hs, ← map_add]
    exact congrArg _ (Prod.ext (add_zero _).symm rfl)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Listen.columns

end Tapes

/-! ## Field columns

For a twisted test field v we set

* slots := normalized solution for v;
* `lead` := song (v, slots; zero tape; zero external force);
* `glow` := variation of the cusp along that song;
* `speaker` := response, sending echo(v) as force and glow(v) as cusp.

Next two steps:

1. Slot estimates and equations make lead a `PassSong`.
2. `note`: apply the linearized high residual estimate to that
   PassSong. It gives exactly the high force estimate needed to lift.
-/

section Voice

open scoped SmoothBranching.Weyl.Fast
local notation "B" => Box.unit ∅

variable [Engine] {p : Props} {τ : Take θ} {z : ℂ}

def track : Film × Input θ →ₗ[ℝ] Song θ where
  toFun y := ((0, 0, y.2.r), y.1, y.2.q)
  map_add' _ _ := Prod.ext (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)) rfl
  map_smul' _ _ := Prod.ext (Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm rfl)) rfl

def lead (τ : Take θ) (z : ℂ) : Cx Film →ₗ[ℂ] Cx (Song θ) where
  toFun x := Cx.ofLinear (track.comp (x.toLinear.prod (slots τ z x).toLinear))
  map_add' x y := Cx.ext fun w => by
    change track (_, slots τ z (x + y) w) = _
    rw [map_add]
    exact track.map_add (x w, slots τ z x w) (y w, slots τ z y w)
  map_smul' c x := Cx.ext fun w => by
    change track (_, slots τ z (c • x) w) = _
    rw [map_smul]
    rfl

def glow (τ : Take θ) (z : ℂ) : Cx Film →ₗ[ℂ] Cx Film :=
  (Cx.map τ.dcusp).comp (lead τ z)

def speaker (p : Props) (τ : Take θ) (z : ℂ) : Cx Film →ₗ[ℂ] Cx Film :=
  send p τ (Cx.map (τ.echo p)) (glow τ z)

section

variable {x : Cx Film}

theorem lead_tip (hs : Harmony τ z x (slots τ z x)) (w : ℂ) :
    (lead τ z x w).tip = slots τ z x w :=
  ext rfl (hs.s w).symm (hs.u w).symm rfl

theorem glow_twist [EmitAPI] (hs : Harmony τ z x (slots τ z x)) (a : τ.Basic) :
    (glow τ z x).Twist τ.P z := by
  intro w t
  change τ.dcusp (lead τ z x w) (t + τ.P) = τ.dcusp (lead τ z x (w * z)) t
  rw [Take.dcusp_apply, Take.dcusp_apply, lead_tip hs, lead_tip hs, ← hs.twist]
  obtain ⟨R, hR, h⟩ := a.tape
  have hp : Fed θ τ.P (fun _ => τ.tape) := ⟨R, hR, _, tape_const h (by norm_num)⟩
  have h0 : Fed θ τ.P 0 := ⟨R, hR, _, (tape_valid ..).zero⟩
  have hd := EmitAPI.dshift a.valid a.pos hp h0 1 (v := slots τ z x w)
    (a.reg.toWell.view (t := t + _) trivial)
  rw [Int.cast_one, one_mul, a.periodic.shift_eq] at hd
  exact hd.symm

end

variable [FlowAPI] (h : τ.Live ⊤)
include h

theorem mastered {i} (hi : Input.Class i (buffer θ) univ) (hl : τ.tip.DLaw i univ) :
    i.QClass 2 univ := by
  rw [← interior_univ]
  exact FlowAPI.dregular h.valid h.reg.toFine
    (h.reg.base.of_le (by unfold buffer depth N; upar at h.valid.tower))
    (h.slots.of_le (by unfold Turf.xt; upar at h.valid.tower))
    (hi.of_le (by unfold buffer depth N; upar at h.valid.tower)) hl

variable [RegAPI]

omit [FlowAPI] in
theorem hears {v : Film} (hv : (Low θ θ.xlo univ).mem v) :
    v.Class (depth θ) univ :=
  (ev_const.mp (timbre h (WS_valid.bound_const hv))).of_le short

omit h [FlowAPI] [RegAPI] [Engine] in
theorem low {x : Cx Film} (hx : (testGauge θ).mem x) (w : ℂ) :
    (Low θ θ.xlo univ).mem (x w) :=
  let ⟨_, hy⟩ := hx; ⟨_, cx_apply hy w⟩

variable [LocatorAPI] [ReadingAPI] [TwistAPI] [CastAPI] (hz : ‖z‖ = 1)
include hz

theorem sung {x : Cx Film} (hx : (testGauge θ).mem x) (ht : x.Twist τ.P z) :
    Harmony τ z x (slots τ z x) :=
  harmony h hz (fun w => hears h (low hx w)) ht

variable [SolveBoxAPI] [FieldBoxAPI]

theorem passes {x : Hy (Cx Film)} {r : Hy ℝ} (hx : x ≲g[testGauge θ] r)
    (ht : Ev (x.Twist τ.P z)) (w : ℂ) :
    PassSong .base B univ τ 0 r (lead τ z x w) := by
  have hw := probe hx w
  have a := plays h hx z w
  have hs : Ev (Harmony τ z x (slots τ z x)) := by
    filter_upwards [hx.mem, ht] with _ b c
    exact sung h hz b c
  have hl : Ev (τ.tip.DLaw (lead τ z x w).tip univ) := by
    filter_upwards [hs] with _ s
    rw [lead_tip s]
    exact s.law w
  refine ⟨?_, ?_, ?_, a.load.r, hw.const_box WS_valid.evValid B, hl.mono (fun b _ _ => b)⟩
  · exact ⟨⟨le_rfl, by positivity⟩, τ.P, 1, .of_forall (fun _ => rfl), one_pos,
      ((tape_valid ..).evValid.box B).zero⟩
  · filter_upwards [hw.mem, a.regular, hs] with _ ⟨_, b⟩ c s
    intro _ _
    rw [lead_tip s]
    exact ⟨c, WS_per b, mastered h c (s.law w)⟩
  · exact (playback h hx hz (hs.mono fun s => s.twist) w).const_box
      (ofNorm_valid.cube _ _).evValid B

end Voice

section Song

variable [Engine] {p : Props} {τ : Take θ} {z : ℂ}

structure Host (p : Props) (τ : Take θ) : Prop where
  gold : τ.Golden
  check : Check p τ

variable (a : Host p τ)
include a

theorem original : Original p τ := by
  obtain ⟨_, hi⟩ := a.gold.iso
  exact ⟨a.gold.toLive.of_le le_top, a.check, _, Iso_of_le hi
    (by unfold Turf.pct; upar at a.gold.valid.tower)⟩

variable [RegAPI]

omit [Engine] a in
theorem to_low {v : Film} {k : ℕ} (hk : θ.xlo + θ.xt + 1 ≤ k)
    (hi : (Iso k univ).mem v) (hp : v.Per univ) :
    (Low θ θ.xlo univ).mem v := by
  obtain ⟨_, u⟩ := hi
  obtain ⟨_, _, b⟩ := Iso_tri (E := Ten ℝ) (θ.xlo + θ.xt)
  exact ⟨_, Tri_ws (b (Iso_of_le u hk) hp) (by simp) (Nat.le_add_left ..)⟩

theorem Host.admits : Admits p τ :=
  ⟨a.gold.toBasic, a.check, to_low
    (by unfold Turf.xlo Turf.xt; upar at a.gold.valid.tower) a.gold.iso a.gold.per⟩

theorem to_wave {v : Hy Film} {r : Hy ℝ} (hv : v ≲g[Low θ θ.xlo univ] r) :
    v ≲g[Wave 20 univ] r := by
  refine hv.map ?_
  filter_upwards [timbre a.gold.toLive hv] with _ hc
  have hi : v.Class 1 univ := hc.of_le (by unfold buffer N; upar at a.gold.valid.tower)
  have hj : 1 ≤ θ.xt := by unfold Turf.xt; upar at a.gold.valid.tower
  intro _ hb
  refine Wave_iff.mpr ⟨hi, WS_of_le hb ?_ (Nat.zero_le _),
    WS_dt (WS_of_le hb ?_ hj) hi .univ⟩
  all_goals unfold Turf.xlo; upar at a.gold.valid.tower

variable [StackAPI] [ResidueAPI] [LiftAPI] [TaylorAPI]

theorem note {s : Hy (Song θ)} {r : Hy ℝ}
    (hs : PassSong .base (Box.unit ∅) univ τ 0 r s) :
    Ev (Landed p τ θ.xlo (τ.echo p s.u) (τ.dcusp s) (receive p τ (τ.echo p s.u, τ.dcusp s))) ∧
    receive p τ (τ.echo p s.u, τ.dcusp s) ≲g[Plus θ θ.xlo univ] r := by
  have hu := hs.low.of_const_box
  have b := StackAPI.stack a.admits.trial a.gold.toBasic
  refine rise a.admits (.inl rfl) (g := τ.clinF p true s.u)
    ?_ (ResidueAPI.dshine b .univ hs) (to_wave a hu) ?_ ?_
  · obtain ⟨C, hc⟩ := TaylorAPI.echo_good (original a) (.inl rfl)
    exact hu.map_constant C (.of_forall fun h => hc _ _ h)
  · exact hu.mem.mono fun h t => ((TaylorAPI.correct a.admits.trial).echo_out h t).symm
  · have hj : (θ.S : ℝ) + 80000 * θ.B ∈ Icc (θ.S : ℝ) (roof θ) := by
      unfold roof; constructor <;> upar at a.gold.valid.tower
    refine (ResidueAPI.linear (feedback := true) b .univ
      (fun _ => .of_forall fun _ _ _ _ => subset_univ _) hs hj
      ((Wave_valid.bound_const a.gold.high).const_box Wave_valid.evValid _)).of_const_box.map ?_
    exact .of_forall fun _ h => Ha.Shop.force_of_le h (by unfold Turf.crown; upar at a.gold.valid.tower)

variable [FlowAPI] [LocatorAPI] [ReadingAPI] [TwistAPI] [CastAPI]
  [SolveBoxAPI] [FieldBoxAPI] (hz : ‖z‖ = 1)
include hz

/-- Bound into a higher regularity space. -/
theorem uniform : ∃ C, ∀ (x : Cx Film) (r : ℝ), x.Twist τ.P z → testGauge θ x r →
    resultGauge θ (speaker p τ z x) (C * r) := by
  obtain ⟨C, _, _, b⟩ := WS_valid.cx.evValid.uniform
    (fun i : Cx Film × ℝ => i.1.Twist τ.P z ∧ testGauge θ i.1 i.2)
    (fun i => speaker p τ z i.1) Prod.snd (fun i hi =>
      stereo WS_valid (fun w => (note a (passes a.gold.toLive hz
        (x := i.1) ⟨i.2, hi.mono (fun h => h.2), .refl _⟩ (hi.mono fun h => h.1) w)).2))
  apply ev_const.mp
  filter_upwards [b] with _ b
  refine ⟨C, fun x r t h => ?_⟩
  rw [← abs_of_nonneg (WS_valid.cx.nonneg h)]
  exact b (x, r) ⟨t, h⟩

variable {x : Cx Film}

theorem reply (hx : (testGauge θ).mem x) (ht : x.Twist τ.P z) (w) :
    Landed p τ θ.xlo (τ.echo p (x w)) (glow τ z x w) (speaker p τ z x w) :=
  ev_const.mp (note a (passes a.gold.toLive hz
    (WS_valid.cx.bound_const hx) (.of_forall ht) w)).1

theorem reply_twist [EmitAPI] (hx : (testGauge θ).mem x) (ht : x.Twist τ.P z) :
    (speaker p τ z x).Twist τ.P z :=
  out_twist a.admits (.inl rfl)
    ((TaylorAPI.correct a.admits.trial).twist hx ht).2
    (glow_twist (sung a.gold.toLive hz hx ht) a.gold.toBasic) (reply a hz hx ht)

end Song

/-! ## Reading seam solutions

Compare the formal operator to any given normalized twisted
solution (`Air`).

* Its field lies in test space by `Wind.volume`.
* In the periodic case the frame equation identifies the rate
  signal; as the song has zero rates, the signal vanishes.
* The solution indeed uses our slots, by uniqueness (this
  part doesn't need vanishing of signal, since at twist one we had
  included rates in the unknowns).
* The cusp variation therefore splits into our glow plus the
  cusp of the input tape.
* `receipt`: the field itself is already a correct lift (uses
  `Wind.wave` for regularity after cusp subtraction). Hence the
  receiver outputs that same field.
* By the splitting this is also the output of the formal operator.
* If tape and field are zero the whole song must vanish.
-/

section Wind

open scoped SmoothBranching.Weyl.Fast

variable [Engine] [Tracks] {p : Props} {τ : Take θ} {z : ℂ} {x : Cx Page} {s : Cx (Song θ)}

variable {m : ℕ}

structure Air (p : Props) (τ : Take θ) (z : ℂ) (x : Cx Page) (s : Cx (Song θ)) (m : ℕ) : Prop where
  host : Host p τ
  venue : τ.Venue m
  unit : ‖z‖ = 1
  allowed : CxAllowed x
  wind : τ.Wind z x s
  normal : Normalized z s

namespace Air

variable (a : Air p τ z x s m)
include a

theorem drive (w) : (s w).drive = Drive.wind z x w := DFunLike.congr_fun a.wind.1 w

theorem rate (w) : (s w).tip.r = 0 := congrArg Drive.rates (a.drive w)

theorem period (w) : (s w).tip.shift τ.P = (s (w * z)).tip := by
  have he : Song.shift τ.P 1 (s w) = s (w * z) := DFunLike.congr_fun a.wind.2.1 w
  rw [← he]
  have : τ.P = ((1 : ℤ) : ℝ) * τ.P := by simp
  nth_rw 1 [this]
  rfl

theorem heard_twist : (heard s).Twist τ.P z :=
  fun w t => congrArg (fun i => i.u t) (a.period w)

variable [LawAPI]

theorem playing (w) : τ.TuneOn true univ (s w) :=
  (a.wind.2.2 w).1.tune a.host.gold.toBasic

theorem harmony : Harmony τ z (heard s) (Cx.map Song.tip s) := by
  refine ⟨fun _ => rfl, fun _ => rfl, a.period, fun w => ?_, fun w => (a.playing w).law⟩
  unfold clamp
  split
  · exact a.normal ‹_› w
  · exact a.rate w

variable [StateAPI]

omit [LawAPI] in
theorem iso (w) : (Iso (θ.S * 97 / 100) univ).mem (heard s w) :=
  let ⟨_, h⟩ := a.wind.volume_at a.venue a.unit (wrap a.allowed) w
  ⟨_, h.1⟩

theorem signal [LocatorAPI] [ReadingAPI] [InstantAPI] (hz : z = 1) :
    Cx.map τ.signal (heard s) = 0 := by
  subst z
  refine Cx.ext fun w => ?_
  have hd : τ.Audible (heard s w) := by
    obtain ⟨_, h⟩ := a.iso w
    refine ⟨fun t => by simpa using a.heard_twist w t, _, Iso_of_le h ?_⟩
    unfold Turf.xt; upar at a.host.gold.valid.tower
  obtain ⟨_, hs⟩ := Signal.response a.host.gold.toLive hd
  refine (hs.rate_unique (v := (s w).tip.frame) ?_ ?_).symm.trans (a.rate w)
  · have he := a.period w
    rw [mul_one] at he
    rw [← zero_add τ.P]
    exact congrArg (fun i => i.frame 0) he
  · have h := a.playing w
    exact fun t => h.law.dframed a.host.gold.reg.baseReg
      ⟨.zero, h.smooth.of_le (by unfold buffer N Turf.xt; upar at a.host.gold.valid.tower)⟩
      a.host.gold.valid _ trivial

variable [RegAPI]

theorem heard_mem : (testGauge θ).mem (heard s) := by
  have hm (w) : (Low θ θ.xlo univ).mem (heard s w) := by
    refine to_low ?_ (a.iso w) (a.playing w).per
    unfold Turf.xlo Turf.xt
    upar at a.host.gold.valid.tower
  exact WS_valid.cx_mem.mpr ⟨hm _, hm _⟩

theorem receipt [TaylorAPI] (w) :
    Received p τ (τ.echo p (heard s w)) (τ.dcusp (s w)) (heard s w) := by
  have hm := low a.heard_mem w
  have h := a.playing w
  refine ⟨h.smooth.of_le (by unfold Turf.xt; upar at a.host.gold.valid.tower),
    ⟨h.per, h.fits⟩, hm, ?_, ?_⟩
  · obtain ⟨_, hq⟩ := a.wind.wave a.venue a.host.gold.toBasic a.unit (wrap a.allowed) w
    exact ⟨_, Wave_of_le hq (by unfold Turf.mid; upar at a.host.gold.valid.tower)⟩
  · intro t y hy
    rw [(TaylorAPI.correct a.host.admits.trial).echo hm t hy, Pi.sub_apply, Pi.sub_apply]
    have hd : τ.dF (heard s w) t y = (s w).drive.force t y := h.eqn t trivial hy
    rw [hd, a.drive]
    exact (sub_zero _).symm

variable [FlowAPI] [LocatorAPI] [ReadingAPI] [TwistAPI] [CastAPI]

theorem slots_eq (w) : slots τ z (heard s) w = (s w).tip :=
  DFunLike.congr_fun (unique a.host.gold.toLive a.unit
    (sung a.host.gold.toLive a.unit a.heard_mem a.heard_twist) a.harmony) w

theorem silence (hh : heard s = 0) (hx : x = 0) : s = 0 := by
  refine Cx.ext fun w => ?_
  have hi := a.slots_eq w
  rw [hh, map_zero] at hi
  refine Prod.ext ?_ (Prod.ext (congrArg Input.u hi.symm) (congrArg Input.q hi.symm))
  exact (a.drive w).trans (by rw [hx, map_zero]; rfl)

theorem split (w) :
    τ.dcusp (s w) = glow τ z (heard s) w + cuspField τ z x w := by
  let f := (τ.tip.dplay₁ τ.cut τ.P).flip (fun _ => τ.tape)
  change f (s w).tip + τ.pass (s w).drive.tape =
    f (lead τ z (heard s) w).tip + τ.pass 0 + _
  rw [lead_tip (sung a.host.gold.toLive a.unit a.heard_mem a.heard_twist),
    a.slots_eq, map_zero, add_zero, a.drive]
  rfl

theorem hears_back [LiftAPI] [ColumnAPI] [TaylorAPI] :
    Phi.listen (speaker p τ z) p τ z (heard s) x = heard s := by
  refine Cx.ext fun w => ?_
  have hc := (ColumnAPI.solution a.host.admits a.unit a.allowed).lands w
  change receive p τ (τ.echo p (heard s w), glow τ z (heard s) w) +
    column p τ z x w = heard s w
  rw [← landed a.host.admits (.inr rfl) hc, ← map_add, Prod.mk_add_mk, add_zero, ← a.split]
  exact received a.host.admits (a.receipt w)

end Air

variable [RegAPI] [StateAPI] [LawAPI]
  [LocatorAPI] [ReadingAPI] [InstantAPI] [TwistAPI]
  [FlowAPI] [CastAPI] [EmitAPI] [SolveBoxAPI] [FieldBoxAPI]
  [StackAPI] [ResidueAPI] [TaylorAPI] [LiftAPI] [ColumnAPI]

theorem listens (a : Host p τ) (v : τ.Venue m) (hz : ‖z‖ = 1) :
    Listens p τ z (speaker p τ z) where
  bound := uniform a hz
  response ht hx :=
    let h := reply a hz hx ht
    ⟨reply_twist a hz hx ht, Wave_valid.cx_mem.mpr ⟨(h _).wave, (h _).wave⟩,
      fun w => (h w).canon, fun w => (h w).fit⟩
  wind {x s} hx h hn :=
    let b : Air p τ z x s m := ⟨a, v, hz, hx, h, hn⟩
    ⟨b.heard_twist, b.heard_mem, b.signal, b.hears_back, b.silence⟩

public theorem speakers [PhiAPI] [Take.Loom] : ListenAPI where
  exists_listens h hc hz :=
    let g := PhiAPI.golden hc h
    ⟨_, listens ⟨g, hc⟩ (Take.Loom.attic g hc) hz⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Listen.speakers

end Wind

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Listen
