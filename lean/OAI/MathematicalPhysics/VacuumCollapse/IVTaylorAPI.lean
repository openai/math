module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVTaylorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareTube
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Variations and secant estimates for the feedback system

* `API.wave γ` and `API.gauge γ` give rules for the wave residual
  and constraint of `clip γ`. Similarly `API.wave_actual` and
  `API.gauge_actual` for the orthodox (unclipped) system at good fields.
  E.g., with hypotheses `h : Based ...`,
  `((API.wave γ).atBase h).d2_add_right ...`.
* Estimates use the absolute budget, clipped system, scene control
  through `Score`, and time sets as in `Stab.Ha.WiringAPI`. Use
  `API.wave_est γ` (resp. `API.gauge_est γ`). E.g., with scene
  controlled as `hs : Stage ...`,
  `((API.wave_est γ).point hs).secant ...`.
* In particular we get two-point expansions of the residual with a
  Lipschitz-cubic remainder. This lets us work with Lipschitz
  parametrizations and analyze the reduced equations and
  linearized returns without differentiating the solver itself.
* `API.smooth_cyclic` etc. for actual smoothness and the slot chain rule
  on periodic scenes. No solver.

File outline:

* Second-order rules and estimates (packages and utilities)
* Channel splitting
* Higher variations
* API class
-/

set_option autoImplicit false

@[expose] public section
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

namespace Stabilization.Taylor

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Finite (non-ultra) rules -/

/-- Base field on a listening time set. Use `Set.univ` in the first argument
(no restriction on field values) for clipped systems. -/
structure Based (K : Set G) (T : Set ℝ) (s : Scene) (u : U) : Prop where
  shape : Shape 1 s
  time : Wiring.Time s.setup.span T
  cd : u.Class 2 T
  good : ∀ t ∈ T, ∀ x, u t x ∈ K

/-- Actuation is off at this point. -/
def Off (s : Scene) (t : ℝ) (x : V 3) : Prop :=
  ∀ m, s.act m t x = 0

/-- Two fields are regular and agree on the specified slab. -/
structure Same (T : Set ℝ) (u u' : U) : Prop where
  cd : u.Class 2 T
  cd' : u'.Class 2 T
  eqOn : EqOn u u' T

structure AtBase (T : Set ℝ) (u : U) (F : U → Ground E)
    (d : U → U → Ground E) (d2 : U → U → U → Ground E) : Prop where
  line {v : U} (hv : v.Class 2 T) {t} (ht : t ∈ T) (x) :
    HasDerivAt (fun a : ℝ => F (u + a • v) t x) (d u v t x) 0
  line2 {v w : U} (hv : v.Class 2 T) (hw : w.Class 2 T) {t} (ht : t ∈ T) (x) :
    HasDerivAt (fun a : ℝ => d (u + a • v) w t x) (d2 u v w t x) 0

  d_add {v w : U} (hv : v.Class 2 T) (hw : w.Class 2 T) :
    EqOn (d u (v + w)) (d u v + d u w) T
  d_smul {v : U} (hv : v.Class 2 T) (a : ℝ) :
    EqOn (d u (a • v)) (a • d u v) T

  d2_swap {v w : U} (hv : v.Class 2 T) (hw : w.Class 2 T) :
    EqOn (d2 u v w) (d2 u w v) T
  d2_add_right {v w₁ w₂ : U} (hv : v.Class 2 T)
      (h₁ : w₁.Class 2 T) (h₂ : w₂.Class 2 T) :
    EqOn (d2 u v (w₁ + w₂)) (d2 u v w₁ + d2 u v w₂) T
  d2_smul_right {v w : U} (hv : v.Class 2 T) (hw : w.Class 2 T) (a : ℝ) :
    EqOn (d2 u v (a • w)) (a • d2 u v w) T

structure Rules (K : Set G) (F : Scene → U → Ground E)
    (d : Scene → U → U → Ground E) (d2 : Scene → U → U → U → Ground E) : Prop where
  atBase {T s u} : Based K T s u → AtBase T u (F s) (d s) (d2 s)

  -- Regularity.
  class0 {T s u} (h : Based K T s u) {k : ℕ} (hs : Shape (k+1 : ℕ∞) s)
    (hu : u.Class (k+2) T) : (F s u).Class k T
  class1 {T s u} (h : Based K T s u) {k : ℕ} (hs : Shape (k+1 : ℕ∞) s)
    (hu : u.Class (k+2) T) {v : U} (hv : v.Class (k+2) T) : (d s u v).Class k T
  class2 {T s u} (h : Based K T s u) {k : ℕ} (hs : Shape (k+1 : ℕ∞) s)
    (hu : u.Class (k+2) T) {v w : U} (hv : v.Class (k+2) T)
    (hw : w.Class (k+2) T) : (d2 s u v w).Class k T

  -- Spatial periodicity.
  per {T s u} (h : Based K T s u) (hu : u.Per T) : (F s u).Per T
  per1 {T s u} (h : Based K T s u) (hu : u.Per T)
    {v : U} (hv : v.Class 2 T) (hp : v.Per T) : (d s u v).Per T
  per2 {T s u} (h : Based K T s u) (hu : u.Per T)
    {v w : U} (hv : v.Class 2 T) (hw : w.Class 2 T) (hp : v.Per T) (hp' : w.Per T) :
    (d2 s u v w).Per T

  -- Time shift (for base and first variations use Scene.Periodic.*).
  shift2 {P} {s : Scene} (h : s.Periodic P) (u v w) (m : ℤ) (t : ℝ) :
    d2 s u v w (t + m*P) =
      d2 s (fun r => u (r + m*P)) (fun r => v (r + m*P)) (fun r => w (r + m*P)) t

  -- Locality on listening time intervals.
  congr {T s} (hs : Shape 1 s) (hT : Wiring.Time s.setup.span T)
    {u u'} (hu : Same T u u') : EqOn (F s u) (F s u') T
  congr1 {T s} (hs : Shape 1 s) (hT : Wiring.Time s.setup.span T)
    {u u' v v'} (hu : Same T u u') (hv : Same T v v') :
    EqOn (d s u v) (d s u' v') T
  congr2 {T s} (hs : Shape 1 s) (hT : Wiring.Time s.setup.span T)
    {u u' v v' w w'} (hu : Same T u u') (hv : Same T v v') (hw : Same T w w') :
    EqOn (d2 s u v w) (d2 s u' v' w') T

  -- Support.
  off {s t x} (h : Off s t x) {u u' : U} (he : u.j2 t x = u'.j2 t x) :
    F s u t x = F s u' t x
  off1 {s t x} (h : Off s t x) (u) {v : U} (he : v.j2 t x = 0) :
    d s u v t x = 0
  off2 {s t x} (h : Off s t x) (u) {v w : U} (he : v.j2 t x = 0 ∨ w.j2 t x = 0) :
    d2 s u v w t x = 0

/-! ## Estimates -/

/-- Scene control for single-point estimates of the residual in `Iso k T`. -/
structure Stage (k : ℕ) (T : Hy (Set ℝ)) (s : Hy Scene) : Prop where
  time : Ev (Wiring.Time s.setup.span T)
  shape : Ev (Shape (k+1 : ℕ∞) s)
  size : s.setup.total + s.setup.span ≲ 1
  score : s.sheet ≲g[Score (k+1)] 1

/-- Field control (index by output order: input requires two more). -/
structure Input (k : ℕ) (T : Hy (Set ℝ)) (u : Hy U) (a : Hy ℝ) : Prop where
  cd : Ev (u.Class 2 T)
  iso : u ≲g[Iso (k+2) T] a

set_option synthInstance.maxSize 2048 in -- instance for `Sheet`
/-- Two nearby scenes (for continuity statements). -/
structure NearStage (k : ℕ) (T : Hy (Set ℝ)) (s s' : Hy Scene) : Prop where
  base : Stage k T s
  shape' : Ev (Shape (k+1 : ℕ∞) s')
  keys : Ev (s.setup.Keys s'.setup)
  diff : s'.sheet - s.sheet ≺₀g[Score (k+1)] 1

/-- Two nearby fields. -/
structure NearInput (k : ℕ) (T : Hy (Set ℝ)) (u u' : Hy U) (a : Hy ℝ) : Prop where
  base : Input k T u a
  cd' : Ev (u'.Class 2 T)
  diff : u' - u ≺₀g[Iso (k+2) T] a

/-- Input bound on a box. -/
structure BoxInput (k : ℕ) (T : Hy (Set ℝ)) (b : Hy Box) (u : HC U) (a : Hy ℝ) : Prop where
  cd : Ev (b.At (u.Class 2 T))
  iso : u ≲g[(Iso (k+2) T).box b] a

structure PointBounds (k : ℕ) (T : Hy (Set ℝ)) (s : Hy Scene)
    (F : Scene → U → Ground E)
    (d : Scene → U → U → Ground E) (d2 : Scene → U → U → U → Ground E) : Prop where
  value {u : Hy U} (hu : Input k T u 1) : F s u ≲g[Iso k T] 1
  first {u v : Hy U} {a : Hy ℝ} (hu : Input k T u 1) (hv : Input k T v a) :
    d s u v ≲g[Iso k T] a
  second {u v w : Hy U} {a b : Hy ℝ} (hu : Input k T u 1)
      (hv : Input k T v a) (hw : Input k T w b) :
    d2 s u v w ≲g[Iso k T] a*b

  /-- Secant expansion: second order, with Lipschitz-cubic error. -/
  secant {u v w : Hy U} {ε δ : Hy ℝ}
    (hu : Input k T u 1) (hv : Input k T v ε) (hw : Input k T w ε)
    (hd : v - w ≲g[Iso (k+2) T] δ) (hε : ε ≲ 1) :
    F s (u+v) - F s (u+w) - d s u (v-w) -
      (1/2 : ℝ) • d2 s u (v+w) (v-w) ≲g[Iso k T] ε^2 * δ

  /-- First-order expansion from a base point. -/
  linear {u v : Hy U} {ε : Hy ℝ} (hu : Input k T u 1) (hv : Input k T v ε) (hε : ε ≲ 1) :
    F s (u+v) - F s u - d s u v ≲g[Iso k T] ε^2

  /-- Expansion of the first variation. -/
  tangent {u v w : Hy U} {ε a : Hy ℝ}
    (hu : Input k T u 1) (hv : Input k T v ε) (hw : Input k T w a) (hε : ε ≲ 1) :
    d s (u+v) w - d s u w - d2 s u v w ≲g[Iso k T] ε^2 * a

structure NearBounds (k : ℕ) (T : Hy (Set ℝ)) (s s' : Hy Scene)
    (F : Scene → U → Ground E)
    (d : Scene → U → U → Ground E) (d2 : Scene → U → U → U → Ground E) : Prop where
  value {u u' : Hy U} (hu : NearInput k T u u' 1) :
    F s' u' - F s u ≺₀g[Iso k T] 1
  first {u u' v v' : Hy U} {a : Hy ℝ}
    (hu : NearInput k T u u' 1) (hv : NearInput k T v v' a) :
    d s' u' v' - d s u v ≺₀g[Iso k T] a
  second {u u' v v' w w' : Hy U} {a b : Hy ℝ}
    (hu : NearInput k T u u' 1) (hv : NearInput k T v v' a) (hw : NearInput k T w w' b) :
    d2 s' u' v' w' - d2 s u v w ≺₀g[Iso k T] a*b

structure BoxBounds (k : ℕ) (T : Hy (Set ℝ)) (b : Hy Box) (s : HC Scene)
    (F : Scene → U → Ground E)
    (d : Scene → U → U → Ground E) (d2 : Scene → U → U → U → Ground E) : Prop where
  value {u : HC U} (hu : BoxInput k T b u 1) :
    F s u ≲g[(Iso k T).box b] 1
  first {u v : HC U} {a : Hy ℝ} (hu : BoxInput k T b u 1) (hv : BoxInput k T b v a) :
    d s u v ≲g[(Iso k T).box b] a
  second {u v w : HC U} {a c : Hy ℝ}
    (hu : BoxInput k T b u 1) (hv : BoxInput k T b v a) (hw : BoxInput k T b w c) :
    d2 s u v w ≲g[(Iso k T).box b] a*c

structure Estimates (F : Scene → U → Ground E)
    (d : Scene → U → U → Ground E) (d2 : Scene → U → U → U → Ground E) : Prop where
  box {k} {T : Hy (Set ℝ)} {b : Hy Box} {base : Hy Setup} {s : HC Scene}
    (mix : Wiring.Mix .base b k base s) (ht : Ev (Wiring.Time base.span T)) :
    BoxBounds k T b s F d d2
  near {k} {T : Hy (Set ℝ)} {s s' : Hy Scene} (hs : NearStage k T s s') :
    NearBounds k T s s' F d d2
  point {k} {T : Hy (Set ℝ)} {s : Hy Scene} (hs : Stage k T s) :
    PointBounds k T s F d d2

end

/-! ## Specializations and utilities -/

variable {T : Set ℝ} {s : Scene} {u v v' w w' : U}

theorem Based.clip (hs : Shape 1 s) (ht : Wiring.Time s.setup.span T)
    (hu : u.Class 2 T) : Based univ T s u :=
  ⟨hs, ht, hu, fun _ _ _ => trivial⟩

theorem Same.refl (hu : u.Class 2 T) : Same T u u :=
  ⟨hu, hu, fun _ _ => rfl⟩

theorem Off.of_notMem {t : ℝ} {x : V 3} (hx : x ∈ cube) (h : tx t x ∉ s.senders) :
    Off s t x := by
  intro m
  have hz : tx t x ∉ footprint (s.act m) := fun hm => h (s.footprint_act m hm)
  have hx' : sp (tx t x) ∈ cube := by simpa using hx
  simpa using (eventually_zero_of_notMem_footprint hx' hz).self_of_nhds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace AtBase

variable {F : U → Ground E} {d : U → U → Ground E} {d2 : U → U → U → Ground E}
variable (h : AtBase T u F d d2)
include h

theorem d_zero : EqOn (d u 0) 0 T := by simpa using h.d_smul .zero 0

theorem d_sub (hv : v.Class 2 T) (hw : w.Class 2 T) :
    EqOn (d u (v-w)) (d u v - d u w) T := by
  intro t ht
  have hh := h.d_add (hv.sub hw) hw ht
  rw [sub_add_cancel, Pi.add_apply] at hh
  exact eq_sub_of_add_eq hh.symm

theorem d2_zero_right (hv : v.Class 2 T) :
    EqOn (d2 u v 0) 0 T := by simpa using h.d2_smul_right hv .zero 0

theorem d2_sub_right (hv : v.Class 2 T) (hw : w.Class 2 T) (hw' : w'.Class 2 T) :
    EqOn (d2 u v (w-w')) (d2 u v w - d2 u v w') T := by
  intro t ht
  have hh := h.d2_add_right hv (hw.sub hw') hw' ht
  rw [sub_add_cancel, Pi.add_apply] at hh
  exact eq_sub_of_add_eq hh.symm

theorem d2_zero_left (hw : w.Class 2 T) :
    EqOn (d2 u 0 w) 0 T :=
  (h.d2_swap .zero hw).trans (h.d2_zero_right hw)

theorem d2_smul_left (hv : v.Class 2 T) (hw : w.Class 2 T) (a : ℝ) :
    EqOn (d2 u (a • v) w) (a • d2 u v w) T := by
  intro t ht
  rw [h.d2_swap (hv.smul a) hw ht, h.d2_smul_right hw hv a ht,
    Pi.smul_apply, h.d2_swap hw hv ht, Pi.smul_apply]

theorem d2_add_left (hv : v.Class 2 T) (hv' : v'.Class 2 T) (hw : w.Class 2 T) :
    EqOn (d2 u (v+v') w) (d2 u v w + d2 u v' w) T := by
  intro t ht
  rw [h.d2_swap (hv.add hv') hw ht, h.d2_add_right hw hv hv' ht,
    Pi.add_apply, h.d2_swap hw hv ht, h.d2_swap hw hv' ht, Pi.add_apply]

theorem d2_sub_left (hv : v.Class 2 T) (hv' : v'.Class 2 T) (hw : w.Class 2 T) :
    EqOn (d2 u (v-v') w) (d2 u v w - d2 u v' w) T := by
  intro t ht
  rw [h.d2_swap (hv.sub hv') hw ht, h.d2_sub_right hw hv hv' ht,
    Pi.sub_apply, h.d2_swap hw hv ht, h.d2_swap hw hv' ht, Pi.sub_apply]

end AtBase

namespace Rules

variable {K : Set G} {F : Scene → U → Ground E} {d : Scene → U → U → Ground E}
variable {d2 : Scene → U → U → U → Ground E}

theorem periodic2 (h : Rules K F d d2) {P : ℝ} (hs : s.Periodic P)
    (hu : Function.Periodic u P) (hv : Function.Periodic v P) (hw : Function.Periodic w P) :
    Function.Periodic (d2 s u v w) P := by
  intro t
  simpa only [Int.cast_one, one_mul, hu _, hv _, hw _] using h.shift2 hs u v w 1 t

end Rules

/-! ## Estimate hypotheses -/

variable {k n : ℕ} {T : Hy (Set ℝ)} {s : Hy Scene} {u v : Hy U} {a b : Hy ℝ}

theorem Stage.of_le (hs : Stage k T s) (hn : n ≤ k) : Stage n T s :=
  { hs with
    shape := hs.shape.mono fun h => h.of_le (add_le_add_left (by exact_mod_cast hn) _)
    score := hs.score.map (.of_forall fun _ h => score_of_le h (Nat.succ_le_succ hn)) }

theorem Stage.fixed {s : Scene} {P : ℝ} (ht : Ev (Wiring.Time s.setup.span T))
    (hs : Shape (k+1 : ℕ∞) s) (hp : s.Periodic P) :
    Stage k T s where
  time := ht
  shape := .of_forall hs
  size := .const _
  score :=
    let ⟨r, hr⟩ := (show Shape ((k+1 : ℕ) : ℕ∞) s by simpa using hs).score hp
    ⟨r, .of_forall hr, Budget.bound_base.mpr (.const _)⟩

namespace Input

theorem of_le (hu : Input k T u a) (hn : n ≤ k) : Input n T u a :=
  ⟨hu.cd, hu.iso.iso_of_le (by omega)⟩

theorem univ (hu : u ≲g[Iso n Set.univ] a) (h : k+2 ≤ n) (hn : 3 ≤ n) :
    Input k Set.univ u a where
  cd :=
    ((hu.iso_of_le hn).mem).mono fun h => Iso_class h.choose_spec isOpen_univ
  iso := hu.iso_of_le h

theorem zero : Input k T 0 a :=
  ⟨.of_forall Class.zero, Iso_evValid.zero⟩

theorem add (hu : Input k T u a) (hv : Input k T v a) : Input k T (u+v) a :=
  ⟨(hu.cd.and hv.cd).mono (fun h => h.1.add h.2), Iso_evValid.add hu.iso hv.iso⟩

theorem sub (hu : Input k T u a) (hv : Input k T v a) : Input k T (u-v) a :=
  ⟨(hu.cd.and hv.cd).mono (fun h => h.1.sub h.2), Iso_evValid.sub hu.iso hv.iso⟩

theorem trans (hu : Input k T u a) (h : a ≲ b) : Input k T u b :=
  ⟨hu.cd, hu.iso.trans (Budget.bound_base.mpr h)⟩

theorem smul (hu : Input k T u a) {r : Hy ℝ} (h : r ≲ b) : Input k T (r • u) (b*a) :=
  ⟨hu.cd.mono fun h => h.smul _, Iso_evValid.smul (Budget.bound_base.mpr h) hu.iso⟩

theorem smul_one (hu : Input k T u a) {r : Hy ℝ} (h : r ≲ 1) : Input k T (r • u) a := by
  simpa only [one_mul] using hu.smul h

end Input

theorem NearInput.refl (hu : Input k T u a) : NearInput k T u u a :=
  ⟨hu, hu.cd, by simp only [sub_self]; exact Iso_evValid.zero⟩

set_option synthInstance.maxSize 2048 in -- instance for `Sheet`
theorem NearStage.refl (hs : Stage k T s) : NearStage k T s s :=
  ⟨hs, hs.shape, .of_forall (Setup.Keys.refl _),
    by simp only [sub_self]; exact Wiring.score_ev.zero⟩

end Stabilization.Taylor

/-!
## Channel splitting

In high variations it is useful to isolate the linear feedback of
raw u-channels and of local-C channels.
-/

open Stabilization.Branching.EAlg.Reduced (Param)

namespace SmoothBranching.Ha

local notation "X" => Vec ℝ

namespace Scene
open Stabilization.Branching.Ha.Scene

variable (s : Scene) (u : U) (v : Ground X)

/-- The c (local-C) part of the feedback. -/
def csend : Ground Param :=
  s.act (0, s.setup.readC v, 0, 0)

/-- The X, A and scale channels. -/
def usend : Ground Param :=
  s.act (s.setup.readX u, 0, s.setup.readA u, s.readScale u)

theorem act_collect :
    s.act (s.collect u v) = s.usend u + s.csend v := by
  simp only [usend, csend, ← act_add, Prod.mk_add_mk, zero_add, add_zero]
  rfl

theorem csend_smul (a : ℝ) :
    s.csend (a • v) = a • s.csend v := by
  simp only [csend, Setup.readC_smul, ← act_smul, Prod.smul_mk, smul_zero]

theorem usend_smul (a : ℝ) :
    s.usend (a • u) = a • s.usend u := by
  simp only [usend, Setup.readX_smul, Setup.readA_smul, readScale_smul,
    ← act_smul, Prod.smul_mk, smul_zero]

theorem csend_zero : s.csend 0 = 0 := by
  simpa only [zero_smul] using s.csend_smul 0 0

theorem usend_zero : s.usend 0 = 0 := by
  simpa only [zero_smul] using s.usend_smul 0 0

theorem act_collect_left :
    s.act (s.collect u 0) = s.usend u := by rw [act_collect, csend_zero, add_zero]

theorem act_collect_right :
    s.act (s.collect 0 v) = s.csend v := by rw [act_collect, usend_zero, zero_add]

theorem footprint_csend : footprint (s.csend v) ⊆ s.senders :=
  s.footprint_act _

theorem footprint_usend : footprint (s.usend u) ⊆ s.senders :=
  s.footprint_act _

variable {s u v} {u' : U} {v' : Ground X} {P : ℝ} {k : ℕ∞}

theorem Smooth.collect_add_eq (h : s.Smooth k)
    (hu : Continuous u.uncurry) (hu' : Continuous u'.uncurry)
    (hv : Continuous v.uncurry) (hv' : Continuous v'.uncurry) :
    s.collect (u+u') (v+v') = s.collect u v + s.collect u' v' := by
  refine Signals.at_ext fun n => ?_
  rw [Signals.at_add]
  exact h.collect_add (fun _ _ => hu.continuousAt) (fun _ _ => hu'.continuousAt)
    (fun _ _ => hv.continuousAt) (fun _ _ => hv'.continuousAt)

theorem Smooth.csend_add (h : s.Smooth k)
    (hv : Continuous v.uncurry) (hv' : Continuous v'.uncurry) :
    s.csend (v+v') = s.csend v + s.csend v' := by
  have hc : Continuous (0 : U).uncurry := continuous_const
  simpa only [add_zero, act_collect_right, act_add] using
    congrArg s.act (h.collect_add_eq hc hc hv hv')

theorem Smooth.usend_add (h : s.Smooth k)
    (hu : Continuous u.uncurry) (hu' : Continuous u'.uncurry) :
    s.usend (u+u') = s.usend u + s.usend u' := by
  have hc : Continuous (0 : Ground X).uncurry := continuous_const
  simpa only [add_zero, act_collect_left, act_add] using
    congrArg s.act (h.collect_add_eq hu hu' hc hc)

theorem Periodic.act_collect (h : s.Periodic P)
    (hu : Function.Periodic u P) (hv : Function.Periodic v P) :
    Function.Periodic (s.act (s.collect u v)) P := by
  refine h.act fun n => ?_
  simpa only [one_mul, Int.cast_one, hu _, hv _] using h.collect_shift u v 1 n

theorem Periodic.csend (h : s.Periodic P)
    (hv : Function.Periodic v P) :
    Function.Periodic (s.csend v) P := by
  rw [← act_collect_right]
  exact h.act_collect (fun _ => rfl) hv

theorem Periodic.usend (h : s.Periodic P)
    (hu : Function.Periodic u P) :
    Function.Periodic (s.usend u) P := by
  rw [← act_collect_left]
  exact h.act_collect hu (fun _ => rfl)

end Scene

namespace Doctrine
open Stabilization.Branching.Ha.Doctrine

variable (D : Doctrine) (s : Scene) (u v : U)

theorem env_send :
    D.env s u = s.envBase + s.act s.offset + s.usend u + s.csend (D.localC s u) := by
  rw [env, signals_eq, Scene.act_add, Scene.act_collect]
  abel

theorem denv_send :
    D.denv s u v = s.usend v + s.csend (D.dlocalC s u v) := by
  change s.act (D.dsignals s u v) = _
  rw [dsignals_eq, Scene.act_collect]

end Doctrine

end SmoothBranching.Ha

namespace Stabilization.Taylor

/-! ## Higher variations -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Package of maps at a fixed scene. -/
structure SmoothSystem (p : Gauge U) (r : Gauge (Ground Param))
    (q : Gauge U) (q' : Gauge (Ground (Vec ℝ))) (D : Doctrine) (s : Scene) : Prop where
  wave (n : ℕ) {u} : p.mem u → p.SmoothNear q n (D.eval s) u
  gauge (n : ℕ) {u} : p.mem u → p.SmoothNear q' n (D.Cfull s) u
  env (n : ℕ) {u} : p.mem u → p.SmoothNear r n (D.env s) u

/-- Mixed derivatives through order two, in terms of the explicitly
defined first and second variations. -/
structure MixTwo (F : U → Ground E)
    (d : U → U → Ground E) (d2 : U → U → U → Ground E) : Prop where
  singleton {α P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → U} {x : P} (hf : (Iso 3 univ).CdAt 1 f x) (v : α → P) (i : α) :
    mixMap₂ v (fun y => F (f y)) x {i} =
      d (f x) (mixMap₂ v f x {i})
  pair {α P : Type} [DecidableEq α] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → U} {x : P} (hf : (Iso 3 univ).CdAt 2 f x) (v : α → P) {i j : α} (h : i ≠ j) :
    mixMap₂ v (fun y => F (f y)) x {i, j} =
      d (f x) (mixMap₂ v f x {i, j}) +
      d2 (f x) (mixMap₂ v f x {i}) (mixMap₂ v f x {j})

end

/-! ## API -/

class API : Prop where
  wave (γ : ℕ) : Rules univ (clip γ).eval (clip γ).deval (clip γ).d2eval
  gauge (γ : ℕ) : Rules univ (clip γ).Cfull (clip γ).dCfull (clip γ).d2Cfull

  wave_actual : Rules {q | Reduced.Good q} Scene.F Scene.dF Scene.d2F
  gauge_actual : Rules {q | Reduced.Good q} Scene.C Scene.dC Scene.d2C

  wave_est (γ : ℕ) : Estimates (clip γ).eval (clip γ).deval (clip γ).d2eval
  gauge_est (γ : ℕ) : Estimates (clip γ).Cfull (clip γ).dCfull (clip γ).d2Cfull

  /-- Agreement of second variations through clipping (compare
  `ClipAPI.matchClip`). -/
  clip_eq {γ : ℕ} {s : Scene} {u : U}
    (h : ∀ z ∈ s.setup.sensors, Safe γ (u.uncurry z))
    (v w : U) {t x} (hx : Safe γ (u t x)) :
    (clip γ).d2eval s u v w t x = s.d2F u v w t x ∧
    (clip γ).d2Cfull s u v w t x = s.d2C u v w t x

  /-- Constraint variation along genuinely nonlinear paths. -/
  gauge_path {s : Scene} (hs : Shape 2 s)
    {f : ℝ → U} {r : ℝ} {v : U}
    (h : ∀ z, ContDiffAt ℝ 2 (fun p : ℝ × V 4 => (f p.1).uncurry p.2) (r, z))
    (hg : ∀ z, Reduced.Good ((f r).uncurry z))
    (hv : ∀ z, HasDerivAt (fun a => (f a).uncurry z) (v.uncurry z) r)
    (z : V 4) :
    DifferentiableAt ℝ (fun p : ℝ × V 4 => (s.C (f p.1)).uncurry p.2) (r, z) ∧
    HasDerivAt (fun a => (s.C (f a)).uncurry z) ((s.dC (f r) v).uncurry z) r

  -- Higher variations.

  mix_wave (γ : ℕ) {s : Scene} {P : ℝ} (hs : Shape 2 s) (hp : s.Periodic P) :
    MixTwo ((clip γ).eval s) ((clip γ).deval s) ((clip γ).d2eval s)

  mix_gauge (γ : ℕ) {s : Scene} {P : ℝ} (hs : Shape 2 s) (hp : s.Periodic P) :
    MixTwo ((clip γ).Cfull s) ((clip γ).dCfull s) ((clip γ).d2Cfull s)

  smooth_cyclic (γ : ℕ) {s : Scene} {P : ℝ} {k : ℕ} (hs : Shape (k+1 : ℕ∞) s)
    (hp : s.Periodic P) (hk : 1 ≤ k) :
    SmoothSystem (Cyclic P (k+2)) (Cyclic P k) (Cyclic P k) (Cyclic P k) (clip γ) s

  csend_bound {s : Scene} {P : ℝ} {k : ℕ} (hs : Shape (k+1 : ℕ∞) s)
    (hp : s.Periodic P) :
    ∃ C : ℝ, ∀ v A, Cyclic P 1 v A → Cyclic P k (s.csend v) (C*A)

  usend_bound {s : Scene} {P : ℝ} {k : ℕ} (hs : Shape (k+1 : ℕ∞) s)
    (hp : s.Periodic P) :
    ∃ C : ℝ, ∀ v A, Cyclic P 1 v A → Cyclic P k (s.usend v) (C*A)

  /-- Slot formula for higher mixed derivatives. -/
  mix (γ : ℕ) {s : Scene} {P : ℝ} (hs : Shape 2 s) (hp : s.Periodic P)
    {α E : Type} [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → U} {x : E} (v : α → E) {S : Finset α} (h : S.Nonempty)
    (hf : (Iso 3 univ).CdAt S.card f x) :
    mixMap₂ v (fun y => (clip γ).eval s (f y)) x S =
      (clip γ).deval s (f x) (mixMap₂ v f x S) +
      Slots.src (clip γ) s (f x) (mixMap₂ v f x) S

end Stabilization.Taylor

end
end

end OAI.MathematicalPhysics.VacuumCollapse
