module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationFlow
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Run.Playable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Calibration rank and its stability

The interfaces to station geometry, `ActAPI` and `OcclusionAPI`, are
at the end. Most of the file develops the rank argument in general form,
assuming the geometric inputs about continuation and regularity as needed.

At an exact tuned station, a built periodic or unit-twist play automatically
has high regularity through I. It continues uniquely through E for any
compatible slot variations. We package these properties in `Poised`, and derive
linearity for the joint rank problem and a way to fill in the test at twist 1.
We also provide linear-map representatives for the allocator and other output
rows, for use on more general configurations. See Hc7, Xm.

* `Poised` packages the properties; the interface gives
  a source at a tuned point. The algebra here only needs those properties.
* On the real side (`Hit`), `Poised.hit_iff` eliminates the E solution,
  and on the complex side (`Sustained`), `Poised.sustained_iff`.
  This makes linear closure immediate, including the output identities.
  In particular a periodic rank test has a free complexification
  (`Joint.sweeps_one`).
* Persistence reduces to continuation column by column, using openness
  of rank. See `Joint.ev_of_following`, `near_notes`, etc.
-/

set_option autoImplicit false

public section

noncomputable section

section
namespace Run
open SmoothBranching SmoothBranching.Stab

open Branching.EAlg SmoothBranching.EAlg Set Branching.Ha SmoothBranching.Ha
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf}

local notation "G" => Ground (Ten ℝ)

/-! ## Linear representatives -/

section

open Branching.Stab.MR SmoothBranching.Stab.MR

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private def realize (S : Submodule ℝ E) (f : E → F) : E →ₗ[ℝ] F :=
  Classical.epsilon fun L => ∀ x ∈ S, L x = f x

private theorem realize_apply (S : Submodule ℝ E) (f : E → F)
    (hf : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, f (a • x + b • y) = a • f x + b • f y)
    {x} (hx : x ∈ S) : realize S f x = f x := by
  let L : S →ₗ[ℝ] F :=
    { toFun := fun z => f z
      map_add' := fun u v => by simpa using hf _ u.2 _ v.2 1 1
      map_smul' := fun a u => by simpa using hf _ u.2 _ u.2 a 0 }
  obtain ⟨M, hM⟩ := L.exists_extend
  have he : ∃ N : E →ₗ[ℝ] F, ∀ x ∈ S, N x = f x :=
    ⟨M, fun _ hx => LinearMap.congr_fun hM ⟨_, hx⟩⟩
  exact Classical.epsilon_spec he x hx

private def continuousSpace : Submodule ℝ (G × Slots ℝ) where
  carrier := {x | Continuous x.1.uncurry}
  zero_mem' := continuous_const
  add_mem' h k := Continuous.add h k
  smul_mem' a _ h := Continuous.const_smul h a

-- Define from less than a full station to make it easy to reuse rows.

def Rows.alloc (e : Setup) : G × Slots ℝ →ₗ[ℝ] Slots ℝ :=
  realize continuousSpace fun p => (e.expand p.2).output p.1

/-- Linear representative for allocator outputs; also works for nonperiodic data. -/
@[expose] def alloc (s : Run θ) : G × Slots ℝ →ₗ[ℝ] Slots ℝ :=
  Rows.alloc s.east

variable {s : Run θ}

theorem alloc_apply (hr : ∀ i, Continuous (s.east.recvA i).uncurry)
    {dv : G} (hv : Continuous dv.uncurry) (ξ : Slots ℝ) :
    s.alloc (dv, ξ) = (s.east.expand ξ).output dv := by
  refine realize_apply continuousSpace _ ?_ hv
  rintro ⟨v, x⟩ (hv : Continuous v.uncurry) ⟨w, y⟩ (hw : Continuous w.uncurry) a b
  change s.east.readA (a • v + b • w) + (a • x + b • y)
    = a • (s.east.readA v + x) + b • (s.east.readA w + y)
  rw [smul_add, smul_add, add_add_add_comm (a • s.east.readA v)]
  refine congrArg (· + _) ?_
  funext n i
  let st := s.east.span
  let f : G → Ground ℝ := fun z t x => s.east.recvA i t x ⬝ᵥ z t x
  change sample st n (f _) = a • sample st n (f v) + b • sample st n (f w)
  have hv : sampleCont st n (f v) := sampleCont_dot (hr _) (fun _ _ _ => hv.continuousAt)
  have hw : sampleCont st n (f w) := sampleCont_dot (hr _) (fun _ _ _ => hw.continuousAt)
  rw [← sample_smul, ← sample_smul, ← sample_add (hv.smul a) (hw.smul b)]
  refine congrArg _ (funext fun t => funext fun x => ?_)
  simp [f, dotProduct_add, dotProduct_smul]

private def tuneSpace : Submodule ℝ G where
  carrier := {x | Clean 100 univ x}
  zero_mem' := clean_zero
  add_mem' h k := Clean.add h k
  smul_mem' a _ h := Clean.smul h a

def Rows.tune (r : Gear.Rack) (u : G) : G →ₗ[ℝ] (r.nodes → ℝ) :=
  realize tuneSpace (diffD r u)

@[expose] def dtuneMap (s : Run θ) (c : Cmd) : G →ₗ[ℝ] (c.rack.nodes → ℝ) :=
  Rows.tune c.rack s.u

local notation "Knobs" => Hb.Knob → ℝ

private def meterSpace (c : Cmd) : Submodule ℝ (G × G × Slots ℝ × (Knobs)) where
  carrier := {p | Clean (depth c) univ p.1 ∧ Clean (depth c) univ p.2.1 ∧
    Function.Periodic p.1 c.job.P}
  zero_mem' := ⟨clean_zero, clean_zero, fun _ => rfl⟩
  add_mem' h k := ⟨h.1.add k.1, h.2.1.add k.2.1, h.2.2.add k.2.2⟩
  smul_mem' a _ h := ⟨h.1.smul a, h.2.1.smul a, h.2.2.comp (a • ·)⟩

local notation "Args" => G × G × Slots ℝ × (Knobs)

-- Same formula as doutputs.

private def raw (c : Cmd) (e : Setup) (u v : G)
    (du dv : G) (ξ : Slots ℝ) (k : Knobs) : Meter → ℝ
  | .row r => c.drow (met u) (dmet u du) k r
  | .alloc i => (e.expand ξ).output dv i.1 i.2
  | .pin i => c.device.dval (met v) c.knobs (dmet v dv) k i

def Rows.meter (c : Cmd) (e : Setup) (u v : G) (P : ℝ) :
    Args →ₗ[ℝ] Volts (Stab.board c.job (e.cells P) c.device.rows) :=
  realize (meterSpace c) (fun p i => raw c e u v p.1 p.2.1 p.2.2.1 p.2.2.2 i)

@[expose] def doutputsMap (s : Run θ) (c : Cmd) :
    G × G × Slots ℝ × (Knobs) →ₗ[ℝ] Volts (s.board c) :=
  Rows.meter c s.east s.u s.v s.P

variable {c : Cmd} {du dv : G}

theorem dtuneMap_apply (h : Licensed c.rack s.u) (hu : Clean 100 univ du) :
    s.dtuneMap c du = s.dtune c.rack du :=
  realize_apply tuneSpace _ (fun _ hv _ hw =>
    h.linear (Clean.mono hv (subset_univ _)) (Clean.mono hw (subset_univ _))) hu

theorem doutputsMap_apply [MeterAPI] {U} (h : Arms U s c)
    (hu : Clean (depth c) univ du) (hv : Clean (depth c) univ dv)
    (hp : Function.Periodic du c.job.P) (ξ : Slots ℝ) (k : Knobs) :
    s.doutputsMap c (du, dv, ξ, k) = fun i : s.board c => s.doutputs c du dv ξ k i :=
  realize_apply (meterSpace c) _ (fun _ hu _ hv a b => funext fun i =>
    h.linear hu.1 hu.2.1 hv.1 hv.2.1 hu.2.2 hv.2.2 _ _ _ _ a b i.2) ⟨hu, hv, hp⟩

open Classical in
private def extendRows {ι : Type} (l : Finset ι) : (l → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => if h : i ∈ l then LinearMap.proj ⟨i, h⟩ else 0

private theorem extendRows_apply {ι : Type} (l : Finset ι) (x : l → ℝ) (i : l) :
    extendRows l x i = x i := by
  rw [extendRows, LinearMap.pi_apply, dite_eq_left i.2]
  rfl

def Rows.desk (c : Cmd) (e : Setup) (u v : G) (P : ℝ) :
    Args →ₗ[ℝ] (Code.Node → ℝ) × (Meter → ℝ) :=
  (extendRows _ ∘ₗ Rows.tune c.rack u ∘ₗ LinearMap.fst ..).prod
    (extendRows _ ∘ₗ Rows.meter c e u v P)

/-- Linear representatives in station-independent target spaces. -/
@[expose] def desk (s : Run θ) (c : Cmd) :
    Args →ₗ[ℝ] (Code.Node → ℝ) × (Meter → ℝ) :=
  Rows.desk c s.east s.u s.v s.P

theorem desk_fst_map (s : Run θ) (c : Cmd) (p : Args) (i : c.rack.nodes) :
    (s.desk c p).1 i = s.dtuneMap c p.1 i :=
  extendRows_apply _ _ i

theorem desk_snd_map (s : Run θ) (c : Cmd) (p : Args) (i : s.board c) :
    (s.desk c p).2 i = s.doutputsMap c p i :=
  extendRows_apply _ _ i

theorem desk_fst (h : Licensed c.rack s.u) (hu : Clean 100 univ du)
    (dv : G) (ξ : Slots ℝ) (k : Knobs) (i : c.rack.nodes) :
    (s.desk c (du, dv, ξ, k)).1 i = s.dtune c.rack du i :=
  (s.desk_fst_map ..).trans (congrFun (dtuneMap_apply h hu) i)

theorem desk_snd [MeterAPI] {U} (h : Arms U s c)
    (hu : Clean (depth c) univ du) (hv : Clean (depth c) univ dv)
    (hp : Function.Periodic du c.job.P) (ξ : Slots ℝ) (k : Knobs)
    {i} (hi : i ∈ s.board c) :
    (s.desk c (du, dv, ξ, k)).2 i = s.doutputs c du dv ξ k i :=
  (s.desk_snd_map c _ ⟨i, hi⟩).trans (congrFun (doutputsMap_apply h hu hv hp ξ k) ⟨i, hi⟩)

end

/-! ## Complex allocator -/

private def zipCx {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] :
    Cx E × Cx F →ₗ[ℂ] Cx (E × F) where
  toFun p := Cx.ofLinear (p.1.toLinear.prod p.2.toLinear)
  map_add' _ _ := Cx.ext fun _ => rfl
  map_smul' _ _ := Cx.ext fun _ => rfl

def Rows.allocCx (e : Setup) : Cx G × Cx (Slots ℝ) →ₗ[ℂ] Cx (Slots ℝ) :=
  (Cx.map (Rows.alloc e)).comp zipCx

@[expose] def allocCx (s : Run θ) : Cx G × Cx (Slots ℝ) →ₗ[ℂ] Cx (Slots ℝ) :=
  Rows.allocCx s.east

theorem allocCx_apply (s : Run θ) (v : Cx G) (ξ : Cx (Slots ℝ)) (w : ℂ) :
    s.allocCx (v, ξ) w = s.alloc (v w, ξ w) := by exact rfl

def Rows.allocZ (e : Setup) : Cx G × Cx (Slots ℝ) →ₗ[ℂ] (ℤ × ℕ → ℂ) :=
  LinearMap.pi fun i =>
    Cx.realEquiv.symm.toLinearMap ∘ₗ
      Cx.map (LinearMap.proj i.2 ∘ₗ LinearMap.proj i.1) ∘ₗ Rows.allocCx e

@[expose] def allocZ (s : Run θ) : Cx G × Cx (Slots ℝ) →ₗ[ℂ] (ℤ × ℕ → ℂ) :=
  Rows.allocZ s.east

theorem allocZ_apply (s : Run θ) (v : Cx G) (ξ : Cx (Slots ℝ)) (i : ℤ × ℕ) :
    s.allocZ (v, ξ) i = ⟨s.alloc (v.re, ξ.re) i.1 i.2, s.alloc (v.im, ξ.im) i.1 i.2⟩ := by exact rfl

theorem re_allocZ (s : Run θ) (v : Cx G) (ξ : Cx (Slots ℝ))
    (i : ℤ × ℕ) (w : ℂ) :
    (w * s.allocZ (v, ξ) i).re = s.alloc (v w, ξ w) i.1 i.2 := by
  rw [← smul_eq_mul, ← Pi.smul_apply, ← map_smul]
  change (s.allocZ (w • v, w • ξ) i).re = _
  simp only [allocZ_apply, Cx.re, Cx.smul_apply, one_mul]

variable {s : Run θ} {c : Cmd}

theorem playsOut_iff {v : Cx G}
    (hr : ∀ i, Continuous (s.east.recvA i).uncurry)
    (hv : ∀ w, Continuous (v w).uncurry)
    {ξ : Cx (Slots ℝ)} {b : ℤ × ℕ → ℂ} :
    s.PlaysOut v ξ b ↔ EqOn (s.allocZ (v, ξ)) b ↑(s.east.cells s.P) := by
  constructor
  · intro h i hi
    have hs (w : ℂ) : (w * s.allocZ (v, ξ) i).re = (w * b i).re := by
      rw [re_allocZ, alloc_apply hr (hv _), h w i hi]
    exact Complex.ext (by simpa using hs 1) (by simpa using hs (-Complex.I))
  · intro h w i hi
    rw [← alloc_apply hr (hv _), ← re_allocZ, h hi]

theorem validTwist_allocCx (hr : ∀ i, Continuous (s.east.recvA i).uncurry)
    (hp : s.east.Periodic s.P) {pad : ℝ} (ht : s.east.Timed pad)
    {v : Cx G} {ξ : Cx (Slots ℝ)} {z : ℂ}
    (hv : ∀ w, Continuous (v w).uncurry)
    (h : ∀ w t, v w (t + s.P) = v (w * z) t)
    (hξ : s.east.ValidTwist s.P z ξ) :
    s.east.ValidTwist s.P z (s.allocCx (v, ξ)) where
  shift w n := by
    rw [allocCx_apply, allocCx_apply, alloc_apply hr (hv w), alloc_apply hr (hv (w * z))]
    have hae : s.east.readA (v w) (n + s.east.reps s.P) = s.east.readA (v (w * z)) n := by
      simpa only [one_mul, Int.cast_one, h] using hp.readA_shift (v w) 1 n
    exact congrArg₂ (· + ·) hae (hξ.shift w n)
  zero w n i hi := by
    rw [allocCx_apply, alloc_apply hr (hv w)]
    change s.east.readA (v w) n i + ξ w n i = 0
    rw [ht.readA_zero (v w) _ hi, hξ.zero w n i hi, add_zero]

/-! ## Station hypotheses -/

open Branching.Stab.MR SmoothBranching.Stab.MR

/-- Restriction of linearized play through the shrinking chamber. -/
structure Westward (s : Run θ) (du : G) : Prop where
  smooth : (Ground.Iso (θ.S * 97 / 100) univ).mem du
  per : du.Per univ
  canon (t : ℝ) : canonI (du t) = du t
  solves (t : ℝ) (x : V 3) : x ∈ ki → s.setup.shrink.dF s.u du t x = 0

/-- The variation through E determined by field variation through I
and variation of allocator schedule. -/
@[expose] def nextE (s : Run θ) : G × Slots ℝ →ₗ[ℝ] G :=
  Extension.tangent s.cap ⟨⟨s.east, s.xi, s.u⟩, s.v⟩

variable [Tracks]

/-- Properties available at an exact tuned station for linear work with rank.
Includes the linear realization of meter outputs and regularity high enough
for differentiating the outputs.
-/
structure Poised (s : Run θ) (c : Cmd) : Prop where
  east : s.east.Periodic s.P
  timed : ∃ pad, s.east.Timed pad
  period : c.job.P = s.P
  arms : ∃ U, Arms U s c
  meter {du dv}
      (hu : Clean (depth c) univ du) (hv : Clean (depth c) univ dv)
      (hp : Function.Periodic du c.job.P) (ξ k) :
    s.doutputsMap c (du, dv, ξ, k) = fun i : s.board c => s.doutputs c du dv ξ k i
  west_clean {du} (hu : s.Westward du) : Clean (depth c) univ du
  east_clean {du dv ξ} (hv : s.Eastward du dv ξ) : Clean (depth c) univ dv
  loop {p g} (hp : Page.Built θ p) (hg : s.Loop p g) : s.Westward g.u
  wind {z p g} (hz : ‖z‖ = 1) (hp : ∀ w, Page.Built θ (p w)) (hg : s.Wind z p g)
      (w) : s.Westward (g w).u
  response {du dv ξ} (hu : s.Westward du) (hx : slotsGauge.mem ξ) :
    s.Eastward du dv ξ ↔ dv = s.nextE (du, ξ)
  shift {du ξ} (hu : s.Westward du) (hx : slotsGauge.mem ξ) (t) :
    s.nextE (fun r => du (r + s.P), fun n => ξ (n - (s.east.reps s.P : ℤ))) t =
      s.nextE (du, ξ) (t - s.P)
  loop_zero : s.Loop 0 0
  loop_add {p g p' g'} : s.Loop p g → s.Loop p' g' → s.Loop (p + p') (g + g')
  loop_smul {p g} : s.Loop p g → ∀ a : ℝ, s.Loop (a • p) (a • g)
  wind_zero {z} : s.Wind z 0 0
  wind_add {z p g p' g'} :
    s.Wind z p g → s.Wind z p' g' → s.Wind z (p + p') (g + g')
  wind_smul {z p g} : s.Wind z p g → ∀ a : ℂ, s.Wind z (a • p) (a • g)
  single {p g} : s.Loop p g → s.Wind 1 (Cx.single p) (Cx.single g)
  probe {p g} : s.Wind 1 p g → ∀ w, s.Loop (p w) (g w)

namespace Poised

variable (hh : s.Poised c)
include hh

theorem licensed : Licensed c.rack s.u :=
  let ⟨_, h⟩ := hh.arms; h.licensed

theorem recv (i) : Continuous (s.east.recvA i).uncurry :=
  let ⟨_, h⟩ := hh.arms
  continuous_iff_continuousAt.mpr fun _ => (h.recvA i _ trivial).continuousAt

end Poised

/-! ## Extension for periodic rank -/

omit [Tracks] in
theorem valid_single {e : Setup} {P : ℝ} {ξ : Slots ℝ} (h : e.Valid P ξ) :
    e.ValidTwist P 1 (Cx.single ξ) where
  shift w n := by rw [mul_one, Cx.single_apply]; exact (h.smul w.re).1 n
  zero w n i hi := by rw [Cx.single_apply]; exact (h.smul w.re).2 n i hi

omit [Tracks] in
theorem slots_mem_twist {e : Setup} {P : ℝ} {z : ℂ} (hp : e.Periodic P)
    (hz : ‖z‖ = 1) {ξ : Cx (Slots ℝ)} (hx : e.ValidTwist P z ξ) (w) :
    slotsGauge.mem (ξ w) := by
  obtain ⟨R, h⟩ := hx.exists_bound hp.reps_pos hz
  have : 0 ≤ ‖w‖ * R := (norm_nonneg _).trans (h w 0 0)
  exact ⟨_, this, fun n => ⟨this, h w n⟩⟩

omit [Tracks] in
theorem slots_mem {e : Setup} {P : ℝ} (hp : e.Periodic P)
    {ξ : Slots ℝ} (hx : e.Valid P ξ) : slotsGauge.mem ξ := by
  simpa using slots_mem_twist hp (by simp) (valid_single hx) 1

section

variable {p : Page} {e : Entry} {g : Song θ} {dv : G}

theorem periodic_u {s : Take θ} (h : s.Loop p g) :
    Function.Periodic g.u s.P := by
  intro t
  have k := congrArg (fun g => g.u t) h.2.1
  simpa using k

namespace Hit

variable (h : s.Hit c e g dv)
include h

theorem periodic_u : Function.Periodic g.u s.P :=
  Run.periodic_u h.loop

variable (hh : s.Poised c)
include hh

theorem west : s.Westward g.u :=
  hh.loop h.tape h.loop

theorem clean_u : Clean (depth c) univ g.u :=
  hh.west_clean (h.west hh)

theorem clean_v : Clean (depth c) univ dv :=
  hh.east_clean h.east

theorem valid_output : s.east.Valid s.P ((s.east.expand e.2.1).output dv) :=
  let ⟨_, ht⟩ := hh.timed
  (hh.east.readA_valid ht h.periodic).add h.valid

theorem nextE : dv = s.nextE (g.u, e.2.1) :=
  (hh.response (h.west hh) (slots_mem hh.east h.valid)).mp h.east

end Hit

namespace Poised

variable (hh : s.Poised c)
include hh

theorem mk_hit (hp : Page.Built θ e.1) (hx : s.east.Valid s.P e.2.1)
    (hk : ∀ k, k ∉ c.adjust → e.2.2 k = 0) (hg : s.Loop e.1 g) :
    s.Hit c e g (s.nextE (g.u, e.2.1)) := by
  have hw := hh.loop hp hg
  have hm := slots_mem hh.east hx
  refine ⟨hp, hx, hk, hg, fun t => ?_, (hh.response hw hm).mpr rfl⟩
  have h := hh.shift hw hm (t + s.P)
  rw [show (fun r => g.u (r + s.P)) = g.u from funext (periodic_u hg),
    show (fun n => e.2.1 (n - (s.east.reps s.P : ℤ))) = e.2.1 from funext hx.1.sub_eq,
    add_sub_cancel_right] at h
  exact h

theorem hit_iff : s.Hit c e g dv ↔
    Page.Built θ e.1 ∧ s.east.Valid s.P e.2.1 ∧
      (∀ k, k ∉ c.adjust → e.2.2 k = 0) ∧ s.Loop e.1 g ∧ dv = s.nextE (g.u, e.2.1) :=
  ⟨fun h => ⟨h.tape, h.valid, h.knobs, h.loop, h.nextE hh⟩,
    by rintro ⟨p, x, k, l, rfl⟩; exact hh.mk_hit p x k l⟩

theorem ex_hit (hp : Page.Built θ e.1) (hx : s.east.Valid s.P e.2.1)
    (hk : ∀ k, k ∉ c.adjust → e.2.2 k = 0) (hg : s.Loop e.1 g) :
    ∃ dv, s.Hit c e g dv :=
  ⟨_, hh.mk_hit hp hx hk hg⟩

theorem loop_hit (hp : Page.Built θ p) (hg : s.Loop p g) :
    ∃ dv, s.Hit c (p, 0, 0) g dv :=
  hh.ex_hit hp Setup.valid_zero (by intros; rfl) hg

theorem hit_zero : s.Hit c 0 0 0 :=
  hh.hit_iff.mpr ⟨Page.built_zero _, Setup.valid_zero, by intros; rfl,
    hh.loop_zero, (map_zero s.nextE).symm⟩

end Poised

/-! ## Periodic linearity -/

namespace Hit

variable {e' : Entry} {g' : Song θ} {dv' : G}

theorem add (h : s.Hit c e g dv) (h' : s.Hit c e' g' dv') (hh : s.Poised c) :
    s.Hit c (e + e') (g + g') (dv + dv') := by
  refine hh.hit_iff.mpr ⟨h.tape.add h'.tape, h.valid.add h'.valid, ?_,
    hh.loop_add h.loop h'.loop, ?_⟩
  · intro k hk; change e.2.2 k + e'.2.2 k = 0; rw [h.knobs _ hk, h'.knobs _ hk, add_zero]
  · rw [h.nextE hh, h'.nextE hh, ← map_add]
    rfl

theorem smul (h : s.Hit c e g dv) (hh : s.Poised c) (a : ℝ) :
    s.Hit c (a • e) (a • g) (a • dv) := by
  refine hh.hit_iff.mpr ⟨h.tape.smul a, h.valid.smul a, ?_, hh.loop_smul h.loop a, ?_⟩
  · intro k hk; change a • e.2.2 k = 0; rw [h.knobs _ hk, smul_zero]
  · rw [h.nextE hh, ← map_smul]
    rfl

variable {ι : Type*}

theorem sum (hh : s.Poised c) {l : Finset ι}
    {e : ι → Entry} {g : ι → Song θ} {dv : ι → G}
    (h : ∀ i ∈ l, s.Hit c (e i) (g i) (dv i)) :
    s.Hit c (∑ i ∈ l, e i) (∑ i ∈ l, g i) (∑ i ∈ l, dv i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using hh.hit_zero
  | insert _ _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (by simp)).add (ih fun _ hi => h _ (by simp [hi])) hh

end Hit

/-- Combined rows, on plays. -/
@[expose] def hitMap (s : Run θ) (c : Cmd) :
    Entry × Song θ × G →ₗ[ℝ] (c.rack.nodes → ℝ) × Volts (s.board c) where
  toFun p := (s.dtuneMap c p.2.1.u, s.doutputsMap c (p.2.1.u, p.2.2, p.1.2))
  map_add' p q := Prod.ext (map_add (s.dtuneMap c) _ _)
    (map_add (s.doutputsMap c) (p.2.1.u, p.2.2, p.1.2) (q.2.1.u, q.2.2, q.1.2))
  map_smul' r p := Prod.ext (map_smul (s.dtuneMap c) r _)
    (map_smul (s.doutputsMap c) r (p.2.1.u, p.2.2, p.1.2))

namespace Hit

theorem dtune_eq (h : s.Hit c e g dv) (hh : s.Poised c) :
    s.dtune c.rack g.u = (s.hitMap c (e, g, dv)).1 :=
  (dtuneMap_apply hh.licensed ((h.clean_u hh).of_le (depth_ge _))).symm

theorem doutputs_eq (h : s.Hit c e g dv) (hh : s.Poised c)
    {i} (hi : i ∈ s.board c) :
    s.doutputs c g.u dv e.2.1 e.2.2 i = (s.hitMap c (e, g, dv)).2 ⟨i, hi⟩ :=
  congrFun (hh.meter (h.clean_u hh) (h.clean_v hh)
    (hh.period.symm ▸ h.periodic_u) _ _).symm ⟨i, hi⟩

variable {e' : Entry} {g' : Song θ} {dv' : G}

theorem dtune_zero (hh : s.Poised c) :
    s.dtune c.rack 0 = 0 :=
  (hh.hit_zero.dtune_eq hh).trans (congrArg Prod.fst (map_zero (s.hitMap c)))

theorem dtune_add (h : s.Hit c e g dv) (h' : s.Hit c e' g' dv') (hh : s.Poised c) :
    s.dtune c.rack (g + g').u = s.dtune c.rack g.u + s.dtune c.rack g'.u := by
  rw [(h.add h' hh).dtune_eq hh, h.dtune_eq hh, h'.dtune_eq hh]
  exact congrArg Prod.fst (map_add (s.hitMap c) (e, g, dv) (e', g', dv'))

theorem dtune_smul (h : s.Hit c e g dv) (hh : s.Poised c) (a : ℝ) :
    s.dtune c.rack (a • g).u = a • s.dtune c.rack g.u := by
  rw [(h.smul hh a).dtune_eq hh, h.dtune_eq hh]
  exact congrArg Prod.fst (map_smul (s.hitMap c) a (e, g, dv))

variable {i : Meter}

theorem doutputs_zero (hh : s.Poised c) (hi : i ∈ s.board c) :
    s.doutputs c 0 0 0 0 i = 0 :=
  (hh.hit_zero.doutputs_eq hh hi).trans
    (congrFun (congrArg Prod.snd (map_zero (s.hitMap c))) ⟨i, hi⟩)

theorem doutputs_add (h : s.Hit c e g dv) (h' : s.Hit c e' g' dv') (hh : s.Poised c)
    (hi : i ∈ s.board c) :
    s.doutputs c (g + g').u (dv + dv') (e + e').2.1 (e + e').2.2 i =
      s.doutputs c g.u dv e.2.1 e.2.2 i + s.doutputs c g'.u dv' e'.2.1 e'.2.2 i := by
  rw [(h.add h' hh).doutputs_eq hh hi, h.doutputs_eq hh hi, h'.doutputs_eq hh hi]
  exact congrFun (congrArg Prod.snd (map_add (s.hitMap c) (e, g, dv) (e', g', dv'))) ⟨i, hi⟩

theorem doutputs_smul (h : s.Hit c e g dv) (hh : s.Poised c) (a : ℝ)
    (hi : i ∈ s.board c) :
    s.doutputs c (a • g).u (a • dv) (a • e).2.1 (a • e).2.2 i =
      a * s.doutputs c g.u dv e.2.1 e.2.2 i := by
  rw [(h.smul hh a).doutputs_eq hh hi, h.doutputs_eq hh hi]
  exact congrFun (congrArg Prod.snd (map_smul (s.hitMap c) a (e, g, dv))) ⟨i, hi⟩

variable {ι : Type*} {l : Finset ι} {e : ι → Entry} {g : ι → Song θ} {dv : ι → G}

omit [Tracks] in
private theorem pack_sum :
    ((∑ j ∈ l, e j), (∑ j ∈ l, g j), ∑ j ∈ l, dv j) = ∑ j ∈ l, (e j, g j, dv j) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
  · rw [Prod.snd_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]

theorem dtune_sum (hh : s.Poised c)
    (h : ∀ j ∈ l, s.Hit c (e j) (g j) (dv j)) :
    s.dtune c.rack (∑ j ∈ l, g j).u = ∑ j ∈ l, s.dtune c.rack (g j).u := by
  rw [(sum hh h).dtune_eq hh, pack_sum, map_sum, Prod.fst_sum]
  exact Finset.sum_congr rfl fun _ hj => ((h _ hj).dtune_eq hh).symm

theorem doutputs_sum (hh : s.Poised c)
    (h : ∀ j ∈ l, s.Hit c (e j) (g j) (dv j)) (hi : i ∈ s.board c) :
    s.doutputs c (∑ j ∈ l, g j).u (∑ j ∈ l, dv j) (∑ j ∈ l, e j).2.1 (∑ j ∈ l, e j).2.2 i =
      ∑ j ∈ l, s.doutputs c (g j).u (dv j) (e j).2.1 (e j).2.2 i := by
  rw [(sum hh h).doutputs_eq hh hi, pack_sum, map_sum, Prod.snd_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ hj => ((h _ hj).doutputs_eq hh hi).symm

end Hit

end

/-! ## Twisted rank -/

section

variable {z : ℂ} {p : Cx Page} {g : Cx (Song θ)} {dv : Cx G} {ξ : Cx (Slots ℝ)}

def nextZ (s : Run θ) : Cx (Song θ) × Cx (Slots ℝ) →ₗ[ℂ] Cx G :=
  let L : Song θ →ₗ[ℝ] G := ⟨⟨Song.u, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  Cx.map (s.nextE.comp (L.prodMap LinearMap.id)) ∘ₗ zipCx

omit [Tracks] in
theorem nextZ_apply (s : Run θ) (g : Cx (Song θ)) (ξ : Cx (Slots ℝ)) (w : ℂ) :
    s.nextZ (g, ξ) w = s.nextE ((g w).u, ξ w) := by exact rfl

theorem shift_u {s : Take θ} (h : s.Wind z p g) (w : ℂ) (t : ℝ) :
    (g w).u (t + s.P) = (g (w * z)).u t := by
  have k := congrArg (fun G₁ => (G₁ w).u t) h.2.1
  simpa using k

namespace Sustained

theorem shift_u (h : s.Sustained z p g dv ξ) (w : ℂ) (t : ℝ) :
    (g w).u (t + s.P) = (g (w * z)).u t := Run.shift_u h.wind w t

variable (h : s.Sustained z p g dv ξ) (hh : s.Poised c)
include h hh

theorem clean_v (w : ℂ) : Clean (depth c) univ (dv w) :=
  hh.east_clean (h.east w)

theorem continuous_v (w : ℂ) : Continuous (dv w).uncurry :=
  continuous_iff_continuousAt.mpr fun _ => (h.clean_v hh w _ trivial).continuousAt

theorem alloc : s.east.ValidTwist s.P z⁻¹ (s.allocCx (dv, ξ)) :=
  let ⟨_, ht⟩ := hh.timed
  validTwist_allocCx hh.recv hh.east ht (h.continuous_v hh) h.shift h.valid

theorem output (w : ℂ) :
    (s.east.expand (ξ w)).output (dv w) = s.allocCx (dv, ξ) w :=
  (alloc_apply hh.recv (h.continuous_v hh _) _).symm.trans (s.allocCx_apply ..).symm

theorem playsOut_iff {b} :
    s.PlaysOut dv ξ b ↔ EqOn (s.allocZ (dv, ξ)) b ↑(s.east.cells s.P) :=
  Run.playsOut_iff hh.recv (h.continuous_v hh)

theorem playsOut : s.PlaysOut dv ξ (s.allocZ (dv, ξ)) :=
  (h.playsOut_iff hh).mpr (fun _ _ => rfl)

variable (hz : ‖z‖ = 1)
include hz

theorem west (w : ℂ) : s.Westward (g w).u :=
  hh.wind hz h.tape h.wind w

theorem clean_u (w : ℂ) : Clean (depth c) univ (g w).u :=
  hh.west_clean (h.west hh hz w)

theorem nextZ : dv = s.nextZ (g, ξ) := by
  refine Cx.ext fun w => ?_
  rw [nextZ_apply]
  exact (hh.response (h.west hh hz w)
    (slots_mem_twist hh.east (by simp [hz]) h.valid w)).mp (h.east w)

end Sustained

namespace Poised

variable (hh : s.Poised c) (hz : ‖z‖ = 1)
include hh hz

theorem mk_sustained (hp : ∀ w, Page.Built θ (p w)) (hx : s.east.ValidTwist s.P z⁻¹ ξ)
    (hg : s.Wind z p g) : s.Sustained z p g (s.nextZ (g, ξ)) ξ := by
  have hw := hh.wind hz hp hg
  have hm := slots_mem_twist hh.east (by simp [hz]) hx
  refine ⟨hp, hx, hg, fun w t => ?_, fun w => (hh.response (hw w) (hm w)).mpr (s.nextZ_apply ..)⟩
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  have hu : (fun r => (g (w * z⁻¹)).u (r + s.P)) = (g w).u := by
    funext r
    rw [shift_u hg, inv_mul_cancel_right₀ hn]
  have he : (fun n => ξ (w * z⁻¹) (n - (s.east.reps s.P : ℤ))) = ξ w := by
    funext n
    rw [← hx.shift, sub_add_cancel]
  have h := hh.shift (hw (w * z⁻¹)) (hm (w * z⁻¹)) (t + s.P)
  rw [hu, he, add_sub_cancel_right] at h
  rw [nextZ_apply, nextZ_apply]
  exact h

theorem sustained_iff : s.Sustained z p g dv ξ ↔
    (∀ w, Page.Built θ (p w)) ∧ s.east.ValidTwist s.P z⁻¹ ξ ∧
      s.Wind z p g ∧ dv = s.nextZ (g, ξ) :=
  ⟨fun h => ⟨h.tape, h.valid, h.wind, h.nextZ hh hz⟩,
    by rintro ⟨hp, hx, hg, rfl⟩; exact hh.mk_sustained hz hp hx hg⟩

theorem ex_sustained (hp : ∀ w, Page.Built θ (p w)) (hx : s.east.ValidTwist s.P z⁻¹ ξ)
    (hg : s.Wind z p g) : ∃ dv, s.Sustained z p g dv ξ :=
  ⟨_, hh.mk_sustained hz hp hx hg⟩

theorem wind_sustained (hp : ∀ w, Page.Built θ (p w)) (hg : s.Wind z p g) :
    ∃ dv, s.Sustained z p g dv 0 :=
  hh.ex_sustained hz hp (Setup.validTwist_zero ..) hg

theorem sustained_zero : s.Sustained z 0 0 0 0 :=
  (hh.sustained_iff hz).mpr ⟨fun _ => Page.built_zero _, Setup.validTwist_zero .., hh.wind_zero,
    (map_zero s.nextZ).symm⟩

end Poised

/-! ## Complex linearity -/

variable {p' : Cx Page} {g' : Cx (Song θ)} {dv' : Cx G} {ξ' : Cx (Slots ℝ)}
variable {ι : Type*} {l : Finset ι}

namespace Sustained

theorem add (h : s.Sustained z p g dv ξ) (h' : s.Sustained z p' g' dv' ξ')
    (hh : s.Poised c) (hz : ‖z‖ = 1) :
    s.Sustained z (p + p') (g + g') (dv + dv') (ξ + ξ') := by
  refine (hh.sustained_iff hz).mpr ⟨fun w => (h.tape w).add (h'.tape w),
    h.valid.add h'.valid, hh.wind_add h.wind h'.wind, ?_⟩
  rw [h.nextZ hh hz, h'.nextZ hh hz, ← map_add]
  rfl

theorem smul (h : s.Sustained z p g dv ξ) (hh : s.Poised c) (a : ℂ) :
    s.Sustained z (a • p) (a • g) (a • dv) (a • ξ) where
  tape w := h.tape (w * a)
  valid := h.valid.smul a
  wind := hh.wind_smul h.wind a
  shift w t := by rw [Cx.smul_apply, Cx.smul_apply, h.shift, mul_right_comm]
  east w := h.east (w * a)

theorem sum (hh : s.Poised c) (hz : ‖z‖ = 1)
    {p : ι → Cx Page} {g : ι → Cx (Song θ)} {dv : ι → Cx G} {ξ : ι → Cx (Slots ℝ)}
    (h : ∀ i ∈ l, s.Sustained z (p i) (g i) (dv i) (ξ i)) :
    s.Sustained z (∑ i ∈ l, p i) (∑ i ∈ l, g i) (∑ i ∈ l, dv i) (∑ i ∈ l, ξ i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using hh.sustained_zero hz
  | insert _ _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (by simp)).add (ih fun _ hi => h _ (by simp [hi])) hh hz

end Sustained

namespace PlaysOut

variable {b b' : ℤ × ℕ → ℂ}

omit [Tracks] in
theorem congr (h : s.PlaysOut dv ξ b) (e : EqOn b b' ↑(s.east.cells s.P)) :
    s.PlaysOut dv ξ b' :=
  fun w i hi => (h w i hi).trans (by rw [e hi])

omit [Tracks] in
theorem smul (h : s.PlaysOut dv ξ b) (a : ℂ) :
    s.PlaysOut (a • dv) (a • ξ) (a • b) :=
  fun w i hi => (h (w * a) i hi).trans (by rw [Pi.smul_apply, smul_eq_mul, mul_assoc])

omit [Tracks] in
theorem zero : s.PlaysOut 0 0 0 := by
  rintro w ⟨n, i⟩ -
  change sample s.east.span n (fun t x => s.east.recvA i t x ⬝ᵥ 0) + 0 = (w * 0).re
  simp only [dotProduct_zero, add_zero, mul_zero, Complex.zero_re]
  exact sample_zero

omit [Tracks] in
theorem add_of_continuous (h : s.PlaysOut dv ξ b) (h' : s.PlaysOut dv' ξ' b')
    (hr : ∀ i, Continuous (s.east.recvA i).uncurry)
    (hv : ∀ w, Continuous (dv w).uncurry) (hv' : ∀ w, Continuous (dv' w).uncurry) :
    s.PlaysOut (dv + dv') (ξ + ξ') (b + b') := by
  rw [playsOut_iff hr hv] at h
  rw [playsOut_iff hr hv'] at h'
  rw [playsOut_iff hr (v := dv + dv') (fun w => (hv w).add (hv' w)),
    ← Prod.mk_add_mk, map_add]
  exact fun _ hi => congrArg₂ (· + ·) (h hi) (h' hi)

theorem add (h : s.PlaysOut dv ξ b) (h' : s.PlaysOut dv' ξ' b')
    (hs : s.Sustained z p g dv ξ) (hs' : s.Sustained z p' g' dv' ξ') (hh : s.Poised c) :
    s.PlaysOut (dv + dv') (ξ + ξ') (b + b') :=
  h.add_of_continuous h' hh.recv (hs.continuous_v hh) (hs'.continuous_v hh)

theorem sum (hh : s.Poised c) (hz : ‖z‖ = 1)
    {p : ι → Cx Page} {g : ι → Cx (Song θ)} {dv : ι → Cx G} {ξ : ι → Cx (Slots ℝ)}
    {b : ι → ℤ × ℕ → ℂ}
    (hs : ∀ i ∈ l, s.Sustained z (p i) (g i) (dv i) (ξ i))
    (h : ∀ i ∈ l, s.PlaysOut (dv i) (ξ i) (b i)) :
    s.PlaysOut (∑ i ∈ l, dv i) (∑ i ∈ l, ξ i) (∑ i ∈ l, b i) := by
  have he : ((∑ i ∈ l, dv i), ∑ i ∈ l, ξ i) = ∑ i ∈ l, (dv i, ξ i) :=
    Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])
  rw [(Sustained.sum hh hz hs).playsOut_iff hh, he, map_sum]
  intro i hi
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj => ((hs j hj).playsOut_iff hh).mp (h j hj) hi

end PlaysOut

/-! ## Test at twist one -/

theorem Sustained.hit (h : s.Sustained 1 p g dv ξ) (hh : s.Poised c) (w : ℂ) :
    s.Hit c (p w, ξ w, 0) (g w) (dv w) where
  tape := h.tape w
  valid := by
    have hx := h.valid
    rw [inv_one] at hx
    exact hx.valid w
  knobs _ _ := rfl
  loop := hh.probe h.wind w
  periodic t := by simpa using h.shift w t
  east := h.east w

end

section

variable {e : Entry} {g : Song θ} {dv : G}

theorem Hit.single (h : s.Hit c e g dv) (hh : s.Poised c) :
    s.Sustained 1 (Cx.single e.1) (Cx.single g) (Cx.single dv) (Cx.single e.2.1) where
  tape w := by rw [Cx.single_apply]; exact (h.smul hh w.re).tape
  valid := by rw [inv_one]; exact valid_single h.valid
  wind := hh.single h.loop
  shift w t := by rw [inv_one, mul_one, Cx.single_apply]; exact (h.smul hh w.re).periodic t
  east w := by simp only [Cx.single_apply]; exact (h.smul hh w.re).east

omit [Tracks] in
theorem mem_board_alloc {i} (hi : i ∈ s.east.cells s.P) :
    Meter.alloc i ∈ s.board c := by
  exact (alloc_mem_board ..).mpr hi

theorem Hit.playsOut_single (h : s.Hit c e g dv) (hh : s.Poised c)
    {b : ℤ × ℕ → ℝ}
    (hb : ∀ i ∈ s.east.cells s.P, s.doutputs c g.u dv e.2.1 e.2.2 (.alloc i) = b i) :
    s.PlaysOut (Cx.single dv) (Cx.single e.2.1) (fun i => b i) := by
  intro w i hi
  rw [Cx.single_apply, Cx.single_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← hb i hi]
  exact h.doutputs_smul hh w.re (mem_board_alloc hi)

theorem Joint.sweeps_real (h : s.Joint c) (hh : s.Poised c) (b : ℤ × ℕ → ℝ) :
    ∃ p g dv dξ, s.Sustained 1 p g dv dξ ∧ s.PlaysOut dv dξ (fun i => b i) := by
  obtain ⟨_, _, _, hs, -, ho⟩ := h 0 (fun | .alloc i => b i | _ => 0)
  exact ⟨_, _, _, _, hs.single hh, hs.playsOut_single hh fun _ hi => ho _ (mem_board_alloc hi)⟩

theorem Joint.sweeps_one (h : s.Joint c) (hh : s.Poised c) : s.Sweeps 1 := by
  intro b
  obtain ⟨_, _, _, _, hr, hbr⟩ := h.sweeps_real hh (fun i => (b i).re)
  obtain ⟨_, _, _, _, hi, hbi⟩ := h.sweeps_real hh (fun i => (b i).im)
  refine ⟨_, _, _, _, hr.add (hi.smul hh Complex.I) hh (by simp), ?_⟩
  refine (hbr.add (hbi.smul Complex.I) hr (hi.smul hh _) hh).congr fun i _ => ?_
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Complex.re_add_im]

end

/-! ## Linear persistence -/

open SmoothBranching.Ultra Filter
open scoped Topology

section

variable {ι 𝕜 : Type} [Fintype ι] [NontriviallyNormedField 𝕜]

/-- A finite family spanning with controlled coefficients, in sup norm. -/
@[expose] def Loud (x : ι → ι → 𝕜) : Prop :=
  ∀ y : ι → 𝕜, ∃ a : ι → 𝕜, ‖a‖ ≤ 2 * ‖y‖ ∧ ∑ i, a i • x i = y

variable [DecidableEq ι]

omit [Tracks] in
theorem Loud.of_sum {x : ι → ι → 𝕜}
    (h : ∑ i, ‖Pi.single i 1 - x i‖ ≤ 1/2) : Loud x := by
  let L : (ι → 𝕜) →ₗ[𝕜] (ι → 𝕜) :=
    { toFun a := ∑ i, a i • x i
      map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' c a := by simp [Finset.smul_sum, smul_smul] }
  have bound (a : ι → 𝕜) : ‖a‖ ≤ 2 * ‖L a‖ := by
    have e : a - L a = ∑ i, a i • (Pi.single i 1 - x i) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      refine congrArg (· - L a) (funext fun j => ?_)
      simp [Finset.sum_apply, Pi.single_apply]
    have : ‖a - L a‖ ≤ ‖a‖ * (1 / 2) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left h (norm_nonneg a))
      rw [e, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun i _ => (norm_smul_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg _)
    linarith only [this, norm_sub_norm_le a (L a)]
  have surj : Function.Surjective L := by
    rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    simpa [ha] using bound a
  intro y
  obtain ⟨a, rfl⟩ := surj y
  exact ⟨a, bound a, rfl⟩

omit [Tracks] in
theorem Loud.of_near (x : Hy (ι → ι → 𝕜))
    (h : ∀ i, Near (𝓝 (Pi.single i 1)) (x i)) : Ev (Loud x) := by
  have ht : Near (𝓝 0) (∑ i, ‖Pi.single i 1 - x i‖) := by
    simpa only [Near, sub_self, norm_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ =>
        ((tendsto_const_nhds (x := Pi.single i 1)).sub (h i)).norm)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))] with _ hi
  exact Loud.of_sum hi

end

/-- All rows tested for joint rank. Rack and board are explicit, to compare points. -/
@[expose] def chords (s : Run θ) (c : Cmd) (r : Gear.Rack) (B : Finset Meter) (e : Entry)
    (g : Song θ) (dv : G) : (r.nodes ⊕ B) → ℝ :=
  Sum.elim (s.dtune r g.u) (fun i => s.doutputs c g.u dv e.2.1 e.2.2 i)

/-- The periodic rank test in finite vector coordinates. -/
theorem joint_iff : s.Joint c ↔
    ∀ x, ∃ e g dv, s.Hit c e g dv ∧ s.chords c c.rack (s.board c) e g dv = x := by
  classical
  constructor
  · intro h x
    let b i := if h : i ∈ s.board c then x (.inr ⟨i, h⟩) else 0
    obtain ⟨_, _, _, hs, ht, ho⟩ := h (fun i => x (.inl i)) b
    refine ⟨_, _, _, hs, funext ?_⟩
    rintro (i | i)
    · exact congrFun ht i
    · exact (ho _ i.2).trans (dite_eq_left i.2)
  · intro h a b
    obtain ⟨_, _, _, hs, hx⟩ := h (Sum.elim a (fun i => b i))
    exact ⟨_, _, _, hs, funext fun i => congrFun hx (.inl i),
      fun i hi => congrFun hx (.inr ⟨i, hi⟩)⟩

namespace Hit

local notation "ch" => s.chords c c.rack (s.board c)

theorem chords_smul {e g dv} (h : s.Hit c e g dv) (hh : s.Poised c) (a : ℝ) :
    ch (a • e) (a • g) (a • dv) = a • ch e g dv := by
  funext i
  cases i with
  | inl i => exact congrFun (h.dtune_smul hh a) i
  | inr i => exact h.doutputs_smul hh a i.2

theorem chords_sum (hh : s.Poised c)
    {ι : Type*} {l : Finset ι} {e : ι → Entry} {g : ι → Song θ} {dv : ι → G}
    (h : ∀ i ∈ l, s.Hit c (e i) (g i) (dv i)) :
    ch (∑ i ∈ l, e i) (∑ i ∈ l, g i) (∑ i ∈ l, dv i) =
      ∑ i ∈ l, ch (e i) (g i) (dv i) := by
  funext i
  rw [Finset.sum_apply]
  cases i with
  | inl i => exact (congrFun (dtune_sum hh h) i).trans (Finset.sum_apply ..)
  | inr i => exact doutputs_sum hh h i.2

end Hit

theorem Joint.of_loud {r : Gear.Rack} {B : Finset Meter} (hh : s.Poised c)
    (hr : c.rack = r) (hb : s.board c = B)
    {e : (r.nodes ⊕ B) → Entry} {g : (r.nodes ⊕ B) → Song θ} {dv : (r.nodes ⊕ B) → G}
    (hs : ∀ i, s.Hit c (e i) (g i) (dv i))
    (hl : Loud (fun i => s.chords c r B (e i) (g i) (dv i))) :
    s.Joint c := by
  subst r B
  rw [joint_iff]
  intro x
  obtain ⟨a, -, hx⟩ := hl x
  have ht : ∀ i ∈ Finset.univ, s.Hit c (a i • e i) (a i • g i) (a i • dv i) :=
    fun i _ => (hs i).smul hh _
  refine ⟨_, _, _, Hit.sum hh ht, ?_⟩
  rw [Hit.chords_sum hh ht]
  exact Eq.trans (Finset.sum_congr rfl fun i _ => (hs i).chords_smul hh _) hx

section

variable {t : Hy (Run θ)} {a : Hy Cmd}

/-- Persistence of periodic rank from continuation of individual solutions. -/
theorem Joint.ev_of_chords (h : s.Joint c) (hp : Ev (t.Poised a))
    (hr : Ev (a.rack = c.rack)) (hb : Ev (t.board a = s.board c))
    (cont : ∀ {e g dv}, s.Hit c e g dv →
      ∃ (e' : Hy Entry) (g' : Hy (Song θ)) (dv' : Hy G), Ev (t.Hit a e' g' dv') ∧
        Near (𝓝 (s.chords c c.rack (s.board c) e g dv))
          (t.chords a c.rack (s.board c) e' g' dv')) :
    Ev (t.Joint a) := by
  classical
  have step (i : c.rack.nodes ⊕ s.board c) :
      ∃ (e' : Hy Entry) (g' : Hy (Song θ)) (dv' : Hy G), Ev (t.Hit a e' g' dv') ∧
        Near (𝓝 (Pi.single i 1)) (t.chords a c.rack (s.board c) e' g' dv') := by
    obtain ⟨_, _, _, hs, hx⟩ := joint_iff.mp h (Pi.single i 1)
    rw [← hx]
    exact cont hs
  choose e g dv hs hx using step
  have hi : Ev (∀ i, t.Hit a (e i) (g i) (dv i)) := eventually_all.mpr hs
  have hl := Loud.of_near (fun i => t.chords a c.rack (s.board c) (e i) (g i) (dv i)) hx
  filter_upwards [hp, hr, hb, hi, hl] with _ hp hr hb hi hl
  exact Joint.of_loud hp hr hb hi hl

/-- It suffices to continue fixed Hits with slot and knob variations unchanged. -/
theorem Joint.ev_of_following [MeterAPI] (h : s.Joint c) (hh : s.Poised c)
    (hp : Ev (t.Poised a)) (ht : Following s c t a)
    (hc : Ev (t.east.cells t.P = s.east.cells s.P))
    (cont : ∀ {e g dv}, s.Hit c e g dv →
      ∃ (p' : Hy Page) (g' : Hy (Song θ)) (dv' : Hy G), Ev (t.Hit a (p', e.2) g' dv') ∧
        Approach (depth c) univ uf (fun _ => g'.u) g.u ∧ Approach (depth c) univ uf (@dv') dv) :
    Ev (t.Joint a) := by
  apply h.ev_of_chords hp
  · filter_upwards [ht.job, ht.kit] with _ hj hk
    unfold Cmd.rack
    rw [hj, hk]
  · filter_upwards [ht.job, hc, ht.device] with _ hj hc hd
    unfold board
    rw [hj, hc, hd]
  intro e g dv hs
  obtain ⟨_, _, _, h', hu, hv⟩ := cont hs
  refine ⟨_, _, _, h', tendsto_pi_nhds.mpr ?_⟩
  rintro (i | i)
  · apply tendsto_pi_nhds.mp (hh.licensed.tendsto_diff
      ((ht.u.of_le (depth_ge c)).mono (subset_univ _))
      ((hu.of_le (depth_ge c)).mono (subset_univ _))) i
  · obtain ⟨_, ha⟩ := hh.arms
    exact ha.tends_d (x := e.2.1) (xi := e.2.1) (k := e.2.2) (ki := e.2.2) ht hu hv
      tendsto_const_nhds (fun _ _ => tendsto_const_nhds)
      (by
        filter_upwards [h', ht.P] with _ hs hP
        rw [hh.period, ← hP]
        exact hs.periodic_u) i.2

end

/-! ## Twisted output columns -/

/-- The twisted output rows, with cell index set explicit for comparison. -/
@[expose] def notes (s : Run θ) (C : Finset (ℤ × ℕ)) : Cx G × Cx (Slots ℝ) →ₗ[ℂ] (C → ℂ) :=
  LinearMap.pi fun i => LinearMap.proj i.val ∘ₗ s.allocZ

variable {z : ℂ} {p : Cx Page} {g : Cx (Song θ)} {dv : Cx G} {ξ : Cx (Slots ℝ)}

theorem Sustained.playsOut_iff_notes (h : s.Sustained z p g dv ξ) (hh : s.Poised c) {b} :
    s.PlaysOut dv ξ b ↔ s.notes (s.east.cells s.P) (dv, ξ) =
      fun i : (s.east.cells s.P) => b i :=
  (h.playsOut_iff hh).trans ⟨fun h => funext fun i => h i.2,
    fun h i hi => congrFun h ⟨i, hi⟩⟩

theorem sweeps_iff (hh : s.Poised c) :
    s.Sweeps z ↔ ∀ x, ∃ p g dv ξ, s.Sustained z p g dv ξ ∧
      s.notes (s.east.cells s.P) (dv, ξ) = x := by
  constructor
  · intro h x
    let b i := if h : i ∈ s.east.cells s.P then x ⟨i, h⟩ else 0
    obtain ⟨_, _, _, _, hs, ho⟩ := h b
    rw [hs.playsOut_iff_notes hh] at ho
    exact ⟨_, _, _, _, hs, ho.trans (funext fun i => dite_eq_left i.2)⟩
  · intro h b
    obtain ⟨_, _, _, _, hs, ho⟩ := h (fun i => b i)
    exact ⟨_, _, _, _, hs, (hs.playsOut_iff_notes hh).mpr ho⟩

theorem sweep_of_loud {C : Finset (ℤ × ℕ)} (hh : s.Poised c) (hz : ‖z‖ = 1)
    (hc : s.east.cells s.P = C)
    {p : C → Cx Page} {g : C → Cx (Song θ)} {dv : C → Cx G} {ξ : C → Cx (Slots ℝ)}
    (hs : ∀ i, s.Sustained z (p i) (g i) (dv i) (ξ i))
    (hl : Loud (fun i => s.notes C (dv i, ξ i))) (b : ℤ × ℕ → ℂ) :
    ∃ a : C → ℂ, ‖a‖ ≤ 2 * ‖fun i : C => b i‖ ∧
      s.Sustained z (∑ i, a i • p i) (∑ i, a i • g i) (∑ i, a i • dv i) (∑ i, a i • ξ i) ∧
      s.PlaysOut (∑ i, a i • dv i) (∑ i, a i • ξ i) b := by
  subst C
  obtain ⟨a, ha, he⟩ := hl (fun i => b i)
  have h := Sustained.sum hh hz (l := Finset.univ) (fun i _ => (hs i).smul hh (a i))
  refine ⟨a, ha, h, (h.playsOut_iff_notes hh).mpr ?_⟩
  have heq : ((∑ i, a i • dv i), ∑ i, a i • ξ i) = ∑ i, a i • (dv i, ξ i) :=
    Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)
  rw [heq, map_sum]
  exact Eq.trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _) he

omit [Tracks] in
private theorem near_of_probes {x : ℂ} {y : Hy ℂ}
    (h : ∀ w, Near (𝓝 (w * x).re) (w * y).re) :
    Near (𝓝 x) y := by
  have hr : Near (𝓝 x.re) y.re := by simpa using h 1
  have hi : Near (𝓝 x.im) y.im := by simpa using h (-Complex.I)
  simpa only [Near, Complex.re_add_im] using hr.ofReal.add (hi.ofReal.mul_const Complex.I)

section

variable {t : Hy (Run θ)} {a : Hy Cmd}
variable {dv' : Hy (Cx G)} {ξ' : Hy (Cx (Slots ℝ))}

omit [Tracks] in
theorem near_allocZ [MeterAPI] {U} (ha : Arms U s c)
    (ht : Following s c t a)
    (hr : Ev (∀ i, Continuous (t.east.recvA i).uncurry))
    (hc : ∀ w, Ev (Continuous (dv' w).uncurry))
    (hv : ∀ w, Approach (depth c) univ uf (fun _ => dv' w) (dv w))
    (hx : ∀ w, Near (𝓝 (ξ w)) (ξ' w))
    {i} (hi : i ∈ s.east.cells s.P) :
    Near (𝓝 (s.allocZ (dv, ξ) i)) (t.allocZ (dv', ξ') i) := by
  refine near_of_probes fun w => ?_
  have hrs (i) : Continuous (s.east.recvA i).uncurry :=
    continuous_iff_continuousAt.mpr fun _ => (ha.recvA i _ trivial).continuousAt
  have hcs : Continuous (dv w).uncurry :=
    continuous_iff_continuousAt.mpr fun _ => ((hv w).clean _ trivial).continuousAt
  rw [re_allocZ s, alloc_apply hrs hcs]
  have hm := ha.tends_d (u := 0) (ui := 0) (k := 0) (ki := 0)
    ht clean_zero.approach (hv w) (hx w)
    (fun _ _ => tendsto_const_nhds) (.of_forall (fun _ => rfl)) (mem_board_alloc hi)
  refine Tendsto.congr' ?_ hm
  filter_upwards [hr, hc w] with _ hr hc
  rw [re_allocZ, alloc_apply hr hc]
  rfl

/-- Twisted output columns converge with the post data. -/
theorem near_notes [MeterAPI] (hh : s.Poised c) (hp : Ev (t.Poised a))
    (ht : Following s c t a)
    {Z : Hy ℂ} {P : Hy (Cx Page)} {g' : Hy (Cx (Song θ))}
    (h' : Ev (t.Sustained Z P g' dv' ξ'))
    (hv : ∀ w, Approach (depth c) univ uf (fun _ => dv' w) (dv w))
    (hx : ∀ w, Near (𝓝 (ξ w)) (ξ' w)) :
    Near (𝓝 (s.notes (s.east.cells s.P) (dv, ξ)))
      (t.notes (s.east.cells s.P) (dv', ξ')) := by
  obtain ⟨_, ha⟩ := hh.arms
  refine tendsto_pi_nhds.mpr fun i =>
    near_allocZ ha ht (hp.mono (fun hp => hp.recv)) ?_ hv hx i.2
  intro w
  filter_upwards [hp, h'] with _ hp h'
  exact h'.continuous_v hp w

end

end Run
end

/-!
# Persistence and atlas of twisted rank

It suffices to continue individual periodic or twisted solutions, with
bounded representatives for controls. Span persists by finite-dimensional
openness. Moreover the twisted allocator tests on bounded targets can be
performed with a compact family of page controls uniformly on the unit
circle. We prove this also by openness, taking columns at each twist,
continuing them at nearby twists and checking that the new columns
still span. Taking bounded linear combinations and a finite subcover
leaves everything controlled.

We use nonstandard convergence to express stability, including when
both the underlying calibrated data and the twist vary simultaneously.
-/

section
namespace Run
open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra Set Filter Branching.EAlg SmoothBranching.EAlg Branching.Ha SmoothBranching.Ha Branching.Stab.MR SmoothBranching.Stab.MR
open scoped Topology SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

local notation "G" => Ground (Ten ℝ)

/-! ## Compact sets of page controls -/

/-- Admissible compact sets of page primitives. -/
structure Shelf (K : Set Page) : Prop where
  compact : IsCompact K
  supp : ∃ R, 0 < R ∧ ∀ p ∈ K, Function.support p ⊆ Page.box R

@[expose] def OnShelf (K : Set Page) (q : Cx Page) : Prop :=
  q.re ∈ K ∧ q.im ∈ K

variable {θ : Turf} {K K' : Set Page}

namespace Shelf

open scoped Pointwise

theorem zero : Shelf {0} :=
  ⟨isCompact_singleton, 1, one_pos, by rintro _ rfl; exact (Page.supported _).zero_mem⟩

theorem union (h : Shelf K) (h' : Shelf K') : Shelf (K ∪ K') := by
  obtain ⟨R, hR, hk⟩ := h.supp
  obtain ⟨S, hS, hk'⟩ := h'.supp
  refine ⟨h.compact.union h'.compact, max R S, hR.trans_le (le_max_left _ _), ?_⟩
  rintro p (hp|hp)
  · exact (hk _ hp).trans (Page.box_mono hR (le_max_left _ _))
  · exact (hk' _ hp).trans (Page.box_mono hS (le_max_right _ _))

theorem add (h : Shelf K) (h' : Shelf K') : Shelf (K + K') := by
  obtain ⟨R, hR, hk⟩ := (h.union h').supp
  refine ⟨h.compact.add h'.compact, R, hR, ?_⟩
  rintro _ ⟨p, hp, q, hq, rfl⟩
  exact (Page.supported (Page.box R)).add_mem (hk p (.inl hp)) (hk q (.inr hq))

theorem rotate (h : Shelf K) :
    ∃ L, Shelf L ∧ ∀ q, OnShelf K q → ∀ a : ℂ, ‖a‖ ≤ 2 → OnShelf L (a • q) := by
  let S := Icc (-2:ℝ) 2 • K
  have hs : Shelf S := by
    obtain ⟨R, hR, hk⟩ := h.supp
    refine ⟨isCompact_Icc.smul_set h.compact, R, hR, ?_⟩
    rintro _ ⟨a, -, p, hp, rfl⟩
    exact (Page.supported (Page.box R)).smul_mem a (hk p hp)
  refine ⟨_, hs.add hs, fun q hq a ha => ?_⟩
  have hm (w : ℂ) (hw : ‖w‖ = 1) : (a • q) w ∈ S + S := by
    have hz : ‖w*a‖ ≤ 2 := by simpa [hw] using ha
    rw [Cx.smul_apply, Cx.formula, sub_eq_add_neg, ← neg_smul]
    exact add_mem_add
      (smul_mem_smul (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)) hq.1)
      (smul_mem_smul (abs_le.mp (by rw [abs_neg]; exact (Complex.abs_im_le_norm _).trans hz))
        hq.2)
  exact ⟨hm _ norm_one, hm _ (by simp)⟩

/-- We can afford bounded coefficients in any finite combination. -/
theorem combos {ι : Type*} {K : ι → Set Page} (h : ∀ i, Shelf (K i)) (l : Finset ι) :
    ∃ L, Shelf L ∧ ∀ q : ι → Cx Page, (∀ i, OnShelf (K i) (q i)) →
      ∀ a : ι → ℂ, (∀ i, ‖a i‖ ≤ 2) → OnShelf L (∑ i ∈ l, a i • q i) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    refine ⟨_, zero, fun _ _ _ _ => ?_⟩
    rw [Finset.sum_empty]
    exact ⟨rfl, rfl⟩
  | insert i _ hi ih =>
    obtain ⟨_, hs, he⟩ := (h i).rotate
    obtain ⟨_, hs', he'⟩ := ih
    refine ⟨_, hs.add hs', fun q hq a ha => ?_⟩
    rw [Finset.sum_insert hi]
    have hm := he _ (hq i) _ (ha i)
    have hm' := he' q hq a ha
    exact ⟨add_mem_add hm.1 hm'.1, add_mem_add hm.2 hm'.2⟩

end Shelf

/-- Lift a built-in page to a primitive. -/
theorem exists_primitive {p : Cx Page} (hp : ∀ w, Page.Built θ (p w)) :
    ∃ K, Shelf K ∧ ∃ q, OnShelf K q ∧ Cx.map (Page.long θ).toLinearMap q = p := by
  have step (w) : ∃ q, Shelf {q} ∧ Page.long θ q = p w :=
    let ⟨_, hr, _, hs, e⟩ := hp w
    ⟨_, ⟨isCompact_singleton, _, hr, by rintro _ rfl; exact hs⟩, e.symm⟩
  obtain ⟨r, sr, hr⟩ := step 1
  obtain ⟨i, si, hi⟩ := step (-Complex.I)
  refine ⟨_, sr.union si, Cx.pair r i, ⟨?_, ?_⟩, Cx.ext ?_⟩
  · exact .inl (Cx.pair_re ..)
  · exact .inr (Cx.pair_im ..)
  · intro w
    change Page.long θ (Cx.pair r i w) = _
    rw [Cx.pair_apply, map_sub, map_smul, map_smul, hr, hi]
    exact (p.formula w).symm

theorem Shelf.built (h : Shelf K) {q : Cx Page} (hq : OnShelf K q) (w : ℂ) :
    Page.Built θ (Cx.map (Page.long θ).toLinearMap q w) := by
  obtain ⟨R, hr, hs⟩ := h.supp
  have : q ∈ Cx.subspace (Page.supported (Page.box R)) :=
    Cx.mem_subspace_iff.mpr ⟨hs _ hq.1, hs _ hq.2⟩
  exact ⟨_, hr, _, this w, rfl⟩

open scoped Pointwise in
/-- A bounded perturbation in a fixed finite-dimensional family is affordable too.
Useful for continuation of one column at a time. -/
theorem shelf_perturb {p : Cx Page} (hp : ∀ w, Page.Built θ (p w))
    {n : ℕ} (D : V n →ₗ[ℝ] Page)
    {R : ℝ} (hR : 0 < R) (hs : ∀ a, Function.support (D a) ⊆ Page.box R) :
    ∃ K, Shelf K ∧ ∀ x : Cx (V n), Gauge.ofNorm.cx x 1 →
      ∃ q, OnShelf K q ∧ Cx.map (Page.long θ).toLinearMap q =
        p + Cx.map ((Page.long θ).toLinearMap.comp D) x := by
  obtain ⟨_, hk, q, hq, rfl⟩ := exists_primitive hp
  have hd : Shelf (D '' Metric.closedBall 0 1) :=
    ⟨(isCompact_closedBall ..).image D.continuous_of_finiteDimensional,
      _, hR, by rintro _ ⟨a, -, rfl⟩; exact hs a⟩
  refine ⟨_, hk.add hd, fun x hx => ⟨q + Cx.map D x, ?_, ?_⟩⟩
  · exact ⟨add_mem_add hq.1 (mem_image_of_mem D
      (mem_closedBall_zero_iff.mpr (Gauge.ofNorm_valid.cx_re hx))),
      add_mem_add hq.2 (mem_image_of_mem D
      (mem_closedBall_zero_iff.mpr (Gauge.ofNorm_valid.cx_im hx)))⟩
  · rw [map_add]
    rfl

/-! ## The bounds we require -/

theorem slotsGauge_valid : (slotsGauge (E := ℝ)).Valid :=
  Gauge.pi_valid (fun _ => Gauge.pi_valid (fun _ => Gauge.ofNorm_valid))

private theorem scale {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid)
    {x : Cx E} {r : ℝ} (hx : p.cx x r) {a : ℂ} (ha : ‖a‖ ≤ 2) :
    p.cx (a • x) (2 * r) :=
  hp.cx.mono (hp.cx_smul a hx) (mul_le_mul_of_nonneg_right ha (hp.cx.nonneg hx))

variable [Tracks] {s : Run θ} {g : Cx (Song θ)} {dv : Cx G} {ξ : Cx (Slots ℝ)}

structure Soft (s : Run θ) (g : Cx (Song θ)) (dv : Cx G) (ξ : Cx (Slots ℝ)) (r : ℝ) :
    Prop where
  slice : (stGauge θ θ.mid).cx (Cx.map (s.slice 0) g) r
  body : (Body.volume θ univ).cx (Cx.map Song.body g) r
  iso : (Ground.Iso (θ.xt / 20) univ).cx dv r
  slots : slotsGauge.cx ξ r

namespace Soft

variable [StateAPI]

theorem mono {r r'} (h : s.Soft g dv ξ r) (hle : r ≤ r') : s.Soft g dv ξ r' :=
  ⟨st_valid.cx.mono h.slice hle, Body.volume_valid.cx.mono h.body hle,
    Ground.Iso_valid.cx.mono h.iso hle, slotsGauge_valid.cx.mono h.slots hle⟩

theorem smul {r} (h : s.Soft g dv ξ r) {a : ℂ} (ha : ‖a‖ ≤ 2) :
    s.Soft (a • g) (a • dv) (a • ξ) (2 * r) where
  slice := by rw [map_smul]; exact scale st_valid h.slice ha
  body := by rw [map_smul]; exact scale Body.volume_valid h.body ha
  iso := scale Ground.Iso_valid h.iso ha
  slots := scale slotsGauge_valid h.slots ha

theorem sum {ι : Type*} [Fintype ι] {g : ι → Cx (Song θ)}
    {dv : ι → Cx G} {ξ : ι → Cx (Slots ℝ)} {r : ι → ℝ}
    (h : ∀ i, s.Soft (g i) (dv i) (ξ i) (r i)) :
    s.Soft (∑ i, g i) (∑ i, dv i) (∑ i, ξ i) (∑ i, r i) where
  slice := by rw [map_sum]; exact st_valid.cx.sum (fun i _ => (h i).slice)
  body := by rw [map_sum]; exact Body.volume_valid.cx.sum (fun i _ => (h i).body)
  iso := Ground.Iso_valid.cx.sum (fun i _ => (h i).iso)
  slots := slotsGauge_valid.cx.sum (fun i _ => (h i).slots)

end Soft

/-- A bounded rank statement at one twist; the conclusion we want uniformly
on the circle. -/
structure Chorus (s : Run θ) (K : Set Page) (r : ℝ) (z : ℂ) : Prop where
  sweeps : s.Sweeps z
  bound (b : ℤ × ℕ → ℂ) (hb : ∀ i ∈ s.east.cells s.P, ‖b i‖ ≤ 1) :
    ∃ q g dv ξ, s.Sustained z (Cx.map (Page.long θ).toLinearMap q) g dv ξ ∧
      s.PlaysOut dv ξ b ∧ OnShelf K q ∧ s.Soft g dv ξ r

variable {c : Cmd} {z : ℂ}

namespace Chorus

variable [StateAPI]

theorem mono {r r'} (h : s.Chorus K r z) (hk : K ⊆ K') (hr : r ≤ r') : s.Chorus K' r' z :=
  ⟨h.sweeps, fun b hb =>
    let ⟨_, _, _, _, hs, ho, hq, hb⟩ := h.bound b hb
    ⟨_, _, _, _, hs, ho, ⟨hk hq.1, hk hq.2⟩, hb.mono hr⟩⟩

theorem of_loud (hp : s.Poised c) (hz : ‖z‖ = 1)
    {C : Finset (ℤ × ℕ)} (hc : s.east.cells s.P = C)
    {q : C → Cx Page} {g : C → Cx (Song θ)}
    {dv : C → Cx G} {ξ : C → Cx (Slots ℝ)} {r : C → ℝ}
    (hs : ∀ i, s.Sustained z (Cx.map (Page.long θ).toLinearMap (q i)) (g i) (dv i) (ξ i))
    (hl : Loud (fun i => s.notes C (dv i, ξ i)))
    (hq : ∀ a : C → ℂ, (∀ i, ‖a i‖ ≤ 2) → OnShelf K (∑ i, a i • q i))
    (hr : ∀ i, s.Soft (g i) (dv i) (ξ i) (r i)) :
    s.Chorus K (∑ i, 2 * r i) z where
  sweeps b :=
    let ⟨_, _, hs', ho⟩ := sweep_of_loud hp hz hc hs hl b
    ⟨_, _, _, _, hs', ho⟩
  bound b hb := by
    subst C
    obtain ⟨a, ha, hs', ho⟩ := sweep_of_loud hp hz rfl hs hl b
    have hle : ‖a‖ ≤ 2 := by
      apply ha.trans (mul_le_of_le_one_right (by norm_num) ?_)
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => hb i i.2
    have he (i) := (norm_le_pi_norm a i).trans hle
    refine ⟨_, _, _, _, ?_, ho, hq a he, Soft.sum fun i => (hr i).smul (he i)⟩
    simpa only [map_sum, map_smul] using hs'

end Chorus

/-! ## Single-column continuation criterion -/

/-- Conditions ensuring persistence of paired rank, following the station and
command together. The shelf of controls in `wind` can depend on the initial
solution but must be chosen before varying the twist. The new solution must
be bounded, but the bound can be chosen after varying the twist.
-/
structure Reverb (s : Run θ) (c : Cmd) (t : Hy (Run θ)) (a : Hy Cmd) : Prop where
  pre : s.Poised c
  post : Ev (t.Poised a)
  circle : Ev t.Circle
  cells : Ev (t.east.cells t.P = s.east.cells s.P)
  follows : Following s c t a
  hit {e g dv} (h : s.Hit c e g dv) :
    ∃ (p' : Hy Page) (g' : Hy (Song θ)) (dv' : Hy G), Ev (t.Hit a (p', e.2) g' dv') ∧
      Approach (depth c) univ uf (fun _ => g'.u) g.u ∧ Approach (depth c) univ uf (@dv') dv
  wind {z : ℂ} (hz : ‖z‖ = 1) {p g dv ξ} (h : s.Sustained z p g dv ξ) :
    ∃ K, Shelf K ∧ ∀ Z : Hy ℂ, Ev (‖Z‖ = 1) → Near (𝓝 z) Z →
      ∃ (q : Hy (Cx Page)) (g' : Hy (Cx (Song θ))) (dv' : Hy (Cx G))
        (ξ' : Hy (Cx (Slots ℝ))) (r : ℝ),
        Ev (t.Sustained Z (Cx.map (Page.long θ).toLinearMap q) g' dv' ξ') ∧
        Ev (OnShelf K q) ∧ Ev (t.Soft g' dv' ξ' r) ∧
        (∀ w, Approach (depth c) univ uf (fun _ => dv' w) (dv w)) ∧
        ∀ w, Near (𝓝 (ξ w)) (ξ' w)

namespace Reverb

variable [MeterAPI] {t : Hy (Run θ)} {a : Hy Cmd}
variable (hv : Reverb s c t a) (hp : s.Playable c)
include hv hp

local notation "C" => s.east.cells s.P

/-- Continue one column, recording convergence of its outputs. -/
theorem column (hz : ‖z‖ = 1) (x : C → ℂ) :
    ∃ K, Shelf K ∧ ∀ Z : Hy ℂ, Ev (‖Z‖ = 1) → Near (𝓝 z) Z →
      ∃ (q : Hy (Cx Page)) (g' : Hy (Cx (Song θ))) (dv' : Hy (Cx G))
        (ξ' : Hy (Cx (Slots ℝ))) (r : ℝ),
        Ev (t.Sustained Z (Cx.map (Page.long θ).toLinearMap q) g' dv' ξ') ∧
        Ev (OnShelf K q) ∧ Ev (t.Soft g' dv' ξ' r) ∧
        Near (𝓝 x) (t.notes C (dv', ξ')) := by
  obtain ⟨_, _, _, _, hs, rfl⟩ := (sweeps_iff hv.pre).mp (hp.span z hz) x
  obtain ⟨_, hk, hw⟩ := hv.wind hz hs
  refine ⟨_, hk, fun _ hZ hn => ?_⟩
  obtain ⟨_, _, _, _, _, hs', hq, hr, hd, hx⟩ := hw _ hZ hn
  exact ⟨_, _, _, _, _, hs', hq, hr, near_notes hv.pre hv.post hv.follows hs' hd hx⟩

variable [StateAPI]

theorem at_twist (hz : ‖z‖ = 1) :
    ∃ K, Shelf K ∧ ∀ Z : Hy ℂ, Ev (‖Z‖ = 1) → Near (𝓝 z) Z →
      ∃ r : ℝ, Ev (t.Chorus K r Z) := by
  choose K hk hw using fun i : C => hv.column hp hz (Pi.single i 1)
  obtain ⟨L, hl, hf⟩ := Shelf.combos hk Finset.univ
  refine ⟨L, hl, fun Z hZ hn => ?_⟩
  choose q g dv ξ r hs hq hr hnear using fun i => hw i Z hZ hn
  have hs : Ev (∀ i, t.Sustained Z (Cx.map (Page.long θ).toLinearMap (q i))
      (g i) (dv i) (ξ i)) := eventually_all.mpr hs
  have hq : Ev (∀ i, OnShelf (K i) (q i)) := eventually_all.mpr hq
  have hr : Ev (∀ i, t.Soft (g i) (dv i) (ξ i) (r i)) := eventually_all.mpr hr
  have hloud := Loud.of_near (fun i => t.notes C (dv i, ξ i)) hnear
  refine ⟨∑ i, 2 * r i, ?_⟩
  filter_upwards [hv.post, hZ, hv.cells, hs, hloud, hq, hr] with _ hp hz hc hs hl hq hr
  exact Chorus.of_loud hp hz hc hs hl (hf _ hq) hr

private theorem on_circle :
    ∃ K, Shelf K ∧ ∃ r : ℝ, Ev (∀ z ∈ {z : ℂ | ‖z‖ = 1}, t.Chorus K r z) := by
  have hc : IsCompact {z : ℂ | ‖z‖ = 1} := by
    simpa [Metric.sphere] using isCompact_sphere (0 : ℂ) 1
  apply hc.induction_on (p := fun S => ∃ K, Shelf K ∧ ∃ r : ℝ, Ev (∀ z ∈ S, t.Chorus K r z))
  · exact ⟨_, Shelf.zero, 0, .of_forall (by simp)⟩
  · rintro _ _ h ⟨_, hk, _, hr⟩
    exact ⟨_, hk, _, hr.mono fun hr z hz => hr z (h hz)⟩
  · rintro _ _ ⟨_, hk, r, hr⟩ ⟨_, hk', r', hr'⟩
    refine ⟨_, hk.union hk', max r r', ?_⟩
    filter_upwards [hr, hr'] with _ hr hr'
    rintro z (hz|hz)
    · exact (hr z hz).mono subset_union_left (le_max_left _ _)
    · exact (hr' z hz).mono subset_union_right (le_max_right _ _)
  · intro z hz
    obtain ⟨K, hk, hf⟩ := hv.at_twist hp hz
    have step (Z : Hy ℂ) (hn : Near (𝓝[{z : ℂ | ‖z‖ = 1}] z) Z) :
        ∃ n : ℕ, Ev (t.Chorus K n Z) := by
      obtain ⟨r, hr⟩ := hf Z (hn.eventually self_mem_nhdsWithin)
        (hn.mono_right nhdsWithin_le_nhds)
      obtain ⟨n, hn⟩ := exists_nat_gt r
      exact ⟨n, hr.mono fun h => h.mono Subset.rfl hn.le⟩
    obtain ⟨_, _, hs, h⟩ := uniformize_near (fun n z => t.Chorus K n z)
      (.of_forall (fun _ _ _ hn h => h.mono Subset.rfl (Nat.cast_le.mpr hn))) step
    exact ⟨_, hs, _, hk, _, h⟩

theorem persists : Ev (t.Playable a) := by
  have hj := hp.joint.ev_of_following hv.pre hv.post hv.follows hv.cells hv.hit
  obtain ⟨_, _, _, hs⟩ := hv.on_circle hp
  filter_upwards [hv.circle, hj, hs] with _ hc hj hs
  exact ⟨hc, hj, fun z hz => (hs z hz).sweeps⟩

theorem atlas :
    ∃ R, 0 < R ∧ ∃ K : Set Page, IsCompact K ∧
      (∀ p ∈ K, Function.support p ⊆ Page.box R) ∧
      Ev (∀ z : ℂ, ‖z‖ = 1 → t.Chorus K R z) := by
  obtain ⟨K, hk, r, hs⟩ := hv.on_circle hp
  obtain ⟨R, hR, h⟩ := hk.supp
  exact ⟨max R r, hR.trans_le (le_max_left _ _), K, hk.compact,
    fun p hp => (h p hp).trans (Page.box_mono hR (le_max_left _ _)),
    hs.mono fun hs z hz => (hs z hz).mono Subset.rfl (le_max_right _ _)⟩

end Reverb

end Run
end

/-! ## Interface to calibration -/

open SmoothBranching SmoothBranching.Stab

open Cal SmoothBranching.Ultra Set

/-- The paired solution theory at decks. -/
class ActAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] : Prop where
  poised {e : Env} {laser : Bool} {s : Show e.θ} {c : Cmd} :
    Decking e laser s → Keyed e s.site c → s.Poised c

namespace Decking

export ActAPI (poised)
end Decking

theorem Latch.poised [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [ActAPI]
    {e : Env} {laser : Bool} {s : Console e.θ}
    (h : Latch e laser s) : s.Poised s.cmd :=
  h.deck.poised h.keyed

/-- Retaining rank at nearby decks, and a compact atlas of controls
for the twisted rank problem. -/
class OcclusionAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] : Prop where
  persists {e : Env} {laser : Bool} {s : Console e.θ} (h : Latch e laser s)
      {t : Hy (Console e.θ)} (hc : s.Close t) (hl : s.Limit t.toTake)
      (ha : Ev t.OnAir)
      (hd : Ev (Decking e laser t.toShow)) (hk : Ev (Keyed e t.site t.cmd)) :
    Ev (t.Playable t.cmd)
  atlas {e : Env} {laser : Bool} {s : Console e.θ} (h : Latch e laser s) :
    ∃ R : ℝ, 0 < R ∧ ∃ K : Set Page, IsCompact K ∧
      (∀ p ∈ K, Function.support p ⊆ Page.box R) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ b : ℤ × ℕ → ℂ, (∀ i ∈ s.east.cells s.P, ‖b i‖ ≤ 1) →
      ∃ q g dv dξ, s.Sustained z (Cx.map (Page.long e.θ).toLinearMap q) g dv dξ ∧
        s.PlaysOut dv dξ b ∧ q.re ∈ K ∧ q.im ∈ K ∧
        (stGauge e.θ e.θ.mid).cx (Cx.map (s.slice 0) g) R ∧
        (Body.volume e.θ univ).cx (Cx.map Song.body g) R ∧
        (Ground.Iso (e.θ.xt / 20) univ).cx dv R ∧ Ha.slotsGauge.cx dξ R

namespace Latch

export OcclusionAPI (persists atlas)
end Latch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
