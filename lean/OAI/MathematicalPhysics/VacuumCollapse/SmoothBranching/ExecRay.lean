module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Executing rays

FEAS closure properties for short ray flights (and pin device readings).

We work near regular metrics and rays on fixed neighborhoods at level YY.
This avoids any issues with probing long flights, exits, or the edge of a
domain. For consecutive short flights the input phase varies as well, and
the initial time can be far away from zero. In particular we specify access
to the metric in terms of computable **relative** times.

The `Scenery` condition (comparison to a standard metric) adapts statements
of classical local stability (`TendsCAt`) and helps generate the required
regularity and `RayTight` conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Set Param Ultra
open scoped Matrix Matrix.Norms.Elementwise

namespace Bichar
open scoped FilterAll Ultra.Grow

/-- Sliced metric, close at level YY to a standard sliced metric. -/
structure SafeSlice (G : Hy (Mat 4 4)) : Prop where
  sliced : Ev (Sliced G)
  shadow : ∃ G₀ : Hy (Mat 4 4), Ev (Sliced G₀) ∧ NearStd YY G₀ G

structure SafeMet (g : Hy Met) (z : Hy (V 4)) : Prop where
  slice : SafeSlice (g z)
  jet : JetAt (Budget.level YY) 2 1 g z

/-- Spacetime point near the flight. -/
def RayTube (g : Hy Met) (s : Hy ℝ) (e : Hy Phase) (t : Hy ℝ) (z : Hy (V 4)) : Prop :=
  ∃ u : Hy ℝ, Ev (u ∈ uIcc s t) ∧
    dist z (tx u (ray g s e u).1) ≺[Budget.level YY] 1

/-- A short regular flight, with the momentum remaining of order one. -/
structure RayTight (g : Hy Met) (s : Hy ℝ) (e : Hy Phase) (t : Hy ℝ) : Prop where
  lives : Ev (Lives g s e t)
  short : t - s ≲[Budget.level YY] 1
  order : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → rad (ray g s e u).2 ≐[Budget.level YY] 1
  safe : ∀ z : Hy (V 4), RayTube g s e t z → SafeMet g z

section
variable {g : Hy Met} {s t : Hy ℝ} {e : Hy Phase} {z : Hy (V 4)}

lemma RayTube.at_time {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) :
    RayTube g s e t (tx u (ray g s e u).1) :=
  ⟨u, hu, by simp only [dist_self]; ugrow []⟩

lemma RayTube.of_close (h : RayTube g s e t z) {y : Hy (V 4)}
    (hc : dist y z ≺[Budget.level YY] 1) : RayTube g s e t y := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨u, hu, ?_⟩
  have triangle (w : Hy (V 4)) : Ev (0 ≤ dist y w ∧ dist y w ≤ dist y z + dist z w) :=
    .of_forall ⟨dist_nonneg, dist_triangle _ _ _⟩
  ugrow [hc, h, triangle (tx u (ray g s e u).1)]

lemma RayTight.final_order (h : RayTight g s e t) :
    rad (ray g s e t).2 ≐[Budget.level YY] 1 :=
  h.order t (.of_forall right_mem_uIcc)

end

lemma RayTube.mono {g : Hy Met} {s : Hy ℝ} {e : Hy Phase} {t u : Hy ℝ} {z : Hy (V 4)}
    (h : RayTube g s e u z) (hu : Ev (u ∈ uIcc s t)) : RayTube g s e t z := by
  obtain ⟨v, hv, hc⟩ := h
  exact ⟨v, filter_all _ => uIcc_subset_uIcc_left ¡hu ¡hv, hc⟩

lemma rad_order_iff {k d : ℕ} {p : Hy (V d)} :
    rad p ≐[Budget.level k] 1 ↔ ∃ p₀ : Hy (V d), Ev (p₀ ≠ 0) ∧ NearStd k p₀ p := by
  constructor
  · intro hp
    have e : Ev (‖p‖ ≤ rad p) := .of_forall (norm_le_rad _)
    have hb : ‖p‖ ≲[Budget.level k] 1 := by ugrow [hp, e]
    obtain ⟨p₀, h⟩ := NearStd.of_bounded hb
    refine ⟨_, ?_, h⟩
    rw [ev_not]
    intro he
    have he : Ev (rad p₀ = 0) := he.mono rad_eq_zero.mpr
    have ht := h.map_const continuous_rad
    have hr : rad p ≺[Budget.level k] 1 := by ugrow [he, (nearAt_real_iff ht.std).mp ht.near]
    exact hr hp.2
  · rintro ⟨_, hn, h⟩
    exact (h.map_const continuous_rad).order_one (hn.mono rad_eq_zero.not.mpr)

section
variable {ι : Type*}

/-- Sliced metric convergence on an open set. -/
structure MetLimit (n : ℕ) (g₀ : Met) (U : Set (V 4)) (l : Filter ι) (gi : ι → Met) : Prop where
  op : IsOpen U
  sliced : ∀ z ∈ U, Sliced (g₀ z)
  eventually_sliced : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, Sliced (gi y.1 y.2)
  metric : TendsCOn n l gi g₀ U

variable {n : ℕ} {g₀ : Met} {U : Set (V 4)} {l : Filter ι} {gi : ι → Met}
  (h : MetLimit n g₀ U l gi)
include h

lemma MetLimit.of_le {m : ℕ} (hm : m ≤ n) : MetLimit m g₀ U l gi :=
  { h with metric := fun z hz => (h.metric z hz).of_le (Nat.cast_le.mpr hm) }

lemma MetLimit.mono {U' : Set (V 4)} (hs : U' ⊆ U) (ho : IsOpen U') :
    MetLimit n g₀ U' l gi where
  op := ho
  sliced z hz := h.sliced z (hs hz)
  eventually_sliced z hz := h.eventually_sliced z (hs hz)
  metric z hz := h.metric z (hs hz)

lemma MetLimit.map : MetLimit n g₀ U (Filter.map gi l) id where
  op := h.op
  sliced := h.sliced
  eventually_sliced z hz := by
    rw [← Filter.map_id (f := 𝓝 z), Filter.prod_map_map_eq, eventually_map]
    exact h.eventually_sliced z hz
  metric z hz := by
    have ht := h.metric z hz
    refine ⟨ht.contDiffAt, ?_, ?_⟩
    · intro k hk hf
      rw [← Filter.map_id (f := 𝓝 z), Filter.prod_map_map_eq, eventually_map]
      exact ht.eventually_contDiffAt hk hf
    · intro k hk
      rw [← Filter.map_id (f := 𝓝 z), Filter.prod_map_map_eq, tendsto_map'_iff]
      exact ht.tendsto_jet k hk

end

/-- `g` compared on `U` to standard `g₀`, via a standard filter exhibiting
the convergence. To construct, use `Scenery.of_limit` with your own index type.
Work at order `n ≥ 2`. -/
structure Scenery (n : Hy ℕ) (g₀ : Hy Met) (U : Hy (Set (V 4))) (g : Hy Met) : Prop where
  two : Ev (2 ≤ n)
  std_n : Std YY n
  ref : Std YY g₀
  region : Std YY U
  limit : ∃ l : Hy (Filter Met), InHalo YY l g ∧ Ev (MetLimit n g₀ U l id)

namespace Scenery
variable {n : Hy ℕ} {g₀ g : Hy Met} {U : Hy (Set (V 4))}

lemma of_limit {ι : Type*} {l : Hy (Filter ι)} {gi : Hy (ι → Met)} {a : Hy ι}
    (hn : Ev (2 ≤ n)) (hn' : Std YY n) (hg : Std YY g₀) (hU : Std YY U)
    (hgi : Std YY gi) (ha : InHalo YY l a) (ht : Ev (MetLimit n g₀ U l gi)) :
    Scenery n g₀ U (gi a) :=
  ⟨hn, hn', hg, hU, _, ha.map hgi, ht.mono MetLimit.map⟩

variable (h : Scenery n g₀ U g)
include h

lemma of_le {m : Hy ℕ} (hm : Ev (2 ≤ m)) (hmn : Ev (m ≤ n)) :
    Scenery m g₀ U g where
  two := hm
  std_n := h.std_n.of_le hmn
  ref := h.ref
  region := h.region
  limit := by
    obtain ⟨l, hg, ht⟩ := h.limit
    exact ⟨l, hg, filter_all _ => (¡ht).of_le ¡hmn⟩

lemma mono {U' : Hy (Set (V 4))} (hU : Std YY U') (hs : Ev (U' ⊆ U)) (ho : Ev (IsOpen U')) :
    Scenery n g₀ U' g where
  two := h.two
  std_n := h.std_n
  ref := h.ref
  region := hU
  limit := by
    obtain ⟨l, hg, ht⟩ := h.limit
    exact ⟨l, hg, filter_all _ => (¡ht).mono ¡hs ¡ho⟩

lemma congr {g' : Hy Met} (he : Ev (g = g')) : Scenery n g₀ U g' where
  two := h.two
  std_n := h.std_n
  ref := h.ref
  region := h.region
  limit := let ⟨l, hg, ht⟩ := h.limit; ⟨l, hg.congr he, ht⟩

lemma op : Ev (IsOpen U) :=
  let ⟨_, _, ht⟩ := h.limit; ht.mono MetLimit.op

variable {z₀ z : Hy (V 4)} (hz₀ : Ev (z₀ ∈ U)) (hz : NearStd YY z₀ z)
include hz₀ hz

lemma mem : Ev (z ∈ U) :=
  hz.near _ h.region (filter_all _ => (¡h.op).mem_nhds ¡hz₀)

lemma metric : NearStdJet YY n g₀ z₀ g z := by
  obtain ⟨l, hg, ht⟩ := h.limit
  exact hg.nearJet h.std_n (.const id) h.ref hz (filter_all _ => (¡ht).metric _ ¡hz₀)

lemma safe : SafeMet g z := by
  obtain ⟨l, hg, ht⟩ := h.limit
  have hj := h.metric hz₀ hz
  refine ⟨⟨?_, _, ?_, hj.value⟩, hj.jet.of_le h.two⟩
  · exact (hg.prod hz.halo).ev (.const (fun y => Sliced (y.1 y.2)))
      (filter_all _ => (¡ht).eventually_sliced _ ¡hz₀)
  · exact filter_all _ => (¡ht).sliced _ ¡hz₀

end Scenery

/-- Comparison of a ray flight to a standard reference at level YY. -/
structure FlightClose (n : Hy ℕ) (g₀ : Hy Met) (U : Hy (Set (V 4)))
    (s₀ : Hy ℝ) (e₀ : Hy Phase) (t₀ : Hy ℝ)
    (g : Hy Met) (s : Hy ℝ) (e : Hy Phase) (t : Hy ℝ) : Prop where
  through : Ev (Through g U s e t)
  tight : RayTight g s e t
  endpoint : NearStdJet YY (n - 1) (inputs (ray g₀)) (s₀, e₀, t₀)
    (inputs (ray g)) (s, e, t)
  tube : ∀ z : Hy (V 4), RayTube g s e t z → Ev (z ∈ U) ∧ ‖z‖ ≲[Budget.level YY] 1

class ShortRayAPI : Prop where
  flight {n : Hy ℕ} {g₀ : Hy Met} {U : Hy (Set (V 4))}
    {s₀ : Hy ℝ} {e₀ : Hy Phase} {t₀ : Hy ℝ}
    {g : Hy Met} {s : Hy ℝ} {e : Hy Phase} {t : Hy ℝ}
    (h : Scenery n g₀ U g)
    (h₀ : Ev (Through g₀ U s₀ e₀ t₀))
    (hs : NearStd YY s₀ s) (he : NearStd YY e₀ e) (ht : NearStd YY t₀ t) :
    FlightClose n g₀ U s₀ e₀ t₀ g s e t
  initial_order {g : Hy Met} {s : Hy ℝ} {e : Hy Phase} {t : Hy ℝ}
    (h : RayTight g s e t) : rad e.2 ≐[Budget.level YY] 1
  restrict {g : Hy Met} {s : Hy ℝ} {e : Hy Phase} {t : Hy ℝ}
    (h : RayTight g s e t) {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) : RayTight g s e u
  field_jet {g : Hy Met} {t : Hy ℝ} {x p : Hy (V 3)}
    (h : SafeMet g (tx t x)) (hp : rad p ≐[Budget.level YY] 1) :
    JetAt (Budget.level YY) 1 1 (field g) (t, x, p)

namespace Scenery
export ShortRayAPI (flight)
end Scenery

namespace RayTight
export ShortRayAPI (initial_order restrict)
end RayTight

namespace SafeMet
export ShortRayAPI (field_jet)
end SafeMet

end Bichar
/-! ## FEAS -/

open CPU Feas

namespace Bichar

/-- Access to the metric on bounded points in `U`, at all refinements. -/
def MetricOracle [Session] (p : Precision) (W : Work) (g : Var Met)
    (U : Var (Set (V 4))) : Prop :=
  ∀ ⦃W' : Work⦄, W' ⊒[model] W → ∀ z : Var (V 4), Comp (plan p) W' z →
    (∀ [Point], Active W' → Ev (z ∈ U) ∧ ‖z‖ ≲[Budget.level YY] 1) →
    Comp (plan p) W' (g z)

/-- Data to compute an endpoint. Times are specified relative to the initial time. -/
structure ExecFlight [Session] (p : Precision) (W : Work)
    (g : Var Met) (s : Var ℝ) (e : Var Phase) (t : Var ℝ) : Prop where
  tight : ∀ [Point], Active W → RayTight g s e t
  duration : Comp (plan p) W (t - s)
  input : Comp (plan p) W e
  metric : ∀ ⦃W' : Work⦄, W' ⊒[model] W → ∀ z : Var (V 4), Comp (plan p) W' (z - tx s 0) →
    (∀ [Point], Active W' → RayTube g s e t z) → Comp (plan p) W' (g z)

section
variable [Session] {p : Precision} {W W' : Work}
  {g : Var Met} {U : Var (Set (V 4))} {s : Var ℝ} {e : Var Phase} {t : Var ℝ}

lemma MetricOracle.mono (h : MetricOracle p W g U) (r : W' ⊒[model] W) :
    MetricOracle p W' g U :=
  fun _ r' => h (r'.trans r)

lemma ExecFlight.mono (h : ExecFlight p W g s e t) (r : W' ⊒[model] W) :
    ExecFlight p W' g s e t where
  tight a := h.tight (a.up r)
  duration := h.duration.mono r
  input := h.input.mono r
  metric _ r' := h.metric (r'.trans r)

lemma ExecFlight.restrict [ShortRayAPI] (h : ExecFlight p W g s e t)
    {u : Var ℝ} (hu : Comp (plan p) W (u - s))
    (hi : ∀ [Point], Active W → Ev (u ∈ uIcc s t)) :
    ExecFlight p W g s e u where
  tight a := (h.tight a).restrict (hi a)
  duration := hu
  input := h.input
  metric _ r z hz ht := h.metric r z hz fun a => (ht a).mono (hi (a.up r))

end

structure CompSlice [Session] (p : Precision) (W : Work)
    (G : Var (Mat 4 4)) (q : Var (V 3)) : Prop where
  ham : Comp (plan p) W (Bichar.ham G q)
  wav : Comp (plan p) W (Bichar.wav G q)
  vel : Comp (plan p) W (Bichar.vel G q)
  aff : Comp (plan p) W (Bichar.aff G q)

structure ComputedFlight [Session] (p : Precision) (W : Work)
    (g : Var Met) (s : Var ℝ) (e : Var Phase) (t : Var ℝ) : Prop where
  ray : Comp (plan p) W (Bichar.ray g s e t)
  pRay : Comp (plan p) W (Bichar.pRay g s e t)
  mult : Comp (plan p) W (Bichar.mult g s e t)

class ExecRayAPI : Prop where
  comp_rad [Session] {p : Precision} {W : Work} {d : ℕ} {x : Var (V d)}
    (hx : Comp (plan p) W x) :
    Comp (plan p) W (rad x)
  comp_inv [Session] {p : Precision} {W : Work} {G : Var (Mat 4 4)}
    (hG : Comp (plan p) W G) (hs : ∀ [Point], Active W → SafeSlice G) :
    Comp (plan p) W G⁻¹
  comp_slice [Session] {p : Precision} {W : Work}
    {G : Var (Mat 4 4)} {q : Var (V 3)}
    (hG : Comp (plan p) W G) (hq : Comp (plan p) W q)
    (hs : ∀ [Point], Active W → SafeSlice G)
    (ho : ∀ [Point], Active W → rad q ≐[Budget.level YY] 1) :
    CompSlice p W G q
  of_region [Session] {p : Precision} {W : Work}
    {g : Var Met} {U : Var (Set (V 4))} {s : Var ℝ} {e : Var Phase} {t : Var ℝ}
    (ho : MetricOracle p W g U)
    (hs : Comp (plan p) W s) (he : Comp (plan p) W e) (ht : Comp (plan p) W t)
    (hf : ∀ [Point], Active W → RayTight g s e t ∧
      ∀ z : Hy (V 4), RayTube g s e t z → Ev (z ∈ U) ∧ ‖z‖ ≲[Budget.level YY] 1) :
    ExecFlight p W g s e t
  comp_gradient [Session] {p : Precision} {W : Work}
    {g : Var Met} {s : Var ℝ} {e : Var Phase} {t : Var ℝ}
    (h : ExecFlight p W g s e t) {z v : Var (V 4)}
    (hz : Comp (plan p) W (z - tx s 0))
    (ht : ∀ [Point], Active W → RayTube g s e t z)
    (hv : Comp (plan p) W v) :
    Comp (plan p) W (fderiv ℝ g z v)
  comp_field [Session] {p : Precision} {W : Work}
    {g : Var Met} {s : Var ℝ} {e : Var Phase} {t : Var ℝ}
    (h : ExecFlight p W g s e t) {u : Var ℝ} {x q : Var (V 3)}
    (hu : Comp (plan p) W (u - s))
    (hx : Comp (plan p) W x)
    (hq : Comp (plan p) W q)
    (ht : ∀ [Point], Active W → RayTube g s e t (tx u x))
    (ho : ∀ [Point], Active W → rad q ≐[Budget.level YY] 1) :
    Comp (plan p) W (field g (u, x, q))
  compute [Session] {p : Precision} {W : Work}
    {g : Var Met} {s : Var ℝ} {e : Var Phase} {t : Var ℝ}
    (h : ExecFlight p W g s e t) :
    ComputedFlight p W g s e t

export ExecRayAPI (comp_rad comp_inv comp_slice)

namespace ExecFlight
export ExecRayAPI (of_region comp_gradient comp_field compute)

variable [ExecRayAPI] [Session] {p : Precision} {W : Work}
  {g : Var Met} {U : Var (Set (V 4))} {s : Var ℝ} {e : Var Phase} {t : Var ℝ}

lemma of_close {n : Var ℕ} {g₀ : Var Met} {s₀ : Var ℝ} {e₀ : Var Phase} {t₀ : Var ℝ}
    (ho : MetricOracle p W g U)
    (hs : Comp (plan p) W s) (he : Comp (plan p) W e) (ht : Comp (plan p) W t)
    (hf : ∀ [Point], Active W → FlightClose n g₀ U s₀ e₀ t₀ g s e t) :
    ExecFlight p W g s e t :=
  of_region ho hs he ht fun a => ⟨(hf a).tight, (hf a).tube⟩

variable (h : ExecFlight p W g s e t)
include h

lemma comp_ray : Comp (plan p) W (ray g s e t) := h.compute.ray
lemma comp_pRay : Comp (plan p) W (pRay g s e t) := h.compute.pRay
lemma comp_mult : Comp (plan p) W (mult g s e t) := h.compute.mult

end ExecFlight
end Bichar

open Bichar
namespace Pin.Device

/-- Fixed (row-independent) standard reference. Computing the direction
is assumed; there is no such requirement for the radius and seed. -/
structure Ready [Session] (p : Precision) (W : Work)
    (D : Hy Device) (g₀ : Hy Met) (P₀ : Hy ℝ) (U : Hy (Set (V 4)))
    (g : Var Met) (P : Var ℝ) : Prop where
  device : Std YY D
  ref : Std YY g₀
  period₀ : Std YY P₀
  region : Std YY U
  armed : Ev (D.Armed g₀ P₀ 1 U)
  metric : MetricOracle p W g (interior U)
  direction : Comp (plan p) W D.dir
  period : Comp (plan p) W P
  scenery : ∀ [Point], Active W → Scenery 3 g₀ (interior U) g
  close : ∀ [Point], Active W → NearStd YY P₀ P

lemma Ready.mono [Session] {p : Precision} {W W' : Work}
    {D : Hy Device} {g₀ : Hy Met} {P₀ : Hy ℝ} {U : Hy (Set (V 4))}
    {g : Var Met} {P : Var ℝ} (h : Ready p W D g₀ P₀ U g P)
    (r : W' ⊒[model] W) : Ready p W' D g₀ P₀ U g P :=
  { h with
    metric := h.metric.mono r
    direction := h.direction.mono r
    period := h.period.mono r
    scenery := fun a => h.scenery (a.up r)
    close := fun a => h.close (a.up r) }

structure Results [Session] (p : Precision) (W : Work)
    (D : Hy Device) (g₀ : Hy Met) (P₀ : Hy ℝ)
    (g : Var Met) (P : Var ℝ) : Prop where
  state : Comp (plan p) W (D.state g P)
  read : Comp (plan p) W (D.read g P)
  axis : Comp (plan p) W (D.axis g P)
  shape : Comp (plan p) W (D.shape g P)
  scale : Ev (D.shape g₀ P₀ ≠ 0) → Comp (plan p) W (D.scale g P)

end Pin.Device
namespace Pin

class ExecDeviceAPI : Prop where
  compute [Session] {p : Precision} {W : Work}
    {D : Hy Device} {g₀ : Hy Met} {P₀ : Hy ℝ} {U : Hy (Set (V 4))}
    {g : Var Met} {P : Var ℝ} (h : Device.Ready p W D g₀ P₀ U g P) :
    Device.Results p W D g₀ P₀ g P

namespace Device.Ready
export ExecDeviceAPI (compute)
end Device.Ready

end Pin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
