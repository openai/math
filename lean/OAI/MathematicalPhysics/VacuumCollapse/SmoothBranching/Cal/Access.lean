module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.TwinTest.TwinTest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Beacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Flash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber

/-!
# Access to stations

Xa1 and Xf2, and Ac-Ae on the closed-horizon branch. The place along the
route is represented by the **whole** spacetime metric, including in the
auxiliary cap; the vacuum equation required through its edge (station
regularity requires more than that). We use a fixed period and fixed cap
along the whole route, folding repetition and cap flexibility into the
access arguments instead.

* `Walk`: walkable towards another mark on the route (e.g., the anchor).
  Piecewise continuous in a high topology (`M`), with the extra signalling
  conditions for the creased case (X). In place of whole guides only their
  seam points are used. A common flash test for all through-paths
  decouples stop signals. We also preserve `HasRoom` along the walk:
  thus when the procedure is used to get the visible pilot for VI §21,
  we will have the cone test available to rule out traps. Like flash,
  the floor condition is kept even in the strict-only variants.
* `Faces`: the split upper pin mark leads to a walk back to the anchor
  (along strict geometry).
* `Access`: used especially for tangent geometry; detects *approach*
  by such splits in an even higher topology (`100*M`). The notion
  doesn't presuppose pin rank.
* `Ranked`: tangent geometry and a pin rank witness. As in Xf2.1, rank
  will give a locally constant access test.

A lower reserve than the manuscript's `4M` suffices, because all the
parameters needed to use the walk are chosen before `M`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Cyl Geometry World
open Bichar (Phase)
open scoped Topology

structure Zone.Proper (z : Zone) : Prop where
  valid : z.θ.Valid
  compact : IsCompact z.K
  subset : z.K ⊆ annulus
  full : z.crease = true → z.K = annulus
  unpinned : z.pinned = false → z.K = ∅ ∧ z.crease = false

abbrev Zone.U (z : Zone) : ℕ := 100 * z.θ.M

abbrev ceiling : ℝ := cut 0.193

/-- Basic admissibility for metrics along walks (`M` derivatives). -/
structure Floor (z : Zone) (p : ℕ) (g : Fabric) : Prop where
  reg : Render.Reg ceiling p g
  cd : IsCd z.θ.M g
  damp : Damping.Damped (101 * z.θ.M) g
  base : Base g
  flash : Signal.HasFlash (ge g) 0.137 0.183
  room : Signal.HasRoom (ge g)

/-- Strict geometry for walks. -/
structure Handle (z : Zone) (p : ℕ) (r : Root) : Prop where
  floor : Floor z p r.g
  edge : z.crease = false → StrictEdge (ge r.g) rim stop z.θ.G
  pilot : z.crease = true → Pilot (shift p) (ge r.g) r.y

/-- Movement in the strict regime towards the anchor. For the creased case it is
important that this is the *reverse* of the orientation of an anchored route
in Xa1. Jumps on the same geometry must allow passing a signal forwards. -/
inductive Walk (z : Zone) (p : ℕ) : Root → Root → Prop where
  | trans {r b a} (h : Walk z p r b) (k : Walk z p b a) : Walk z p r a
  | jump {r a} (left : Handle z p r) (right : Handle z p a)
      (eq : r.g = a.g)
      (hand : z.crease = true → Hand (shift p) (ge r.g) r.y a.y) :
      Walk z p r a
  | path (f : ℝ → Root)
      (strict : ∀ t ∈ Icc 0 1, Handle z p (f t))
      (cont : ∀ t ∈ Icc 0 1, TendsCOn z.θ.M (𝓝[Icc 0 1] t) (fun s => (f s).g) (f t).g X)
      (guide : z.crease = true → ContinuousOn (fun t => (f t).y) (Icc 0 1)) :
      Walk z p (f 0) (f 1)

abbrev Split (z : Zone) (p : ℕ) (g : Fabric) (e : Phase) : Prop :=
  Pin.Split (ge g) (shift p) z.K e

abbrev Tangency (z : Zone) (p : ℕ) (g : Fabric) (e : Phase) : Prop :=
  Pin.Tangency (ge g) (shift p) z.K e

abbrev Clear (z : Zone) (p : ℕ) (g : Fabric) : Prop :=
  Pin.Clear (ge g) (shift p) z.K

/-- Geometry regime used to define access. -/
structure Stage (z : Zone) (p : ℕ) (g : Fabric) : Prop where
  floor : Floor z p g
  high : IsCd z.U g
  healthy : Healthy (ge g) (shift p) rim stop z.crease z.θ.G z.K
  strict : z.pinned = false → StrictEdge (ge g) rim stop z.θ.G

/-!
### Twin excursions

To locate creases via passage through two channels, we augment the access
condition itself (rather than tracking period divisibility separately through
calibration). With any successful return to the reserve anchorage we require
such excursions starting **at** that anchorage, available with the very same
period. This requirement respects period multiplication. It is inert throughout
all local accesses / continuation arguments: there the anchor and period are
held fixed.

Excursions are for the creased construction only. A knob `d ∈ [0,1]` interpolates
between forcing passage through a northerly channel and a southerly one.
For intermediate `d`, both may be open. The pilot marks can be allowed a jump
as `d` varies; only metrics must be jointly continuous.
-/

def TwinReach (z : Zone) (a : Root) (p : ℕ) : Prop :=
  z.crease = true →
    ∃ D : ℝ, 0 < D ∧ ∃ f : unitInterval → unitInterval → Root,
      (∀ d, f d 0 = a) ∧ (∀ d t, Handle z p (f d t)) ∧
      (∀ v, TendsCOn z.θ.M (𝓝 v)
        (fun w : unitInterval × unitInterval => (f w.1 w.2).g) (f v.1 v.2).g X) ∧
      (∀ d, Continuous (fun t => (f d t).y)) ∧
      (∀ d, TwinTest (ge (f d 1).g) d D)

/-- Used particularly for a split upper ray `e`. In the closed-horizon
(non-creased) case the phase argument doesn't actually matter. -/
structure Faces (z : Zone) (a : Root) (p : ℕ) (g : Fabric) (e : Phase) : Prop where
  twin : TwinReach z a p
  walk : ∀ᶠ ε in 𝓝[>] 0, Walk z p ⟨g, buoy e ε⟩ a

def Access (z : Zone) (a : Root) (p : ℕ) (g : Fabric) : Prop :=
  ∃ h : ℕ → Fabric, TendsCOn z.U atTop h g X ∧
    ∀ n, Stage z p (h n) ∧ ∃ e, Split z p (h n) e ∧ Faces z a p (h n) e

/-- Equation/regularity prerequisites. Other stage conditions are open. -/
structure Output (z : Zone) (p : ℕ) (g : Fabric) : Prop where
  echo : Echo p g
  high : IsCd z.U g
  vac : Render.Vac ceiling g

/-- Strong-topology secant at 0 (`slope 0` in physical coordinates ignored). -/
def Secant (k : ℕ) (line : ℝ → Fabric) (slope : Fabric) : Prop :=
  TendsCOn k (𝓝[≠] 0) (fun t => t⁻¹ • (line t - line 0)) slope X

/-- Rank witness. Neither auxiliary rank (other pin, link, etc.) nor high
topology continuity *along* the line is required. -/
structure Rank (z : Zone) (p : ℕ) (g : Fabric) (e : Phase) (d : Pin.Device)
    (line : ℝ → Fabric) (slope : Fabric) : Prop where
  tangent : Tangency z p g e
  centered : d.Centered (ge g) (shift p) (Pin.cage z.K) e
  zero : line 0 = g
  output : ∀ᶠ t in 𝓝 0, Output z p (line t)
  secant : Secant z.U line slope
  ne : deriv (fun t => d.read (ge (line t)) (shift p)) 0 ≠ 0

/-- Rank tangency. To apply local access one also needs `Stage`. -/
def Ranked (z : Zone) (p : ℕ) (g : Fabric) : Prop :=
  ∃ e d line slope, Rank z p g e d line slope

/-- The statuses for which we have local constancy of the access test. -/
def Active (z : Zone) (p : ℕ) (g : Fabric) : Prop :=
  (∃ e, Split z p g e) ∨ Ranked z p g

/-! ## Basic implications -/

variable {z : Zone} {p : ℕ} {r a : Root} {g : Fabric} {e : Phase}

theorem Floor.period_pos (h : Floor z p g) : 0 < shift p :=
  shift_pos (by exact_mod_cast h.reg.hp)

theorem Floor.period (h : Floor z p g) : Bichar.shift (shift p) (ge g) = ge g :=
  funext (h.reg.echo.back .e)

theorem Floor.cd₂ (h : Floor z p g) : ContDiffOn ℝ 2 g X :=
  fun _ hx => (h.reg.cd.contDiffAt hx).contDiffWithinAt.of_le (by
    have hl : 2 ≤ Render.coreLevel := by
      rw [Render.coreLevel_eq, Render.baseLevel_eq]
      decide
    exact_mod_cast hl)

theorem Floor.setup (h : Floor z p g) (_hz : z.Proper) : Geometry.Setup (ge g) rim stop :=
  h.base.setup_e h.cd₂ ⟨by norm_num [rim], by norm_num [rim]⟩
    ⟨by norm_num [stop], by norm_num [stop]⟩

theorem Floor.pin_setup (h : Floor z p g) (hz : z.Proper) :
    Pin.Setup (ge g) (shift p) z.K :=
  ⟨h.period_pos, h.period, hz.compact, fun _ hx =>
    h.base.regular_e h.cd₂ (le_trans (by norm_num [rim]) (hz.subset hx).1)⟩

theorem Stage.output (h : Stage z p g) : Output z p g :=
  ⟨h.floor.reg.echo, h.high, h.floor.reg.vac⟩

theorem Handle.walk (h : Handle z p r) : Walk z p r r :=
  .jump h h rfl fun b => (h.pilot b).hand

theorem Walk.left (h : Walk z p r a) : Handle z p r := by
  induction h with
  | trans _ _ hl _ => exact hl
  | jump hr => exact hr
  | path f hf => exact hf _ (left_mem_Icc.mpr zero_le_one)

theorem Walk.right (h : Walk z p r a) : Handle z p a := by
  induction h with
  | trans _ _ _ ha => exact ha
  | jump _ ha => exact ha
  | path f hf => exact hf _ (right_mem_Icc.mpr zero_le_one)

theorem Faces.access (h : Faces z a p g e)
    (hg : Stage z p g) (hs : Split z p g e) : Access z a p g :=
  ⟨_, fun _ hx => (hg.high.contDiffAt hx).tendsCAt, fun _ => ⟨hg, e, hs, h⟩⟩

theorem Access.handle (h : Access z a p g) : Handle z p a := by
  obtain ⟨_, _, ht⟩ := h
  obtain ⟨_, _, _, hw⟩ := ht 0
  obtain ⟨_, hp⟩ := hw.walk.exists
  exact hp.right

theorem Access.twin (h : Access z a p g) : TwinReach z a p := by
  obtain ⟨_, _, ht⟩ := h
  obtain ⟨_, _, _, hw⟩ := ht 0
  exact hw.twin

theorem Ranked.tangent (h : Ranked z p g) : ∃ e, Tangency z p g e := by
  obtain ⟨e, _, _, _, hr⟩ := h
  exact ⟨e, hr.tangent⟩

theorem Ranked.active (h : Ranked z p g) : Active z p g := .inr h

theorem Rank.ranked {d : Pin.Device} {line : ℝ → Fabric} {slope : Fabric}
    (h : Rank z p g e d line slope) : Ranked z p g := ⟨_, _, _, _, h⟩

theorem Split.active (h : Split z p g e) : Active z p g := .inl ⟨_, h⟩

/-! ## Local principle -/

class AccessAPI : Prop where
  persists {z : Zone} {p : ℕ} {g : Fabric}
    (hg : Stage z p g) (hz : z.Proper)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → Fabric}
    (ho : ∀ᶠ i in l, Output z p (h i))
    (ht : TendsCOn z.U l h g X) :
    ∀ᶠ i in l, Stage z p (h i)
  split_near {z : Zone} {p : ℕ} {g : Fabric}
    (hg : Stage z p g) (hz : z.Proper)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → Fabric}
    (ho : ∀ᶠ i in l, Output z p (h i))
    (ht : TendsCOn z.U l h g X)
    (hs : ∃ e, Split z p g e) :
    ∀ᶠ i in l, ∃ e, Split z p (h i) e
  clear_near {z : Zone} {p : ℕ} {g : Fabric}
    (hg : Stage z p g) (hz : z.Proper)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → Fabric}
    (ho : ∀ᶠ i in l, Output z p (h i))
    (ht : TendsCOn z.U l h g X)
    (hc : Clear z p g) :
    ∀ᶠ i in l, Clear z p (h i)
  local_access {z : Zone} {p : ℕ} {g : Fabric}
    (hg : Stage z p g) (hz : z.Proper)
    (a : Root) (ha : Active z p g)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → Fabric}
    (ho : ∀ᶠ i in l, Output z p (h i))
    (ht : TendsCOn z.U l h g X) :
    ∀ᶠ i in l, Active z p (h i) → (Access z a p g ↔ Access z a p (h i))
  local_walk {z : Zone} {p : ℕ} {g : Fabric}
    (hg : Stage z p g) (hz : z.Proper)
    (a : Root) (hp : z.pinned = false)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → Fabric}
    (ho : ∀ᶠ i in l, Output z p (h i))
    (ht : TendsCOn z.U l h g X) :
    ∀ᶠ i in l, Walk z p ⟨g, 0⟩ a ↔ Walk z p ⟨h i, 0⟩ a
  faces {z : Zone} {p : ℕ} {g : Fabric} {a : Root} {e : Phase}
    (ha : Access z a p g)
    (hz : z.Proper) (hg : Stage z p g) (hs : Split z p g e) :
    Faces z a p g e
  axis_device {z : Zone} {p : ℕ} {g : Fabric}
    (hg : Stage z p g) (hz : z.Proper)
    {e : Phase} (ht : Tangency z p g e) :
    ∃ d : Pin.Device, d.Centered (ge g) (shift p) (Pin.cage z.K) e ∧
      ∃ i : Fin 3, d.dir = Pi.single i 1 ∨ d.dir = Pi.single i (-1)
  stays_centered {z : Zone} {p : ℕ} {g : Fabric}
    (hg : Stage z p g) (hz : z.Proper)
    {e : Phase} (ht : Tangency z p g e)
    {d : Pin.Device} (hd : d.Centered (ge g) (shift p) (Pin.cage z.K) e)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → Fabric}
    (ho : ∀ᶠ i in l, Output z p (h i))
    (hc : TendsCOn z.U l h g X) :
    ∀ᶠ i in l, ∀ e', Tangency z p (h i) e' →
      d.Centered (ge (h i)) (shift p) (Pin.cage z.K) e'
  /-- Repetition rules use a tangency at the point in question (except for
  `Walk`, where repetition is straightforward). -/
  repeat_walk {z : Zone} {p n : ℕ} {r a : Root}
    (h : Walk z p r a) (hz : z.Proper) (hn : 0 < n) :
    Walk z (p * n) r a
  repeat_stage {z : Zone} {p n : ℕ} {g : Fabric} {e : Phase}
    (hg : Stage z p g) (hz : z.Proper)
    (ht : z.pinned = true → Tangency z p g e) (hn : 0 < n) :
    Stage z (p * n) g ∧ (z.pinned = true → Tangency z (p * n) g e)
  repeat_ranked {z : Zone} {p n : ℕ} {g : Fabric}
    (h : Ranked z p g) (hz : z.Proper) (hg : Stage z p g) (hn : 0 < n) :
    Ranked z (p * n) g
  repeat_access {z : Zone} {p n : ℕ} {g : Fabric} {a : Root} {e : Phase}
    (h : Access z a p g) (hz : z.Proper) (hg : Stage z p g)
    (ht : Tangency z p g e) (hn : 0 < n) :
    Access z a (p * n) g
  shot_diff {z : Zone} {p : ℕ} {g : Fabric}
    (hg : Stage z p g) (hz : z.Proper)
    {line : ℝ → Fabric} {slope : Fabric}
    (h₀ : line 0 = g) (hc : ∀ᶠ t in 𝓝 0, Echo p (line t) ∧ IsCd z.U (line t))
    (h : Secant z.U line slope)
    {d : Pin.Device} (hd : d.Armed (ge g) (shift p) 1 (Pin.cage z.K)) :
    DifferentiableAt ℝ (fun t => d.shot (ge (line t)) (shift p) 1) 0
  deriv_repeat {z : Zone} {p n : ℕ} {g : Fabric}
    (hg : Stage z p g) (hz : z.Proper)
    {e : Phase} (ht : Tangency z p g e) (hn : 0 < n)
    {line : ℝ → Fabric} {slope : Fabric}
    (h₀ : line 0 = g) (hc : ∀ᶠ t in 𝓝 0, Echo p (line t) ∧ IsCd z.U (line t))
    (h : Secant z.U line slope)
    {d d' : Pin.Device}
    (hd : d.Centered (ge g) (shift p) (Pin.cage z.K) e)
    (hd' : d'.Centered (ge g) (shift (p * n : ℕ)) (Pin.cage z.K) e) :
    (e.2 ⬝ᵥ d'.dir) * deriv (fun t => d'.read (ge (line t)) (shift (p * n : ℕ))) 0 =
    n * ((e.2 ⬝ᵥ d.dir) * deriv (fun t => d.read (ge (line t)) (shift p)) 0)
  continuous_line {z : Zone} {p : ℕ} {g : Fabric}
    (h : Ranked z p g) (hz : z.Proper) (hg : Stage z p g)
    (hc : IsCd (101 * z.θ.M) g) :
    ∃ e d line slope, Rank z p g e d line slope ∧
      ∀ᶠ t in 𝓝 0, TendsCOn z.θ.M (𝓝 t) line (line t) X
  detune {z : Zone} {p : ℕ} {g : Fabric} {e : Phase} {d : Pin.Device}
    {line : ℝ → Fabric} {slope : Fabric}
    (h : Rank z p g e d line slope)
    (hz : z.Proper) (hg : Stage z p g)
    (hp : 0 < deriv (fun t => d.read (ge (line t)) (shift p)) 0) :
    ∀ᶠ t in 𝓝[>] 0, Stage z p (line t) ∧
      0 < d.read (ge (line t)) (shift p) ∧
      ∃ e', d.Bridge (ge (line t)) (shift p) z.K e'

namespace Stage
export AccessAPI (persists split_near clear_near local_access repeat_stage shot_diff deriv_repeat
  axis_device stays_centered local_walk)
end Stage

namespace Access
export AccessAPI (faces repeat_access)
end Access

namespace Walk
export AccessAPI (repeat_walk)
end Walk

namespace Ranked
export AccessAPI (repeat_ranked continuous_line)
end Ranked

namespace Rank
export AccessAPI (detune)
end Rank

/-! ## Consequences -/

variable {line : ℝ → Fabric} {slope : Fabric} {d : Pin.Device}

theorem Secant.tends {k : ℕ} (h : Secant k line slope) (hc : IsCd k (line 0)) :
    TendsCOn k (𝓝[≠] 0) line (line 0) X := by
  intro x hx
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  refine (((tendsCAt_const h₀).smul (h x hx)).add (hc.contDiffAt hx).tendsCAt).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with z hz
    rw [Pi.smul_apply, smul_inv_smul₀ hz, Pi.sub_apply, sub_add_cancel]
  · exact .of_forall (by simp)

theorem Rank.tends (h : Rank z p g e d line slope) :
    TendsCOn z.U (𝓝[≠] 0) line g X :=
  h.zero ▸ h.secant.tends h.output.self_of_nhds.high

variable [AccessAPI]

theorem Rank.shot_diff (h : Rank z p g e d line slope) (hz : z.Proper) (hg : Stage z p g) :
    DifferentiableAt ℝ (fun t => d.shot (ge (line t)) (shift p) 1) 0 :=
  hg.shot_diff hz h.zero (h.output.mono fun _ ho => ⟨ho.echo, ho.high⟩)
    h.secant h.centered.toArmed

theorem Rank.detune_faces (h : Rank z p g e d line slope)
    (hz : z.Proper) (hg : Stage z p g)
    (hp : 0 < deriv (fun t => d.read (ge (line t)) (shift p)) 0)
    (ha : Access z a p g) :
    ∀ᶠ t in 𝓝[>] 0, Stage z p (line t) ∧
      0 < d.read (ge (line t)) (shift p) ∧
      ∃ e', d.Bridge (ge (line t)) (shift p) z.K e' ∧
        ∀ᶠ ε in 𝓝[>] 0, Walk z p ⟨line t, buoy e' ε⟩ a := by
  have hl := hg.local_access hz a h.ranked.active
    (h.output.filter_mono nhdsWithin_le_nhds) h.tends
  filter_upwards [h.detune hz hg hp, hl.filter_mono (nhdsGT_le_nhdsNE 0)] with t h₁ h₂
  obtain ⟨hs, hr, e', hb⟩ := h₁
  have he : Split z p (line t) e' := hb.split
  exact ⟨hs, hr, e', hb, (((h₂ he.active).mp ha).faces hz hs he).walk⟩

/-- Access propagates along connected sets in the split and ranked-tangent
regimes. -/
theorem access_constant (hz : z.Proper) (a : Root)
    {ι : Type} [TopologicalSpace ι] [FirstCountableTopology ι]
    {S : Set ι} (hc : IsPreconnected S)
    {f : ι → Fabric}
    (hs : ∀ i ∈ S, Stage z p (f i))
    (ha : ∀ i ∈ S, Active z p (f i))
    (ht : ∀ i ∈ S, TendsCOn z.U (𝓝[S] i) f (f i) X)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    Access z a p (f i) ↔ Access z a p (f j) := by
  refine hc.induction₂' (fun x y => Access z a p (f x) ↔ Access z a p (f y))
    (fun x hx => ?_) (fun _ _ _ _ _ _ => Iff.trans) hi hj
  have he : ∀ᶠ y in 𝓝[S] x, y ∈ S := eventually_mem_nhdsWithin
  filter_upwards [he, (hs x hx).local_access hz a (ha x hx)
    (he.mono fun y hy => (hs y hy).output) (ht x hx)] with y hy h
  exact ⟨h (ha y hy), (h (ha y hy)).symm⟩

/-- On the split side and accessible; the open-set test for degree
arguments (Xf2.2; taking connected components isn't necessary here). -/
def Favorable (z : Zone) (a : Root) (p : ℕ) (g : Fabric) : Prop :=
  (∃ e, Split z p g e) ∧ Access z a p g

theorem Favorable.near (h : Favorable z a p g)
    (hz : z.Proper) (hg : Stage z p g)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Fabric}
    (ho : ∀ᶠ i in l, Output z p (f i))
    (ht : TendsCOn z.U l f g X) :
    ∀ᶠ i in l, Favorable z a p (f i) := by
  filter_upwards [hg.split_near hz ho ht h.1, hg.local_access hz a (.inl h.1) ho ht]
    with i hs ha
  exact ⟨hs, (ha (.inl hs)).mp h.2⟩

theorem Access.not_clear (h : Access z a p g)
    (hz : z.Proper) (hg : Stage z p g) :
    ¬ Clear z p g := by
  intro hc
  obtain ⟨f, ht, hf⟩ := h
  obtain ⟨i, hi⟩ := (hg.clear_near hz (.of_forall fun i => (hf i).1.output) ht hc).exists
  obtain ⟨e, he, -⟩ := (hf i).2
  exact hi ⟨e, he.toUp⟩

theorem Access.tangent (h : Access z a p g)
    (hz : z.Proper) (hg : Stage z p g) (hn : ¬ Favorable z a p g) :
    ∃ e, Tangency z p g e :=
  (hg.healthy.crossing.resolve_left (h.not_clear hz hg)).resolve_left fun hs => hn ⟨hs, h⟩

theorem access_of_closure
    {ι : Type} [TopologicalSpace ι] [FirstCountableTopology ι]
    {S : Set ι} {f : ι → Fabric} {i : ι}
    (hz : z.Proper)
    (hs : ∀ j ∈ S, Stage z p (f j))
    (ht : TendsCOn z.U (𝓝[S] i) f (f i) X)
    (hc : i ∈ closure {j ∈ S | Favorable z a p (f j)}) :
    Access z a p (f i) := by
  obtain ⟨j, hj, hji⟩ := mem_closure_iff_seq_limit.mp hc
  have hjs := tendsto_nhdsWithin_iff.mpr ⟨hji, .of_forall fun n => (hj n).1⟩
  refine ⟨fun n => f (j n), fun x hx => (ht x hx).reindex hjs, fun n => ?_⟩
  obtain ⟨hj, ⟨e, he⟩, ha⟩ := hj n
  exact ⟨hs _ hj, e, he, ha.faces hz (hs _ hj) he⟩

/-! ## Pin-optional variants

For zones not asking for a pin or creases we use an easier access criterion:
a strict walk, starting right at the candidate, back to the anchor. No boundary
crossing in pin space is needed; however we can use exactly the same degree
boxes, putting "plus" on an entire component. -/

section
omit [AccessAPI]

abbrev Qualified (z : Zone) (p : ℕ) (g : Fabric) : Prop :=
  z.pinned = true → Ranked z p g

structure QualifiedAccess (z : Zone) (a : Root) (p : ℕ) (g : Fabric) : Prop where
  pins : z.pinned = true → Access z a p g
  walk : z.pinned = false → Walk z p ⟨g, 0⟩ a

structure PlusAccess (z : Zone) (a : Root) (p : ℕ) (g : Fabric) : Prop where
  pins : z.pinned = true → Favorable z a p g
  walk : z.pinned = false → Walk z p ⟨g, 0⟩ a

theorem clear_empty {g' : Bichar.Met} {P : ℝ} : Pin.Clear g' P ∅ := by
  rintro ⟨_, he⟩
  exact (he.stays 0).mem _ left_mem_uIcc

theorem healthy_empty {g' : Bichar.Met} {P c d : ℝ} {J : ℕ} {b : Bool} :
    Healthy g' P c d b J ∅ :=
  ⟨.inl clear_empty, fun _ he => (clear_empty ⟨_, he⟩).elim⟩

theorem clear_of_unpinned (hz : z.Proper) (hp : z.pinned = false) : Clear z p g := by
  unfold Clear
  rw [(hz.unpinned hp).1]
  exact clear_empty

theorem PlusAccess.iff_pins (hp : z.pinned = true) :
    PlusAccess z a p g ↔ Favorable z a p g :=
  ⟨fun h => h.pins hp, fun h => ⟨fun _ => h, by simp [hp]⟩⟩

theorem PlusAccess.iff_walk (hp : z.pinned = false) :
    PlusAccess z a p g ↔ Walk z p ⟨g, 0⟩ a :=
  ⟨fun h => h.walk hp, fun h => ⟨by simp [hp], fun _ => h⟩⟩

theorem QualifiedAccess.iff_pins (hp : z.pinned = true) :
    QualifiedAccess z a p g ↔ Access z a p g :=
  ⟨fun h => h.pins hp, fun h => ⟨fun _ => h, by simp [hp]⟩⟩

theorem QualifiedAccess.iff_walk (hp : z.pinned = false) :
    QualifiedAccess z a p g ↔ Walk z p ⟨g, 0⟩ a :=
  ⟨fun h => h.walk hp, fun h => ⟨by simp [hp], fun _ => h⟩⟩

theorem Qualified.tangent (h : Qualified z p g) :
    ∃ e, z.pinned = true → Tangency z p g e := by
  cases hp : z.pinned
  · exact ⟨0, by simp⟩
  obtain ⟨e, he⟩ := (h hp).tangent
  exact ⟨e, fun _ => he⟩

theorem QualifiedAccess.handle (h : QualifiedAccess z a p g) : Handle z p a := by
  cases hp : z.pinned
  · exact (h.walk hp).right
  · exact (h.pins hp).handle

end

theorem Qualified.repeat_qualified {n : ℕ} (h : Qualified z p g) (hz : z.Proper)
    (hg : Stage z p g) (hn : 0 < n) : Qualified z (p * n) g :=
  fun hp => (h hp).repeat_ranked hz hg hn

theorem QualifiedAccess.repeat_qualifiedAccess {n : ℕ} (h : QualifiedAccess z a p g)
    (hz : z.Proper) (hg : Stage z p g) (ht : z.pinned = true → Tangency z p g e)
    (hn : 0 < n) : QualifiedAccess z a (p * n) g :=
  ⟨fun hp => (h.pins hp).repeat_access hz hg (ht hp) hn,
    fun hp => (h.walk hp).repeat_walk hz hn⟩

theorem Stage.local_qualifiedAccess (hg : Stage z p g) (hz : z.Proper)
    (a : Root) (ha : Qualified z p g)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → Fabric}
    (ho : ∀ᶠ i in l, Output z p (h i))
    (ht : TendsCOn z.U l h g X) :
    ∀ᶠ i in l, Qualified z p (h i) →
      (QualifiedAccess z a p g ↔ QualifiedAccess z a p (h i)) := by
  cases hp : z.pinned
  · simp only [QualifiedAccess.iff_walk hp]
    exact (hg.local_walk hz a hp ho ht).mono fun _ hi _ => hi
  · simp only [QualifiedAccess.iff_pins hp]
    exact (hg.local_access hz a (ha hp).active ho ht).mono fun _ hi h' => hi (h' hp).active

theorem qualifiedAccess_constant (hz : z.Proper) (a : Root)
    {ι : Type} [TopologicalSpace ι] [FirstCountableTopology ι]
    {S : Set ι} (hc : IsPreconnected S)
    {f : ι → Fabric}
    (hs : ∀ i ∈ S, Stage z p (f i))
    (ha : ∀ i ∈ S, Qualified z p (f i))
    (ht : ∀ i ∈ S, TendsCOn z.U (𝓝[S] i) f (f i) X)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    QualifiedAccess z a p (f i) ↔ QualifiedAccess z a p (f j) := by
  refine hc.induction₂' (fun x y => QualifiedAccess z a p (f x) ↔ QualifiedAccess z a p (f y))
    (fun x hx => ?_) (fun _ _ _ _ _ _ => Iff.trans) hi hj
  have he : ∀ᶠ y in 𝓝[S] x, y ∈ S := eventually_mem_nhdsWithin
  filter_upwards [he, (hs x hx).local_qualifiedAccess hz a (ha x hx)
    (he.mono fun y hy => (hs y hy).output) (ht x hx)] with y hy h
  exact ⟨h (ha y hy), (h (ha y hy)).symm⟩

theorem PlusAccess.near (h : PlusAccess z a p g)
    (hz : z.Proper) (hg : Stage z p g)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Fabric}
    (ho : ∀ᶠ i in l, Output z p (f i))
    (ht : TendsCOn z.U l f g X) :
    ∀ᶠ i in l, PlusAccess z a p (f i) := by
  cases hp : z.pinned
  · simp only [PlusAccess.iff_walk hp]
    exact (hg.local_walk hz a hp ho ht).mono fun _ hi => hi.mp (h.walk hp)
  · simp only [PlusAccess.iff_pins hp]
    exact (h.pins hp).near hz hg ho ht

theorem qualifiedAccess_of_closure
    {ι : Type} [TopologicalSpace ι] [FirstCountableTopology ι]
    {S : Set ι} {f : ι → Fabric} {i : ι} (hi : i ∈ S)
    (hz : z.Proper)
    (hs : ∀ j ∈ S, Stage z p (f j))
    (ht : TendsCOn z.U (𝓝[S] i) f (f i) X)
    (hc : i ∈ closure {j ∈ S | PlusAccess z a p (f j)}) :
    QualifiedAccess z a p (f i) := by
  constructor
  · intro hp
    simp only [PlusAccess.iff_pins hp] at hc
    exact access_of_closure hz hs ht hc
  intro hp
  obtain ⟨j, hj, hji⟩ := mem_closure_iff_seq_limit.mp hc
  have hjs := tendsto_nhdsWithin_iff.mpr ⟨hji, .of_forall fun n => (hj n).1⟩
  have ho : ∀ᶠ j in 𝓝[S] i, Output z p (f j) :=
    eventually_mem_nhdsWithin.mono fun j h => (hs j h).output
  obtain ⟨n, hn⟩ := (hjs.eventually ((hs i hi).local_walk hz a hp ho ht)).exists
  exact hn.mpr ((hj n).2.walk hp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
