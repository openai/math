module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Outputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Meter regularity

This API groups the regularity needed in tuning the outer meters of
nonlinear station solvers and the linearity and stability of their
linearizations. See Ha, Hb, Hc, Hp, Vq.

* `Arms`: reference conditions at an ordinary station / trial
  (solutions and unsolved trials behave the same here).
* `Following`: nearby trials, using only weak convergence, through
  `depth` (far less than the system's available regularity).
* `MeterAPI`: convergence, secant convergence, cube estimates,
  locality (keyhole measurements and chamber localization).
* `Optics`: individual meter estimates with even weaker requirements
  (through possibly smaller footprints).
* See also `Licensed` for the detuning array.

Statements are independent of any system's internal laws; they work
directly on the data types `Run`, `Cmd`, `Meter` etc. Some
arguments are phrased as persistence along ultrafilter-indexed
families. The regularity here doesn't need the more delicate gauges
of wave estimates; plain isotropic bounds more than suffice. We give
most statements directly in terms of `Approach` and `Clean`
and one may use `IsoAPI` with a margin of two derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar EAlg Ha Ultra
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ground (Ten ℝ)

section

variable {θ : Turf} {U W : Set (V 4)} {s : Run θ} {c : Cmd}

def depth (c : Cmd) := 6 + c.job.loss

theorem depth_ge (c : Cmd) : 100 ≤ depth c := by
  unfold depth Hb.Job.loss
  omega

/-- Keyhole persistence conclusion. -/
structure Reads (U W : Set (V 4)) (s : Run θ) (c : Cmd) : Prop where
  accepts : c.kit.Accepts c.job U s.I c.knobs c.slip
  armed : c.job.pinned = true → c.device.Armed s.E s.P 1 W
  shape : c.job.pinned = true → 0 < c.device.shape s.E s.P

/-- Ordinary reference conditions on a station trial. -/
structure Arms (U W : Set (V 4)) (s : Run θ) (c : Cmd) : Prop extends Reads U W s c where
  works : c.kit.Works c.job 6
  period : Function.Periodic s.u c.job.P
  slicedI : ∀ x ∈ interior U, Sliced (s.I x)
  slicedE : ∀ x ∈ interior W, Sliced (s.E x)
  u : Clean (depth c) univ s.u
  v : Clean (depth c) univ s.v
  recvA : ∀ i, Clean 6 univ (s.east.recvA i)

theorem Reads.mono (h : Reads U W s c) {U' W'} (hu : U ⊆ U') (hw : W ⊆ W') :
    Reads U' W' s c :=
  ⟨h.accepts.mono hu, fun hp => (h.armed hp).mono hw, h.shape⟩

/-- Actual trials near the reference, with the *same* job, kit,
device, period, and slab span. No convergence hypotheses for any
other fields, such as tapes and rates, are needed here. -/
structure Following (s : Run θ) (c : Cmd) (t : Hy (Run θ)) (a : Hy Cmd) : Prop where
  job : Ev (a.job = c.job)
  kit : Ev (a.kit = c.kit)
  device : Ev (a.device = c.device)
  P : Ev (t.P = s.P)
  span : Ev (t.east.span = s.east.span)
  period : Ev (Function.Periodic t.u c.job.P)
  u : Approach (depth c) univ uf (fun _ => t.u) s.u
  v : Approach (depth c) univ uf (fun _ => t.v) s.v
  recvA : ∀ i, Approach 6 univ uf (fun _ => t.east.recvA i) (s.east.recvA i)
  xi : Near (𝓝 s.xi) t.xi
  knobs : Hb.TendsKnobs c.job uf (fun _ => a.knobs) c.knobs
  slip : Hb.TendsSlip c.job uf (fun _ => a.slip) c.slip
  tilt : ∀ i ∈ c.job.tilts, Near (𝓝 (c.tilt i)) (a.tilt i)

theorem Arms.following (h : Arms U W s c) : Following s c s c where
  job := .of_forall rfl
  kit := .of_forall rfl
  device := .of_forall rfl
  P := .of_forall rfl
  span := .of_forall rfl
  period := .of_forall h.period
  u := h.u.approach
  v := h.v.approach
  recvA i := (h.recvA i).approach
  xi := tendsto_const_nhds
  knobs _ _ := tendsto_const_nhds
  slip n hn := ⟨tendsto_const_nhds, .of_forall fun _ => (h.accepts.valid.range n hn).1⟩
  tilt _ _ := tendsto_const_nhds

theorem Arms.licensed (h : Arms U W s c) : Licensed c.rack s.u where
  works n hn := ⟨_, _, by omega, h.works.setting n hn⟩
  pass := h.accepts.bridges.pass
  sliced x hx := by
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp hx
    exact h.slicedI x (h.accepts.bridges.keep n hn hx)
  clean := (h.u.of_le (depth_ge _)).mono (subset_univ _)

/-- Inputs for meter cube estimates. The fields have mixed-difference estimates;
slips and allocator setups (not allocator inputs) are fixed across the cube.
All vertices that occur must be near the reference. No requirement that
the box lengths be infinitesimal. -/
structure CubeTest (s : Run θ) (c : Cmd) (b : Hy Box) (k : ℕ)
    (t : HC (Run θ)) (a : HC Cmd) : Prop where
  dim : Ev (b.dim ≤ 6)
  vertices (v : Hy (Finset ℕ)) : Ev (v ⊆ b.axes) → Following s c (vertex v t) (vertex v a)
  slip (v : Hy (Finset ℕ)) : Ev (v ⊆ b.axes) → Ev ((vertex v a).slip = (vertex ∅ a).slip)
  east (v : Hy (Finset ℕ)) : Ev (v ⊆ b.axes) → Ev ((vertex v t).east = (vertex ∅ t).east)
  depth_le : depth c + 2 ≤ k
  u : t.u ≲g[(Ground.Iso k univ).box b] 1
  v : t.v ≲g[(Ground.Iso k univ).box b] 1
  xi (n i) : b.N (t.xi n i) ≲ 1
  knobs : ∀ i ∈ c.job.keys, b.N (a.knobs i) ≲ 1
  tilt : ∀ i ∈ c.job.tilts, b.N (a.tilt i) ≲ 1

end

class MeterAPI : Prop where
  /-- Convenient source of receiver convergence from setup approximation. -/
  recvA {s : Setup} (hs : ∀ i, Clean 6 univ (s.recvA i))
      {k : ℕ} (hk : 8 ≤ k) {t : Hy Setup}
      (ht : t.wires - s.wires ≺₀g[Setup.iso k] 1) (i : ℕ) :
    Approach 6 univ uf (fun _ => t.recvA i) (s.recvA i)

  persists {θ U W} {s : Run θ} {c} (h : Arms U W s c)
      {t : Hy (Run θ)} {a : Hy Cmd} (ht : Following s c t a) :
    Ev (Reads U W t a)
  tends {θ U W} {s : Run θ} {c} (h : Arms U W s c)
      {t : Hy (Run θ)} {a : Hy Cmd} (ht : Following s c t a) {i} (hi : i ∈ s.board c) :
    Near (𝓝 (s.outputs c i)) (t.outputs a i)

  secant {θ U W} {s : Run θ} {c} (h : Arms U W s c)
      {t : Hy (Run θ)} {a : Hy Cmd} (ht : Following s c t a)
      {t' : Hy (Run θ)} {a' : Hy Cmd} (ht' : Following s c t' a')
      (heast : Ev (t'.east = t.east)) (hslip : Ev (a'.slip = a.slip)) (htilt : Ev (a'.tilt = a.tilt))
      {du dv dx dk} {r : Hy ℝ}
      (hu : Approach (depth c) univ uf (fun _ => r • (t'.u - t.u)) du)
      (hv : Approach (depth c) univ uf (fun _ => r • (t'.v - t.v)) dv)
      (hx : Near (𝓝 dx) (r • (t'.xi - t.xi)))
      (hk : Hb.TendsKnobs c.job uf (fun _ => r • (a'.knobs - a.knobs)) dk)
      {i} (hi : i ∈ s.board c) :
    Near (𝓝 (s.doutputs c du dv dx dk i)) (r • (t'.outputs a' i - t.outputs a i))

  linear {θ U W} {s : Run θ} {c} (h : Arms U W s c) {u v u' v'}
      (hu : Clean (depth c) univ u) (hv : Clean (depth c) univ v)
      (hu' : Clean (depth c) univ u') (hv' : Clean (depth c) univ v')
      (hp : Function.Periodic u c.job.P) (hp' : Function.Periodic u' c.job.P)
      (x k x' k') (a b : ℝ) {i} (hi : i ∈ s.board c) :
    s.doutputs c (a • u + b • u') (a • v + b • v') (a • x + b • x') (a • k + b • k') i =
      a * s.doutputs c u v x k i + b * s.doutputs c u' v' x' k' i

  tends_d {θ U W} {s : Run θ} {c} (h : Arms U W s c)
      {t : Hy (Run θ)} {a : Hy Cmd} (ht : Following s c t a)
      {u v x k} {ui vi : Hy G} {xi : Hy (Slots ℝ)} {ki : Hy (Hb.Knob → ℝ)}
      (hu : Approach (depth c) univ uf @ui u) (hv : Approach (depth c) univ uf @vi v)
      (hx : Near (𝓝 x) xi) (hk : Hb.TendsKnobs c.job uf @ki k)
      (hp : Ev (Function.Periodic ui c.job.P))
      {i} (hi : i ∈ s.board c) :
    Near (𝓝 (s.doutputs c u v x k i)) (t.doutputs a ui vi xi ki i)

  box {θ U W} {s : Run θ} {c} (h : Arms U W s c)
      {b : Hy Box} {k} {t : HC (Run θ)} {a : HC Cmd}
      (hc : CubeTest s c b k t a) {i} (hi : i ∈ s.board c) :
    b.N (t.outputs a i) ≲ 1

  /-- Locality in the fields. -/
  locality {θ U W} {s : Run θ} {c} (h : Arms U W s c) {t : Run θ}
      (hP : t.P = s.P) (heast : t.east = s.east) (hx : t.xi = s.xi)
      (hp : Function.Periodic t.u c.job.P)
      (hu : EqOn s.u.uncurry t.u.uncurry (interior U))
      (hv : EqOn s.v.uncurry t.v.uncurry (interior W))
      (hr : EqOn s.v.uncurry t.v.uncurry s.east.locus) :
    Reads U W t c ∧
      EqOn (s.outputs c) (t.outputs c) ↑(s.board c) ∧
      EqOn (s.detune c) (t.detune c) ↑c.job.c.nodes

namespace Arms
export MeterAPI (persists tends secant linear tends_d box locality)
end Arms

/-! ## Individual meters on weak footprints -/

/-- Independent pin optics (one order on scale uses depth 3).
In `pin_stable` we can forget knobs, by taking the active set empty;
for dummy knob perturbations use `atKeys_const`. -/
class Optics : Prop where
  pin_stable {ι : Type} {D : Pin.Device} {g p W}
      (ha : D.Armed g p 1 W) (hs : 0 < D.shape g p)
      (hg : Form 3 (interior W) 0 g) (hx : ∀ x ∈ interior W, Sliced (g x))
      {l : Filter ι} :
    Stable 3 (interior W) 0 (∅ : Set Unit)
      (fun g _ => D.scale g p) g 0 l (fun _ g _ => D.scale g p)
  pin_persists {ι : Type} {D : Pin.Device} {g p W}
      (ha : D.Armed g p 1 W) (hs : 0 < D.shape g p)
      {l : Filter ι} {gi}
      (hg : Moving 3 (interior W) 0 l gi g) (hx : ∀ x ∈ interior W, Sliced (g x)) :
    ∀ᶠ i in l, D.Armed (gi i) p 1 W ∧ 0 < D.shape (gi i) p

export Optics (pin_stable pin_persists)

variable {ι : Type} {l : Filter ι} {m n : ℕ} {U : Set (V 4)}
  {g : Met} {j : Hb.Job}

/-- Independent row optics. Also supports arbitrary acceptances with
slips and slip variation; no differentiation in the slip variable is
claimed. -/
theorem eval_stable [Hb.MarkAPI] {k : Hb.MarkKit} {z u ui v vi}
    (hw : k.Works j m) (hm : 1 ≤ m) (ha : k.Accepts j U g z u)
    (hg : Form (1 + j.loss) (interior U) j.P g)
    (hx : ∀ x ∈ interior U, Sliced (g x))
    (hu : Hb.TendsSlip j l ui u)
    (hv : AtKeys (↑j.tilts) l vi v)
    {r} (hr : r ∈ j.rows) :
    Stable (1 + j.loss) (interior U) j.P ↑j.keys
      (fun g z => k.eval j g z u v r) g z l
      (fun i g z => k.eval j g z (ui i) (vi i) r) where
  two := by unfold Hb.Job.loss; omega
  base := hg
  sliced := hx
  plot bg bz hG hp hpi hz := by
    subst g
    subst z
    exact (Hb.MarkAPI.execute (hw.of_le hm) ha ⟨hG, hp, hpi⟩ hz hu).eval
      (v := fun i _ => vi i) (v₀ := fun _ => v)
      (fun a ha => tendsCAt_const (hv a ha)) hr

/-- Ordinary family (no external variation). -/
theorem eval_stable_const [Hb.MarkAPI] {k : Hb.MarkKit} {z u}
    (hw : k.Works j m) (hm : 1 ≤ m) (ha : k.Accepts j U g z u)
    (hg : Form (1 + j.loss) (interior U) j.P g)
    (hx : ∀ x ∈ interior U, Sliced (g x))
    (v) {r} (hr : r ∈ j.rows) :
    Stable (1 + j.loss) (interior U) j.P ↑j.keys
      (fun g z => k.eval j g z u v r) g z l
      (fun _ g z => k.eval j g z u v r) :=
  eval_stable hw hm ha hg hx
    (fun n hn => ⟨tendsto_const_nhds, .of_forall fun _ => (ha.valid.range n hn).1⟩)
    atKeys_const hr

theorem Moving.tendsMetric {gi}
    (h : Moving n U j.P l gi g)
    (hn : 2 ≤ n) (hx : ∀ x ∈ U, Sliced (g x)) (hm : m ≤ n) :
    Hb.TendsMetric j m U l gi g where
  tends x hx := (h.tends x hx).of_le (Nat.cast_le.mpr hm)
  base x hy := ⟨(h.base.cd x hy).of_le (by exact_mod_cast hn),
    (h.base.cd x hy).continuousAt.tendsto.eventually_sliced (hx x hy) (h.base.symm x hy)⟩
  sliced x hy := (h.tends x hy).tendsto.eventually_sliced (hx x hy) (h.symm x hy)
  periodic := h.base.periodic
  eventuallyPeriodic := h.periodic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR
