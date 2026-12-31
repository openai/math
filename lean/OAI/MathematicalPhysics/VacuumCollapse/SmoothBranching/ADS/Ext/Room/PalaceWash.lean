module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Shutter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Fare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceSplice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Tray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# The interpolation itself

See ADS "Renewal of compact equations".

At an exposure let the sweep relative to a lower cutoff be
`g`, with graph `H`. At renewal we prepare another sweep
(g'), with its graph (H'). There are *two* simple splice
operations on these data:

* globally interpolate the metric;
* interpolate the graph with an extra taper in the outer
  (extended) coordinates.

Later in the file we perform that splice at the two exposures,
using the stage selectors.

We collect regularity, symmetry and other low wages. These
arguments do not depend on the sampled-wave passes. In particular
payments require comparisons only on mask support, and the second
taper makes it enough to carry optical comparisons in a compact
radial window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
namespace Wash
open ZoomCalc Silo Plate Shutter
open scoped Matrix

variable [Zoom]

section Shifts

theorem shift_eq (t : K) (x : KV 4) :
    AxK.shiftT t x = x + Pi.single 0 t := by
  unfold AxK.shiftT
  funext i
  cases i using Fin.cases <;> simp
  rfl

variable [AxK.Theory]

variable {t θ : K}

private theorem shift_period (h : Turn 1 θ) :
    AxK.rot θ = id ∧ AxK.rotM θ = 1 := by
  unfold Turn at h
  rw [one_mul] at h
  have w := h.wave_eq_one
  unfold KC.wave at w
  rw [mul_div_cancel₀ _ (mul_pos (by norm_num) K.pi_pos).ne'] at w
  have c : θ.cos = K.cos 0 := by simpa using congrArg KC.re w
  have s : θ.sin = K.sin 0 := by simpa using congrArg KC.im w
  exact
    ⟨funext fun x => (show AxK.rot θ x = AxK.rot 0 x by unfold AxK.rot; rw [c,s]).trans
      (AxK.rot_zero _),
     (show AxK.rotM θ = AxK.rotM 0 by unfold AxK.rotM; rw [c,s]).trans AxK.rotM_zero⟩

theorem period_rot (h : Turn 1 θ) (x : KV 4) :
    AxK.rot θ x = x := congrFun (shift_period h).1 x

theorem spin_trivial {m : K} (hm : m = 1) (f : Fn K) : Spin m f := by
  subst m
  intro θ h z _
  unfold rot
  rw [period_rot h, period_rot h, ksp_ktx]

theorem axial_trivial {h : Hall K} (hm : h.mz = 1) (g : Cloth K) (x)
    (hz : Turn h.mz θ) :
    g (AxK.rot θ x) = AxK.rotM θ * g x * (AxK.rotM θ)ᵀ := by
  rw [hm] at hz
  rw [period_rot hz,(shift_period hz).2, Matrix.transpose_one, one_mul, mul_one]

theorem radius_shift (t : K) (x : KV 4) :
    Hall.radius (AxK.shiftT t x) = Hall.radius x := AxK.srad_shiftT ..

theorem R_rot (h : Hall K) (θ : K) (x : KV 4) :
    h.R (AxK.rot θ x) = h.R x := by
  unfold Hall.R
  rw [show Hall.radius (AxK.rot θ x) = Hall.radius x from AxK.srad_rot ..]

theorem taper_shift (X v v' t : K) (x : KV 4) :
    taper X (v', AxK.shiftT t x) = taper X (v,x) :=
  congrArg (cap _ _) (radius_shift t x)

theorem taper_rot (X v θ : K) (x : KV 4) :
    taper X (v,AxK.rot θ x) = taper X (v,x) :=
  congrArg (cap _ _) (AxK.srad_rot θ x)

theorem low_shift (h : Hall K) (v v' t : K) (x : KV 4) :
    low h (v',AxK.shiftT t x) = low h (v,x) :=
  congrArg (cap _ _) (radius_shift t x)

theorem polar_shift (h : Hall K) (v v' t : K) (x : KV 4) :
    polar h (v',AxK.shiftT t x) = polar h (v,x) :=
  congrArg₂ (· * ·) (congrArg (1 - ·) (low_shift h v v' t x))
    (congrArg (cap _ _) (AxK.cylrad_shiftT t x))

end Shifts

/-! ## Graph welding -/

variable [Request] [Design] [Forecast]
variable {w : ℝ} {h : Hall K} {y : Slip}

/-- Both width and period checks, year by year. -/
structure Ready (w : ℝ) (h : Hall K) (y : Slip) (F : Family K) : Prop where
  joint : Joint w F
  periods : Periods h y F

namespace Ready

variable {F G : Family K}

theorem add (a : Ready w h y F) (b : Ready w h y G) : Ready w h y (F+G) :=
  ⟨a.joint.add b.joint,
   ⟨fun _ _ hs v _ hz =>
      congrArg₂ (· + ·) (a.periods.round _ _ hs v hz) (b.periods.round _ _ hs v hz),
    fun v θ hs z hz => congrArg₂ (· + ·)
      (a.periods.spin v θ hs z hz) (b.periods.spin v θ hs z hz)⟩⟩

theorem sub (a : Ready w h y F) (b : Ready w h y G) : Ready w h y (F-G) :=
  ⟨a.joint.sub b.joint,
   ⟨fun _ _ hs v _ hz =>
      congrArg₂ (· - ·) (a.periods.round _ _ hs v hz) (b.periods.round _ _ hs v hz),
    fun v θ hs z hz => congrArg₂ (· - ·)
      (a.periods.spin v θ hs z hz) (b.periods.spin v θ hs z hz)⟩⟩

theorem zero (hw : 0 ≤ w) : Ready w h y 0 :=
  ⟨.zero hw, ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩

theorem mono {u : ℝ} (a : Ready u h y F) (le : u ≤ w) : Ready w h y F :=
  ⟨a.joint.mono le, a.periods⟩

end Ready

/-- Grey mask invariant under the year periods. -/
structure Tone (w : ℝ) (h : Hall K) (y : Slip) (m : Site → K) : Prop extends Grey w m where
  hours (u t) : Round y.time.inherited y.time.slow u t →
    ∀ v x, m (v+u,AxK.shiftT t x) = m (v,x)
  spin (θ) : Turn h.mz θ → ∀ v x, m (v,AxK.rot θ x) = m (v,x)

namespace Tone

variable {m n : Site → K} {F : Family K}

theorem mul (a : Tone w h y m) (b : Tone w h y n) :
    Tone w h y (m * n) :=
  ⟨a.toGrey.mul b.toGrey,
   fun u t hs v x => congrArg₂ (· * ·) (a.hours u t hs v x) (b.hours u t hs v x),
   fun θ hs v x => congrArg₂ (· * ·) (a.spin θ hs v x) (b.spin θ hs v x)⟩

theorem dim (a : Tone w h y m) (b : Ready w h y F) :
    Ready w h y (dim m F) :=
  ⟨a.toGrey.dim b.joint,
   ⟨fun u t hs v _ hz =>
      congrArg₂ (· * ·) (by simpa only [shift_eq,shift] using a.hours u t hs v _) (b.periods.round u t hs v hz),
    fun v θ hs z hz => congrArg₂ (· * ·) (a.spin θ hs v _) (b.periods.spin v θ hs z hz)⟩⟩

variable [AxK.Theory]

theorem of_hours (hm : h.mz = 1) (a : Grey w m)
    (hours : ∀ u t, Round y.time.inherited y.time.slow u t →
      ∀ v x, m (v+u, AxK.shiftT t x) = m (v,x)) :
    Tone w h y m :=
  ⟨a,hours,fun _ hs v x => congrArg (fun z => m (v,z)) (period_rot (hm ▸ hs) x)⟩

theorem of_taper {X : K} (a : Grey w (taper X)) : Tone w h y (taper X) :=
  ⟨a,fun _ _ _ _ _ => taper_shift ..,fun _ _ _ _ => taper_rot ..⟩

theorem of_low (hm : h.mz = 1) (a : Grey w (low h)) : Tone w h y (low h) :=
  of_hours hm a (fun _ _ _ _ _ => low_shift ..)

theorem of_polar (hm : h.mz = 1) (a : Grey w (polar h)) : Tone w h y (polar h) :=
  of_hours hm a (fun _ _ _ _ _ => polar_shift ..)

end Tone

/-- Change a graph to another as a mask develops. -/
def swap (m : Site → K) (f g : Family K) : Family K :=
  f + dim m (g - f)

theorem ready_swap {m : Site → K} (a : Tone w h y m) {f g : Family K}
    (b : Ready w h y f) (c : Ready w h y g) :
    Ready w h y (swap m f g) :=
  b.add (a.dim (c.sub b))

section
omit [Request] [Design] [Forecast]

variable {m : Site → K} {v : K} {z : Pt K}

theorem swap_on (hm : m (v,z.1) = 1) (f g : Family K) :
    swap m f g v z = g v z := by simp [swap, dim, hm]

theorem swap_off (hm : m (v,z.1) = 0) (f g : Family K) :
    swap m f g v z = f v z := by simp [swap, dim, hm]

theorem swap_price (hm : Grey w m) {f g : Family K} {q : ℝ}
    (close : m (v,z.1) ≠ 0 → Price q (g v z - f v z)) :
    Price q (swap m f g v z - f v z) := by
  by_cases h : m (v,z.1) = 0
  · rw [swap_off h, sub_self]
    exact .zero
  · rw [swap, Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
    exact zero_add q ▸ (hm.price _).mul (close h)

theorem swap_price' (hm : Grey w m) {f g : Family K} {q : ℝ}
    (close : m (v,z.1) ≠ 1 → Price q (g v z - f v z)) :
    Price q (swap m f g v z - g v z) := by
  by_cases h : m (v,z.1) = 1
  · rw [swap_on h, sub_self]
    exact .zero
  · exact (swap_price hm (fun _ => close h)).sub_trans (close h).sub_symm

end

/-! ## Metric wages under masks -/

abbrev Fabric := K → Cloth K

abbrev Wage (w : ℝ) (h : Hall K) (y : Slip) (V : Cloth K) (g : Fabric) :=
  Warden.Gross w h y.time V (5 - y.X⁻¹) g

def mark (m : Site → K) (f : Fabric) : Fabric :=
  fun v x => m (v,x) • f v x

namespace Wage

variable {V V' : Cloth K} {f g : Fabric}

theorem mono {u : ℝ} (a : Wage u h y V f) (le : u ≤ w) : Wage w h y V f :=
  { a with width := a.width.mono' le }

theorem add (a : Wage w h y V f) (b : Wage w h y V' g) : Wage w h y (V+V') (f+g) where
  width := a.width.add' b.width
  symm v x := (a.symm v x).add (b.symm v x)
  fake v x hx := congrArg₂ (· + ·) (a.fake v x hx) (b.fake v x hx)
  time hs v x := congrArg₂ (· + ·) (a.time hs v x) (b.time hs v x)
  axial hz v x := by
    simp only [Pi.add_apply, a.axial hz, b.axial hz, mul_add, add_mul]

theorem sub (a : Wage w h y V f) (b : Wage w h y V' g) : Wage w h y (V-V') (f-g) where
  width := a.width.sub' b.width
  symm v x := (a.symm v x).sub (b.symm v x)
  fake v x hx := congrArg₂ (· - ·) (a.fake v x hx) (b.fake v x hx)
  time hs v x := congrArg₂ (· - ·) (a.time hs v x) (b.time hs v x)
  axial hz v x := by
    simp only [Pi.sub_apply, a.axial hz, b.axial hz, mul_sub, sub_mul]

theorem zero : Wage w h y 0 0 where
  width := .const 0
  symm _ _ := Matrix.isSymm_zero
  fake _ _ _ := rfl
  time _ _ _ := rfl
  axial _ _ _ := by simp

theorem mark_zero {m : Site → K} (a : Tone w h y m) (b : Wage w h y 0 f) :
    Wage w h y 0 (mark m f) where
  width := a.width.smul b.width
  symm v x := (b.symm v x).smul _
  fake v x hx := by
    rw [mark, b.fake v x hx, Pi.zero_apply, smul_zero]
  time hs v x := congrArg₂ (· • ·) (a.hours _ _ hs v x) (b.time hs v x)
  axial hz v x := by
    rw [mark, a.spin _ hz, b.axial hz, mark, mul_smul_comm, smul_mul_assoc]

end Wage

/-! ## Additive edits -/

variable [Block]

structure Change where
  metric : Fabric
  graph : Family K

instance : Zero Change := ⟨⟨0,0⟩⟩
instance : Add Change := ⟨fun a b => ⟨a.metric + b.metric,a.graph + b.graph⟩⟩

/-- Cutoff point between the two sides of renewal.
Includes the boundary in a vanishing claim. -/
def Protected (h : Hall K) (x : KV 4) :=
  h.lane ≠ .main ∨ h.level x ≤ h.d ^ s 630

def energy (P : Suite K) : Family K := fun v => (P v).H

structure Good (w q : ℝ) (h : Hall K) (y : Slip) (P : Suite K) (e : Change) : Prop where
  wage : Wage w h y 0 e.metric
  price (v x) : Price q (e.metric v x)
  quiet (v x) : Protected h x → e.metric v x = 0
  ready : Ready w h y e.graph
  paid (v) : Paid q (e.graph v)
  dark (v) (z : Pt K) : Protected h z.1 → e.graph v z = 0
  axial (v) (z : Pt K) :
    z ∈ slit → h.R z.1 ≤ 11/100 → AxialAt (P v).H z → AxialAt (e.graph v) z

variable {q : ℝ} {P : Suite K}

namespace Good

variable {e b : Change}

theorem zero (hw : 0 ≤ w) : Good w q h y P 0 :=
  ⟨.zero,fun _ _ => Price.zero, fun _ _ _ => rfl,
    .zero hw, fun _ => Paid.zero, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩

theorem add (a : Good w q h y P e) (c : Good w q h y P b) :
    Good w q h y P (e+b) where
  wage := by
    change Wage _ _ _ _ (e.metric + b.metric)
    simpa only [add_zero] using (Wage.add a.wage c.wage)
  price v x := (a.price v x).add (c.price v x)
  quiet v x hx :=
    (congrArg₂ (· + ·) (a.quiet v x hx) (c.quiet v x hx)).trans (add_zero _)
  ready := a.ready.add c.ready
  paid v := (a.paid v).add (c.paid v)
  dark v z hx :=
    (congrArg₂ (· + ·) (a.dark v z hx) (c.dark v z hx)).trans (add_zero _)
  axial v z s l g θ := congrArg₂ (· + ·)
    (a.axial v z s l g θ) (c.axial v z s l g θ)

theorem edit (a : Good w q h y P e)
    (le : w ≤ y.x * c 99.95) (sep : h.d ^ s 640 ≤ h.d ^ s 630) :
    Edit h y P e.graph where
  joint := a.ready.joint.mono le
  periods := a.ready.periods
  zero v z _ zone := by
    apply a.dark
    by_cases m : h.lane = .main
    · exact Or.inr ((zone.2.2 m).trans sep)
    · exact Or.inl m
  axial := a.axial

end Good

/-! ## Interpolation at an exposure -/

structure Panel where
  mask : Site → K
  g : Fabric
  H : Family K

def Panel.out (b : Panel) (y : Slip) (g : Fabric) (P : Suite K) : Change where
  metric := mark b.mask (b.g - g)
  graph := dim (b.mask * taper y.X) (b.H - energy P)

/-- Sufficient conditions for developing a graph and metric on an
exposure (with a taper for the former). -/
structure Fit (w q : ℝ) (h : Hall K) (y : Slip) (V : Cloth K) (g : Fabric)
    (P : Suite K) (b : Panel) : Prop where
  tone : Tone w h y b.mask
  support (v x) : Protected h x → b.mask (v,x) = 0
  circle (v x) : h.R x ≤ 11/100 → ∀ θ, b.mask (v,AxK.rot θ x) = b.mask (v,x)
  wage : Wage w h y V b.g
  ready : Ready w h y b.H
  axial (v) (z : Pt K) : z ∈ slit → h.R z.1 ≤ 11/100 →
    b.mask (v,z.1) ≠ 0 → AxialAt (b.H v) z
  rate (v x) : b.mask (v,x) ≠ 0 → Price q (b.g v x - g v x)
  comparison (v) (z : Pt K) : z ∈ band → Hall.radius z.1 ≤ 7 + 1 / y.X →
    b.mask (v,z.1) ≠ 0 → Price q (b.H v z - (P v).H z)

structure Palette (w : ℝ) (h : Hall K) (y : Slip) (V : Cloth K) (g : Fabric)
    (P : Suite K) : Prop where
  pos : 0 < y.X
  taper : Grey w (taper y.X)
  wage : Wage w h y V g
  ready : Ready w h y (energy P)

variable {V : Cloth K} {g : Fabric} {b b' : Panel}

namespace Panel

omit [Block]

variable {v : K} {x : KV 4} {z : Pt K}

theorem metric (b : Panel) :
    (b.out y g P).metric v x = b.mask (v,x) • (b.g v x - g v x) := rfl

theorem graph (b : Panel) :
    (b.out y g P).graph v z =
      b.mask (v,z.1) * taper y.X (v,z.1) * (b.H v z - (P v).H z) := rfl

theorem metric_off (off : b.mask (v,x) = 0) :
    (b.out y g P).metric v x = 0 := by rw [metric,off,zero_smul]

theorem graph_off (off : b.mask (v,z.1) = 0) :
    (b.out y g P).graph v z = 0 := by rw [graph,off,zero_mul,zero_mul]

theorem metric_on (on : b.mask (v,x) = 1) :
    (b.out y g P).metric v x = b.g v x - g v x := by rw [metric,on,one_smul]

theorem graph_on (xp : 0 < y.X) (on : b.mask (v,z.1) = 1)
    (rad : Hall.radius z.1 ≤ 7 + 0.5 / y.X) :
    (b.out y g P).graph v z = b.H v z - (P v).H z := by
  rw [graph,on,one_mul,taper_on xp rad,one_mul]

end Panel

namespace Fit

theorem metric_rate (f : Fit w q h y V g P b) (v x) :
    Price q ((b.out y g P).metric v x) := by
  by_cases off : b.mask (v,x) = 0
  · rw [Panel.metric_off off]; exact .zero
  · exact zero_add q ▸ (f.tone.price _).smul (f.rate v x off)

theorem graph_rate (f : Fit w q h y V g P b) (a : Palette w h y V g P) (v) :
    Paid q ((b.out y g P).graph v) := by
  intro z hz
  by_cases off : b.mask (v,z.1) = 0
  · rw [Panel.graph_off off]; exact .zero
  rcases le_total (Hall.radius z.1) (7 + 1/y.X) with hr | hr
  · exact zero_add q ▸ ((f.tone.toGrey.mul a.taper).price _).mul
      (f.comparison v z hz hr off)
  · rw [Panel.graph, taper_off a.pos hr, mul_zero, zero_mul]
    exact .zero

theorem good [AxK.Theory] (f : Fit w q h y V g P b) (a : Palette w h y V g P) :
    Good w q h y P (b.out y g P) where
  wage := Wage.mark_zero f.tone (sub_self V ▸ Wage.sub f.wage a.wage)
  price := f.metric_rate
  quiet _ _ hx := Panel.metric_off (f.support _ _ hx)
  ready := (f.tone.mul (.of_taper a.taper)).dim (f.ready.sub a.ready)
  paid := f.graph_rate a
  dark _ _ hx := Panel.graph_off (f.support _ _ hx)
  axial v z hz hr hp θ := by
    have mask : b.mask (v,(rot θ z).1) = b.mask (v,z.1) :=
      f.circle _ _ hr θ
    have taper_eq :
        taper y.X (v,(rot θ z).1) = taper y.X (v,z.1) := taper_rot y.X v θ z.1
    rw [Panel.graph, Panel.graph, mask, taper_eq, hp θ]
    by_cases off : b.mask (v,z.1) = 0
    · rw [off, zero_mul, zero_mul, zero_mul]
    · rw [f.axial _ _ hz hr off θ]

end Fit

/-! ## Keeping clearance -/

omit [Block]

/-- The metric and final lamp used where the panel fully develops. -/
def Panel.offer (b : Panel) (v : K) : Fare.Offer K := ⟨b.g v,b.H v⟩

end Wash
end

section
namespace Fare
open ZoomCalc Silo Plate

variable [Zoom]

/-- A horizontal comparison between offers. -/
structure Close (q : ℝ) (U : Set (KV 4)) (o p : Offer K) : Prop where
  bed : ∀ x ∈ U, Price q (o.g x - p.g x)
  lamp : ∀ z ∈ band, z.1 ∈ U → Price q (o.lamp z - p.lamp z)

variable {q : ℝ} {U : Set (KV 4)} {o p : Offer K}

namespace Close

theorem symm (h : Close q U o p) : Close q U p o :=
  ⟨fun x hx => (h.bed x hx).sub_symm, fun z hz hx => (h.lamp z hz hx).sub_symm⟩

theorem trans {r : Offer K} (h : Close q U o p) (k : Close q U p r) : Close q U o r :=
  ⟨fun x hx => (h.bed x hx).sub_trans (k.bed x hx),
   fun z hz hx => (h.lamp z hz hx).sub_trans (k.lamp z hz hx)⟩

theorem mono {r : ℝ} {V : Set (KV 4)} (h : Close q U o p) (le : r ≤ q) (sub : V ⊆ U) :
    Close r V o p :=
  ⟨fun x hx => (h.bed x (sub hx)).mono le,
   fun z hz hx => (h.lamp z hz (sub hx)).mono le⟩

end Close

variable [Request] [Design] [Forecast]
variable {y : Slip}

/-- From an individual offer to a two-year offer on a smaller exposure. -/
theorem Clear.update {V : Set (KV 4)} {g : Cloth K} {pl : Plate K}
    (h : Clear y U g pl o) (sub : V ⊆ U)
    (agree : Close (4 * pay y) V p o) :
    Clear y V g pl p :=
  ⟨fun x hx => (h.bed x (sub hx)).sub_trans (agree.symm.bed x hx),
   fun z hz hx hr =>
    (h.graph z hz (sub hx) hr).sub_trans (agree.symm.lamp z hz hx),
   fun z hx => h.vacant z (sub hx)⟩

/-- Upon advancing the exposure, compare the two-year offer with
the following individual one. -/
theorem Leave.attach {g : Cloth K} {pl : Plate K} {far : Fn K}
    (agree : Close (6 * pay y) U o p)
    (hard : ∀ x ∈ U, g x = o.g x)
    (bright : ∀ z ∈ band, z.1 ∈ U → Hall.radius z.1 ≤ 7 + 2/y.X →
      pl.H z = o.lamp z)
    (mark : ∀ z ∈ band, z.1 ∈ U → far z = 0) :
    Leave y U (enter g pl far) p :=
  ⟨fun x hx =>
      show Price _ (g x - p.g x) from (hard x hx).symm ▸ agree.bed x hx,
   fun z hz hx hr =>
      show Price _ (pl.H z - p.lamp z) from (bright z hz hx hr).symm ▸ agree.lamp z hz hx,
   mark⟩

end Fare
end

/-!
## Interpolation at the two exposures

See ADS "Renewal of compact equations". Here is where we integrate
the pair sweeps as edits of the actual tray, using clearance
(independently established) on selector support.

`Duet`: both sweep proposals and their currency.

`Refrain`: exact identification of the resulting update (`Far`)
on fully exposed regions.

Also various ingredients for `Duet`, based on known widths.
-/

section
namespace Palace
open ZoomCalc Stage Stage.Scenario Silo Wash

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

section Widths

variable [Zoom] [Desk] [Desk.Compact] [Scenario]

abbrev width : ℝ := (y).x * c 99.95
abbrev rate : ℝ := 3 * (y).year.P 31

omit [Cast]
omit [Bell] [AlmanacTables] in
theorem mz (main : lane = .main) : hall.mz = 1 := ite_eq_left main

omit [Bell] [AlmanacTables] in
theorem sep : hall.d ^ s 640 ≤ hall.d ^ s 630 :=
  let p : 0 ≤ hall.d := Calendar.scale_read.nonneg (.of_forall Calendar.visit_d_pos.le)
  let h : hall.d ≤ 1 := Calendar.scale_read.le .one (.of_forall Calendar.visit_d_lt.le)
  pow_le_pow_of_le_one p h (by price [])

omit [Aperture] [Vista]

theorem x_width : (y).x ≤ width := by eprice [(y).pos]

theorem width_pos : 0 ≤ width := (y).pos.le.trans x_width

theorem width92 : (y).x * c 92 ≤ width := by eprice [(y).pos]
theorem width93 : (y).x * c 93 ≤ width := by eprice [(y).pos]
theorem width94 : (y).x * c 94 ≤ width := by eprice [(y).pos]

theorem rate_le : rate ≤ 4 * Fare.pay y := by
  let v : ℝ := c 110
  have hv : (10 : ℝ)^32 ≤ v := by unfold v; price []
  let a : ℝ := (y).page.v 234.5
  have hp : 0 < (y).f := (y).year.f_pos
  have ap : 0 < a := by unfold a; eprice []
  calc rate = 3 * ((y).f * a * ((10 : ℝ)^32)^31 * 10^15) := rfl
       _ ≤ 3 * ((y).f * a * v^31 * 10^15) := by gcongr
       _ ≤ _ := by unfold a v Fare.pay; eprice [(y).pos]

private theorem grey [ElemTheory] :
    Shutter.Grey width (Shutter.taper (y).X) := by
  have hl : ExactPrice (-(y).x) (y).X := .mon _
  have hp : 0 < (y).X := mon_pos _
  apply Shutter.grey_taper width_pos _ (hl.price.mono (neg_le_neg x_width))
  simpa [abs_of_pos hp] using (hl.low.mon_lt_abs (neg_lt_zero.mpr (y).pos)).le

end Widths

/-! ## The two voices -/

variable [Shade] [TrayBed] [TrayPlate]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- `true` denotes the upper exposure throughout. -/
def mask (b : Bool) : KV 4 → K := if b then Shade.upper else Shade.lower

/-- The proposal at one exposure. Clearance is only needed where
the selector is nonzero. -/
structure Voice (b : Bool) where
  g : Fabric
  H : Plate.Family K
  off (x) : Protected hall x → mask b x = 0
  circle (x) : hall.R x ≤ 11/100 → ∀ θ, mask b (AxK.rot θ x) = mask b x
  wage : Wage width hall y venue g
  ready : Wash.Ready width hall y H
  axial (v) (u : Plate.Pt K) : u ∈ Plate.slit → hall.R u.1 ≤ 11/100 →
    mask b u.1 ≠ 0 → Plate.AxialAt (H v) u
  clear (v) : Fare.Clear y {x | mask b x ≠ 0} (TrayBed.g v) (TrayPlate.p v) ⟨g v,H v⟩

end

class Duet where
  tray [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Plate.Ready hall y TrayPlate.p
  voice [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (m : lane = .main) (b) : Voice b

namespace Duet

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] [Duet]

def panel (m : lane = .main) (b : Bool) : Panel :=
  ⟨fun x => mask b x.2,(voice m b).g,(voice m b).H⟩

def changeAt (m : lane = .main) (b : Bool) : Change :=
  (panel m b).out y TrayBed.g TrayPlate.p

def change : Change :=
  if m : lane = .main then changeAt m true + changeAt m false else 0

private theorem fit [Room.Stamp] [AxK.Theory] (m : lane = .main) (b : Bool) :
    Fit width (4 * Fare.pay y) hall y venue TrayBed.g TrayPlate.p (panel m b) where
  tone := by
    have h : Shade.Fit ((y).x * c 92) (y).time.inherited (mask b) := by
      cases b
      · exact Room.Stamp.lower
      · exact Room.Stamp.upper
    refine Tone.of_hours (mz m) ⟨?_,fun _ => h.bounds _⟩
      (fun _ _ hr _ x => h.time hr.fast x)
    exact (h.width.mono' width92).comp UniformZ.id.snd (fun _ _ h => h.snd)
  support _ := (voice m b).off
  circle _ := (voice m b).circle
  wage := (voice m b).wage
  ready := (voice m b).ready
  axial := (voice m b).axial
  rate v x hx := (((voice m b).clear v).bed x hx).sub_symm
  comparison v u hu ru hx := (((voice m b).clear v).graph u hu hx ru).sub_symm

variable [NomNow] [Warden.Home] [Warden.Tray]

private theorem palette [ElemTheory] :
    Palette width hall y venue TrayBed.g TrayPlate.p :=
  ⟨mon_pos _, grey,
    Wage.mono Warden.Tray.paid.toGross width93,
    ⟨tray.works.graph.mono width94,tray.graph_periods⟩⟩

private theorem good [Room.Stamp] [AxK.Theory] [ElemTheory] :
    Good width (4 * Fare.pay y) hall y TrayPlate.p change := by
  unfold change
  split
  · exact ((fit _ true).good palette).add ((fit _ false).good palette)
  · exact .zero width_pos

end Duet

variable [Duet]

@[instance_reducible]
def send : Far where
  g := TrayBed.g + Duet.change.metric
  heat := Duet.change.graph

attribute [local instance] send in
theorem splicedFare [NomNow] [Warden.Home] [Warden.Tray]
    [Room.Stamp] [AxK.Theory] [ElemTheory] : Splice where
  gross := add_zero venue ▸ Wage.add Duet.palette.wage Duet.good.wage
  price v x := (add_sub_cancel_left (TrayBed.g v x) _).symm ▸ (Duet.good.price v x).mono rate_le
  support v x off := by
    change TrayBed.g v x + Duet.change.metric v x = _
    rw [Duet.good.quiet v x off, add_zero]
  edit := Duet.good.edit le_rfl sep
  paid v := (Duet.good.paid v).mono rate_le
  zero v u off := Duet.good.dark v u off

/-! ## On the exposures -/

def Full [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (b : Bool) (x : KV 4) : Prop :=
  mask b x = 1 ∧ mask (!b) x = 0

class Refrain [Far] : Prop where
  bed [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      (m : lane = .main) (b v x) (h : Full b x) :
    Far.g v x = (Duet.voice m b).g v x
  lamp [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      (m : lane = .main) (b v u) (h : Full b u.1)
      (rad : Hall.radius u.1 ≤ 7 + 0.5 / (y).X) :
    Far.heat v u = (Duet.voice m b).H v u - (TrayPlate.p v).H u
  surplus [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      (v) : Plate.Paid (4 * Fare.pay y) (Far.heat v)

open Duet

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

private theorem order (m : lane = .main) (b : Bool) :
    Duet.change = Duet.changeAt m b + Duet.changeAt m (!b) := by
  rw [Duet.change, dite_eq_left m]
  cases b
  · exact congrArg₂ Change.mk (add_comm _ _) (add_comm _ _)
  · rfl
end

attribute [local instance] send in
theorem refrainFare [NomNow] [Warden.Home] [Warden.Tray]
    [Room.Stamp] [AxK.Theory] [ElemTheory] : Refrain where
  bed m b v x h := by
    change TrayBed.g v x + Duet.change.metric v x = _
    rw [order m b]
    change _ + ((changeAt m b).metric v x + (changeAt m (!b)).metric v x) = _
    unfold changeAt
    rw [Panel.metric_on, Panel.metric_off, add_zero, add_sub_cancel]
    · rfl
    · exact h.2
    · exact h.1
  lamp m b v u h rad := by
    change Duet.change.graph v u = _
    rw [order m b]
    change (changeAt m b).graph v u + (changeAt m (!b)).graph v u = _
    unfold changeAt
    rw [Panel.graph_on _ _ rad, Panel.graph_off, add_zero]
    · rfl
    · exact h.2
    · exact mon_pos _
    · exact h.1
  surplus := Duet.good.paid

end Palace
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Palace.send
  SmoothBranching.ADS.Ext.Room.Palace.splicedFare
  SmoothBranching.ADS.Ext.Room.Palace.refrainFare

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
