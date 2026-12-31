module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CellData

/-!
# Calculus in slots

Contracts:

* `CellAPI`: basic box coordinates, reading visible germs, regularity;
* `TailAPI`: later seams and tail bundle.

Operations do not assume damping/genericity/geometry outside the slot.
Motion in the tail at zero detuning uses `Cell.Pinned`. There are results
also for fixed-depth changes to later seams with genuine (small)
detuning; see `Address.Travels`.

Use `hc.facts` with `hc : c.Valid p g`, `hc.tail` with `hc : c.Pinned p g`.
See Hb3.3, Hb4, Hb6.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter Topology
open Bichar hiding Phase
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Address

/-- Observe on the same ray at a different time. -/
def atTime (a : Address) (t : ℝ) : Address :=
  ⟨a.i, t, a.x.2⟩

/-- Use a different absolute-time copy. -/
def echo (a : Address) (p : ℝ) (j : ℤ) : Address :=
  ⟨a.i + j, a.x.1 + j * p, a.x.2⟩

/-- Contract at a good address. -/
structure Properties (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Prop where
  start : c.inside (a.start c s)
  unit : rad (a.direction c p g s).2 = 1
  regular : Regular g (a.event c p g s)
  screen : Spin.Pos (g (a.event c p g s)) (a.direction c p g s).2 (a.screen c p g s)
  eventually : ∀ᶠ b in 𝓝 a, b.Good c p g s
  cd_direction : ContDiffAt ℝ 1 (fun x => (mk a.i x).direction c p g s) a.x
  cd_event : ContDiffAt ℝ 1 (fun x => (mk a.i x).event c p g s) a.x
  seam_lives : Lives g a.x.1 (a.direction c p g s) (a.i * p)
  seam : pRay g a.x.1 (a.direction c p g s) (a.i * p) = a.start c s
  decode : c.decode p g s a.i a.x.1 (a.direction c p g s) = a
  cd_decode : ContDiffAt ℝ 1 (fun ty => (c.decode p g s a.i ty.1 ty.2).x)
    (a.x.1, a.direction c p g s)
  momentum_ne {D} : c.win.onClock s D a.x.2.1 → a.momentum c p g s D ≠ 0
  normed_loaded {D} : c.win.onClock s D a.x.2.1 →
    normed (a.loaded c p g s D) = a.direction c p g s
  pull {D} : c.win.onClock s D a.x.2.1 → ∀ v,
    cov g a.x.1 (a.loaded c p g s D) ⬝ᵥ fderiv ℝ (fun x => (mk a.i x).event c p g s) a.x v =
    fderiv ℝ (fun x => (mk a.i x).value c p s D) a.x v
  cd_loaded {D} : c.win.onClock s D a.x.2.1 →
    ContDiffAt ℝ 1 (fun x => (mk a.i x).loaded c p g s D) a.x
  time {t} : Lives g a.x.1 (a.direction c p g s) t →
    (a.atTime t).Good c p g s ∧
    (a.atTime t).direction c p g s = pRay g a.x.1 (a.direction c p g s) t
  time_loaded {D t} : c.win.onClock s D a.x.2.1 → Lives g a.x.1 (a.direction c p g s) t →
    Lives g a.x.1 (a.loaded c p g s D) t ∧
    (a.atTime t).loaded c p g s D = ray g a.x.1 (a.loaded c p g s D) t
  time_screen {t} : Lives g a.x.1 (a.direction c p g s) t →
    (a.atTime t).screen c p g s =
      Spin.moved g a.x.1 (a.direction c p g s) t (a.screen c p g s)
  echo (h : Function.Periodic g (tx p 0)) (j) :
    (a.echo p j).Good c p g s ∧
    (a.echo p j).direction c p g s = a.direction c p g s ∧
    (∀ D, (a.echo p j).loaded c p g s D = a.loaded c p g s D) ∧
    (a.echo p j).screen c p g s = a.screen c p g s ∧
    (a.Visible c p g s → (a.echo p j).Visible c p g s)
  local_eq {g'} : a.within c p g s {z | g =ᶠ[𝓝 z] g'} →
    a.Good c p g' s ∧ a.direction c p g' s = a.direction c p g s ∧
    (∀ D, a.loaded c p g' s D = a.loaded c p g s D) ∧
    a.screen c p g' s = a.screen c p g s ∧
    (a.Visible c p g s → a.Visible c p g' s)

/-- Contract at a visible address. -/
structure Vision (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Prop where
  eventually : ∀ᶠ b in 𝓝 a, b.Visible c p g s
  map_event : map (fun b : Address => b.event c p g s) (𝓝 a) = 𝓝 (a.event c p g s)
  exists_reader {U} : a.within c p g s (interior U) →
    ∃ b : Reader, b.Pass c p g s (a.event c p g s) ∧ b.within c p g s U ∧
      b.address c p g s (a.event c p g s) = a
  equal {D v v'} : a.Reads c p g s D v → a.Reads c p g s D v' →
    v =ᶠ[𝓝 (a.event c p g s)] v'
  reads_near {D v} : a.Reads c p g s D v → ∀ᶠ b in 𝓝 a, b.Reads c p g s D v
  grad {D v} : D ∈ Icc 0 c.win.bound → a.Reads c p g s D v →
    grad v (a.event c p g s) = cov g a.x.1 (a.loaded c p g s D)
  optical {D v} : D ∈ Icc 0 c.win.bound → a.Reads c p g s D v →
    Optical g v (a.event c p g s)
  cd {D v} : D ∈ Icc 0 c.win.bound → a.Reads c p g s D v →
    ContDiffAt ℝ 2 v (a.event c p g s)

end Address

namespace Reader

/-- Contract at a passing reader. -/
structure Properties (b : Reader) (c : Cell) (p : ℝ) (g : Met) (s : End) (z : V 4) :
    Prop where
  eventually : ∀ᶠ y in 𝓝 z, b.Pass c p g s y
  cd : ContDiffAt ℝ 1 (fun y => (b.address c p g s y).x) z
  reads (D) : (b.address c p g s z).Reads c p g s D (b.phase c p g s D)
  local_eq {g'} : b.within c p g s {z | g =ᶠ[𝓝 z] g'} →
    b.Pass c p g' s z ∧ b.within c p g' s {z | g =ᶠ[𝓝 z] g'} ∧
    b.address c p g' s =ᶠ[𝓝 z] b.address c p g s

lemma Pass.invert {b : Reader} {c p g s z} (hb : b.Pass c p g s z) {a : Address}
    (hi : a.i = b.i) (hd : dist a.x b.center ≤ b.r) (he : a.event c p g s = z) :
    a = b.address c p g s z :=
  Address.ext hi (hb.unique a.x hd (by rwa [← hi]))

end Reader

namespace Cell

/-- Fixed-cell facts. -/
structure Info (c : Cell) (p : ℝ) (g : Met) : Prop where
  unit (u) : rad (c.dir u).2 = 1
  omega (u) : 0 < c.cut.omega (c.dir u)
  axis_ne (u) : (c.dir u).2 c.face.1 ≠ 0
  coords_dir {u} : ‖u‖ ≤ c.win.outer → c.coords (c.dir u) = u
  inside_dir {u} : ‖u‖ < c.win.r → c.inside (c.dir u)
  dir_coords {e} : c.inside e → c.dir (c.coords e) = normed e
  isOpen_inside : IsOpen {e | c.inside e}
  inside_normed {e} : c.inside (normed e) ↔ c.inside e
  coords_normed {e} : e.2 ≠ 0 → c.coords (normed e) = c.coords e
  cd_dir {u} : ‖u‖ ≤ c.win.outer → ContDiffAt ℝ 5 c.dir u
  cd_coords {e} : c.inside e → ContDiffAt ℝ 5 c.coords e
  lives {u} : ‖u‖ ≤ c.win.outer → Lives g 0 (c.dir u) p
  seamFrame_pos {u t} : Regular g (tx t (c.dir u).1) →
    Spin.Pos (g (tx t (c.dir u).1)) (c.dir u).2 (c.seamFrame g t u)
  pitch_pos {u} : ‖u‖ ≤ c.win.r → 0 < c.pitch u
  load_pos {u s D} : ‖u‖ ≤ c.win.r → c.win.onClock s D u.1.1 → 0 < c.load p s D u
  taut {s : End} {x} : ‖x‖ ≤ c.win.r → ∀ v : Wing,
    taut (c.dir (s.embed x)) (fderiv ℝ c.dir (s.embed x) (s.embed v)) =
      c.pitch (s.embed x) * v.1
  step {u} : ‖u‖ ≤ c.win.r → pRay g 0 (c.dir u) p = c.dir (c.chart.step u)
  step_coords {e} : c.inside e →
    c.coords (pRay g 0 e p) = c.chart.step (c.coords e)
  /-- Normalized unit frequency satisfies exact relation on either wing. -/
  freq {s : End} {x} : ‖x‖ < c.win.r → ‖c.chart.step (s.embed x)‖ ≤ c.win.r →
    rad (ray g 0 (c.dir (s.embed x)) p).2 * c.pitch (c.chart.step (s.embed x)) *
      deriv c.chart.f x.1 = c.pitch (s.embed x)
  /-- Can prescribe the outgoing unstable side on that wing. -/
  preimage {a : ℝ} {v : Side} : |a| < c.win.r → ‖v‖ < c.win.r →
    ∃ v' : Side, ‖v'‖ ≤ ‖v‖ ∧ c.chart.step (bp a 0 v') = bp (c.chart.f a) 0 v
  good {a : Address} {s} : a.Good c p g s → a.Properties c p g s
  valid {a : Address} {s} : a.Valid c p g s → ∀ᶠ b in 𝓝 a, b.Valid c p g s
  visible {a : Address} {s} : a.Visible c p g s → a.Vision c p g s
  visible_iff {a : Address} {s} : a.Valid c p g s →
    (a.Visible c p g s ↔ Function.Bijective (fderiv ℝ (fun x =>
      ((Address.mk a.i (a.x.1,x)).direction c p g s).1) a.x.2))
  reader {b : Reader} {s z} : b.Pass c p g s z → b.Properties c p g s z

end Cell

/-! ## Regularity

For a `TendsCellAt` plot and metric plot one can continue an address or a reader.
Posing the conclusions on a *joint neighborhood* is useful here.
-/

section
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Properties of convergence of boxes. -/
structure BoxConvergence (m : ℕ) (l : Filter ι) (C : ι → Cell) (c : Cell) : Prop where
  dir {u} : ‖u‖ ≤ c.win.outer → TendsCAt m l (fun i => (C i).dir) c.dir u
  coords {e} : c.inside e → TendsCAt m l (fun i => (C i).coords) c.coords e
  inside {e} : c.inside e → ∀ᶠ y in l ×ˢ 𝓝 e, (C y.1).inside y.2

structure CellPlot (m : ℕ) (l : Filter ι) (C : ι → E → Cell) (C₀ : E → Cell) (e : E) :
    Prop where
  dir {u} : ‖u‖ ≤ (C₀ e).win.outer →
    TendsCAt m l (fun i z => (C i z.1).dir z.2) (fun z => (C₀ z.1).dir z.2) (e,u)
  coords {y} : (C₀ e).inside y →
    TendsCAt m l (fun i z => (C i z.1).coords z.2) (fun z => (C₀ z.1).coords z.2) (e,y)

structure Address.Plot (a : Address) (s : End)
    (m : ℕ) (l : Filter ι) (C : ι → E → Cell) (C₀ : E → Cell)
    (p : ℝ) (G : ι → E → Met) (G₀ : E → Met) (e : E) (U : Set (V 4)) : Prop where
  good : ∀ᶠ y in l ×ˢ 𝓝 (e, a),
    y.2.2.Good (C y.1 y.2.1) p (G y.1 y.2.1) s ∧ y.2.2.within (C y.1 y.2.1) p (G y.1 y.2.1) s U
  good₀ : ∀ᶠ y in 𝓝 (e, a),
    y.2.Good (C₀ y.1) p (G₀ y.1) s ∧ y.2.within (C₀ y.1) p (G₀ y.1) s U
  valid : a.Valid (C₀ e) p (G₀ e) s →
    ∀ᶠ y in l ×ˢ 𝓝 (e, a), y.2.2.Valid (C y.1 y.2.1) p (G y.1 y.2.1) s
  valid₀ : a.Valid (C₀ e) p (G₀ e) s →
    ∀ᶠ y in 𝓝 (e, a), y.2.Valid (C₀ y.1) p (G₀ y.1) s
  visible : a.Visible (C₀ e) p (G₀ e) s →
    ∀ᶠ y in l ×ˢ 𝓝 (e, a), y.2.2.Visible (C y.1 y.2.1) p (G y.1 y.2.1) s
  visible₀ : a.Visible (C₀ e) p (G₀ e) s →
    ∀ᶠ y in 𝓝 (e, a), y.2.Visible (C₀ y.1) p (G₀ y.1) s
  event : TendsCAt m l (fun i z => (Address.mk a.i z.2).event (C i z.1) p (G i z.1) s)
    (fun z => (Address.mk a.i z.2).event (C₀ z.1) p (G₀ z.1) s) (e,a.x)
  direction : TendsCAt m l (fun i z => (Address.mk a.i z.2).direction (C i z.1) p (G i z.1) s)
    (fun z => (Address.mk a.i z.2).direction (C₀ z.1) p (G₀ z.1) s) (e,a.x)
  screen : TendsCAt m l (fun i z => (Address.mk a.i z.2).screen (C i z.1) p (G i z.1) s)
    (fun z => (Address.mk a.i z.2).screen (C₀ z.1) p (G₀ z.1) s) (e,a.x)
  value {σ : ι → ℝ} {σ₀ t} : Tendsto σ l (𝓝 σ₀) → (∀ᶠ i in l, 0 ≤ σ i) → 0 < t →
    (C₀ e).win.onClock s (σ₀ * t) a.x.2.1 →
    TendsCAt m l (fun i z => (Address.mk a.i z.2.2).value (C i z.1) p s (σ i * z.2.1))
      (fun z => (Address.mk a.i z.2.2).value (C₀ z.1) p s (σ₀ * z.2.1)) (e,t,a.x)

structure Reader.Plot (b : Reader) (s : End)
    (m : ℕ) (l : Filter ι) (C : ι → E → Cell) (C₀ : E → Cell)
    (p : ℝ) (G : ι → E → Met) (G₀ : E → Met) (e : E) (U : Set (V 4)) (z : V 4) :
    Prop where
  pass : ∀ᶠ y in l ×ˢ 𝓝 (e,z), b.Pass (C y.1 y.2.1) p (G y.1 y.2.1) s y.2.2
  pass₀ : ∀ᶠ y in 𝓝 (e,z), b.Pass (C₀ y.1) p (G₀ y.1) s y.2
  within : ∀ᶠ y in l ×ˢ 𝓝 e, b.within (C y.1 y.2) p (G y.1 y.2) s U
  within₀ : ∀ᶠ x in 𝓝 e, b.within (C₀ x) p (G₀ x) s U
  x : TendsCAt m l (fun i y => (b.address (C i y.1) p (G i y.1) s y.2).x)
    (fun y => (b.address (C₀ y.1) p (G₀ y.1) s y.2).x) (e,z)
  address : Tendsto (fun y => b.address (C y.1 y.2.1) p (G y.1 y.2.1) s y.2.2)
    (l ×ˢ 𝓝 (e,z)) (𝓝 (b.address (C₀ e) p (G₀ e) s z))
  direction : TendsCAt m l
    (fun i y => let c := C i y.1; let g := G i y.1; (b.address c p g s y.2).direction c p g s)
    (fun y => let c := C₀ y.1; let g := G₀ y.1; (b.address c p g s y.2).direction c p g s) (e,z)
  screen : TendsCAt m l
    (fun i y => let c := C i y.1; let g := G i y.1; (b.address c p g s y.2).screen c p g s)
    (fun y => let c := C₀ y.1; let g := G₀ y.1; (b.address c p g s y.2).screen c p g s) (e,z)
  phase {σ : ι → ℝ} {σ₀ t} : Tendsto σ l (𝓝 σ₀) → (∀ᶠ i in l, 0 ≤ σ i) → 0 < t →
    σ₀ * t ∈ Icc 0 (C₀ e).win.bound →
    TendsCAt m l
      (fun i y => b.phase (C i y.1) p (G i y.1) s (σ i * y.2.1) y.2.2)
      (fun y => b.phase (C₀ y.1) p (G₀ y.1) s (σ₀ * y.2.1) y.2.2) (e,t,z)

end

class CellAPI : Prop where
  facts {c p g} : Cell.Valid c p g → c.Info p g
  convergence {ι : Type} {m} {l : Filter ι} {C c p g} :
    TendsBox m l C c → c.Valid p g → BoxConvergence m l C c
  cellPlot {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {m} {l : Filter ι} {C C₀} {e : E} :
    TendsCellAt m l C C₀ e → CellPlot m l C C₀ e
  addressPlot {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {m} {l : Filter ι} {C C₀} {e : E} {p} {G : ι → E → Met} {G₀ : E → Met} {U}
      {a : Address} {s}
      (h : TendsCellAt m l C C₀ e) (hm : 1 ≤ m) (hc : (C₀ e).Valid p (G₀ e))
      (reg : ∀ z ∈ U, PlotAt (m+2) l G G₀ (e,z))
      (ha : a.Good (C₀ e) p (G₀ e) s) (hu : a.within (C₀ e) p (G₀ e) s (interior U)) :
    a.Plot s m l C C₀ p G G₀ e U
  readerPlot {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {m} {l : Filter ι} {C C₀} {e : E} {p} {G : ι → E → Met} {G₀ : E → Met} {U}
      {b : Reader} {s z}
      (h : TendsCellAt m l C C₀ e) (hm : 1 ≤ m) (hc : (C₀ e).Valid p (G₀ e))
      (reg : ∀ z ∈ U, PlotAt (m+2) l G G₀ (e,z))
      (hb : b.Pass (C₀ e) p (G₀ e) s z) (hu : b.within (C₀ e) p (G₀ e) s (interior U)) :
    b.Plot s m l C C₀ p G G₀ e U z

namespace Cell.Valid
export CellAPI (facts)
end Cell.Valid
namespace TendsBox
export CellAPI (convergence)
end TendsBox
namespace TendsCellAt
export CellAPI (cellPlot addressPlot readerPlot)
end TendsCellAt

/-! ## Changing seams -/

namespace Address

/-- Through these seams one has a valid address for the same direction. -/
def Travels (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (j : ℤ) : Prop :=
  s.later a.i j ∧ a.Valid c p g s ∧
    ∀ k ∈ uIcc a.i j, (a.shift c p g s k).Valid c p g s ∧
      (a.shift c p g s k).direction c p g s = a.direction c p g s

/-- Facts along such a journey (given genuine detuning). -/
structure Shift (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (D : ℝ)
    (j : ℤ) : Prop where
  valid : (a.shift c p g s j).Valid c p g s
  direction : (a.shift c p g s j).direction c p g s = a.direction c p g s
  event : (a.shift c p g s j).event c p g s = a.event c p g s
  value : (a.shift c p g s j).value c p s D = a.value c p s D
  loaded : (a.shift c p g s j).loaded c p g s D = a.loaded c p g s D
  visible : (a.shift c p g s j).Visible c p g s ↔ a.Visible c p g s
  reads {v} : (a.shift c p g s j).Reads c p g s D v ↔ a.Reads c p g s D v
  spin : c.Spins p g →
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ b : Address, b.i = a.i → b.Travels c p g s j → b.value c p s D = a.value c p s D →
        (b.shift c p g s j).screen c p g s = Spin.rot (b.screen c p g s) z

lemma shift_i (a : Address) (c p g s j) : (a.shift c p g s j).i = j := rfl
lemma shift_t (a : Address) (c p g s j) : (a.shift c p g s j).x.1 = a.x.1 := rfl

/-- Continued stay. Includes the case of the central leaf. -/
def Remains (c : Cell) (p : ℝ) (g : Met) (s : End) (i : ℤ)
    (t : ℝ) (y : Bichar.Phase) : Prop :=
  ∀ j, s.later i j → Lives g t y (j * p) ∧ c.inside (pRay g t y (j * p))

/-- Samples traveling into a tail. -/
def samples (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) (j : ℤ) :=
  pRay g a.x.1 (a.direction c p g s) (j * p)

/-- Continued stay and estimates in the tail on a pinned cell. -/
structure Tails (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Prop where
  remains : Remains c p g s a.i a.x.1 (a.direction c p g s)
  stays {j} (hj : s.later a.i j) : (a.shift c p g s j).Stays c p g s
  direction {j} (hj : s.later a.i j) :
    (a.shift c p g s j).direction c p g s = a.direction c p g s
  sample {j} (hj : s.later a.i j) :
    a.samples c p g s j = (a.shift c p g s j).start c s
  valid {j} (hj : s.later a.i j) :
    (a.shift c p g s j).Valid c p g s ↔ a.Valid c p g s
  norm {j} (hj : s.later a.i j) : ‖(a.shift c p g s j).x.2‖ ≤ ‖a.x.2‖
  decay : ∃ μ ∈ Ioo (0:ℝ) 1, ∀ n,
    ‖(a.shift c p g s (s.reach a.i n)).x.2.2‖ ≤ μ^n * ‖a.x.2.2‖
  zero : Tendsto (fun j => (a.shift c p g s j).x.2) s.towards (𝓝 0)
  samples : Tendsto (a.samples c p g s) s.towards (𝓝 (c.dir 0))
  central : a.x.2.1 = 0 →
    Tendsto (fun j : ℤ => (j:ℝ) • (a.samples c p g s j - c.dir 0)) s.towards (𝓝 0)

/-- Facts only on the peeled part of that tail. -/
structure PeeledTail (a : Address) (c : Cell) (p : ℝ) (g : Met) (s : End) : Prop where
  travels {j} (hj : s.later a.i j) : a.Travels c p g s j
  shift {j} (hj : s.later a.i j) : a.Shift c p g s 0 j
  scalar : Tendsto (fun j : ℤ => (j:ℝ) * (a.shift c p g s j).x.2.1) s.towards (𝓝 1)
  samples : Tendsto (fun j : ℤ => (j:ℝ) • (a.samples c p g s j - c.dir 0))
    s.towards (𝓝 (fderiv ℝ c.dir 0 longitudinal))
  frequency : Tendsto (fun j : ℤ =>
    ((j:ℝ)^2)⁻¹ • (ray g a.x.1 (a.loaded c p g s 0) (j * p)).2)
    s.towards (𝓝 ((p / c.pitch 0) • (c.dir 0).2))

end Address

namespace Cell

structure Tail (c : Cell) (p : ℝ) (g : Met) : Prop where
  decode {s i t y} : Address.Remains c p g s i t y →
    (c.decode p g s i t y).Stays c p g s ∧
      (c.decode p g s i t y).direction c p g s = normed y
  stays {a : Address} {s} : a.Stays c p g s → a.Tails c p g s
  peeled {a : Address} {s} : a.Valid c p g s → a.PeeledTail c p g s

end Cell

class TailAPI : Prop where
  /-- Fixed-depth shifts. -/
  shift {c p g D} {a : Address} {s j}
      (hc : Cell.Valid c p g) (hp : Function.Periodic g (tx p 0))
      (hd : c.chart.d = -(D^2)) (hD : D ∈ Icc 0 c.win.bound)
      (ha : a.Travels c p g s j) :
    a.Shift c p g s D j
  tail {c p g} : Cell.Pinned c p g → c.Tail p g
  travels_stable {c p g s j} {a : Address}
      {ι : Type} {l : Filter ι} {C : ι → Cell} {G : ι → Met} {A : ι → Address}
      (hc : Cell.Valid c p g) (hp : Function.Periodic g (tx p 0))
      (ha : a.Travels c p g s j)
      (h : ∀ᶠ i in l, (C i).Valid p (G i) ∧ Function.Periodic (G i) (tx p 0) ∧
        (A i).Valid (C i) p (G i) s)
      (tc : TendsBox 1 l C c) (ta : Tendsto A l (𝓝 a)) :
    (∀ᶠ i in l, (A i).Travels (C i) p (G i) s j) ∧
      Tendsto (fun i => (A i).shift (C i) p (G i) s j) l (𝓝 (a.shift c p g s j))
  bundle {c p g s} {a : Address}
      {ι : Type} {l : Filter ι} {C : ι → Cell} {G : ι → Met} {A : ι → Address}
      (hc : Cell.Pinned c p g) (ha : a.Stays c p g s)
      (h : ∀ᶠ i in l, (C i).Pinned p (G i) ∧ (A i).Stays (C i) p (G i) s)
      (tc : TendsBox 1 l C c) (ta : Tendsto A l (𝓝 a)) :
    Bundle p s l G (fun i => (A i).x.1) (fun i => (A i).direction (C i) p (G i) s) (c.dir 0)
  /-- Openness in a tail bundle. The last two hypotheses are local along
  a finite ray segment. -/
  of_bundle {c p g s} {a : Address}
      {ι : Type} {l : Filter ι} {C : ι → Cell} {G : ι → Met}
      {t : ι → ℝ} {y : ι → Bichar.Phase}
      (hc : Cell.Pinned c p g) (ha : a.Stays c p g s)
      (h : ∀ᶠ i in l, (C i).Pinned p (G i)) (tc : TendsBox 1 l C c)
      (hb : Bundle p s l G t y (c.dir 0))
      (hl : ∀ᶠ i in l, Lives (G i) (t i) (y i) (a.i * p))
      (ht : Tendsto (fun i => pRay (G i) (t i) (y i) (a.i * p)) l (𝓝 (a.start c s))) :
    ∀ᶠ i in l,
      let b := (C i).decode p (G i) s a.i (t i) (y i)
      b.Stays (C i) p (G i) s ∧ b.direction (C i) p (G i) s = normed (y i) ∧
        (a.Valid c p g s → b.Valid (C i) p (G i) s)
  /-- In one pinned cell this applies to every tail bundle converging at
  observation, even without knowing the motion at the seam. -/
  local_bundle {c p g s} {a : Address}
      {ι : Type} {l : Filter ι} {t : ι → ℝ} {y : ι → Bichar.Phase}
      (hc : Cell.Pinned c p g) (ha : a.Valid c p g s)
      (hb : Bundle p s l (fun _ => g) t y (c.dir 0))
      (ht : Tendsto t l (𝓝 a.x.1))
      (hy : Tendsto (fun i => normed (y i)) l (𝓝 (a.direction c p g s))) :
    let A := fun i => c.decode p g s a.i (t i) (y i)
    Tendsto A l (𝓝 a) ∧
      ∀ᶠ i in l, (A i).Valid c p g s ∧ (A i).direction c p g s = normed (y i)
  visible_of_bundle {c p g s} {a : Address}
      {y : V 3 → Bichar.Phase} {x : V 3}
      (hc : Cell.Pinned c p g) (ha : a.Valid c p g s)
      (hb : Bundle p s (𝓝 x) (fun _ => g) (fun _ => a.x.1) y (c.dir 0))
      (he : normed (y x) = a.direction c p g s)
      (hd : DifferentiableAt ℝ y x)
      (hs : Function.Surjective (fderiv ℝ (fun z => (y z).1) x)) :
    a.Visible c p g s

namespace Cell.Valid
export TailAPI (shift travels_stable)
end Cell.Valid
namespace Cell.Pinned
export TailAPI (tail bundle of_bundle local_bundle visible_of_bundle)
end Cell.Pinned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
