module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DStart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.EgDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact

/-!
# Long chart canonical flow

Interface for V.D1.2. On outward propagation from any `Reach` point,
reach persists and we have very slow growth bounds for all derivatives
of the ray flow (with frequency normalized). This includes segment
transports in *either* direction between any two points of that ray.

`Pilot` records the properties; `calibrate` arranges them uniformly for
the family of metrics as well as suitable nearby metrics. See `age`
for the slow-growth budget.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Lift an event and spatial covector from physical coordinates
to compressed chart coordinates. -/
def phaseCoords (c : Chart) (j : ℤ) (w : V 4 × V 3) : V 4 × V 3 :=
  let y := c.coords j w.1
  (y, (c.B * c.R j (y 0)) • w.2)

theorem Works.ham_eq {c : Chart} (h : c.Works)
    (g : Tensor) (j : ℤ) {y : V 4} (hy : y ∈ c.zone (1/2)) (ξ : V 3) :
    c.ham g j (y 0) (sp y, ξ) = c.D * c.root g j y ξ := by
  dsimp only [ham]
  rw [tx_sp, h.wrap_eq (h.zone_mono (by norm_num) hy),
    h.cut_one (by constructor <;> norm_num) hy, mul_one]

open scoped ContDiff in
theorem Works.contDiff_phaseCoords {c : Chart} (h : c.Works) {n : ℕ∞ω} (j : ℤ) :
    ContDiff ℝ n (c.phaseCoords j) :=
  let hf := (h.contDiff_coords (n := n) j).comp
    (contDiff_fst (F := V 3))
  hf.prodMk (((contDiff_const (c := c.B)).mul ((c.contDiff_R j).comp
    ((contDiff_apply ℝ ℝ (0 : Fin 4)).comp hf))).smul contDiff_snd)

/-- Derivative identity for the physical-to-chart lift. -/
def Canonical (c : Chart) (g : Tensor) : Prop :=
  ∀ (j : ℤ) (x : V 4) (p : V 3), p ≠ 0 → c.coords j x ∈ c.zone (1/4) →
    fderiv ℝ (c.phaseCoords j) (x, p) (rad x •
      (Bichar.tang (Cyl.met g x) p, Bichar.force (Cyl.met g) x p)) =
      let q := c.phaseCoords j (x, p)
      let v := hamVF (c.ham g j (q.1 0)) (sp q.1, q.2)
      (c.rho q.1 / c.D) • (tx 1 v.1, v.2)

section

variable [Freq]

/-- Reach and derivative estimates along a ray segment from time `s` to `t`. -/
structure Trip (c : Hy Chart) (h : Hy (ℝ → PS 3 → ℝ)) (s : Hy ℝ)
    (z : Hy (PS 3)) (t : Hy ℝ) : Prop where
  reach {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) :
    Reach c u (ray h s z u).1
  freq {u : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) :
    ‖(ray h s z u).2‖ ≐[age c t] ‖z.2‖
  flow {b : Budget} (hb : age c t ≤ b) {p : Hy ℝ} (hp : Ev (0 < p)) (hz : ‖z.2‖ ≐[b] p)
      {u v : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) (hv : Ev (v ∈ uIcc s t)) :
    FlowJet b c.D p h u (ray h s z u) v
  flow_fast {b : Budget} (hb : age c t ≤ b) {p : Hy ℝ} (hp : Ev (0 < p)) (hz : ‖z.2‖ ≐[b] p)
      (hd : c.D ≲[b] 1)
      {u v : Hy ℝ} (hu : Ev (u ∈ uIcc s t)) (hv : Ev (v ∈ uIcc s t)) :
    FlowJet b 1 p h u (ray h s z u) v

/-- Chart properties for a metric. -/
structure Pilot (c : Hy Chart) (g : Hy Tensor) : Prop where
  valid : Valid c
  nice : CNice sharp 1 1 g
  metric ⦃x : Hy (V 4)⦄ : Ev (x ≠ 0) → Halo 2 {a | Sliced (EAlg.mat a)} (g x)
  good : Ev (Cyl.Good g)
  speed : Ev (∀ x, x ≠ 0 → ∀ p, p ≠ 0 → rad (Bichar.vel (Cyl.met g x) p) ≤ c.B / 20000)
  speed_chart : Ev (∀ j t (z : PS 3), z.2 ≠ 0 → rad (hamVF (c.ham g j t) z).1 ≤ c.D)
  canonical : Ev (Canonical c g)
  smooth (j : Hy ℤ) : HamSmooth (c.ham g j)
  symbol (j : Hy ℤ) {b : Budget} (hb : sharp ≤ b) {p : Hy ℝ} (hp : Ev (0 < p))
      (t : Hy ℝ) (x : Hy (V 3)) {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐[b] p) :
    TGoodAt b c.D p 1 (c.D * p) (c.ham g j) t x ξ
  symbol_fast (j : Hy ℤ) {b : Budget} (hb : sharp ≤ b) {p : Hy ℝ} (hp : Ev (0 < p))
      (hd : c.D ≲[b] 1)
      (t : Hy ℝ) (x : Hy (V 3)) {ξ : Hy (V 3)} (hξ : ‖ξ‖ ≐[b] p) :
    TGoodAt b 1 p 1 p (c.ham g j) t x ξ
  trip (j : Hy ℤ) {s t : Hy ℝ} {z : Hy (PS 3)}
      (hs : Ev (s ∈ uIcc 0 t)) (ht : Ev (t ∈ interval))
      (hr : Reach c s z.1)
      (hz : Ev (z.2 ≠ 0)) : Trip c (c.ham g j) s z t
  fuzz_vf {g' : Hy Tensor} (hn : CNice sharp 1 1 g') (hf : g ≋ g')
      (j : Hy ℤ) (t : Hy ℝ) {z : Hy (PS 3)} (hz : Tame ‖z.2‖) :
    Tiny (dist (hamVF (c.ham g j t) z) (hamVF (c.ham g' j t) z))

/-- Pilot also for nearby smooth metrics. -/
structure Calibrated (c : Hy Chart) (g : Hy Tensor) : Prop where
  base : Pilot c g
  vary {g' : Hy Tensor} (hn : CNice sharp 1 1 g')
      (he : ∀ x : Hy (V 4), ‖g' x - g x‖ ≺[sharp] 1) :
    Pilot c g'

theorem Calibrated.valid {c : Hy Chart} {g : Hy Tensor} (h : Calibrated c g) :
    Valid c := h.base.valid

end

/-- Choose the calendar uniformly on compact gentle families.
`c.B` (the spatial aperture parameter) may be taken level-one standard,
using the additional hypothesis of a level-one metric halo. -/
class CalibrateAPI : Prop where
  calibrate [Freq] [Later] {G : Hy (Set Tensor)} {m : Hy ℕ}
      (hG : Std 2 G) (hm : Std 2 m) (hhuge : Huge 0 ↑m)
      (hk : Ev ((Cyl.cdGauge 2).Compact G))
      (hgentle : Ev (∀ g ∈ G, Damping.Gentle m g ∧ ∃ p, 0 < p ∧ Cyl.Echo p g))
      (hn : ∀ g : Hy Tensor, Ev (g ∈ G) → CNice sharp 1 1 g)
      (hh : ∀ g : Hy Tensor, Ev (g ∈ G) →
        ∀ x : Hy (V 4), Ev (x ≠ 0) → Halo 1 {a | Sliced (EAlg.mat a)} (g x)) :
    ∃ c : Hy Chart, Valid c ∧ Std 1 c.B ∧
      ∀ g : Hy Tensor, Ev (g ∈ G) → Calibrated c g

export CalibrateAPI (calibrate)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart
