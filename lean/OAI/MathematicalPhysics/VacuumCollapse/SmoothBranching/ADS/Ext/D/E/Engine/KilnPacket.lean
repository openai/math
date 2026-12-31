module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnText
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Waveform operations and the fuel split (axial era)

ADS `dann`, F.D7–11. Toolbox for the aperture calculations:

* Closure lemmas for basic spaces.
* `shaded`: multiply a waveform by a scalar cutoff (no dependence on the clocks).
* Control of mean and oscillatory parts as the two inputs to a solve (`split`, `spill`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

section Shade
variable {ι : Type} [Finite ι]

/-- Scalar shading by sky and position. -/
def shaded (c : Air → K4 → KC) (u : Air → MP ι) : Air → MP ι :=
  fun a z => c a z.2 • u a z

namespace shaded
variable (c : Air → K4 → KC) (u : Air → MP ι)

theorem mode (a k x) :
    Clock.mode (shaded c u a) k x = c a x • Clock.mode (u a) k x :=
  fourierCoeffZ_smul (c a x) (fun t => u a (t, x)) k

theorem mean (a x) :
    Clock.mean (shaded c u a) x = c a x • Clock.mean (u a) x := by
  rw [← Clock.mode_DC, ← Clock.mode_DC, mode]

theorem osc (a) :
    Clock.osc (shaded c u a) = shaded c (fun a => Clock.osc (u a)) a := by
  funext z
  show c a z.2 • u a z - Clock.mean (shaded c u a) z.2 =
    c a z.2 • (u a z - Clock.mean (u a) z.2)
  rw [mean, smul_sub]

theorem sliced {a} {P : Axis.Plan ι} (h : P.Sliced (u a)) :
    P.Sliced (shaded c u a) := by
  intro k hk w hw z hz
  have e : w.Y (Clock.mode (shaded c u a) k) z =
      c a (w.chart z) • w.Y (Clock.mode (u a) k) z := by
    let v := Clock.mode (u a) k
    calc
      _ = w.Y (c a (w.chart z) • v) z := by
          unfold Axis.Window.Y Axis.Window.metric
          rw [mode, Pi.smul_apply]
      _ = _ := congrFun (w.lin_Y.map_smul _ v) z
  rw [e]
  exact (h k hk w hw z hz).smul _

end shaded
end Shade

namespace Hearth
variable {ι : Type} {h : Hearth ι}

namespace Has
variable {u v : Air → MP ι} (s : h.space.Stable)
include s

private def col (u : Air → MP ι) (i j : Fin 4) (_ : Unit) (z : Site ι) : KC :=
  u z.1 z.2 i j

theorem zero : h.Has 0 :=
  fun _ _ => s.zero

theorem add (hu : h.Has u) (hv : h.Has v) : h.Has (u+v) :=
  fun i j => s.add (f := col u i j) (g := col v i j) (hu i j) (hv i j)

theorem sub (hu : h.Has u) (hv : h.Has v) : h.Has (u-v) :=
  fun i j => s.sub (f := col u i j) (g := col v i j) (hu i j) (hv i j)

theorem smul (hu : h.Has u) (a : KC) : h.Has (a • u) :=
  fun i j => s.smul (f := col u i j) a (hu i j)

omit s in
theorem shade {w : ℝ} (g : h.space.Full w) (hu : h.Has u)
    {c : Air → K4 → KC} (hc : h.space (fun z => c z.1 z.2.2)) :
    h.Has (shaded c u) :=
  fun i j => g.mul hc (hu i j)

theorem neg (hu : h.Has u) : h.Has (-u) := by
  simpa only [zero_sub] using sub s (zero s) hu

theorem sum {α : Type*} {t : Finset α} {u : α → Air → MP ι}
    (g : ∀ i ∈ t, h.Has (u i)) : h.Has (∑ i ∈ t, u i) :=
  Finset.sum_induction u (h.Has) (fun _ _ => add s) (zero s) g

theorem lifts_uncurry (hu : h.Has u) : Lifts (Function.uncurry u) :=
  LiftsOn.matrix fun i j => s.good (f := col u i j) (hu i j) ()

theorem lifts (hu : h.Has u) (a) : Lifts (u a) :=
  (hu.lifts_uncurry s).comp ((LiftsOn.const a).pair .id) (fun _ _ => Set.mem_univ _)

end Has

namespace Met
variable {u v : Air → MF} (s : h.space.Stable)
include s

theorem zero : h.Met 0 := Has.zero s

theorem sub (hu : h.Met u) (hv : h.Met v) : h.Met (u-v) :=
  Has.sub s hu hv

theorem smul (hu : h.Met u) (a : KC) : h.Met (a • u) :=
  Has.smul s hu a

omit s in
theorem shade {w : ℝ} (g : h.space.Full w) (hu : h.Met u)
    {c : Air → K4 → KC} (hc : h.space (fun z => c z.1 z.2.2)) :
    h.Met (fun a x => c a x • u a x) :=
  Has.shade g hu hc

theorem neg (hu : h.Met u) : h.Met (-u) := by
  simpa only [zero_sub] using sub s (zero s) hu

theorem add (hu : h.Met u) (hv : h.Met v) : h.Met (u+v) := by
  simpa only [sub_neg_eq_add] using sub s hu (neg s hv)

theorem sum {α : Type*} {t : Finset α} {u : α → Air → MF}
    (g : ∀ i ∈ t, h.Met (u i)) : h.Met (∑ i ∈ t, u i) :=
  Finset.sum_induction u (h.Met) (fun _ _ => add s) (zero s) g

end Met

namespace Wave
variable [Finite ι] {u v : Air → MP ι} (s : h.space.Stable)
include s

theorem zero : h.Wave 0 where
  has := Has.zero s
  mean _ := Clock.mean_zero
  sliced _ := .zero

theorem sub (hu : h.Wave u) (hv : h.Wave v) : h.Wave (u-v) where
  has := hu.has.sub s hv.has
  mean a := by rw [Pi.sub_apply, Clock.mean_sub, hu.mean, hv.mean, sub_self]
  sliced a := (hu.sliced a).sub (hv.sliced a)

omit s in
private theorem mul {c : Air → K4 → KC} (hu : h.Wave u) (g : h.Has (shaded c u)) :
    h.Wave (shaded c u) where
  has := g
  mean a := by
    funext x
    rw [shaded.mean, hu.mean, Pi.zero_apply, smul_zero]
  sliced a := shaded.sliced _ _ (hu.sliced a)

theorem smul (hu : h.Wave u) (a : KC) : h.Wave (a • u) :=
  mul (c := fun _ _ => a) hu (hu.has.smul s a)

omit s in
theorem shade {w : ℝ} (g : h.space.Full w) (hu : h.Wave u)
    {c : Air → K4 → KC} (hc : h.space (fun z => c z.1 z.2.2)) :
    h.Wave (shaded c u) :=
  mul hu (hu.has.shade g hc)

theorem neg (hu : h.Wave u) : h.Wave (-u) := by
  simpa only [zero_sub] using sub s (zero s) hu

theorem add (hu : h.Wave u) (hv : h.Wave v) : h.Wave (u+v) := by
  simpa only [sub_neg_eq_add] using sub s hu (neg s hv)

theorem sum {α : Type*} {t : Finset α} {u : α → Air → MP ι}
    (g : ∀ i ∈ t, h.Wave (u i)) : h.Wave (∑ i ∈ t, u i) :=
  Finset.sum_induction u (h.Wave) (fun _ _ => add s) (zero s) g

end Wave
end Hearth

namespace Kiln.Packet
variable [Request] [Design] [Forecast] [E.Size] {m : Menu}
variable {h : Hearth (Fin (G.dim m))} {u v : Packet m}

namespace Met
variable (s : h.space.Stable)
include s

theorem zero : Met h 0 where
  has := .zero s
  symm _ _ := Matrix.isSymm_zero
  sliced a := by rw [Pi.zero_apply, Clock.osc_zero]; exact .zero

theorem sub (hu : Met h u) (hv : Met h v) : Met h (u-v) where
  has := hu.has.sub s hv.has
  symm a z := (hu.symm a z).sub (hv.symm a z)
  sliced a := by rw [Pi.sub_apply, Clock.osc_sub]; exact (hu.sliced a).sub (hv.sliced a)

omit s in
private theorem mul {c : Air → K4 → KC} (hu : Met h u) (g : h.Has (shaded c u)) :
    Met h (shaded c u) where
  has := g
  symm a z := (hu.symm a z).smul _
  sliced a := by rw [shaded.osc]; exact shaded.sliced _ _ (hu.sliced a)

theorem smul (hu : Met h u) (a : KC) : Met h (a • u) :=
  mul (c := fun _ _ => a) hu (hu.has.smul s a)

omit s in
theorem shade {w : ℝ} (g : h.space.Full w) (hu : Met h u)
    {c : Air → K4 → KC} (hc : h.space (fun z => c z.1 z.2.2)) :
    Met h (shaded c u) :=
  mul hu (hu.has.shade g hc)

theorem neg (hu : Met h u) : Met h (-u) := by
  simpa only [zero_sub] using sub s (zero s) hu

theorem add (hu : Met h u) (hv : Met h v) : Met h (u+v) := by
  simpa only [sub_neg_eq_add] using sub s hu (neg s hv)

theorem sum {α : Type*} {t : Finset α} {u : α → Packet m}
    (g : ∀ i ∈ t, Met h (u i)) : Met h (∑ i ∈ t, u i) :=
  Finset.sum_induction u (Met h) (fun _ _ => add s) (zero s) g

end Met

/-! ## Fuel split -/

theorem split_add (u v : Packet m) : (u+v).split = u.split + v.split :=
  Prod.ext (funext fun a => Clock.mean_add (u a) (v a)) (funext fun a => Clock.osc_add (u a) (v a))

theorem split_smul (c : KC) (u : Packet m) : (c • u).split = c • u.split :=
  Prod.ext (funext fun a => funext fun x => shaded.mean (fun _ _ => c) u a x)
    (funext fun a => shaded.osc (fun _ _ => c) u a)

def splitLinear : Packet m →ₗ[KC] Fuel (Fin (G.dim m)) where
  toFun := split
  map_add' := split_add
  map_smul' := split_smul

theorem split_zero : split (0 : Packet m) = 0 :=
  splitLinear.map_zero

theorem split_neg (u : Packet m) : (-u).split = -u.split :=
  splitLinear.map_neg u

theorem split_sub (u v : Packet m) : (u-v).split = u.split - v.split :=
  splitLinear.map_sub u v

theorem split_sum {α : Type*} (t : Finset α) (u : α → Packet m) :
    split (∑ i ∈ t, u i) = ∑ i ∈ t, split (u i) :=
  map_sum splitLinear u t

theorem spill_sub (venue) (u v : Packet m) : u.spill venue - v.spill venue = (u-v).split := by
  rw [split_sub]
  exact Prod.ext (add_sub_add_left_eq_sub ..) rfl

variable {p : ℝ}

private theorem lifts_row {a : Air} {x : K4} (lu : Lifts (u a)) :
    LiftsOn (fun k => u a (k, x)) unitZ.set :=
  lu.comp (LiftsOn.id.pair (.const _)) (fun _ _ => Set.mem_univ _)

variable [IntegrationTheory]

section Price
variable [GenericAPI.BoundTheory]

theorem price_split_at {a : Air} {x : K4} (lu : Lifts (u a))
    (hu : ∀ k, Price p (u a (k, x))) :
    Price p (u.split.1 a x) ∧ ∀ k, Price p (u.split.2 a (k, x)) := by
  have h : Price p (u.split.1 a x) := by
    simpa only [zero_add] using! price_integralZ_finite (p := 0)
      (by rw [unitZ_mass]; exact .one) (lifts_row lu) (fun k _ => hu k)
  exact ⟨h, fun k => (hu k).sub h⟩

theorem price_split (lu : ∀ a, Lifts (u a)) (hu : Price p u) : Price p u.split :=
  ⟨fun a _ => (price_split_at (lu a) (fun _ => hu a _)).1,
    fun a z => (price_split_at (lu a) (fun _ => hu a _)).2 z.1⟩

theorem price_spill_sub (lu : ∀ a, Lifts (u a)) (lv : ∀ a, Lifts (v a))
    (hu : Price p (u - v)) (venue) :
    Price p (u.spill venue - v.spill venue) := by
  rw [spill_sub]
  exact price_split (fun a => (lu a).sub (lv a)) hu

end Price

theorem arc_split {f : K → Packet m}
    (lf : ∀ t ∈ delta, ∀ a, Lifts (f t a))
    (hf : Arc f) : Arc (fun t => (f t).split) :=
  have ha (a x) : Arc (fun t => (f t).split.1 a x) :=
    arc_integralZ_finite (fun _ _ => hf a _) (fun t ht => lifts_row (lf t ht a))
  ⟨ha, fun a z => (hf a z).sub (ha a z.2)⟩

theorem arc_spill {f : K → Packet m}
    (lf : ∀ t ∈ delta, ∀ a, Lifts (f t a))
    (hf : Arc f) (venue) :
    Arc (fun t => (f t).spill venue) :=
  have h := arc_split lf hf
  ⟨fun a x => (Arc.const (venue a x)).add (h.1 a x), h.2⟩

end Kiln.Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
