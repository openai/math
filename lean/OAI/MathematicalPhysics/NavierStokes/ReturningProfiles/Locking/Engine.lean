module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Envelope
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens

/-!
# Slot engine for the locking proof

Row-level interface: IV synthesis plus record-keeping, so we can
look inside the deployment histories.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.RegularStages StableCascade.Budget
  StableCascade.ControllerOperation StableCascade.Calendar StableCascade.Mesh StableCascade.PhysicalCascade
open scoped Analysis.VectorCalculus.FastVector FastCol Fast Arrow.RawVS

section

variable [Scale] [p : Params] [StableCascade.Width] [StableCascade.Calendar]

class Engine where
  /-- Full recording of the through-slot run. -/
  movie : ∀ {i}, Row i → StableCascade.PhysicalCascade.Film
  /-- Return to the message ports, centered at the calibration. -/
  give : ∀ {i}, Row i → StableCascade.Mesh.Port i
  /-- Message centering constant. -/
  chair : ∀ i, StableCascade.Mesh.Port i
  /-- Calibrated operator. -/
  op : Freight →L[𝓡] Freight

open Engine
variable [Engine]

abbrev Engine.slot (i : ℕ) : StableCascade.RawSlot width (K i) Ctrl :=
  { shape i with supply := give }

abbrev Engine.family : StableCascade.SlotFamily width where
  m := K
  C := fun _ => Ctrl
  slot := Engine.slot

variable [Cinema]

/-- Through-synthesis certificates. -/
class Certified (i : ℕ) : Prop where
  causal : (Engine.slot i).Causal
  paid (x : Row i) : StableCascade.PhysicalCascade.paid i (movie x)
  extra (x : Row i) {a} : ‖x.1‖ ≤ StableCascade.Mesh.outer i → a ≤ maxAge → (Engine.slot i).Launch x a →
    JetBoundOn (m + 10) 1 1 (movie x a 0).q Set.univ (high 948 i)
  ctrl (x : Row i) : (movie x).raw = x.2
  now (x y : Row i) {a j} : a ≤ maxAge → j ≤ K i →
    (shape i).Agree a (StableCascade.SlotShape.ctrlAt j) x y → movie x a j = movie y a j
  edge (x y : Row i) : ‖x.1‖ ≤ StableCascade.Mesh.outer i → ‖y.1‖ ≤ StableCascade.Mesh.outer i →
    ∀ (a : Fin (width + 1)) (j : StableCascade.Mesh.Knot i),
      y.1.k a j = (give x).k a j → x.1.j a j = (give y).j a j →
      Joined i a j (movie x (a+1 : ℕ) j) (movie y a j)
  issue (x y : Row i) : ‖x.1‖ ≤ StableCascade.Mesh.outer i → ‖y.1‖ ≤ StableCascade.Mesh.outer i →
    y.1.b = (give x).b → relayed i (movie x) (movie y)

class Ready : Prop where
  calibration : Engine.family.Calibration StableCascade.Mesh.Packs op radiusLog
  good : Ev i, Certified i

end

variable [Scale] [p : Params] [StableCascade.Calendar] {i : ℕ}

/-! ## Through-film bills give physical years and seams -/

section
variable {a : ℕ}

variable [Separated p] [Tropical.Funded i]

variable [Almanac] [Markers] [Cinema] [Snapshots i]

variable [Shown i] [Guarded i] {b : StableCascade.GeoBudget}

private theorem year (hb : Cost i b) {f : StableCascade.PhysicalCascade.Film} (hf : Roll i a f) :
    StableCascade.Year b a (f.site i a) (f.raw a) where
  site := by rw [hb.K]; exact fun _ hj => Shown.ok hb (hf.seen hj)
  march := by rw [hb.K]; exact fun ha _ hj => Snapshots.march hf ha hj
  time := by
    rw [hb.K]
    rintro rfl
    exact epoch_duration (f := f 0) (fun _ hj => hf.seen hj.le)
  peak := by
    rw [hb.K]
    rintro rfl
    obtain ⟨j, hj, h⟩ := Shown.peak (i := i)
    have seen := hf.seen hj.lt.le
    obtain ⟨x, hx, y, hy, d⟩ := h seen
    exact ⟨j, hj.lt, (Snapshots.armed seen).duration_pos.mpr hj, x, hx, y, hy,
      le_trans (by rw [hb.Q]; bank []) d⟩
  tests := by rw [hb.K]; exact Guarded.tests hb hf

end

open Engine
variable [StableCascade.Width] [Engine] [Cinema] [Certified i]

namespace Certified

theorem seen (x : Row i) {a j} (ha : a ≤ maxAge) (hj : j ≤ K i) :
    Seen i a j (movie x a j) :=
  Roll.seen ⟨Certified.paid x, ha⟩ hj

theorem legal [Separated p] [Tropical.Funded i]
    [Almanac] [Markers] [Shown i] [Guarded i] [Snapshots i]
    {b} (c : Cost i b) :
    (Engine.slot i).Legal b (StableCascade.Mesh.outer i) (fun x => (movie x).site i) where
  width := Nat.succ.inj c.W
  mesh := c.K
  causal x y a ha j hj q := congrArg (fun u : Spot => u.site i a j) (now x y ha hj q)
  year x _ _ ha := by simpa only [Certified.ctrl] using Locking.year c ⟨Certified.paid x, ha⟩
  survives _ _ _ ha := Guarded.survives (Certified.paid _) ha
  preload _ hx _ ha launch :=
    Shown.preload c (seen _ ha (Nat.zero_le _)) (extra _ hx ha launch)
  adjacent _ _ hx hy a j hk hj :=
    Shown.adjacent c (seen _ a.isLt (Nat.le_of_lt_succ j.isLt))
      (seen _ a.isLt.le (Nat.le_of_lt_succ j.isLt))
      (Certified.edge _ _ hx hy a j hk hj)
  issues _ _ hx hy hb := Guarded.issues (Certified.paid _) (issue _ _ hx hy hb)

end Certified

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
