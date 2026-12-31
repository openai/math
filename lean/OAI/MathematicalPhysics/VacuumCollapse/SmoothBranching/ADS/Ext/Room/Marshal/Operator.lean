module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Solver

/-!
# Calling the effective operator

* `Docket.film` is a WKB solve.
* `Docket.office` provides a field operator with patching rules:
  we need the response on a metric both outside the nominal tolerance
  and on sets of changing interest. So we *add the wave load of the patched
  metric* to the bare Einstein term of the **unpatched** input.
* `Docket.pulse` returns the optical Hamiltonian for the patched metric.

`Reel.seat` only renders the operator where patching has no effect.
`Reel.pulse` renders the Hamiltonian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Radial Crown EE.Spot

/-- Hamiltonian. -/
abbrev Energy (R : Type) := (Fin 4 → R) × (Fin 4 → R) → R

section

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] [Zoom]

namespace Docket

variable (d : Docket) (i : Ink)

def card (v : K) : Card d.plan K KC where
  Λ := d.lam
  stage j := (d.scene j.stand).stage ((), fun _ => v)
  pen j := i v j.stand j.cell

def filmAt (v : K) (g : MetricSlice K) : MF × OH :=
  screen d.cells.no_tone d.m (d.card i v) (fun h => (d.cells.no_guest h).elim)
    (Crew.complexify g)

/-- Family of WKB calls. -/
abbrev film (g : Sheet) (v : K) := d.filmAt i v (slice g v)

def estateAt (v : K) (g : MetricSlice K) : MetricSlice K :=
  fun x => ((d.filmAt i v g).1 x).map KC.re

/-- Effective Einstein density. -/
def estate (g : Sheet) : Sheet :=
  fun x => d.estateAt i x.1 (slice g x.1) x.2

/-- Effective Hamiltonian. -/
def energy (g : Sheet) (v : K) : Energy K :=
  fun z => ((d.film i g v).2 z).re

/-- Wave load. -/
def load (g : Sheet) : Sheet :=
  d.estate i g - Crew.vacuum d.lam g

/-- Field operator: bare plus wave load, with patching. -/
def office : Crew.Agency where
  y := d.y
  lam := d.lam
  pivot := d.pivot
  seat v g :=
    ein d.lam g + (d.estateAt i v (d.patchAt v g) - ein d.lam (d.patchAt v g))

/-- Hamiltonian of the patched metric. -/
def pulse (g : Sheet) (v : K) : Energy K :=
  d.energy i (d.patch g) v

theorem eff_eq (g : Sheet) :
    (d.office i).eff g = Crew.vacuum d.lam g + d.load i (d.patch g) := rfl

theorem load_eq (g : Sheet) :
    (d.office i).load g = d.load i (d.patch g) := add_sub_cancel_left ..

theorem eff_here [Crew.Theory] {x : Spot} {g : Sheet}
    (hx : NearZ x.2 {y | d.patch g (x.1, y) = g (x.1, y)}) :
    (d.office i).eff g x = d.estate i (d.patch g) x := by
  have h : Crew.vacuum d.lam (d.patch g) x = Crew.vacuum d.lam g x :=
    Crew.ein_congr d.lam hx
  rw [eff_eq, load, Pi.add_apply, Pi.sub_apply, h, add_sub_cancel]

variable {d i} {g : Sheet}

theorem Bedside.patch (b : d.Bedside) (h : (d.office i).Standing g) :
    d.Trusted (d.patch g) :=
  b.trusted h.toFit h.close

end Docket

end

/-! ## Rendering at archive points -/

class Display [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] where
  estate : Reel → Crew.Seat ℝ
  energy : Reel → MetricSlice ℝ → Energy ℝ
  renders [Zoom] {d : Docket} {i g v} {r : Hy Reel} {m : Hy (MetricSlice ℝ)} :
    d.Ready → d.Usable i → d.Trusted g → d.Link i v r → Models (slice g v) m →
    Models (slice (d.estate i g) v) (estate r m) ∧
    ModelsOn (d.energy i g v) (energy r m) phase

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] [Display]

def Reel.seat (r : Reel) : Crew.Seat ℝ :=
  fun g => Display.estate r (r.patch g)

def Reel.pulse (r : Reel) (g : MetricSlice ℝ) : Energy ℝ :=
  Display.energy r (r.patch g)

variable [Zoom]

namespace Docket
variable {d : Docket} {i : Ink} {v : K} {r : Hy Reel}

omit [Pen.Press] [Pen.Chief] [Display] in
theorem Link.patch (L : d.Link i v r) {g : Sheet} {m : Hy (MetricSlice ℝ)}
    (hm : Models (slice g v) m) :
    Models (slice (d.patch g) v) (r.patch m) := by
  intro x hx y hy
  exact (L.wall hx hy).add ((L.alpha hx hy).smul ((hm hx hy).sub (L.wall hx hy)))

theorem Link.seat_pulse (L : d.Link i v r) (hd : d.Ready) (hi : d.Usable i)
    {g : Sheet} (hg : d.Trusted (d.patch g)) {m : Hy (MetricSlice ℝ)} (hm : Models (slice g v) m) :
    Models (slice (d.estate i (d.patch g)) v) (r.seat m) ∧
    ModelsOn (d.pulse i g v) (r.pulse m) phase :=
  Display.renders hd hi hg L (L.patch hm)

theorem Link.seal [Crew.Theory] (L : d.Link i v r)
    (hd : d.Ready) (b : d.Bedside) (hi : d.Usable i) {D : Set Point}
    (ha : ∀ x ∈ D, NearZ x {y | d.alpha (v, y) = 1}) :
    (d.office i).Seal v r.seat D := by
  intro g hg m hm x hx y hy
  have he : slice ((d.office i).eff g) v x = slice (d.estate i (d.patch g)) v x :=
    d.eff_here i ((ha x hx).mono fun _ h => patch_eq h _)
  rw [he]
  exact (L.seat_pulse hd hi (b.patch hg) hm).1 (Set.mem_univ _) hy

end Docket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal
