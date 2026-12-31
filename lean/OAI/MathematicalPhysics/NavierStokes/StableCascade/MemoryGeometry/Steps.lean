module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Workspace
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Hooks
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Window

/-!
# Computer booking steps

Fix widths exactly. Get the leases, saturating depth.
Commission studios: geometric positions and sufficient
workspaces and licenses for the actions there.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.MemoryGeometry

open Analysis.AsymptoticField

/-!
## Sizing the layout

Exact dyadic choices for all pitches, slot spacings, array widths
and bit widths. Thus even books coupling to physical raw grids
or scanner apertures have the required integer sizes.

Delay is a fixed derived parameter (uncharged here; calibration
and console budget handle its effects).
-/

namespace Sizing

open Classical in
/-- Pick a bit width whenever possible (otherwise zero). -/
def bits (u : ℝ) : ℕ :=
  if h : ∃ n : ℕ, u = (2 : ℝ) ^ n then h.choose else 0

abbrev width (u : ℝ) : ℕ := 2 ^ bits u

theorem bit_spec {u} (h : Dyad u) (hu : 1 ≤ u) : (2 : ℝ) ^ bits u = u := by
  rw [bits, dite_eq_left (h.bits hu)]
  exact (h.bits hu).choose_spec.symm

theorem width_spec {u} (h : Dyad u) (hu : 1 ≤ u) : (width u : ℝ) = u := by
  rw [width, Nat.cast_pow, Nat.cast_ofNat, bit_spec h hu]

theorem spans {step size : ℝ}
    (h : Dyad (size / step)) (hu : 1 ≤ size / step) (hn : 0 < step) :
    step * (2 : ℝ) ^ bits (size / step) = size := by
  rw [bit_spec h hu, mul_div_cancel₀ _ hn.ne']

variable (x : Root)

abbrev signs := 64 * (2 * x.w * x.Q * x.H ^ 105) ^ 2 * x.H ^ 104

def assemble : Dim where
  d := @Budget.depth x.p
  j := width (signs x)
  y := 4 * width (signs x)
  u := width (x.e 204)
  z := width (x.big 906)
  K := width (x.e 400)
  R := width (x.V ^ (0.01 : ℝ))
  bitsRaw b := bits (8 * x.B / x.mesh b)
  bitsGR := bits (x.Eo ^ (-10 : ℝ) / x.g x.Eo)
  masks := width (x.e 290)

theorem assembled [x.Grain] [x.Tuned] : x.Pins (assemble x) where
  j := width_spec (by grain) (by weave)
  u := width_spec (by grain) (by weave)
  z := width_spec (by grain) (by weave)
  K := width_spec (by grain) (by weave)
  R := width_spec (by grain) (by weave)
  raw b := by
    cases b <;> exact spans (by grain) (by weave) (by weave)
  gr := spans (by grain) (by weave) (by weave)
  masks := width_spec (by grain) (by weave)

/-- Old polynomial prices for the short arrays. -/
theorem narrow [p : Params] [Scale] [Width] [Width.Sized] [Root.TunedTable] :
    Width.Narrow := by
  constructor
  all_goals
    apply Growth.of_le
    filter_upwards [Root.TunedTable.tuned, Width.Sized.pins] with i hi h
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_scalePower]
  · rw [h.u]
    weave []
  · rw [Width.Sized.y, Nat.cast_mul, Nat.cast_ofNat, h.j]
    weave []

end Sizing

open Sizing

public theorem fixWidth : WStep (Root.GrainTable Root.TunedTable)
    (Width Width.Sized Width.Delayed Width.Narrow : Width.Poly) := by
  filter_upwards
  intros
  let w : Width := ⟨fun i => assemble (Root.system i)⟩
  have hs : Width.Sized := by
    refine ⟨⟨Budget.depth, fun _ => rfl⟩, fun _ => rfl, fun _ => ⟨_, rfl⟩,
      fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, ?_⟩
    filter_upwards [Root.TunedTable.tuned, Root.GrainTable.grain] with i hi hg
    exact assembled _
  have hn := narrow
  exact ⟨w, hs, ⟨fun _ => rfl⟩, hn,
    ⟨Width.Narrow.u.polyGrowth, Width.Narrow.y.polyGrowth⟩⟩

/-!
## Issuing chapter leases

All requests meet here.

No scores (not even their existence) needed from chamber execution.
Choice of packet motion programs comes later.
-/

section

open Atlas LocalizedVorticity Lens ISynth

public theorem rent [HarmTheory] [HarmCol]
    [Book.API] [Bridge.API] [Terminal.API] [Wash.API]
    [BackendTheory] [Glass.API] :
    WStep () (Rental Rental.Sound Rental.Shines : Crate) := by
  have crate := (ForReels.of_caps (@BackendTheory.library _)).and
    (ForReels.of_caps (P := Caps.Scissors) fun h => forCaps_scissors h)
  have loom : ForReels License :=
    ((Book.API.workshop.and Bridge.API.licensed).and
      (Terminal.API.lease.and (Glass.API.license.and
        (ForReels.of_caps (@Bridge.Mag.valid _))))).mono
        fun _ _ ⟨⟨book, bridge⟩, term, glass, mag⟩ => ⟨book, bridge, term, glass, mag⟩
  filter_upwards [opening (crate.and loom)] with p hp
  intros
  obtain ⟨stock, sound, shines, h⟩ := hp
  exact ⟨stock, sound, shines, ⟨h.mono fun _ a p => (a p).1.1,
    h.mono fun _ a p => (a p).1.2, h.mono fun _ a p => (a p).2⟩⟩

end

/-!
## Loom step

Combines the placement results. In particular the roster of all
bookings is fixed here; no command settings (not even the scores),
rooms after booking, or journey runs required. Quotas are needed
now, not the console computations.
-/

public theorem plan : WStep (Root.GrainTable Root.TunedTable Width.Sized ResponseSwitch.Stocked
      Plank.Law Rental.Sound Crate)
    (Roster Roster.Sound Roster.Marked Fleet Warded : Commissioned) := by
  filter_upwards
  intros
  let P i (m : Manifest (Width.table i)) (u : Shuttle (Width.table i)) :=
    m.Drawn (Plank.micro i) ∧
      Studio.Certified ⟨Root.system i, Rental.load i, m, u⟩
  have h : Ev i, ∃ m u, P i m u := by
    filter_upwards [Root.TunedTable.tuned, Root.GrainTable.grain, Width.Sized.pins,
      eventually_quota, Plank.Law.ready, ResponseSwitch.Stocked.ok, Crate.lease, Rental.Sound.funds,
      Crate.library] with i ht hg hp hq hm hc hl hf lib
    obtain ⟨m, u, drawn, mounted⟩ :=
      Studio.mount _ (Rental.load i) hp hq (Dim.addresses i) _ hm
    exact ⟨m, u, drawn, ht, hg, mounted, hl, hf, lib, hc⟩
  have manifest (i) : Nonempty (Manifest (Width.table i)) := ⟨⟨fun _ _ => 0, fun _ => 0⟩⟩
  obtain ⟨m, hm⟩ := holds_exists_dep.mp h
  have shuttle (i) : Nonempty (Shuttle (Width.table i)) :=
    ⟨⟨(Dim.addresses i).deck, fun _ => 0, fun _ => 0⟩⟩
  obtain ⟨u, hu⟩ := holds_exists_dep.mp hm
  let r : Roster := ⟨m⟩
  let f : Fleet := ⟨u⟩
  have h : Ev i, (Studio.current i).Certified := hu.mono fun _ hi => hi.2
  refine ⟨r, ⟨?_⟩, ⟨hu.mono fun _ hi => hi.1⟩, f, ⟨?_⟩, ⟨h⟩⟩
  · exact h.mono fun _ hi => ⟨hi.2.2.stow.site⟩
  · filter_upwards [h] with i hi
    obtain ⟨ht, -⟩ := hi
    exact (Studio.current i).inside

end StableCascade.MemoryGeometry

end

end OAI.MathematicalPhysics.NavierStokes
