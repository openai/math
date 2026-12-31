module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCkMarker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local

/-!
# Pins, voltages and incidence

Here we collect interfaces for actual ray travel on a calendar window
(Ch–k, Vd). In particular:

* sparsity to place ray constraints;
* licenses at both ends of high packets potentially accessing pins;
* transport of licenses through further ray travel;
* voltage ordering;
* exclusion of incidences targeting higher voltages (or the red
  horizon), except for the explicit marked gate reservation.

Together with the frequency decay rules and wire geometry,
these are used to pass to path purity and to account for costs and
multilinear interactions in compiling the high solver.

`PermitAPI` speaks of beams and travel only. `GatePermitAPI` also
uses mark copies and thus here we use the concrete calendar.

For the basics of gap and licenses see `CPU.Geo.BeamAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section

section
open Code Ultra Param Set

local notation "ly" => Budget.level YY

section
variable [Scale] [Clock] [Drum] [Badges]

/-- Comparison travel connecting the same endpoints (at infinitesimal
beam gap). The two travel intervals need not have the same endpoints.
`b` is a beam on the comparison travel at the indicated intermediate
time (again, up to infinitesimal time gap). -/
def Stitch (f : Hy Track) (l r u : Hy ℝ) (b : Hy Beam) : Prop :=
  ∃ (g : Hy Track) (l' r' u' : Hy ℝ), Travels g₀ l' r' g ∧
    (f.beam g₀ l).gap (g.beam g₀ l') ≺[ly] 1 ∧
    (f.beam g₀ r).gap (g.beam g₀ r') ≺[ly] 1 ∧
    Ev (u' ∈ Icc l' r') ∧ u' - u ≺[ly] 1 ∧ Ev (b = g.beam g₀ u')

/-- Interval far from a given set. -/
def Avoid (F : Hy (Finset ℝ)) (l r : Hy ℝ) : Prop :=
  ∀ v a : Hy ℝ, Ev (v ∈ Icc l r) → Ev (a ∈ F) → 1 ≺[ly] v - a

/-- Interpolation away from sparse breaks. -/
def Fuse (s t : Hy ℝ) (f : Hy Track) (F : Hy (Finset ℝ)) : Prop :=
  ∀ {l r u : Hy ℝ}, Ev (s ≤ l ∧ l ≤ u ∧ u ≤ r ∧ r ≤ t) → Avoid F l r →
    ∀ {b b' : Hy Beam}, Stitch f l r u b → Stitch f l r u b' →
      ¬ Horizon b → (f.beam g₀ u).gap b' ≺[ly] 1

end

/-- Transport and ordering rules for pin licenses. The voltage bounds
themselves need no geometry and are `Fire.price`, `Catch.price`. -/
class PermitAPI [Clock] [Drum] [Built] [Badges] [Ribbons] : Prop where
  sparse [Scale] {s t : Hy ℝ} {f : Hy Track} :
    Alive s → Travels g₀ s t f → ∃ F : Hy (Finset ℝ), Std YY F.card ∧ Fuse s t f F
  drop [Scale] {s t : Hy ℝ} {f : Hy Track} :
    Alive s → Travels g₀ s t f → f.freq t ≺[sub] f.freq s →
      Horizon (f.beam g₀ s)
  seen [Scale] {b : Hy Beam} : Alive b.time → Seen b → Horizon b
  red [Scale] {s t : Hy ℝ} {f : Hy Track} :
    Alive s → Travels g₀ s t f →
      Horizon (f.beam g₀ t) → Horizon (f.beam g₀ s)
  transfer {b b' : Hy Beam} :
    Horizon b → b.gap b' ≺[ly] 1 → Ev (b'.k ≠ 0) → Horizon b'
  red_ray [Scale] {b b' : Hy Beam} :
    Alive b.time → RayRel 0.001 b b' → Horizon b' → Horizon b
  push [Scale] {a v : Hy ℝ} {b b' : Hy Beam} :
    Alive b.time → Ev (0.001 ≤ a) → RayRel a b b' → Fire a v b → Fire a v b'
  pull [Scale] {a v : Hy ℝ} {b b' : Hy Beam} :
    Alive b.time → Ev (0.001 ≤ a) → RayRel a b b' → Catch a v b' → Catch a v b
  not_red [Scale] {v : Hy ℝ} {b : Hy Beam} :
    Alive b.time → Fire 0.001 v b → ¬ Horizon b
  order [Scale] {u v : Hy ℝ} {b : Hy Beam} :
    Alive b.time → Fire 0.001 u b → Catch 0.001 v b → Ev (v ≤ u)
  imprinted [Scale] {b b' : Hy Beam} :
    Alive b.time → b'.time - b.time ≲[ly] L → Ev (imprint b b') →
      hh ^ (-1 + 20 / Λ) ≲[sub] b'.freq ∧ Huge YY (b'.time - b.time) ∧
      ∃ v : Hy ℝ, Catch 0.31 v b ∧ Fire 0.31 v b'

variable [Cal.Device] [Drum] [Built] [Badges] [Ribbons]

/-- The input beams meet at a reserved gate, with the exact arm count,
spacetime and directional localization. The target is near the red
horizon iff it is a write gate. For a logic gate its direction matches
that of the output. -/
def Reserved [Scale] {n : ℕ} (x k : Hy (V 4)) (ξ : Fin n → Hy (V 4)) : Prop :=
  ∃ (g : Hy Gate) (j : Hy ℤ) (slot : Fin n ≃ Fin 4), Stamp g j ∧
    (∀ i : Fin n, OnBeam (0.2 * σpin) ⟨x, ξ i⟩ (inFace g j (slot i)).stamp) ∧
    (Horizon ⟨x, k⟩ ↔ Ev (g.kind = .write)) ∧
    (Ev g.Emits → OnBeam (0.2 * σpin) ⟨x, k⟩ (outFace g j).stamp)

/-- Gate incidences. -/
class GatePermitAPI : Prop where
  in_price [Scale] {g : Hy Gate} {j : Hy ℤ} {i : Hy (Fin 4)} {b : Hy Beam} {v : Hy ℝ} :
    Stamp g j → Fire 0.001 v b → b.gap (inFace g j i).stamp ≺[ly] 1 →
      Ev (volts.target ⟨g, i⟩ ≤ v)
  out_nonred [Scale] {g : Hy Gate} {j : Hy ℤ} {b : Hy Beam} :
    StampOn .logic g j → b.gap (outFace g j).stamp ≺[ly] 1 → ¬ Horizon b
  incidence [Scale] {n : ℕ} {x k : Hy (V 4)} {a : Hy ℝ}
      (ξ : Fin n → Hy (V 4)) (v : Fin n → Hy ℝ) :
    Alive (x 0) → n ≤ 4 → Std YY a → Ev (0.09 ≤ a ∧ a ≤ 0.32) →
    (∀ i, Fire a (v i) ⟨x, ξ i⟩) →
    (∀ i, Ev (v i ≤ 0.6 * Splan)) →
    (Horizon ⟨x, k⟩ ∨ ∃ u : Hy ℝ, Catch 0.001 u ⟨x, k⟩ ∧ ∀ i, Ev (v i < u)) →
    ‖k - ∑ i, (ξ i : V 4)‖ ≺[ly] ‖k‖ →
    (∀ i, hh ^ (a - 0.02) * ‖(ξ i : V 4)‖ ≺[sub] ‖k‖) →
      Reserved x k ξ

end

open scoped Ultra.LocalTactic
open Ultra Param Bichar

/-! ## Locality rules -/

@[local_rule] lemma locSlowBeat :
    Local YY (fun v : Hy (ℝ × Met × ℝ × ℝ × Track) =>
      letI : Scale := ⟨v.1⟩
      SlowBeat v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  show_local

@[local_rule] lemma locFastBeat :
    Local YY (fun v : Hy (ℝ × Met × ℝ × ℝ × ℝ × Track) =>
      letI : Scale := ⟨v.1⟩
      FastBeat v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) := by
  show_local

@[local_rule] lemma locTravels :
    Local YY (fun v : Hy (ℝ × Met × ℝ × ℝ × Track) =>
      letI : Scale := ⟨v.1⟩
      Travels v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  show_local

@[local_rule] lemma locOnBeam :
    Local YY (fun v : Hy (ℝ × ℝ × Beam × Beam) =>
      letI : Scale := ⟨v.1⟩
      OnBeam v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

@[local_rule] lemma locRayRel [Clock] [Drum] :
    Local YY (fun v : Hy (ℝ × ℝ × Beam × Beam) =>
      letI : Scale := ⟨v.1⟩
      RayRel v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

@[local_rule] lemma locSeen [Clock] [Drum] :
    Local YY (fun v : Hy (ℝ × Beam) =>
      letI : Scale := ⟨v.1⟩
      Seen v.2) := by
  show_local

@[local_rule] lemma locHorizon [Badges] : Local YY Horizon := by
  show_local

@[local_rule] lemma locHits [Clock] [Ribbons] [Built] [Drum] :
    Local YY (fun v : Hy (Track × Spark) =>
      Hits v.1 v.2) := by
  show_local

@[local_rule] lemma locFired [Clock] [Drum] [Badges] [Ribbons] [Built] :
    Local YY (fun v : Hy (ℝ × ℝ × ℝ × ℝ × ℝ × Track) =>
      letI : Scale := ⟨v.1⟩
      Fired v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) := by
  show_local

@[local_rule] lemma locFire [Clock] [Drum] [Badges] [Ribbons] [Built] :
    Local YY (fun v : Hy (ℝ × ℝ × ℝ × Beam) =>
      letI : Scale := ⟨v.1⟩
      Fire v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

@[local_rule] lemma locCatch [Clock] [Drum] [Badges] [Ribbons] [Built] :
    Local YY (fun v : Hy (ℝ × ℝ × ℝ × Beam) =>
      letI : Scale := ⟨v.1⟩
      Catch v.2.1 v.2.2.1 v.2.2.2) := by
  show_local

@[local_rule] lemma locAvoid :
    Local YY (fun v : Hy (Finset ℝ × ℝ × ℝ) =>
      Avoid v.1 v.2.1 v.2.2) := by
  show_local

@[local_rule] lemma locStitch [Clock] [Drum] :
    Local YY (fun v : Hy (ℝ × Track × ℝ × ℝ × ℝ × Beam) =>
      letI : Scale := ⟨v.1⟩
      Stitch v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) := by
  show_local

@[local_rule] lemma locFuse [Clock] [Drum] [Badges] :
    Local YY (fun v : Hy (ℝ × ℝ × ℝ × Track × Finset ℝ) =>
      letI : Scale := ⟨v.1⟩
      Fuse v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  show_local

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
