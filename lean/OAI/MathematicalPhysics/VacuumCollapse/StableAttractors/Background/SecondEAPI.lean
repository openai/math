module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondEPrimitive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondERaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMove
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondETile -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEVacuum

-- internal

/-!
# Backgrounds (V E3–4, Stock.1)

Core API (and re-export the primitive/raw statements data).

* Here, `Background.Good` results:
  * `tile`: still good with multiple period; enhancement is preserved too
    (`tile_enhanced`).
  * `vacuum`: physical vacuum in the interior and up to the
    exterior horizon; also versions before geometrical acceptance.
  * `red`, `blue`: transport estimates.
* Promotion and attachment are in separate files:
  * Plant — `CoreModel.Primitive.reduce`: stabilization and
    low-order reduction of the primitive station.
  * Attach — `Background.Good.attach`: integration with geometric
    persistence and the nonlinear exterior solver.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background

set_option autoImplicit false

open Cyl ER
variable {c : Source.Config} {b : Background}

theorem RegPar.tile {k : ℕ∞} (h : b.RegPar k) (n : ℕ) : (b.tile n).RegPar k := /-impl-/
  fun s => (h s).tile

theorem SmoothMove.mono {j k : ℕ∞} {p : ℋ (Side → Settings)}
    (h : b.SmoothMove k p) (hle : j ≤ k) : b.SmoothMove j p :=
  { h with
    cv_b := fun s => (h.cv_b s).mono hle
    cv_f := fun s => (h.cv_f s).mono hle }

namespace Good

variable (h : b.Good c)
include h

theorem pos : 0 < b.L :=
  h.geometry.geo.pos

theorem periodic (s : Side) : Periodic (b.g s) b.L :=
  h.geometry.periodic s

theorem metric : b.Reg (4*c.M) :=
  h.geometry.metric

/-- The possibly longer block law has the same periodic extension. -/
theorem tile_law {n : ℕ} (hn : 0 < n) :
    (b.tile n).law = b.law := /-impl-/
  Background.tiled_law h.setup h.pos hn

variable [c.EReady]

theorem tile {n : ℕ} (hn : 0 < n) : (b.tile n).Good c := /-impl-/ by
  refine {
    geometry := ⟨h.geometry.geo.tile hn, h.geometry.escape, h.geometry.rates⟩
    setup := h.setup.tile h.pos h.geometry.geo.horPeriodic n
    reg := h.reg.tile n
    solved := fun s => by rw [h.tile_law hn]; exact h.solved s
    time := h.time
    damp := fun s => by
      obtain ⟨u, hr, hp, hd⟩ := h.damp s
      rw [h.tile_law hn]
      exact ⟨u, hr, hp.nat_mul n, hd⟩
    inner := ?_
    outer := ?_ }
  · rw [h.tile_law hn]
    refine h.inner.tile hn h.pos fun i f => ?_
    simpa only [Int.cast_natCast, sub_zero] using (((h.piece .inner).c size_200).comm i f).symm
  · rw [h.tile_law hn]
    refine h.outer.tile hn h.pos fun i f => ?_
    simpa only [Int.cast_natCast, sub_zero] using (((h.piece .outer).e size_200).comm i f).symm

theorem tile_enhanced (he : b.Enhanced) {n : ℕ} (hn : 0 < n) :
    (b.tile n).Enhanced := /-impl-/ by
  refine ⟨he.central, ?_⟩
  rw [h.tile_law hn]
  refine he.gauge.tile hn h.pos fun i f => ?_
  simpa only [Int.cast_natCast, sub_zero] using (((h.piece .inner).x size_200).comm i f).symm

theorem inner_C : ∀ x ∈ tube 1,
    (b.law .inner).C (b.g .inner) x = 0 := /-impl-/
  fun x hx => (h.inside x hx).1

/-- Vanishing of gauge constraint up to and including the future horizon. -/
theorem C (s : Side) {x : X 4} (hx : x ∈ tube 1)
    (hpre : s = .outer → 0 ≤ gap (b.H .outer) x) :
    (b.law s).C (b.g s) x = 0 := /-impl-/
  (h.pre s hx hpre).1

/-- Physical vacuum up to and including the future horizon. -/
theorem vacuum (s : Side) {x : X 4} (hx : x ∈ tube 1)
    (hpre : s = .outer → 0 ≤ gap (b.H .outer) x) :
    ric (phys ell b.G s) x = 0 := /-impl-/
  (h.pre s hx hpre).2

/-- Interior vacuum also *before* geometrical acceptance, with fixed
settings and period. -/
theorem inner_early {g : TenF} (hg : Periodic g b.L)
    (hgood : ∀ x ∈ tube 1, GoodAt 50 (tensor g) x)
    (hsol : ∀ x ∈ tube 1, (b.law .inner).F g x = 0)
    (hd : Wave.Dies ((b.law .inner).cF g) 30 .out (ball 1) 0 b.L) :
    ∀ x ∈ tube 1, (b.law .inner).C g x = 0 ∧
      ric (fun y => Real.exp (2 * ell .inner y) • tensor g y) x = 0 := /-impl-/
  (h.studio_i hg hgood).inner_vacuum
    h.setup.inner (by decide) (fun _ => hsol _) hd

/-- Exterior vacuum before geometrical acceptance, in the pre region
where a reference radial certificate remains temporal. -/
theorem outer_early {k : ℕ∞} {f : X 4 → ℝ} {μ : ℝ}
    (hc : Cert k .outer (b.G .outer) Set.univ (b.H .outer) f μ)
    (hk : 1 ≤ k) (hf : Periodic f b.L) {d : ℝ} (hd : 0 ≤ d)
    {b' : Background} (hl : b'.L = b.L) (hp : b'.par = b.par)
    (hg : Cyl.Good 50 b'.G) (hper : ∀ s, Periodic (b'.G s) b'.L)
    (hsol : b'.Solved)
    (hi : ∀ x ∈ tube 1, (b'.law .inner).C (b'.g .inner) x = 0)
    (ht : ∀ x ∈ tube 1, d < f x - 0.25 → ∀ v : X 4, v 0 = 1 →
      Future (b'.G .outer x) dtCov v → fderiv ℝ f x v < 0) :
    ∀ x ∈ tube 1, d < f x - 0.25 →
      (b'.law .outer).C (b'.g .outer) x = 0 ∧ ric (phys ell b'.G .outer) x = 0 := /-impl-/
  fun x hx he => h.farther hc hk hf hd hl hp hg hper hsol hi ht x hx (.inl he)

theorem red : (b.frozen .inner).Red (b.g .inner) b.L b.v.κ c.r := /-impl-/
  h.bounds.1

theorem blue : (b.frozen .outer).Blue (b.g .outer) b.L b.v.κ c.r := /-impl-/
  h.bounds.2

end Good

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background
