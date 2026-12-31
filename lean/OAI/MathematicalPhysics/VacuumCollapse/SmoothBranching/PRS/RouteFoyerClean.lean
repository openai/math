module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Links

/-!
# Station test for local swaps

On paths of periodic vacuum metrics we'll retain properties allowing
the core swaps of the independence construction (cf. PRS VI.C).
`Clean` packages both the lens-side requirements and those of the
local solver, allowing even multiplication of the period.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

open Cyl PRS.Cone
open scoped Topology unitInterval

structure Clean (m p : ℕ) (g : Fabric) : Prop where
  pos : 0 < p
  echo : Echo p g
  good (q : ℕ) : 0 < q → p ∣ q → VacGood m m q g
  sound : Rect.Sound m g X

variable {m n p q : ℕ} {g h i : Fabric}

theorem Clean.station (hg : Clean m p g) : VacGood m m p g :=
  hg.good p hg.pos (dvd_refl _)

theorem Clean.mem (hg : Clean m p g) : (cdGauge m).mem g :=
  hg.station.mem

theorem Clean.cd (hg : Clean m p g) : IsCd m g :=
  hg.station.cd

theorem Clean.mono (hg : Clean m p g) (hn : n ≤ m) : Clean n p g where
  pos := hg.pos
  echo := hg.echo
  good q hq hd := (hg.good q hq hd).mono hn hn
  sound := { hg.sound with
    cd := fun x hx => (hg.sound.cd x hx).of_le (by exact_mod_cast hn) }

theorem Clean.of_dvd (hg : Clean m p g) (hq : 0 < q) (hd : p ∣ q) : Clean m q g :=
  ⟨hq, (hg.good q hq hd).echo, fun _ hp h => hg.good _ hp (hd.trans h), hg.sound⟩

/-- A path of such stations. -/
def RootPath (m p : ℕ) (g h : Fabric) : Prop :=
  ∃ W : I → Fabric, W 0 = g ∧ W 1 = h ∧ (∀ t, Clean m p (W t)) ∧
    ∀ t, (cdGauge m).Tendsto W (𝓝 t) (W t)

namespace RootPath

private theorem iff_links : RootPath m p g h ↔ (cdGauge m).Links (Clean m p) g h := by
  constructor
  · rintro ⟨W, x, y, hw, c⟩
    exact ⟨W, x, y, hw, fun t => (hw t).mem, c⟩
  · rintro ⟨W, x, y, hw, -, c⟩
    exact ⟨W, x, y, hw, c⟩

theorem left (e : RootPath m p g h) : Clean m p g := (iff_links.mp e).left

theorem right (e : RootPath m p g h) : Clean m p h := (iff_links.mp e).right

theorem refl (hg : Clean m p g) : RootPath m p g g :=
  iff_links.mpr (.refl (cdGauge_valid _) hg.mem hg)

theorem symm (e : RootPath m p g h) : RootPath m p h g :=
  iff_links.mpr (iff_links.mp e).symm

theorem trans (e : RootPath m p g h) (f : RootPath m p h i) : RootPath m p g i :=
  iff_links.mpr ((iff_links.mp e).trans (cdGauge_valid _) (iff_links.mp f))

theorem of_dvd (e : RootPath m p g h) (hq : 0 < q) (hd : p ∣ q) : RootPath m q g h :=
  iff_links.mpr ((iff_links.mp e).mono (fun _ hx => hx.of_dvd hq hd))

theorem mono (e : RootPath m p g h) (hn : n ≤ m) : RootPath n p g h := by
  obtain ⟨W, x, y, hw, c⟩ := e
  exact ⟨W, x, y, fun t => (hw t).mono hn, fun t _ h => (c t _ h).mono fun _ g => CdBall.lower g hn⟩

end RootPath

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
