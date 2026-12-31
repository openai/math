module

public import OAI.NumberTheory.Langlands.Kindled
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge
import OAI.NumberTheory.Langlands.Earnings
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lights.BasisLight

/-!
# Light supplies a promoted ribbon arc and twilight accreditation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lights

open _root_.Filter LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
  {c f : Face} {Y : Col → g.clock.Color} {j : ℕ}

theorem autumn (light : Service.Lights (g := g) p c f Y)
    (r : Sash g l floor) {k} (hk : 0 ≤ k) (hj : c.slots = {j}) :
    let t := g.plainLag l k Y
    t.Fits f ∧ r.Prom t j c ∧
      (l.twilight floor).Kindled (t.venue.quake j) ∧
      Function.Surjective (g.arcDial l c (t.sched.paint c)).width := by
  obtain ⟨M,hM⟩ := light.arcbasis l
  have center : pure Y ≤ Service.nearLights (g := g) f Y :=
    map_le_iff_le_comap.mp (by rw [map_pure]; exact pure_le_nhds _)
  obtain ⟨val,basis⟩ := (eventually_pure.mp (hM.filter_mono center)) k
  have kind := g.plainLag_kindled l floor hk Y j
  exact ⟨g.fits_plainLag l k light.range, ⟨r.holds_late rfl hj kind.fits,val⟩,kind,basis.surjective⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lights
