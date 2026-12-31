module

public import OAI.NumberTheory.Langlands.Earnings
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology
import OAI.NumberTheory.Langlands.Kindled
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lights.BasisLight

/-!
# Lodging under lights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open LatticeModifications FieldSetup Wall Supply Rush Lander Author Emission

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

namespace Sash

open AG _root_.Filter

variable [Serre.Available.{0}]
    [BM (Space (l.roster Unit).k)] [WTProgram (l.roster Unit)]
    [WTBasicAPI (l.roster Unit)] [WTUniformAPI (l.roster Unit)]

variable {r : Sash g l floor} {k : Census} {o : x.Slot H}

theorem Hired.light_coupon
    (rdy : r.Hired k) (v : o.Serves (k.emblem l)) (z : g.HolderClass l) (n : Seal.Mode)
    {A B X} (lgt : Service.Lights (g := g) p A B X) :
    ∃ M, ∀ᶠ Y in Service.nearLights (g := g) B X,
      ∀ ⦃y⦄ ⦃t : Terrain l y⦄ ⦃j⦄ ⦃f : Face⦄,
      r.Holds t j A → t.sched.paint A = (g.plainLag l 0 Y).sched.paint A →
      A ⊆ f → t.Fits f → ∀ w, 1 ≤ w →
      (r.honor z n o).Coupon (g.clock.totalDim / 2) M A f t w := by
  obtain ⟨M,hM⟩ := lgt.arcbasis l
  obtain ⟨C,-,hC⟩ := rdy.coupon v z n A (Dial.principalBound (g.arcForm l) M)
  refine ⟨C, ?_⟩
  filter_upwards [hM] with Y hy
  intro y t j f holds paint le fit w hw
  refine hC hw le fit ⟨holds, ?_⟩ (Dial.rich ?_)
  · rw [paint]
    exact (hy 0).1
  · rw [paint]
    exact (hy 0).2

/-- The honored bearer clears lag lodging rate. Stated in the normal
form of LagLodge, so this applies directly in a service built on the
same plate's film. Uniform in width and lag (at least one and
nonnegative respectively). -/
theorem Hired.lagLodge
    (rdy : r.Hired k) (v : o.Serves (k.emblem l)) (z : g.HolderClass l) (n : Seal.Mode) :
    ∀ {A B X}, Service.Lights (g := g) p A B X →
      ∃ M, ∀ᶠ Y in Service.nearLights (g := g) B X, ∀ t w, 0 ≤ t → 1 ≤ w →
        (r.honor z n o).Coupon (g.clock.totalDim / 2) M A B (g.plainLag l t Y) w := by
  intro A B X lgt
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp lgt.slots
  obtain ⟨M,hM⟩ := rdy.light_coupon v z n lgt
  refine ⟨M, ?_⟩
  have hB : Tendsto (fun Y a => Y a.val) (Service.nearLights (g := g) B X)
      (nhds fun a : B => X a) := tendsto_comap
  have range : ∀ᶠ Y in Service.nearLights (g := g) B X, ∀ a : B,
      g.d.Range g.clock (Real.log p) (Y a) :=
    eventually_all.mpr fun a => (tendsto_pi_nhds.mp hB a).eventually (lgt.range a a.2).eventually
  filter_upwards [hM, range] with Y hy hr
  intro t w ht hw
  have late := (g.plainLag_kindled l floor ht Y j).fits
  exact hy (r.holds_late rfl hj late) rfl lgt.sub
    (g.fits_plainLag l t fun a ha => hr ⟨a,ha⟩) w hw

end Sash
end OAI.NumberTheory.Langlands.ArithmeticShtukas
