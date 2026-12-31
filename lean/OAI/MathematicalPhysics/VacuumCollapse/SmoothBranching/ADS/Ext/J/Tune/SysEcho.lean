module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysMint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.SysHalves

/-!
# The echo of a probe digit

ADS jbelt + janchor. At one layer of the tuning iteration,
activating probes with selected digits costs something in the
equations too. Here we pose the **linear correction problem**.

Given a current residual, add the pure probe contributions; make
a linear correction for this sum. We care not only about controlling
the equations, but also about the *echo* -- the resulting reading on
tests. It should match the measured probe signals.

For prices of more general terms under activation, and the combined
contract, see the ignition interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Soft Pod
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

/-! ## Prices for activation -/

section

variable (a : Album) (s : Stage)

/-- Actual signed amplitudes (bounds needed for Echo). -/
structure Polar (A : a.Wave → K) : Prop where
  lifts : Lifts A
  price (i) : ExactPrice 0 (A i / a.amp i)
  tanner (i) : a.team i = .tanner →
    Price (0.09 * s.pole .tanPort) (A i / a.amp i - 1)

/-- Required wages. -/
structure Fuel (r : Row a.toBook) : Prop where
  strike (x i) : Price 0 (r.strike x i / a.amp x.2)
  bonus (x i) : i ≠ 0 →
    Price (100 * s.fy s.b') (r.strike x i / a.amp x.2)
  pace : Price (0.9 * s.rCost) r.pace
  reset : Price (0.9 * s.rCost) r.reset
  thru : Price (0.9 * s.rCost) r.thru
  needle : Price (0.9 * s.rCost) r.needle

end

section

variable {σ : Type} [Finite σ]

/-- A mask for contributions newly activated at layer j. -/
structure Flash (b : Book) (cap j : ℕ) (f : Degree σ → Ink b.Wave → KC) : Prop where
  cellwise : Cellwise b cap f
  price (d m) : d.size ≤ cap → m.card ≤ cap → Price 0 (f d m)
  layer (d m) : d.size ≤ cap → m.card ≤ cap → f d m ≠ 0 →
    ∃ p, b.layer p = j ∧ b.narrator m (.inr p) ≠ 0

end

/-! ## Tested response -/

section
variable (S : Seats) (s : Stage) (G : Rest) (A : S.Wave → K)

def tonePower (v : Ribbon) (i : S.Wave) : KC :=
  S.response s G v i +
    (S.swapRate s G i * A (S.bond i) ^ 2) • S.reaction s G v i

def toneLock (v : Ribbon) (h : S.Lock) : KC :=
  let u := S.instrument s G
  (u.t h v - u.t h (revR v)) / u.j h

/-- Predicted tested response, for slow beats. -/
def D (ξ : Slice S.toBook) (v : Ribbon) : KC :=
  (∫ᶻ i, ξ (.E i) * tonePower S s G A v i ∂tabZ S.Wave) +
  (∫ᶻ h, ξ (.L h) * toneLock S s G v h ∂tabZ S.Lock)

end

/-! ## Echo problem -/

variable (S : Seats) (s : Stage) (G : Rest)

/-- A bill for the pure activations at a layer.
The flash-mask can be given just by properties; on a pure probe it
implements the phase assigned by `d`. -/
def Pulse (A : S.Wave → K) (j : ℕ) (d : S.Probe → Fin 4) (P : Bill S.toBook) : Prop :=
  ∃ r w, r.Valid s w ∧ Fuel S.toAlbum s r ∧
    (∀ a i, r.strike a i = if i = 0 then (A a.2 : KC) else 0) ∧
    ∃ cap, s.m.v 241 ≤ cap ∧ cap ≤ s.shelves ∧
      ∃ f, P = ((S.scene s G).brew r).tally cap f ∧
        Flash S.toBook cap j f ∧
        (∀ e m, e.size ≤ cap → m.card ≤ cap → f e m ≠ 0 → e.size = s.probeLen j) ∧
        (∀ p u, S.layer p = j →
          f (waves S.toBook (S.path p u)) (S.path p u) =
            if u = 1 then KC.I ^ (d p).val else conj (KC.I ^ (d p).val))

variable [Det.Temper]

/-- Linear correction and echo at every layer. -/
def Echo (k : S.Net) : Prop :=
  ∀ {A}, Polar S.toAlbum s A →
    ∀ {j d P}, j ≤ s.finale → Lifts d → Pulse S s G A j d P → Bill.Real s P →
      ∀ {R}, ValidY s k (s.width (j+1)) R →
        BallY s (s.digit j + s.ny (s.v 230.482)) R →
        ∃ x, ValidX s (s.width (j+1)) x ∧
          BallX s (s.digit j - s.ny (s.v 230.4801)) x ∧
          BallY s (s.digit j + s.ny (s.v 230.483))
            (R + Lop (S.swapRate s G) k x + rows s k A P) ∧
          (∀ i v, i.Up → Panel s G i v →
            Price (s.digit j + s.ny (s.v 230.481))
              (D S s G A (x i) v + S.tested s G i (P.jump i) (P.pay i) v -
                S.payoff s G k j d i v))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune
