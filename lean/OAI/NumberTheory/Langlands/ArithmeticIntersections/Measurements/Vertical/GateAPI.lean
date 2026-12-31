module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill

/-!
# Gate estimates: downstream interface

Component-scale laws. See §A maximum principle and §Splitting a signal.

We state only consequences of the vertical matrix estimate, not the estimate itself;
it remains internal, as does its auxiliary version damping the oscillator tails.

* `available_poly`: polynomial request on a finite family of live supplied signals.
* `supply_default`, `supply_row`, `supply_power`: starting estimates.
* `cut`: normalized both-sided price for adding a cutting oscillator.
* `center`: center supplies within a cutting oscillator.
  By interpolation with endpoint supplies this gives the two supplies on their
  respective sides.
* `shear`: translating one oscillator in a stamp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open OC Oscillator Filter

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

/-- Intercept on the affine line through both ends. -/
def cutLine (r : Port) (t : ℝ) : ℝ :=
  r.bRow + (t - r.row) * ((r.bPower - r.bRow) / (r.power - r.row))

/-- Normalized contribution of a cut. -/
def cutPrice (f : Frame s) (r : Port) : ℝ :=
  (r.hi - r.lo) * Real.log ((r.hi - r.lo) / (f.m * (r.bRow - r.bPower)))

/-- Replace variable `o` by itself plus `Z`. -/
def shearPoly (o : Var) (Z : Poly p Var) :
    Poly p Var →ₐ[QpBar p] Poly p Var :=
  MvPolynomial.bind₁ (fun a ↦ if a = o then .X o + Z else .X a)

abbrev shearPanel (o : Var) (Z : Signal p L) (G : Panel s p L) : Panel s p L :=
  { G with val := fun l i y x => shearPoly o (Z l) (G.val l i y x) }

abbrev shearStamp (o : Var) (Z : Signal p L) (T : Stamp s p N L) : Stamp s p N L :=
  ⟨T.tag, (fun l t i ↦ shearPoly o (Z l) (T.val l t i)), T.rack.map (shearPanel o Z)⟩

variable [Finite L]

structure GateStartLaws (c : LocalScene p N) (P : Probe c.D.data L) (K : Kit c.s p N L) : Prop where
  /-- Vertical matrix estimate for a single offer (arbitrary replicates compile to
  one local gate). Polynomial sequence in finitely many supplied signals,
  with coefficients allowed to use the records held there. -/
  available_poly (h : K.Good) {J : Type} [Finite J] {t : ℝ} {Z : J → Signal p L} {d : J → ℝ}
    (live : ∀ j, K.Live t (Z j))
    (supply : ∀ j, Supply c P K (0,t) (Z j) (d j))
    {Q : L → c.s.ι → Poly p J} {b : ℝ}
    (control : K.Control (0,t) Q)
    (tame : ∀ l, Tame c.s (fun i ↦ {Q l i}))
    (gauss : ∀ l, ∀ b' < b, ∀ᶠ i in c.s.U, Gauss d (Q l i) (b' * c.frame.k i)) :
    Available c P K ⟨(0,t), b, fun l i ↦ MvPolynomial.bind₁ (fun j ↦ Z j l) (Q l i)⟩

  supply_default (h : K.Good) {t : ℝ} {Z : Signal p L} {d : ℝ}
    (live : K.Live t Z) (gauss : ∀ l, Gauss K.osc.base (Z l) d) :
    Supply c P K (0,t) Z d

  supply_row (h : K.Good) {o} (ho : o ∈ K.osc.dom) :
    Supply c P K (0,(K.osc.port o).row) (K.osc.row o) (K.osc.port o).bRow

  supply_power (h : K.Good) {o} (ho : o ∈ K.osc.dom) :
    Supply c P K (0,(K.osc.port o).power) (K.osc.power o) (K.osc.port o).bPower

  /-- Uncut and unaccompanied. -/
  solo (o : Var) {r : Port} (hr : r.Good) (hlt : r.bPower < r.bRow) :
    c.frame.quote c.reader (Osc.single o r (0 : Signal p L)) .one =
      Probe.scalar (cutPrice c.frame r)

structure GateLaws (c : LocalScene p N) (P : Probe c.D.data L) (K : Kit c.s p N L)
    : Prop extends GateStartLaws c P K where
  /-- Cut a signal. -/
  cut (h : K.Good) {o} (fresh : o ∉ K.osc.dom) {r : Port} (hlt : r.bPower < r.bRow)
    {Z : Signal p L} (live : K.Live r.cut Z) (good : (K.insert o r Z).Good)
    (supply : Supply c P K (0,r.cut) Z (cutLine r r.cut)) :
    Bounded c P K (K.insert o r Z) (cutPrice c.frame r) (cutPrice c.frame r)

  center (h : K.Good) {o} (ho : o ∈ K.osc.dom)
    (supply : Supply c P K (0,(K.osc.port o).cut) (K.osc.delta o)
      (cutLine (K.osc.port o) (K.osc.port o).cut)) :
    Supply c P K (0,(K.osc.port o).cut) (K.osc.row o)
      (cutLine (K.osc.port o) (K.osc.port o).cut) ∧
    Supply c P K (0,(K.osc.port o).cut) (K.osc.power o)
      (cutLine (K.osc.port o) (K.osc.port o).cut)

  /-- Shear one fresh oscillator in a stamp. Uses the intermediate transaction
  with the `Z` transition; in applications one may harmlessly choose the level high
  enough and the default low enough at setup so `good` holds. -/
  shear (h : K.Good) {o} (fresh : o ∉ K.osc.dom)
    {r : Port} {Z : Signal p L} (good : (K.insert o r Z).Good)
    (row : K.Live r.row Z) (power : K.Live r.power Z)
    (sr : Supply c P K (0,r.row) Z r.bRow) (sp : Supply c P K (0,r.power) Z r.bPower)
    {T : Stamp c.s p N L} (legal : T.Legal (K.insert o r 0).osc)
    (legal' : (shearStamp o Z T).Legal (K.insert o r 0).osc)
    (mid : (shearStamp o Z T).Legal (K.insert o r Z).osc) :
    total c P (K.insert o r 0) (shearStamp o Z T) = total c P (K.insert o r 0) T

class GateAPI : Prop where
  law {p : ℕ} [Fact p.Prime] {N L : Type} [Nontrivial N] [Finite L]
    (c : LocalScene p N) (P : Probe c.D.data L) (K : Kit c.s p N L) : GateLaws c P K

/-- Internal split for deriving the remaining laws. -/
class GateStartAPI : Prop where
  law {p : ℕ} [Fact p.Prime] {N L : Type} [Nontrivial N] [Finite L]
    (c : LocalScene p N) (P : Probe c.D.data L) (K : Kit c.s p N L) : GateStartLaws c P K

instance [GateAPI] : GateStartAPI where
  law c P K := (GateAPI.law c P K).toGateStartLaws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
