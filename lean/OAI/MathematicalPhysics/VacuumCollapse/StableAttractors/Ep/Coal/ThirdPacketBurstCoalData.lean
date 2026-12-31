module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstLane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstShelf
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices

/-!
# Lit pulse estimates through a plot

For clipping at base and in variations (EClip, EResolver). Here we
combine a lit family, admissible messages and a directly carried CP
displacement. Use two plot parameters (also for nominal and
first-order results). See `Stage`, `Spark` for inputs played in one pulse.

`fire`: displacement from the pulse (added to the regular metric
on deep shells).
`flash`: forecast contribution to the required acceleration.
Schematic: commutator with the ramp (not counting the wave operator on
the beam) plus operator on the extra term. We therefore have exact
time localization, even though the equation on the beam (deep) is only
to high accuracy.

* `Ready` → `Burning`: regularity, localization and deep
  size of fire, deep accuracy of flash.
* `Basket` → `Supply`: assembly; variations of the forecast are
  again CP, with a rough polynomial price. (Much finer analysis of
  first variations in `Strike`.)

All functions on X4 Eulerian by default; the CP extra is specified
in comoving coordinates and deep estimates are with comoving
arguments (using the moving chart from the stage). `getSupplyKit` in `Coal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Packet ER Function Filter Topology

@[expose] section

variable [Epoch]

/-- Inputs of a pulse. -/
structure Coal where
  stage : X 2 → Stage
  msg : X 2 → CMsg
  extra : X 2 → CLight

namespace Coal

section
variable [Cur]

/-- Pulsed field. -/
def fire (s : Coal) (i : BID) (q : X 2) : CLight :=
  (s.stage q).fire (birth i) (s.msg q)
    (s.extra q ∘ (birth i).uncom ∘ (s.stage q).back)

/-- Associated flash. -/
def flash (s : Coal) (i : BID) (q : X 2) : CLight :=
  (s.stage q).flash (birth i) (s.msg q)
    (s.extra q ∘ (birth i).uncom ∘ (s.stage q).back)

/-- Nominal coal. -/
def still (i : BID) : Coal :=
  ⟨fun _ => hearth, fun _ => letter i, 0⟩

/-- No extra. -/
def cool (s : Coal) : Coal := { s with extra := 0 }

end

/-- Cap cost per plot derivative. -/
def charge (γ t : ℋ ℝ) : ℋ ℝ :=
  H.val ^ (0.003 : ℝ) * Real.exp (γ * t)

/-- Inputs through plot zero (for a fixed birth); γ for exponential weight, R for cap.
Stage lit (`Lit`), message affine with profile budgets charging at the slot for
variations (`Affixed`), extra from damped profiles. -/
structure Ready (γ R : ℋ ℝ) (i : ℋ BID) (s : ℋ Coal) : Prop where
  anchor : Ev (s.stage 0 = hearth ∧ s.msg 0 = letter i)
  lit {t : ℋ ℝ} : Ev (t ∈ (birth i).season ∪ (birth i).flight) →
    Lit s.stage 0 t R (fun _ => charge γ t)
  msg : Affixed (birth i).parcel s.msg 0 (fun _ => charge γ (birth i).slot) freight
  extra : ∃ f : ℋ (Fin 2 → CLight), Ev (∀ q, s.extra q = ∑ j, q j • f j) ∧
    ∀ j, CPAt (birth i) (Source.m rates) (fun t => Real.exp (γ * t)) (f j)

/-- Budget for burst amplitude. -/
def purse : ℋ ℝ := H.val ^ Epoch.big 45_000_000

/-- Symbol bound in the comoving chart of a pulse. -/
def cap (γ R : ℋ ℝ) (i : ℋ BID) (s : ℋ Coal)
    (f : ℋ (X 2 → CLight)) (x : ℋ (X 4)) (A : ℋ ℝ) :=
  K.g.Sym ⊤ (uncurry fun q => f q ∘ (s.stage q).lab (birth i).center) (0, x)
    (Sum.elim (fun _ => charge γ (x 0)) (X.cons R fun _ => H.val ^ 6)) A

/-- Deep location estimates. Removing the extra permits better time caps (`cool`). -/
structure Deep (γ R : ℋ ℝ) (i : ℋ BID) (s : ℋ Coal) (x : ℋ (X 4)) : Prop where
  fire : cap γ fastT i s (s.fire i) x ((birth i).d (x 0) ^ Source.m rates * purse)
  cool : Ev (s.extra = 0) →
    cap γ R i s (s.fire i) x ((birth i).d (x 0) ^ Source.m rates * purse)
  error : cap γ fastT i s (fun q => (s.stage q).L (s.fire i q) - s.flash i q) x
    ((birth i).d (x 0) ^ Source.m rates * K.val ^ (-5000 * theta))

/-- Outside this region (in x), fire and flash will vanish in a neighborhood
of (0,x) in plot × spacetime. -/
def LitUp [Cur] (i : BID) (x : X 4) : Prop :=
  x 0 ∈ (birth i).season ∧ (birth i).slot - 1 ≤ x 0 ∧
    Aisle (birth i).parcel (birth i).center (chartInv x)

/-- Tests used for the wave equation and overlap. -/
structure Burning (γ R : ℋ ℝ) (i : ℋ BID) (s : ℋ Coal) : Prop where
  season : Ev (∀ q x, s.fire i q x ≠ 0 → x 0 ∈ (birth i).season)
  slot : Ev (∀ q x, s.flash i q x ≠ 0 →
    x 0 ∈ Set.Icc ((birth i).slot - 1) (birth i).freeze)
  fire (x : ℋ (X 4)) : UCAt ⊤ (uncurry (s.fire i)) (0, x)
  flash (x : ℋ (X 4)) : UCAt ⊤ (uncurry (s.flash i)) (0, x)
  off : Ev (∀ x, ¬ LitUp i x →
    uncurry (s.fire i) =ᶠ[𝓝 (0, x)] 0 ∧ uncurry (s.flash i) =ᶠ[𝓝 (0, x)] 0)
  late : Ev (∀ q x, (birth i).freeze < x 0 →
    s.fire i q x = (s.stage q).beam (birth i).center (s.msg q) x)
  deep (x : ℋ (X 4)) :
    Ev (x 0 ∈ (birth i).season) → K.Bd 0 (X.tail x) →
    K.Bd (-0.29 * p) ((birth i).d (x 0)) → Deep γ R i s x

section
variable [Cur]

/-- Forecast flashes in Eulerian coordinates. -/
def flare (f : BID → Coal) (q : X 2) (x : X 4) : Ten ℝ :=
  fold fun i => realPair ((f i).flash i q x)

/-- Burst contributions in Eulerian coordinates. -/
def burst (f : BID → Coal) (q : X 2) (x : X 4) : Ten ℝ :=
  fold fun i => realPair ((f i).fire i q x)

/-- Eulerian plot derivative at zero. -/
def record (v : List (Fin 2)) (u : X 2 → TenF) (x : X 4) : Ten ℝ :=
  pds v (fun q => u q x) 0

end

/-- Summation-plan input. -/
def Basket (γ R : ℋ ℝ) (f : ℋ (BID → Coal)) : Prop :=
  ∀ i : ℋ BID, Born i → Ready γ R i (f i)

/-- Total estimates. The `charges` result includes mixed order; the `change`
result shows the linear displacement variation affected by the extra term
(after splice cutoff) is CP. -/
structure Supply (γ R : ℋ ℝ) (f : ℋ (BID → Coal)) : Prop where
  cool : Basket γ R (fun i => (f i).cool)
  base : Ev (flare f 0 = Ep.flare ∧
    burst f 0 = fun x => fold fun i => realPair (hearth.fire (birth i) (letter i) 0 x))
  sums : Ev (∀ q x t, |x 0 - t| ≤ 1 →
    burst f q x = ∑ i ∈ watch t, realPair ((f i).fire i q x) ∧
    flare f q x = ∑ i ∈ watch t, realPair ((f i).flash i q x))
  both (x : ℋ (X 4)) :
    UCAt ⊤ (uncurry (burst f)) (0, x) ∧ UCAt ⊤ (uncurry (flare f)) (0, x)
  charges (v : List (Fin 2)) : v.length ≤ 2 →
    CP (fun t => Real.exp (γ * t) ^ v.length * K.val ^ (100 * p))
      (record v (flare f))
  change (j : Fin 2) :
    CPDisp (fun t => Real.exp (γ * t)) (fun x => Splice.chip x •
      (record [j] (burst f) x - record [j] (burst (fun i => (f i).cool)) x))

/-- Supply of pulses, including applicability at the nominal stage. -/
structure SupplyKit : Prop where
  nominal {R : ℋ ℝ} : Ev (R ∈ Set.Icc RI RSolver) → Basket 0 R still
  burn {γ R : ℋ ℝ} {i : ℋ BID} {s : ℋ Coal} :
    Weight γ → Born i → Ready γ R i s → Burning γ R i s
  supply {γ R : ℋ ℝ} {f : ℋ (BID → Coal)} :
    Weight γ → Basket γ R f → Supply γ R f

end Coal
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
