module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstLit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeVirtual
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonMatchEnvelope

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition

-- internal

/-!
# Lit-estimate interfaces

* `Kiln` (geometry of a lit stage); see Heat.
* `Blaze` (beam sent through a lit stage); see Blaze.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

noncomputable section

open Wedge ER Cyl Filter Topology Function

/-! ## Geometry -/

@[expose] public section
open Ep (H K cfg rates hearth)
open scoped Accelerate FastAdditive
variable [Epoch]

namespace Stage

variable (s : Stage)

def conductor : Source.Conductor cfg := ⟨s.fr, s.g, rates, s.slots, s.amp⟩

def geom : GField := pullMetric s.chart (tensor s.g)

def input := s.fr.input s.g

def aligned := s.conductor.aligned

def pole (t : ℝ) := s.aligned (X.cons t focus)

/-- Comoving at c → Eulerian. -/
def lab (c : ℝ) := s.chart ∘ com focus rates c

def labInv (c : ℝ) := uncom focus rates c ∘ s.back

/-- Exact identity between Eulerian and aligned operators. -/
def Connects (y : X 4) : Prop :=
  ∀ u : TenF, CAt 2 u (s.chart y) →
    s.fr.linF s.g u (s.chart y) =
      pds [0, 0] (u ∘ s.chart) y - (s.aligned y).acc (u ∘ s.chart) y

end Stage

/-- Reserve for right jets charged at unit cost. -/
def chips := Ep.root / 4

/-- Chart bounds (at a point with bounded spatial part).
The drift estimate deliberately omits zeroth order: time coordinate may be unbounded. -/
structure Shines {n} (f : ℋ (X n → X 4 → X 4))
    (p : ℋ (X n)) (x : ℋ (X 4)) (pc : ℋ (X n)) (R : ℋ ℝ) : Prop where
  space : ordinary.Dom (X.tail (f p x)) 1
  drift : K.g.Drift ⊤ (uncurry f) (p, x) (Sum.elim pc (fun _ => R)) R⁻¹
  jac : Supplied K.g chips (fun q => StableAttractors.jac (f q)) p x pc R ⊤

section
variable {n} (s : ℋ (X n → Stage)) (p : ℋ (X n))
    (t R : ℋ ℝ) (pc : ℋ (X n))

/-- Scene backdrop, near the axis (x aligned). -/
structure WarmSpot (x : ℋ (X 4)) : Prop where
  g : Supplied K.g chips (fun q => (s q).g) p ((s p).chart x) pc R ⊤
  data : Supplied K.g chips (fun q => (s q).fr.data) p ((s p).chart x) pc R ⊤
  safe : ordinary.Safe {j | Temporal (unpack j.g)} ((s p).input ((s p).chart x))
  input : K.g.Sym ⊤ (uncurry fun q => (s q).input)
    (p, (s p).chart x) (Sum.elim pc (fun _ => R)) 1
  wave : K.g.Sym ⊤ (uncurry fun q => (s q).aligned)
    (p, x) (Sum.elim pc (fun _ => R)) 1
  connects : Ev (∀ᶠ z in 𝓝 (p, x), (s z.1).Connects z.2)

/-- Consequences at a lit time. -/
structure Hot : Prop where
  safe : ordinary.Safe {z | Source.Slots.Valid z} ((s p).slots t)
  slots : Supplied K.g chips (fun q => (s q).slots) p t pc R ⊤
  amp : K.g.Sym ⊤ (uncurry fun q => (s q).amp)
    (p, t) (Sum.elim pc (fun _ => R)) 1
  axis : K.g.Sym ⊤ (uncurry fun q => (s q).axis)
    (p, t) (Sum.elim pc (fun _ => R)) 1
  plays : Ev (∀ᶠ z in 𝓝 (p, t), (s z.1).conductor.Plays z.2)
  spot {x : ℋ (X 4)} : Ev (x 0 = t) → Wick (X.tail x) → WarmSpot s p R pc x
  chart {x : ℋ (X 4)} : Ev (x 0 = t) →
    UCAt ⊤ (uncurry fun q => (s q).chart) (p, x)
  back {x : ℋ (X 4)} : Ev (x 0 = t) →
    UCAt ⊤ (uncurry fun q => (s q).back) (p, x)
  shines {x : ℋ (X 4)} : Ev (x 0 = t) → ordinary.Dom (X.tail x) 1 →
    Shines (fun q => (s q).chart) p x pc R ∧
      Shines (fun q => (s q).back) p x pc R

/-- Carrier shell. For the operator comparisons only, we ask for a
coarser cap `H ≥ R`. -/
def braise (c : ℋ ℝ) (x : ℋ (X 4)) : Shell n where
  G := K.g
  k := ⊤
  c := cfg
  b := rates
  τc := c
  p := p
  x := x
  pc := H.val • pc
  R := H.val
  cap := fun _ => H.val

/-- Through comoving variables at cold depth. -/
structure Braised (c : ℋ ℝ) (x : ℋ (X 4)) : Prop where
  ok : (braise p pc c x).Ok
  wave : (braise p pc c x).WaveInput
    (fun q => (s q).geom) (fun q => (s q).geom)
    (fun q => (s q).aligned) (fun q => (s q).pole)
  jacInv : K.g.Sym ⊤ (uncurry fun q => jac ((s q).labInv c) ∘ (s q).lab c)
    (p, x) (Sum.elim pc (fun _ => R)) (depth rates c (x 0))⁻¹
  drift : K.g.Drift ⊤ (uncurry fun q => (s q).lab c)
    (p, x) (Sum.elim pc (fun _ => R)) R⁻¹
  near : Wick (X.tail (braise p pc c x).y)
  driftInv : K.g.Drift ⊤ (uncurry fun q => (s q).labInv c)
    (p, (s p).lab c x) (Sum.elim pc (fun _ => R)) ((depth rates c (x 0))⁻¹ * R⁻¹)
  metric_axis :
    let T := braise p pc c x
    T.FieldSym (fun q z => (s q).g ((s q).lab c z) - (s q).axis (z 0)) (1 * T.d ^ αs T.b 0)

end

open Ep (Spool Draft RI RSolver virtualLength tuned uDraftOn uPartOn)

/-- Geometry under the lit hypothesis; lighting at hearth
and in virtual simulation. -/
structure Kiln : Prop where
  hearth_lit {n} (p : ℋ (X n)) (t : ℋ ℝ) (R : ℋ ℝ) (pc : ℋ (X n)) :
    Ev (R ∈ Set.Icc RI RSolver) →
    Lit (fun _ => hearth) p t R pc
  hot {n} {s : ℋ (X n → Stage)} {p : ℋ (X n)} {t R : ℋ ℝ} {pc : ℋ (X n)} :
    Lit s p t R pc → Hot s p t R pc
  braised {n} {s : ℋ (X n → Stage)} {p : ℋ (X n)} {R : ℋ ℝ} {pc : ℋ (X n)}
      {c : ℋ ℝ} {x : ℋ (X 4)} :
    Lit s p (x 0) R pc → K.Bd 0 (X.tail x) → ¬ K.Lo 0 (depth rates c (x 0)) →
    Braised s p R pc c x
  virtual {S : Spool} {n} {p : ℋ (X n)} {pc : ℋ (ℝ → X n)}
      {s : ℋ (X n → Stage)} {t : ℋ ℝ}
      {x : ℋ (X n → Draft)} {B : ℋ (X n → TenF)}
      {start : ℋ ℝ} {b : ℋ (X n → TenF)} :
    S.Ok → Ev (S.R ∈ Set.Icc RI RSolver) → S.Plot pc p x B →
    S.Nudge pc p start b (fun q => (s q).fr) →
    Ev (t ≤ start + virtualLength) →
    Ev (x p = uDraftOn tuned ∧ B p = uPartOn tuned) →
    Ev (∀ q, (s q).g = (x q).virtualLab (B q) (b q) ∧
      (s q).slots = (x q).virtual (B q) start (b q) (s q).fr) →
    Ev ((s p).amp = 1) →
    Ev (∀ᶠ z in 𝓝 (p, t), (s z.1).Glow z.2) →
    K.g.Sym ⊤ (uncurry fun q => (s q).amp - 1) (p, t)
      (Sum.elim (pc t) (fun _ => S.R)) faint →
    Lit s p t S.R (pc t)

end

/-! ## Beams -/

open Ep (H K cfg rates α)

@[expose] public section
variable [Epoch]

/-- Profile speed; 1 except on ribbons. -/
def Parcel.speed [Cur] (P : Parcel) : ℝ := if P.ribbon then H.val ^ 6 else 1

/-- Pulse cap: speed or larger. -/
def Parcel.cost [Cur] (P : Parcel) (R : ℝ) : ℝ := max R P.speed

/-- Tax for finite word differentiation. -/
def Parcel.tax [Cur] (P : Parcel) : ℝ := if P.ribbon then H.val ^ Epoch.big 44_500_000 else 1

namespace Stage

variable (s : Stage)

/-- Leading coefficient (real), giving a root metric perturbation
including spin from the reference time and scale amplitude. -/
def tip (c t : ℝ) (a : X 2) : Ten ℝ :=
  s.amp t • ∑ j, Source.rot (2 * rates.ω * (t - c)) a j •
    Source.column (s.axis t) (s.slots t) (Source.root cfg) j

/-- On both parts of complex data. -/
def tipC (c t : ℝ) (a : Fin 2 → ℂ) : Ten ℂ :=
  fun j => ⟨s.tip c t (fun i => (a i).re) j, s.tip c t (fun i => (a i).im) j⟩

/-- Leading term normalized in comoving variables. -/
def leading (c : ℝ) (M : CMsg) (x : X 4) : Ten ℂ :=
  s.tipC c (x 0) (pds (List.replicate cfg.moments (0 : Fin 3)) M (X.tail x))

end Stage

/-- Message on an affine plot based at p. -/
def Affixed {n} (P : ℋ Parcel) (M : ℋ (X n → CMsg)) (p pc : ℋ (X n))
    (a : ℋ ℝ) : Prop :=
  Ep.Stitch.Put P (M p) a ∧ ∃ f : ℋ (Fin n → CMsg),
    Ev (∀ q, M q = M p + ∑ i, (q i - p i) • f i) ∧
      ∀ i, Ep.Stitch.Put P (f i) (pc i * a)

/-- Cut region of the beam in aligned coordinates. -/
def Aisle [Cur] (P : Parcel) (c : ℝ) (y : X 4) : Prop :=
  ‖X.tail y - focus‖ ≤ 1 ∧ X.tail (uncom focus rates c y) ∈ P.cage

section
variable {n} (s : ℋ (X n → Stage)) (p : ℋ (X n))
    (R : ℋ ℝ) (pc : ℋ (X n)) (P : ℋ Parcel)
    (M : ℋ (X n → CMsg)) (a : ℋ ℝ)
    (c : ℋ ℝ) (x : ℋ (X 4))

/-- At bounded comoving location, d gauge bounded. -/
structure Blazing : Prop where
  size : K.g.Sym ⊤ (uncurry fun q => (s q).beam c (M q) ∘ (s q).lab c)
    (p, x) (Sum.elim pc (X.cons R fun _ => P.cost R))
    (depth rates c (x 0) ^ Source.m rates * P.tax * a)
  lead : ¬ K.Lo 0 (depth rates c (x 0)) →
    K.g.Sym ⊤ (fun z : X n × X 4 =>
        (depth rates c (z.2 0) ^ Source.m rates)⁻¹ •
          (s z.1).beam c (M z.1) ((s z.1).lab c z.2) - (s z.1).leading c (M z.1) z.2)
      (p, x) (Sum.elim pc (X.cons R fun _ => P.cost R))
      (depth rates c (x 0) ^ (0.3 * α) * P.tax * a)
  quiet : ¬ K.Lo 0 (depth rates c (x 0)) →
    K.g.Sym ⊤ (uncurry fun q => (s q).L ((s q).beam c (M q)) ∘ (s q).lab c)
      (p, x) (Sum.elim pc (fun _ => P.cost R))
      (depth rates c (x 0) ^ (Source.m rates + α * cfg.D / 20) *
        P.tax * H.val ^ (1e-9 : ℝ) * a)

end

/-- Beam estimates. Localization and regularity; estimates at lit
times (`Blazing`): size, leading term and quiet operation. -/
structure Blaze : Prop where
  loc {n} {P : ℋ Parcel} {M : ℋ (X n → CMsg)} {p pc : ℋ (X n)} {a : ℋ ℝ} :
    Affixed P M p pc a →
    Ev (∀ (s : Stage) (q : X n) (c : ℝ) (y : X 4),
      s.beam c (M q) y ≠ 0 → Aisle P c (s.back y))
  uc {n} {P : ℋ Parcel} {M : ℋ (X n → CMsg)} {p pc : ℋ (X n)} {a R : ℋ ℝ}
      {s : ℋ (X n → Stage)} {y : ℋ (X 4)} :
    Shape P → Affixed P M p pc a → Lit s p (y 0) R pc →
    ∀ c : ℋ ℝ, UCAt ⊤ (uncurry fun q => (s q).beam c (M q)) (p, y)
  off {n} {P : ℋ Parcel} {M : ℋ (X n → CMsg)} {p pc : ℋ (X n)} {a R : ℋ ℝ}
      {s : ℋ (X n → Stage)} {c : ℋ ℝ} {y : ℋ (X 4)} :
    Affixed P M p pc a → Lit s p (y 0) R pc → Ev (¬ Aisle P c ((s p).back y)) →
    Ev ((uncurry fun q => (s q).beam c (M q)) =ᶠ[𝓝 (p, y)] 0)
  blazing {n} {P : ℋ Parcel} {M : ℋ (X n → CMsg)} {p pc : ℋ (X n)} {a R : ℋ ℝ}
      {s : ℋ (X n → Stage)} {c : ℋ ℝ} {x : ℋ (X 4)} :
    Shape P → Affixed P M p pc a → Lit s p (x 0) R pc →
    K.Bd 0 (depth rates c (x 0)) → K.Bd 0 (X.tail x) →
    Blazing s p R pc P M a c x

end

/-- The operator on twice the real part. -/
public theorem Stage.pair_L [Epoch] (s : Stage) (u : CLight) (y : X 4) :
    realPair (s.L u y) = s.fr.linF s.g (realPair ∘ u) y := /-impl-/ by
  exact (congrFun (s.fr.linF_smul s.g 2 (fun x i => (u x i).re)) y).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
