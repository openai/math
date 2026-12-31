module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageCore

/-!
# Crossed quadratic response

The quadratic flux in the optical averaging step depends on
first-order Hamiltonians and their primitives. More precisely,
at the marker made of a pair of distinct opposite tags (`+`,`-`)
it contributes

    (1/2) mean {osc W₊, G₋}  +  (1/2) mean {osc W₋, G₊},

for one axis. For the last two axes we call the first (faster) axis
"tile" and the second axis "tone"; the tile terms then enter further
averaged over the tone axis. Here we define the combinations that
will be used in the aiming theorem; we also isolate relevant regularity
and equation hypotheses for such `W` and `G`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open OpticK (Phase)
open Set Filter

variable [Zoom]

/-- Crossed flux of one pair of tags on one axis. -/
def crossed {i : Type} [Finite i] (W G : Bool → OP i) : OH :=
  (2 : KC)⁻¹ • ∑ σ, Clock.mean (Avg.br (Clock.osc (W σ)) (G (!σ)))

abbrev Tick := Fin 1

/-- Waves of the tile and tone steps. `true` is the plus sign.
The first clock is the tone shift; second (if any) the tile shift.
All waves are the **physical** fields (not dephased; they are
evaluated with the shifts frozen). -/
structure Tremor where
  tileW : Bool → Clock (Fin 5) × Clock Tick × Phase 4 → KC
  tileG : Bool → Clock (Fin 5) × Clock Tick × Phase 4 → KC
  toneW : Bool → OP (Fin 5)
  toneG : Bool → OP (Fin 5)

def Tremor.tileFlux (T : Tremor) (θ : Clock (Fin 5)) : OH :=
  crossed (fun σ => freeze (T.tileW σ) θ) (fun σ => freeze (T.tileG σ) θ)

/-- Total flux to test. -/
def Tremor.flux (T : Tremor) : OH :=
  Clock.mean (fun t => T.tileFlux t.1 t.2) + crossed T.toneW T.toneG

/-- Equation for the generator `G` of `W`, as germs at points of `Ω`.
We ask this separately for each shift; `Q` is the nominal Hamiltonian. -/
def Solves {i : Type} [Finite i] (Ω : Avg.Port) (Q : OH) (W G : OP i) : Prop :=
  ∀ θ z, z ∈ Ω → ∀ᶠ z' in nhdsZ z,
    Avg.br (inert Q) G (θ, z') = -(Clock.osc W (θ, z'))

/-- First jet at a point up to a price threshold. -/
structure Jet (p : ℝ) (z : Phase 4) (F : OH) : Prop where
  val : Price p (F z)
  dx : Price p (OpticK.dx F z)
  dp : Price p (OpticK.dp F z)

/-- Regularity at a width, with a price lower bound. -/
structure Budget {X Y R S : Type} [Sub X] [Prices X] [Prices Y]
    [Arcs X] [Arcs Y] [Reps X R] [Reps Y S]
    (w p : ℝ) (A : Set X) (F : X → Y) : Prop where
  well : Avg.Well w A F
  price : ∀ x ∈ A, Price p (F x)

/-- Joint regularity required for the tremor.
There is no separate budget condition on `toneW`; it is the tile mean. -/
structure Tremor.Regular (w p : ℝ) (Ω : Avg.Port) (T : Tremor) : Prop where
  tileW (σ) : Budget w p (univ ×ˢ Avg.over Ω) (T.tileW σ)
  tileG (σ) : Budget w p (univ ×ˢ Avg.over Ω) (T.tileG σ)
  toneG (σ) : Budget w p (Avg.over Ω) (T.toneG σ)
  mean (σ θ z) : z ∈ Ω → T.toneW σ (θ, z) = Clock.mean (freeze (T.tileW σ) θ) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
