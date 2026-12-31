module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

/-!
# Very high frequency conclusions on the working cylinder

The a priori conclusions `Preserves`, `Reconstructs` used in EUltra and Outer,
respectively. See InstalledAPI for theorems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Slab
open Ep (K work)

variable [Epoch] {ι : Type} [Fintype ι]

/-- A test on a (possibly external) past prefix of work 20 with a
nondecreasing weight. -/
def Prefix (d : View K (X 4)) : Prop :=
  ∀ z : ℋ (X 4), d.has z →
    Ev (z ∈ work 20 ∧ 0 < d.w z) ∧
    ∀ y : ℋ (X 4), Ev (y ∈ work 20) → Ev (y 0 ≤ z 0) →
      d.has y ∧ Ev (d.w y ≤ d.w z)

theorem prefix_work : Prefix (View.of K (work 20)) := by
  intro _ hz
  exact ⟨hz.and (Ev.all zero_lt_one), fun _ hy _ => ⟨hy, Ev.all le_rfl⟩⟩

theorem Prefix.growth {d : View K (X 4)} (h : Prefix d)
    {γ : ℋ ℝ} (hγ : Ev (0 ≤ γ)) : Prefix (d.growth γ) := by
  intro z hz
  refine ⟨((h z hz).1.mono ?_), fun y hy ht => ⟨((h z hz).2 y hy ht).1, ?_⟩⟩
  · exact fun {_} p => ⟨p.1, Real.exp_pos _⟩
  · evt [hγ, ht]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hγ)

theorem Prefix.through {d : View K (X 4)} (h : Prefix d) (t : ℋ ℝ) :
    Prefix (d.restrict fun z => Ev (z 0 ≤ t)) := by
  intro z hz
  refine ⟨(h z hz.1).1, fun y hy ht => ?_⟩
  obtain ⟨hy', hw⟩ := (h z hz.1).2 y hy ht
  refine ⟨⟨hy', ?_⟩, hw⟩
  evt [ht, hz.2] with h1 h2
  exact h1.trans h2

/-- Cap preservation for an operator, down to exponent c. -/
def Preserves {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (L : ℋ ((X 4 → E) → X 4 → E)) : Prop :=
  ∀ {d : View K (X 4)}, Prefix d →
    ∀ {x y : ℝ} {u : ℋ (X 4 → E)},
      c ≤ x → d.Cap y u → d.Cap x (L u) → d.Cap x u

section Far

/-- Frequency exponent allowance in Outer. -/
def cap := Epoch.big 500000

/-- All space, past prefix through time t. -/
def untilTime (t : ℋ ℝ) : View K (X 4) :=
  View.of K {z | z 0 ≤ t}

/-- With a narrow collar on work 20. -/
def onCollar (t : ℋ ℝ) : View K (X 4) :=
  View.of K {z | z ∈ work (20 + K.val ^ (-0.0005 : ℝ)) ∧ z 0 ≤ t}

/-- Rule II for Outer, including spacetime solution representative
through the needed collar. x is a sufficiently large exponent,
n a sufficiently high fixed level, d the perturbation threshold.
`G` is the smooth reference medium, `P` a negligible principal-part
perturbation controlled to finite orders. `u` solves the perturbed
equation inside with source `f` plus negligible `g`. The representative
`v` solves the reference equation through a collar in powers,
and the discrepancy of slice data inside has negligible Y-norm extension
at full level. -/
def Reconstructs (G : ℋ (Medium ι)) (n d : ℕ) (x : ℝ) : Prop :=
  ∀ {t : ℋ ℝ} {P : ℋ (Medium ι)} {u f g : ℋ (St (ι → ℝ))},
    (∀ A, Admissible K n d A G (Set.Iic t) P) →
    Ev (∀ z ∈ work 20, z 0 ≤ t → op P u z = f z + g z) →
    (∀ r : ℋ ℝ, Ev (r ≤ t) → K.Modt (Y n (data r u))) →
    (untilTime t).Cap x f →
    (∀ r : ℋ ℝ, Ev (r ≤ t) → K.Negl (H (n-1) (slice r g))) →
    ∃ v : ℋ (St (ι → ℝ)),
      (untilTime t).Cap x v ∧
      (onCollar t).Null (fun z => op G v z - f z) ∧
      ∀ r : ℋ ℝ, Ev (r ≤ t) →
        ∃ p : ℋ (Data (ι → ℝ)), K.Negl (Y n p) ∧
          Ev (∀ y, X.cons r y ∈ work 20 →
            atPt y (data r u - data r v) = atPt y p)

end Far

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
