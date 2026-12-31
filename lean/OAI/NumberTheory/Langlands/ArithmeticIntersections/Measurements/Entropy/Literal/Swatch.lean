module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Deep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Raster colors per view

Buying uniformly, possibly with a fixed sector: equivalent criterion on views.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


open scoped ENNReal

variable {p : Nat.Primes} {L : Type} [Finite L] {s : Raster V L}

/-- Cross sample as a function of scale. -/
abbrev Sight (V : Venue) (p : Nat.Primes) := Scale → V.cross.sample p

namespace Sight

def Through (i : Sight V p) (A : Set (V.B.sample p)) :=
  ∀ᶠ σ in through, (i σ).2.1 ∈ A

abbrev view (i : Sight V p) := View.mk p i

def showTrial (i : Sight V p) (t : TrialAt V p L) : i.view.window.State L :=
  fun n => t (i (View.pattern n))

lemma tends_gap (i : Sight V p) (t : TrialAt V p L) :
    Tendsto (fun σ => (s σ p (i σ)).gap (t (i σ))) through
      (𝓝 (i.view.window.gap (i.view.screen s) (i.showTrial t))) :=
  fun _ h => View.often.mp (State.tendsto_gap _ (i.view.screen s) (i.showTrial t) h)

end Sight


variable {A : Set (V.B.sample p)}

lemma buys_iff_sight {t : TrialAt V p L} :
    Buys s A t ↔ ∀ i : Sight V p, i.Through A →
      i.view.window.Free (i.view.screen s) (i.showTrial t) := by
  constructor
  · intro h i hi
    refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense ?_)
    intro ε he
    refine le_of_tendsto (i.tends_gap t) ?_
    filter_upwards [h ε he, hi] with σ k u
    exact k _ u
  · intro h ε he
    refine View.uniform fun (i : Sight V p) => ?_
    by_cases hi : i.Through A
    · have e := lt_of_eq_of_lt (h i hi) he
      filter_upwards [(i.tends_gap t).eventually (ge_mem_nhds e)] with _ k _
      exact k
    · filter_upwards [Ultrafilter.eventually_not.mpr hi] with _ k u
      exact (k u).elim

variable {X : Type} [Finite X]

lemma buys_record_iff (v : Book V.N) (x : Code L) :
    Buys s A (record v x p) ↔
      ∀ i : Sight V p, i.Through A → i.view.Sees s v x := by
  rw [buys_iff_sight]
  refine forall₂_congr fun i _ => ?_
  exact (i.view.free_iff s (still (record v x))).symm

variable [TestAPI] [Nonempty L] {a : Apt V.N} {x : L → X} {r : Reading p X} {c : Cell Plane}

lemma buys_swatch_iff (hr : r.Valid) (hc : ¬c.IsCentral) (d) :
    Buys s A (swatch a x r c d) ↔
      ∀ i : Sight V p, i.Through A →
        (i.view.spectrum s).Accepts a 0 x r (ink c d) := by
  rw [buys_iff_sight]
  refine forall₂_congr fun i _ => ?_
  exact i.view.window.free_test_iff hr (depth_ink c d)
    (fun hx => i.view.window.affordable_of_integrable hx (integrable_ink hc d).pos_part)

/-- Infinite saturated profile: exact view criterion. -/
lemma saturated_iff_sight (hr : r.Valid) (hc : ¬c.IsCentral)
    (hx : ∀ i : Sight V p, i.Through A → i.view.Home s (info x)) :
    Saturated s A a x r c ↔
      ∀ i : Sight V p, i.Through A → ∀ q ∈ c, (i.view.spectrum s).profile a 0 x r q = ∞ := by
  simp only [Saturated,buys_swatch_iff hr hc]
  rw [forall_comm]
  refine forall_congr' fun i => ?_
  rw [forall_comm]
  exact forall_congr' fun h => accepts_ink_iff _ (hx i h).held hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
