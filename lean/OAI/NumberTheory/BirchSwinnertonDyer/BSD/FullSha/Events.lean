module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ShiftDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Two-sided events

Local horizontal tests for the terminal deficit argument.
Independent of tape and of scores.

Either side of the schedule can be used to bound the increase in
payoff between two eligible cuts. Equal total cost gives the same rank
correction on both sides. See the proof in
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/FullSha/Terminal/Deficit/API.lean`.

`Events` is a schedule of two-sided tests at pairwise coprime depths,
with equal cost on each side.
`Gate.target` applies a gate to the cylinder of a spectator cut.
`Comm` is the test relation on a spectator cut. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.FullSha.Terminal

variable {A : Arith.{u}}

/-- A schedule of weighted local tests at horizontal places.
The two sides have equal cost, positive. Individual depths may be zero. -/
structure Events (A : Arith.{u}) (ι : Type) [Fintype ι] where
  /-- Side. -/
  side : ι → Bool
  /-- Local depth. -/
  depth : ι → Depth A
  /-- Cost on each side. -/
  θ : ℝ
  θ_pos : 0 < θ
  coprm : Pairwise fun i j => (depth i).Coprm (depth j)
  sum_side (b : Bool) : ∑ i with side i = b, (depth i).cost = θ

namespace Events
variable {ι : Type} [Fintype ι] (e : Events A ι)

theorem coprm_on (s : Set ι) :
    s.Pairwise (fun i j => (e.depth i).Coprm (e.depth j)) :=
  fun _ _ _ _ h => e.coprm h

theorem sum_split {R : Type*} [AddCommMonoid R] (f : ι → R) :
    ∑ i, f i =
      ∑ i with e.side i = false, f i + ∑ i with e.side i = true, f i := by
  symm
  simpa only [Bool.not_eq_false] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => e.side i = false) f

theorem sum_cost : ∑ i, (e.depth i).cost = 2 * e.θ := by
  rw [e.sum_split, e.sum_side, e.sum_side, two_mul]

theorem sum_cost_mul (f : Bool → ℝ) :
    ∑ i, (e.depth i).cost * f (e.side i) = e.θ * (f false + f true) := by
  have h (b : Bool) :
      ∑ i with e.side i = b, (e.depth i).cost * f (e.side i) = e.θ * f b := by
    nth_rw 1 [← e.sum_side b]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [e.sum_split, h, h, mul_add]

end Events
end BSD.FullSha.Terminal

namespace BSD.FullSha.Gate
variable {A : Arith.{u}} {X M : A.C} (u : Gate X M) (y : Cut M)

/-- The local test carried by a gate: move the cylinder of y. -/
def target : Cut (X ⊗ M) := pushCut u.hom (⊤ ⊗ₖ y)

theorem target_bot : u.target ⊥ = ⊥ := by rw [target, tensorCut_bot, pushCut_bot]

theorem target_top : u.target ⊤ = ⊤ := by
  rw [target, tensorCut_top_top, pushCut_iso, pullCut_top]

theorem target_inf (z : Cut M) :
    u.target (y ⊓ z) = u.target y ⊓ u.target z := by
  unfold target
  rw [tensorCut_inf, pushCut_inf]

theorem target_sup (z : Cut M) :
    u.target (y ⊔ z) = u.target y ⊔ u.target z := by
  unfold target
  rw [tensorCut_sup, pushCut_sup]

theorem rational_target {y : Cut M} (hy : Rational y) :
    Rational (u.target y) :=
  ((rational_top X).tensor hy).push _

theorem size_target : size (u.target y) = mass X * size y := by
  rw [target, size_pushCut_mono, size_tensorCut, size_top]
  rfl

theorem target_trans (v : Gate X M) :
    target (u ≪≫ v) y = pushCut v.hom (u.target y) :=
  pushCut_comp ..

theorem target_before (Z : A.C) :
    (u.before Z).target y = pushCut (α_ Z X M).inv (⊤ ⊗ₖ u.target y) := by
  rw [target, ← tensorCut_top_top, push_before]; rfl

theorem target_after {Z : A.C} (z : Cut Z) :
    (u.after Z).target (y ⊗ₖ z) = pushCut (α_ X M Z).hom (u.target y ⊗ₖ z) :=
  u.push_after z ⊤ y

theorem target_spectator (X : A.C) (σ : M ≅ M) :
    (spectator X σ).target y = ⊤ ⊗ₖ pushCut σ.hom y :=
  pushCut_whiskerLeft ..

variable {u}

theorem Preserves.inf_target {s : Cut X} (h : u.Preserves s) :
    s ⊗ₖ ⊤ ⊓ u.target y = pushCut u.hom (s ⊗ₖ y) := by
  rw [tensorCut_eq_inf s y, pushCut_inf, h.eq, target]

theorem Preserves.size_inf_target {s : Cut X} (h : u.Preserves s) :
    size (s ⊗ₖ ⊤ ⊓ u.target y) = size s * size y := by
  rw [h.inf_target, size_pushCut_mono, size_tensorCut]

end BSD.FullSha.Gate

namespace BSD.FullSha.Terminal.Events
variable {A : Arith.{u}} {ι : Type} [Fintype ι] {X M : A.C}
variable (e : Events A ι) (U : ι → Gate X M) (π : Gate X M) (σ : M ≅ M) (y : Cut M)

/-- Commutator condition on the translates of a spectator cut. -/
def Comm : Prop :=
  ∀ i, pushCut π.hom ((U i).target y) =
    (U i).target (if e.side i then pushCut σ.hom y else y)

variable {e U π σ y}

theorem Comm.before (h : e.Comm U π σ y) (Z : A.C) :
    e.Comm (fun i => (U i).before Z) (π.before Z) σ y := by
  intro i
  rw [← Gate.target_trans, ← Gate.before_trans, Gate.target_before, Gate.target_before,
    Gate.target_trans, h i]

end BSD.FullSha.Terminal.Events

end OAI.NumberTheory.BirchSwinnertonDyer
