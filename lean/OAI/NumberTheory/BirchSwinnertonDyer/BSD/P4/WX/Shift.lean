module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Thickness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.RollFee

/-!
# Fee refinement and thickness results

See `shift_up` and `shift_down` for the refined fees.

* Refine ascent and descent fees given weight bounds.
* Ascensions hit zero under certain rows,
  descents kill certain columns (by relation of filtration to thickness).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Common Hodge
open scoped ObjLinear

variable {C : Context} {W : WX C} (V : Primary) {a b : ℝ} (i : W.I)

/-- Ascend at reduced fee (`-m`). Needs loose plot for exactness
if the model does not include this shifted operation directly. -/
lemma Loose.shift_up (h : W.Loose (.clear _)) (light : W.b.Light)
    (ab : a ≤ b) (m : ℕ) {hi : ℤ} (weight : V.obj.DRWeights m hi) :
    W.station.Works .glob (-(m • (W.bandCut light i ab).val))
      (fun _ => WOp.rollFee (.plus V) i b a m) := by
  exact h.shift_up_impl V i light ab m weight

lemma Loose.shift_down (h : W.Loose (.clear _)) (light : W.b.Light)
    (ab : a ≤ b) (n : ℕ) (weight : V.obj.DRWeights 0 n) :
    W.station.Works .glob (n • (W.bandCut light i ab).val)
      (fun _ => WOp.rollFee (.plus V) i a b n) := by
  exact h.shift_down_impl V i light ab n weight

namespace Ward

variable {i} {ps : List (Cut W.T)} (h : W.Ward ps i b) (p : Nat.Primes)

lemma cutoff_row_thick (ab : a ≤ b) (τ : ℕ)
    (r : W.station.Restr [τ • W.bandCut h.toHolster.light i ab] ps)
    (l : Module.Dual ℚ_[p] (V.dR p))
    (hl : ∀ u ∈ DR.fil (base p) (V.obj.localRep p).V (1 - τ), l u = 0) :
    W.evalG0 (.towerPlus _ p) ps (fun _ => WOp.cutoff (.plus V) i a b) ≫
      (h.jet V p).row l = 0 := by
  exact (h.elevate ab r).cutoff_row_zero p V l hl

/-- Column from filtration grade ≤ k, after multiplication by k legs:
factors through ascent. -/
lemma cutoff_column (ab : a ≤ b) (τ : ℕ)
    (r : W.station.Restr [τ • W.bandCut h.toHolster.light i ab] ps)
    (k : ℕ) (u : V.dR p)
    (hu : u ∈ DR.fil (base p) (V.obj.localRep p).V (-k))
    {s t : W.T} (st : s ≤ t)
    (eq : s + k • (W.bandCut h.toHolster.light i ab).val = t) :
    ∃ g, (Γ (W.stage (.towerPlus _ p) ps 1)).map (homOfLE st) ≫
        (Γmap ((h.jet V p).col u)).app t =
      g ≫ (Γmap (W.evalG0 (.towerPlus _ p) ps
        (fun _ => WOp.cutoff (.plus V) i a b))).app t := by
  exact by
    obtain ⟨g, e⟩ := (h.elevate ab r).col_factor_app p V k u hu st eq
    have e' := congrArg (sections ..).map e
    rw [Functor.map_comp, Functor.map_comp] at e'
    exact ⟨_, e'⟩

lemma shifted_row_zero (ab : a ≤ b) (m τ : ℕ)
    (r : W.station.Restr [τ • W.bandCut h.toHolster.light i ab] ps)
    {hi : ℤ} (weight : V.obj.DRWeights m hi)
    (l : Module.Dual ℚ_[p] (V.dR p))
    (hl : ∀ u ∈ DR.fil (base p) (V.obj.localRep p).V (1 - m - τ), l u = 0) :
    (W.evalG (.towerPlus _ p) ps (-(m • (W.bandCut h.toHolster.light i ab).val))
        (fun _ => WOp.rollFee (.plus V) i b a m)).append ((h.jet V p).row l) = 0 := by
  exact (h.elevate ab r).shifted_row V p m weight l hl

lemma col_shifted_zero (ab : a ≤ b) (n τ : ℕ)
    (r : W.station.Restr [τ • W.bandCut h.toHolster.light i ab] ps)
    (le : τ ≤ n)
    (weight : V.obj.DRWeights 0 n)
    (u : V.dR p) (hu : u ∈ DR.fil (base p) (V.obj.localRep p).V (τ - n)) :
    (W.evalG (.towerPlus _ p) ps (n • (W.bandCut h.toHolster.light i ab).val)
        (fun _ => WOp.rollFee (.plus V) i a b n)).prepend ((h.jet V p).col u) = 0 := by
  exact (h.elevate ab r).col_shifted V p n le weight u hu

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
