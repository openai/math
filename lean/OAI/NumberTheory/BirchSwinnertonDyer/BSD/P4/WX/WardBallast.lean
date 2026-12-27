module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Headwind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.WardMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardNegative

/-!
# Negative-letter steps on Ward slots

`shift_neg_up` and `shift_neg_down` give the refined fees.
`col_shifted_neg` and `shifted_row_neg` give the vanishing criteria.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Common Hodge
open scoped ObjLinear

variable {C : Context}

lemma ses_minus (W : WX C) (A B E : Primary) {f : A.obj ⟶ B.obj} {g : B.obj ⟶ E.obj}
    (h : Coeff.Designated f g)
    (x : W.I) {c : W.α → ℝ} (hc : Bound.Lin W.b.u c) (hb : W.b.Light) :
    IsSES (W.station.evalX0 (fun i => WOp.mapMinus B E g x (c i)))
      (W.station.evalX0 (fun i => WOp.mapMinus A B f x (c i))) := by
  exact W.reverse_exact A B E h x hc hb

variable {W : WX C} {ps : List (Cut W.T)} {x : W.I} {a b : ℝ}
variable {τ : ℕ}

lemma Chamber.jetNeg_geo (h : W.Chamber ps x a b τ) (V : Primary) (p : Nat.Primes)
    (A : Primary) (f : Coeff.GeoMap V.obj A.obj) (u : V.dR p)
    {ι : Type*} [Fintype ι] (z : ι → AlgebraicClosure ℚ) (v : ι → A.dR p)
    (d : f.DRFormula u z v) :
    W.evalG0 (.towerPlus _ p) ps (fun _ =>
        (WAtom.coeff (.ins (.minus A) x b) (.ins (.minus V) x b) f.matrix.transpose).op) ≫
      (h.ward.jetNeg V p).row (Module.Dual.eval ℚ_[p] _ u) =
    ∑ i, (h.ward.jetNeg A p).row (Module.Dual.eval ℚ_[p] _ (v i)) ≫
      (h.mist p (GJet.embed p τ (z i))).coeHom := by
  exact h.neg_geo V p A f u z v d

variable (V : Primary) (i : W.I)

lemma Loose.shift_neg_down (h : W.Loose (.clear _)) (light : W.b.Light)
    (ab : a ≤ b) (m : ℕ) {hi : ℤ} (weight : V.obj.DRWeights m hi) :
    W.station.Works .glob (-(m • (W.bandCut light i ab).val))
      (fun _ => WOp.rollFee (.minus V) i a b m) := by
  exact h.save_neg V i light ab m weight

lemma Loose.shift_neg_up (h : W.Loose (.clear _)) (light : W.b.Light)
    (ab : a ≤ b) (n : ℕ) (weight : V.obj.DRWeights 0 n) :
    W.station.Works .glob (n • (W.bandCut light i ab).val)
      (fun _ => WOp.rollFee (.minus V) i b a n) := by
  exact h.pay_neg V i light ab n weight

namespace Ward

variable {i} (h : W.Ward ps i b) (p : Nat.Primes)

lemma col_cutoff_neg (ab : a ≤ b)
    (r : W.station.Restr [W.bandCut h.toHolster.light i ab] ps)
    (l : Module.Dual ℚ_[p] (V.dR p)) (hl : ∀ u ∈ V.fil p, l u = 0) :
    (h.jetNeg V p).col l ≫
      W.evalG0 (.towerPlus _ p) ps (fun _ => WOp.cutoff (.minus V) i b a) = 0 := by
  exact (h.elevate (τ := 1) ab (by simpa)).descent_zero V p l (by norm_num; exact hl)

lemma col_shifted_neg (ab : a ≤ b) (m τ : ℕ)
    (r : W.station.Restr [τ • W.bandCut h.toHolster.light i ab] ps)
    {hi : ℤ} (weight : V.obj.DRWeights m hi)
    (l : Module.Dual ℚ_[p] (V.dR p))
    (hl : ∀ u ∈ DR.fil (base p) (V.obj.localRep p).V (1 - m - τ), l u = 0) :
    (W.evalG (.towerPlus _ p) ps (-(m • (W.bandCut h.toHolster.light i ab).val))
      (fun _ => WOp.rollFee (.minus V) i a b m)).prepend ((h.jetNeg V p).col l) = 0 := by
  exact (h.elevate ab r).savings_thick V p m weight l hl

lemma shifted_row_neg (ab : a ≤ b) (n τ : ℕ)
    (r : W.station.Restr [τ • W.bandCut h.toHolster.light i ab] ps)
    (le : τ ≤ n)
    (weight : V.obj.DRWeights 0 n)
    (u : V.dR p) (hu : u ∈ DR.fil (base p) (V.obj.localRep p).V (τ - n)) :
    (W.evalG (.towerPlus _ p) ps (n • (W.bandCut h.toHolster.light i ab).val)
      (fun _ => WOp.rollFee (.minus V) i b a n)).append
        ((h.jetNeg V p).row (Module.Dual.eval ℚ_[p] _ u)) = 0 := by
  exact (h.elevate ab r).rising_thick V p n le weight u hu

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
