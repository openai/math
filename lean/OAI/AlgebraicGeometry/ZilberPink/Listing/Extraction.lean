module

public import OAI.AlgebraicGeometry.ZilberPink.Assembly.Listing
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Extraction
import OAI.AlgebraicGeometry.ZilberPink.Listing.Transfer
import OAI.AlgebraicGeometry.ZilberPink.Listing.SpecialPoints
import OAI.AlgebraicGeometry.ZilberPink.Listing.LowerBound

/-!
# Effective extraction, bounds and listing
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing
open Period DegreeEstimates
open OAI.NumberTheory.Transcendence Groups

variable (T : Tile) (X : AffineSystem (T.ipow 1)) (e : TensorExpr)

private lemma mono_goal (n) : Monotone (Goal T X e n) := by
  intro m k l g
  refine ⟨g.bound.mono le_rfl l, fun Y Z h c j => ?_, fun Y h f z hz j hj => ?_⟩
  · refine (g.detects Y Z h c j).trans (closure_mono ?_)
    rintro _ ⟨a,v,b,d⟩
    exact ⟨a,v,b.trans (by exact_mod_cast l),d⟩
  · rintro v a b ⟨y,d,w⟩
    exact g.gap Y h f z hz j hj v a b
      ⟨y,d,w.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right l 1))⟩

open Nonstandard in
private lemma solve (s : T.Spec) (ex : Extracts T) :
    T.Bounded ∧ PeriodEstimates T := by
  obtain ⟨X,e,h,-,t,w,u⟩ := ex
  obtain ⟨f,hf,g⟩ := computable_bound (Goal T X e) (mono_goal T X e) (by
    eventually M =>
    intro n
    obtain ⟨_,⟨m,rfl⟩,w⟩ := ‡u n (standard_natCast n)
    exact ⟨m,w⟩)
  have b : T.Bounded := ⟨f,hf,fun n => (g n).bound⟩
  refine ⟨b, fun J _ _ _ _ => can_super s b J, ?_⟩
  intro _ _
  obtain ⟨k,S,pins⟩ := exists_pins s h t
  have := h.finite
  obtain ⟨_,_⟩ := exists_easy X.n
  obtain ⟨_,_⟩ := exists_easy X.patch
  have c := calibration h pins
  have hf' := Effective.eff_nat_iff.mpr hf
  exact can_amplitude s b (recognize s h t w g c hf') (lower s h t c hf' g)

theorem joint_construction : Assembly.Listing where
  bounds T s ex := (solve T s ex).1
  algorithm j q s d := algorithm j q s d (fun T spec ex => (solve T spec ex).2)

end OAI.AlgebraicGeometry.ZilberPink.Listing
