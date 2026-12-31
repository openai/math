module

public import OAI.NumberTheory.Langlands.TriCat.TriBiprod
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Stripe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Award
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
import OAI.NumberTheory.Langlands.Price.Deficit
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.NumberTheory.Langlands.BUP.Matches.BandUltra
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.UltraCut

/-!
# Weight rules for stripes
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Stripe

open CategoryTheory Limits

variable (s : Stripe) {C : TriCat.{0}} {P : Price C} {W : C → ℂ} {k : ℝ}

lemma nn (X : C) : 0 ≤ (s.mark P W X).1 := P.mass_nonneg X

lemma iso (h : IsCharge W) {X Y : C} (i : X ≅ Y) : s.mark P W X = s.mark P W Y :=
  Prod.ext (P.mass_iso i) (P.bandHigh_iso h _ _ i)

lemma bip (h : P.Capped W k) (X Y : C) :
    s.mark P W (X ⊞ Y) = s.mark P W X + s.mark P W Y := by
  refine Prod.ext (P.mass_biprod ..) ?_
  change P.bandHigh _ _ _ _ = P.bandHigh _ _ _ _ + P.bandHigh _ _ _ _
  rw [Price.bandHigh_eq, Price.bandHigh_eq, Price.bandHigh_eq,
    ← intervalIntegral.integral_add (h.int X) (h.int Y)]
  exact intervalIntegral.integral_congr fun p _ =>
    (h.charge.iso (P.upper_biprod p X Y).some).trans (h.charge (C.biprod_tri ..).ext)

lemma tri (h : P.Capped W k) {X Y Z : C} (t : C.ext X Y Z) :
    Rebate k (s.c k) (s.mark P W X) (s.mark P W Y) (s.mark P W Z) where
  le := P.mass_triangle t
  change := by
    rw [dist_eq_norm, c, mul_right_comm]
    exact h.bandHigh_dist _ _ t
  bound δ pos small := by
    rw [dist_comm, dist_eq_norm]
    refine (h.deficit_step s.a s.b t pos small).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) h.nn
    exact div_le_self
      (mul_nonneg (inv_nonneg.mpr pos.le) (sub_nonneg.mpr (P.mass_triangle t)))
      (by linarith [Real.pi_gt_three])

open DG

lemma shows {A B : DGCat.{0}} [Stable A] [Stable B]
    {P : Price A.triCat} {Q : Price B.triCat} {W : A.Obj → ℂ} {V : B.Obj → ℂ}
    (hv : IsCharge (C := B.triCat) V)
    {F : A ⟶ B} {r : ℝ} (h : F.Shows P Q r)
    (pay : ∀ X, V (F.obj X) = r • W X) (X : A.Obj) :
    s.mark Q V (F.obj X) = r • s.mark P W X := by
  refine Prod.ext (h.mass X) ?_
  change Q.bandHigh V _ _ _ = r • P.bandHigh W _ _ X
  rw [Price.bandHigh_eq, Price.bandHigh_eq, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun p _ => ?_
  have t := P.cut p X
  have u : Q.IsCut p (F.obj (P.upper p X)) (F.obj X) (F.obj (P.lower p X)) :=
    ⟨h.high_iff.mpr t.high, h.low_iff.mpr t.low, t.ext.map F.exact⟩
  exact (hv.iso u.upper.some).trans (pay _)

open Filter Topology

lemma limit {I : Type} {U : UFrame I} [U.CI] [BUP.Law] {D : I → DGCat.{0}}
    [∀ i, Stable (D i)] {P : BUP.Prices D} {W : ∀ i, (D i).Obj → ℂ}
    (h : ∀ᶠ i in U.f, (P i).Capped (W i) k)
    {L : BUP U D} (m : L.MatchesNow P) {V : L.cat.Obj → ℂ}
    (v : (L.nowPrice P m.priced).Capped V k)
    (pay : ∀ X : L.pre.Obj, Tendsto (fun i => W i (X.1 i)) U.f (𝓝 (V (L.ob X))))
    (X : L.pre.Obj) :
    Tendsto (fun i => s.mark (P i) (W i) (X.1 i)) U.f
      (𝓝 (s.mark (L.nowPrice P m.priced) V (L.ob X))) :=
  (m.mass_limit (m.aligned_now X)).prodMk_nhds
    (m.tendsto_bandHigh v h (fun _ _ => pay _) (m.aligned_now X) _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Stripe
