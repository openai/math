module

public import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec
import OAI.NumberTheory.Transcendence.Deep.Primitive.ValEt
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Base change to any geometric point over a strictly local base

As in OAI.NumberTheory.Transcendence.Deep.Lisse.CellEtLisse for cells, via a valuation ring.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Deep Et Limits

public lemma smoothStrict [EtProperBaseChange.{0}] [SmoothGeneric]
    {R : Type} [CommRing R] [StrictHenselian R] {K : Type} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{0}} {p : X ⟶ Sp R} [IsProper p] [Smooth p]
    {j : Y ⟶ X} {q : Y ⟶ Sp K} {u : Sp K ⟶ Sp R} (sq : IsPullback j q p u)
    {n : ℕ} [NeZero n] (hn : IsUnit (n : R)) :
    (pull (ZMod n) j).Qiso := by
  obtain ⟨V, e, he⟩ := IsLocalRing.exists_factor_valuationRing (Sp.pre u)
  let r : R →+* V := (Sp.pre u).codRestrict _ e
  have : IsLocalHom r := he
  have := strictHenselian_val V
  let g := Sp.map (algebraMap V K)
  have w : g ≫ Sp.map r = u := by
    unfold g
    rw [← Sp.map_comp]
    exact Sp.map_pre u
  have c := IsPullback.of_hasPullback p (Sp.map r)
  let a := c.lift j (q ≫ g) (by rw [sq.w, Category.assoc, w])
  have b : IsPullback a q (pullback.snd p (Sp.map r)) g :=
    .of_right (by simpa [a,w]) (by simp [a]) c
  rw [← show a ≫ pullback.fst p (Sp.map r) = j by simp [a], pull_comp]
  exact (SmoothGeneric.qiso b (by simpa using hn.map r)).comp
    (EtProperBaseChange.qiso c (isStrictCenter_closedPoint R)
      (isStrictCenter_closedPoint V) (IsLocalRing.comap_closedPoint r)
      isOfFinAddOrder_of_finite)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
