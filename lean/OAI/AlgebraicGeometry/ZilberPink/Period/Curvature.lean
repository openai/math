module

public import OAI.AlgebraicGeometry.ZilberPink.Period.DualPoints
import OAI.AlgebraicGeometry.ZilberPink.Period.Analytic
import OAI.AlgebraicGeometry.ZilberPink.Period.Presentation
import all OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicCurvatureProof
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorFlatnessProofs

/-!
# Curvature contraction

Adapts Maurer computation of IteratedPeriods.FilteredConnections and IteratedPeriods.AlgebraicCurvatureProof,
using the flatness theorem TensorFlatnessLaws of *Arithmetic estimates*.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open scoped DualNumber
open KaehlerDifferential OAI.NumberTheory.Transcendence.IteratedPeriods

private lemma contraction {H : Hall} {n i : Type} [Fintype n] [DecidableEq n] [Fintype i]
    {V : Panel 2 H n} (h : V.Sound) (r c : n) (a b : i → H.A)
    (ab : (∑ k, a k • D ℚ H.A (b k)) = V.conn r c)
    {s : H.Mark} (u v : Tang s) :
    (∑ k, (u (D ℚ H.A (a k)) * v (D ℚ H.A (b k)) -
           v (D ℚ H.A (a k)) * u (D ℚ H.A (b k)))) +
    (V.conn.map u * V.conn.map v - V.conn.map v * V.conn.map u) r c = 0 := by
  let := (H.eval s).toAlgebra
  let lin (u : Tang s) : Ω[H.A⁄ℚ] →ₗ[H.A] ℂ :=
    { u with
      map_smul' := fun a ω => (u.map_smulₛₗ _ _).trans (Algebra.smul_def a _).symm }
  let := OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorFlatnessLaws.holds
  have eqn := (TensorFlatnessLaws.flat h.cont h.conn).flat r c
    (Finset.univ.toList.map (fun k => (a k,b k)))
  simp only [List.map_map, Function.comp_def, Finset.sum_map_toList] at eqn

  have z := congrArg (pairDifferentials (lin u) (lin v)) (eqn ab)
  simp only [_root_.map_add, map_sum, pairDifferentials_alternatingTensor, _root_.map_zero] at z
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact z

namespace AffineSystem

lemma Good.curl {i : FI} {X : AffineSystem i} (h : X.Good)
    {x} (hx : x ∈ X.base) {y z} (hy : X.HasTip y) (hz : X.HasTip z)
    (ey : ∀ k, (y k).fst = x k) (ez : ∀ k, (z k).fst = x k) (r c) :
    let M := X.ω.atVec x (fun k => (y k).snd)
    let N := X.ω.atVec x (fun k => (z k).snd)
    (∑ k, ((MvPolynomial.aeval y (X.ω k r c)).snd * (z k).snd -
           (MvPolynomial.aeval z (X.ω k r c)).snd * (y k).snd)) +
      (M * N - N * M) r c = 0 := by
  obtain ⟨s,rfl⟩ := X.mem_base_iff.mp hx
  obtain ⟨u,hu,pu⟩ := h.tang_of_tip s hy ey
  obtain ⟨v,hv,pv⟩ := h.tang_of_tip s hz ez
  choose p hp using fun k => range_complexify _ (h.coeff k r c)
  have g := contraction h.sound r c _ _ (h.gives.conn p r c hp) u v
  rw [h.conn_tang, h.conn_tang, hu, hv] at g
  have uy (k) : u (D ℚ X.H.A (X.coord k)) = (y k).snd := congrFun hu k
  have vz (k) : v (D ℚ X.H.A (X.coord k)) = (z k).snd := congrFun hv k
  simp only [pu,pv,hp,uy,vz] at g
  exact g

end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
