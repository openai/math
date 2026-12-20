module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Bundle
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Decompose
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.CurveTorsion
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SurjSections
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample

open ModSh

attribute [local instance] IsProjective.isProper

variable {X : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (π : X ⟶ Sp k) [Smooth π] [IsProjective π] (hd : Order.krullDim X = 1)

variable {ι : Type} [Finite ι] [Nonempty ι] (b : ι → X) (cb : ∀ i, IsClosed {b i})

include hd cb

local notation "g" => (1 - LineBundle.euler 1 π)

open Filter

private theorem single :
    ∀ᶠ r : ℕ in atTop,
      ∀ {I : Type} [Finite I] (P : I → Point π),
        ∃ V : X.Mod, V.VBOfRank r ∧ V.degree π r = r + g ∧
          ∀ i, Tracks b (P i).L.toMod r V := by
  obtain ⟨c, hc⟩ := LineBundle.exists_generated_of_degree π hd
  obtain ⟨d, hd'⟩ := LineBundle.exists_acyclic_of_degree hd.le π
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((max c d - g).toNat)] with r hr ge
  intro I _ P
  choose B e using fun i ↦ exists_point π hd (b i) (cb i)
  obtain ⟨A, hA, h⟩ := simultaneous π hd
    (fun ij : I × ι ↦ (P ij.1).L⁻¹ ^r * (B ij.2).L⁻¹)
    (r + g) (by
      intro ij
      rw [LineBundle.degree_mul π hd.le, LineBundle.degree_pow π hd.le,
        LineBundle.degree_inv π hd.le, LineBundle.degree_inv π hd.le,
        Point.degree _ hd.le, Point.degree _ hd.le]
      omega)
  have hg := (hc A (by omega)).generated
  have ha := hd' A (by omega)
  have chi (L : X.Line) (a : L.toMod.Acyclic) :
      L.degree π = L.toMod.h π 0 - (1 : X.Line).euler π := by
    rw [LineBundle.degree, LineBundle.euler, euler_of_acyclic π a]
  have hv : A.toMod.h π 0 = r + 1 := by have := chi A ha; omega
  have rk := syzygy_rank π hg hv
  refine ⟨_, rk.dual, (sampler_degree π hd.le hg hv).trans hA, fun i ↦ ?_⟩
  let L := A * (P i).L⁻¹ ^ r
  have hcut j : (L * (B j).L⁻¹).toMod.Acyclic := by
    rw [show L * (B j).L⁻¹ = _ from (mul_assoc A _ _).trans (mul_comm _ _)]
    exact h (i, j)
  obtain ⟨j⟩ := ‹Nonempty ι›
  have al := (freeAt_cut _ (hcut j)).1
  refine tracks_step b (P i) r hr A rk.fp al ?_ ?_
  · have hL := chi _ al
    unfold L at hL
    rw [LineBundle.degree_mul π hd.le, LineBundle.degree_pow π hd.le, LineBundle.degree_inv π hd.le,
      Point.degree _ hd.le] at hL
    omega
  · intro j
    rw [← e]
    exact (freeAt_cut _ (hcut j)).2

private theorem many (N : ℕ) (T : X.Line) :
    ∀ᶠ r : ℕ in atTop,
      ∀ {I : Type} [Finite I] (P : I → Fin N → Point π),
        ∃ V : X.Mod, V.VBOfRank (r ^ N) ∧
          r * V.degree π (r ^ N) =
            (r ^ N : ℤ) * (N * (r + g) + r * T.degree π) ∧
          ∀ i, Tracks b (((∏ j, (P i j).L) * T).toMod) (r ^ N) V := by
  induction N with
  | zero =>
      filter_upwards with r
      intro _ _ P
      simp only [pow_zero, Fin.prod_univ_zero, one_mul]
      exact ⟨T.toMod, T.vbOfRank, by rw [degree_line]; ring, fun _ ↦ .refl _⟩
  | succ N ih =>
      filter_upwards [single π hd b cb, ih] with r one many
      intro _ _ P
      obtain ⟨U, u, d, h⟩ := one (fun i ↦ P i 0)
      obtain ⟨V, v, e, k⟩ := many (fun i j ↦ P i j.succ)
      rw [pow_succ' r]
      refine ⟨_, u.tensor v, ?_, fun i ↦ ?_⟩
      · rw [u.degree_tensor π hd.le v, d, pow_succ']
        push_cast
        linear_combination r * e
      · rw [Fin.prod_univ_succ, mul_assoc]
        exact ((h i).tensor (k i) (LineBundle.vb _) (LineBundle.vb _)).layer
          (tensorTwist _ _)

/-- Polynomial-size sampler simultaneously for an arbitrarily large
finite list of degree-zero lines, after allowing self extensions. -/
theorem exists_sampler :
    ∃ (N : ℕ) (C : ℤ), ∀ᶠ r : ℕ in atTop,
      ∀ {I : Type} [Finite I] (M : I → X.Line), (∀ i, (M i).degree π = 0) →
        ∃ V : X.Mod, V.VBOfRank (r ^ N) ∧
          r * V.degree π (r ^ N) = (r ^ N : ℤ) * C ∧
          ∀ i, Tracks b (M i).toMod (r ^ N) V := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-(1 : X.Line).euler π)
  obtain ⟨T, hT⟩ := exists_degree π hd (-N : ℤ)
  refine ⟨N, N * g, ?_⟩
  filter_upwards [many π hd b cb N T] with r hr
  intro _ _ M hM
  have deg i : (M i * T⁻¹).degree π = N := by
    rw [LineBundle.degree_mul π hd.le, hM, LineBundle.degree_inv π hd.le, hT]; omega
  choose P hP using fun i ↦ decompose π hd N
    ((LineBundle.nontrivial_sections_iff _).mpr
      (LineBundle.exists_section_of_degree hd.le (by rw [deg]; exact hN))) (deg i)
  obtain ⟨V, v, e, h⟩ := hr P
  refine ⟨V, v, by rw [e, hT]; ring, fun i ↦ (h i).layer ?_⟩
  refine (twistSelf _).symm.trans ((twistIso _ ?_).trans (twistSelf _))
  simpa using (hP i).symm.mul (.refl T)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample
