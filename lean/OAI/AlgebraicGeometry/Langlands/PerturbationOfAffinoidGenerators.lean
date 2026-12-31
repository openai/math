module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Generates
public import Mathlib.RingTheory.Finiteness.Defs

import OAI.AlgebraicGeometry.Langlands.FiniteCriterion
import OAI.AlgebraicGeometry.Langlands.FiniteModel
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness

/-!
# Stability of finiteness under perturbing generators
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open TateAlg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable {σ : Type} [Finite σ]

lemma _root_.OAI.AlgebraicGeometry.Langlands.Berk.sub_le (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {R : Type} [NormedCommRing R] [NormedAlgebra K R]
    (z : Berk R) (a b : R) : z (a-b) ≤ max (z a) (z b) := by
  simpa [sub_eq_add_neg] using z.isNonarchimedean K a (-b)

lemma Generates.translate {f : A →ₐ[K] B} {x : σ → B} (h : Generates f x)
    (c : σ → A) (hc : ∀ i, PowerBounded (c i)) :
    Generates f (fun i => x i - f (c i)) := by
  let y i := x i - f (c i)
  have hy (i) : PowerBounded (y i) := by
    rw [powerBounded_iff K]
    intro z
    exact (z.sub_le K _ _).trans
      (max_le ((h.power i).le z) ((power_map (hc i) f).le z))
  refine ⟨aeval f y (bound f) hy,
    h.surjective _ (IsScalarTower.toAlgHom K A _) (by ext; simp) ?_, by simp, by simp [y]⟩
  intro i
  refine ⟨X i + algebraMap A _ (c i), ?_, by simp [y]⟩
  rw [powerBounded_iff K]
  intro z
  exact ((z.isNonarchimedean K) _ _).trans (max_le ((powerBounded_X i).le z)
    ((power_map (hc i) (IsScalarTower.toAlgHom K A _)).le z))

lemma Generates.finite_of_approx {f : A →ₐ[K] B} {x : σ → B} (h : Generates f x)
    (ha : ∀ i, ∃ c : A, PowerBounded c ∧ ∀ z : Berk B, z (x i - f c) < 1) : f.Finite := by
  choose c hc hs using ha
  exact (h.translate c hc).finite fun z i => hs i z

/-- Finite-over-strict is finite. -/
lemma Generates.comp_finite {f : A →ₐ[K] B} {x : σ → B} (h : Generates f x)
    (g : B →ₐ[K] C) (hg : g.Finite)
    (hx : ∀ (z : Berk C) i, z (g (x i)) < 1) : (g.comp f).Finite := by
  obtain ⟨n,y,hy,hs⟩ := finite_small_gen g hg
  apply (hy.comp h).finite
  rintro z (i|i)
  · exact hx z i
  · exact (z.le_norm _).trans_lt (hs i)

lemma finite_of_close {x : σ → A}
    (h : Generates (Algebra.ofId K A) x)
    (f g : A →ₐ[K] B) (hf : f.Finite)
    (hc : ∀ (z : Berk B) i, z (f (x i) - g (x i)) < 1) : g.Finite := by
  obtain ⟨n,y,hy,hs⟩ := finite_small_gen f hf
  have H := hy.comp h
  rw [show f.comp (Algebra.ofId K A) = Algebra.ofId K B by ext] at H
  apply (H.over g).finite_of_approx
  rintro (i|i)
  · exact ⟨x i,h.power i,fun z => hc z i⟩
  · refine ⟨0,.of_norm_le_one (by simp), fun z => ?_⟩
    simpa using (z.le_norm _).trans_lt (hs i)

lemma generates_X (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (σ : Type) [Finite σ] :
    Generates (Algebra.ofId K (TateAlg σ K)) X :=
  ⟨.id _ _, Function.surjective_id, fun _ => rfl, fun _ => rfl⟩

lemma finite_tate_of_close (f g : TateAlg σ K →ₐ[K] B) (hf : f.Finite)
    (hc : ∀ (z : Berk B) i, z (f (X i) - g (X i)) < 1) : g.Finite :=
  finite_of_close (generates_X K σ) f g hf hc

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
/-- Move a projection so that its coordinate functions extend across a dense algebra map. -/
lemma exists_finite_lifting (g : A →ₐ[K] B) (hg : DenseRange g)
    (p : TateAlg σ K →ₐ[K] B) (hp : p.Finite) :
    ∃ (q : TateAlg σ K →ₐ[K] B) (y : σ → A), q.Finite ∧ ∀ i, q (X i) = g (y i) := by
  choose y hy using fun i : σ => hg.exists_dist_lt (p (X i)) zero_lt_one
  have hc (z : Berk B) i : z (p (X i) - g (y i)) < 1 :=
    (z.le_norm _).trans_lt (by rw [← dist_eq_norm_sub]; exact hy i)
  have hb (i) : PowerBounded (g (y i)) := by
    rw [powerBounded_iff K]
    intro z
    simpa using (z.sub_le K _ _).trans
      (max_le ((power_map (powerBounded_X i) p).le z) (hc z i).le)
  exact ⟨eval K _ hb, y, finite_tate_of_close p _ hp (by simpa), by simp⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
