module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Axis
public import Mathlib.Analysis.Analytic.Constructions
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Coordinates expressed analytically in generators
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

variable {A : Type} [CommRing A] [Algebra ℂ A] {I : Type} [Fintype I] {g : I → A}

lemma expression (gen : Algebra.adjoin ℂ (Set.range g) = ⊤) (a : A) :
    ∃ f : (I → ℂ) → ℂ, (∀ z, AnalyticAt ℂ f z) ∧ ∀ x, f (vector g x) = x.value a := by
  have : a ∈ Algebra.adjoin ℂ (Set.range g) := gen.symm ▸ trivial
  induction this using Algebra.adjoin_induction with
  | mem a h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, (ContinuousLinearMap.proj i).analyticAt, fun _ ↦ rfl⟩
  | algebraMap c => exact ⟨fun _ ↦ c, fun _ ↦ analyticAt_const, fun x ↦ (x.value.commutes c).symm⟩
  | add _ _ _ _ h k =>
    obtain ⟨f, h, r⟩ := h
    obtain ⟨v, k, s⟩ := k
    exact ⟨f+v, fun z ↦ (h z).add (k z), fun x ↦ by rw [Pi.add_apply, r, s, map_add]⟩
  | mul _ _ _ _ h k =>
    obtain ⟨f, h, r⟩ := h
    obtain ⟨v, k, s⟩ := k
    exact ⟨f*v, fun z ↦ (h z).mul (k z), fun x ↦ by rw [Pi.mul_apply, r, s, map_mul]⟩

lemma expression_away (gen : Algebra.adjoin ℂ (Set.range g) = ⊤) {a : A} (b : Away a) :
    ∃ f : (I → ℂ) → ℂ, ∀ y : An (ofAlg (Away a)),
      AnalyticAt ℂ f (vector g (map (shrink a) y)) ∧
      f (vector g (map (shrink a) y)) = y.value b := by
  obtain ⟨n, c, e⟩ := IsLocalization.Away.surj a b
  obtain ⟨f, F, r⟩ := expression gen a
  obtain ⟨v, H, s⟩ := expression gen c
  refine ⟨fun z ↦ v z / f z ^ n, fun y ↦ ?_⟩
  have nz : f (vector g (map (shrink a) y)) ^ n ≠ 0 := by
    rw [r]
    exact pow_ne_zero _ ((shrink_iff ..).mp (Set.mem_range_self _))
  refine ⟨(H _).div ((F _).pow _) nz, (div_eq_iff nz).mpr ?_⟩
  rw [r, s]
  change y.value (algebraMap A (Away a) c) =
    y.value b * y.value (algebraMap A (Away a) a) ^ n
  rw [← e, map_mul, map_pow]

lemma principal_axis (s : Smooth (ofAlg A).hom) (x : An (ofAlg A)) :
    ∃ (a : A) (n : ℕ) (z : Fin n → Away a),
      x ∈ Set.range (map (shrink a)) ∧ Axis z := by
  obtain ⟨n, B, f, z, o, m, h⟩ := exists_axis s x.pt
  obtain ⟨a, k, i, e⟩ := shrink_factor (𝟙 _) o (x := x.pt) m
  obtain ⟨φ, rfl⟩ := spAlg_surjective k
  have w : OpenImm (spAlg φ).left := by
    have := o.mono
    apply OpenImm.of_comp (g := f.left)
    rw [← Over.comp_left, e]
    exact shrink_open a
  exact ⟨a, _, _, by rw [range_map_open (shrink_open _)]; exact i, h.restrict w.etale⟩

end OAI.AlgebraicGeometry.Langlands.Betti.An
