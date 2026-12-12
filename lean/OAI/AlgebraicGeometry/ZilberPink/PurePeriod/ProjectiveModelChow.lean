module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModel
import OAI.NumberTheory.Transcendence.Geo.An.Chow

/-!
# High twists via Chow
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Set Filter Topology

open AG _root_.AlgebraicGeometry.PSpace
namespace ProjectiveModel

variable {X ι : Type} [Var X] [Fintype ι] (B : ProjectiveModel X ι)

private lemma raw {d : ℕ} {s : X → ℂ} (hs : s ∈ B.H d) :
    ∃ f, CP.HolSection B.j d f ∧ ∀ x, f x (B.v x) = s x := by
  choose i hi using B.some
  let f x (w : ι → ℂ) := s x * (w (i x) / B.v x (i x)) ^ d
  refine ⟨f, ⟨?_,?_⟩, fun x => by simp [f,hi]⟩
  · intros
    simp only [f,Pi.smul_apply,smul_eq_mul,mul_div_assoc,mul_pow]
    ring
  · intro x w hw h
    obtain ⟨k,hk⟩ := B.some x
    apply ((hs x hk).mul ((hw.apply k).pow d)).congr
    filter_upwards [B.open_v hk,h] with y hy ry
    obtain ⟨a,e⟩ := (B.rep y).exists_unit_smul ry
    dsimp only [f]
    rw [← show (a:ℂ) • B.v y = w y from e]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_div_cancel_right₀ _ (hi _), mul_pow]
    field_simp

variable [CManifold X]

lemma high : ∀ᶠ d in atTop, ∀ s ∈ B.H d, ∃ P : MvPolynomial ι ℂ,
    P.IsHomogeneous d ∧ ∀ x, s x = P.eval (B.v x) := by
  have := B.compact
  let := SmoothChow.assemblyStep
  filter_upwards [SmoothChow.chow B.emb] with d hd s hs
  obtain ⟨f,hf,he⟩ := B.raw hs
  obtain ⟨P,hP,ev⟩ := hd.2.2 f hf
  exact ⟨P,hP,fun x => (he x).symm.trans (ev x _ (B.rep x))⟩

private lemma high_finite : ∀ᶠ d in atTop, FiniteDimensional ℂ (B.H d) := by
  filter_upwards [B.high] with d hd
  let L : MvPolynomial ι ℂ →ₗ[ℂ] (X → ℂ) :=
    LinearMap.pi fun x => (MvPolynomial.aeval (B.v x)).toLinearMap
  have : B.H d ≤ (MvPolynomial.restrictTotalDegree ι ℂ d).map L := by
    intro s hs
    obtain ⟨P,hP,e⟩ := hd s hs
    exact ⟨P,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hP.totalDegree_le,
      funext fun x => (congrFun (MvPolynomial.aeval_eq_eval _) _).trans (e x).symm⟩
  exact Submodule.finiteDimensional_of_le this

lemma finite (d) : FiniteDimensional ℂ (B.H d) := by
  obtain ⟨m,hm,hm'⟩ := (B.high_finite.and (eventually_ge_atTop d)).exists
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm'
  let f : B.H d →ₗ[ℂ] ι → B.H (d+n) :=
    LinearMap.pi fun i =>
      { toFun := fun s => ⟨fun x => s.val x * B.v x i ^ n, fun x =>
          (s.property x).mul (B.twist_v n i x)⟩
        map_add' := fun _ _ => Subtype.ext (funext fun _ => add_mul ..)
        map_smul' := fun _ _ => Subtype.ext (funext fun _ => mul_assoc ..) }
  apply FiniteDimensional.of_injective f
  intro s t he
  apply Subtype.ext; funext x
  obtain ⟨i,h⟩ := B.some x
  exact mul_right_cancel₀ (pow_ne_zero n h)
    (congrFun (congrArg Subtype.val (congrFun he i)) x)

end ProjectiveModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
