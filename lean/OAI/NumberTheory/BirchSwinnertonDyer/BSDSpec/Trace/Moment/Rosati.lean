module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization

/-! # Rosati comparison -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian BSD.Common CategoryTheory AV
open scoped TensorProduct

variable {K : Type} [Field K]
variable {A B : AV K}

section
variable (p : Polar A) (P : Biext A.toGS B.toGS) (u : A.Hom B)
variable (h : P.spec.IsDuality) (e : p.u = u ≫ P.linear)
include h e

private lemma cancel_iso : u.spec.IsIsogeny := by
  have := P.isDuality_iff.mp (P.spec_isDuality.mp h)
  have : (p.u ≫ inv P.linear).IsIsogeny := p.isog.comp (.of_isIso _)
  rw [e, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this
  exact u.spec_isIsogeny.mpr this

variable (L : Type) [Field L] [Algebra K L]
local notation "i" => algebraMap K L

private lemma step (f : A.HomOver A.toGS L) (g : B.HomOver B.toGS L)
    (r : (P.spec.bc i).IsAdjoint (P.spec.bc i) f.specOver g.specOver)
    (x : (A.spec.over L).HomC (A.spec.over L)) :
    Points.compC x ((1 : ℂ) ⊗ₜ u.spec.bc i) = 1 ⊗ₜ (u.spec.bc i ≫ g.specOver) ↔
      x = p.dagger L (1 ⊗ₜ f.specOver) := by
  have := P.isDuality_iff.mp (P.spec_isDuality.mp h)
  have h₁ : g ≫ P.linear.baseChange L = P.linear.baseChange L ≫ dualOver f :=
    (P.isAdjoint_iff_dualOver P f g).mp (((P.bc i).spec_isAdjoint (P.bc i) f g).mp r)
  have h₂ : p.u.baseChange L = u.baseChange L ≫ P.linear.baseChange L := by rw [e]; rfl
  have hP : P.linear.IsIsogeny := .of_isIso _
  rw [← (overHome A.toGS B.toGS L).injective.eq_iff,
    ← (post A.toGS L ℂ hP).injective.eq_iff, overHome_comp]
  change tcomp (coreMap L ℂ P.linear) (tcomp (coreMap L ℂ u) _) =
    tcomp (coreMap L ℂ P.linear) (1 ⊗ₜ (u.baseChange L ≫ g)) ↔ _
  rw [← tcomp_assoc, tcomp_tmul, tcomp_tmul, one_mul, Category.assoc,
    h₁, ← Category.assoc, ← h₂]
  symm
  rw [← (overHome A.toGS A.toGS L).injective.eq_iff,
    ← (post A.toGS L ℂ p.isog).injective.eq_iff,
    p.overHome_dagger, overHome_tmul, p.post_rose_tmul]
  rfl

private lemma criterion
    (d : Module.End ℂ ((A.spec.over L).HomC (A.spec.over L))) :
    (P.spec.bc i).IsRosati (u.spec.bc i) d ↔ d = p.dagger L := by
  constructor
  · intro hd
    apply LinearMap.ext
    intro x
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add, map_add, a, b]
    | tmul c f =>
      obtain ⟨g, r, t⟩ := hd f
      have := (step p P u h e L (homLinearEquiv _ _ f)
        (homLinearEquiv _ _ g) r _).mp t
      change d (1 ⊗ₜ f) = p.dagger L (1 ⊗ₜ f) at this
      rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, this]
  · rintro rfl f
    obtain ⟨g, r, -⟩ := h.1 i (A.bc i).spec_isAV (B.bc i).spec_isAV (P.spec.bc i) f
    exact ⟨g, r, (step p P u h e L (homLinearEquiv _ _ f)
      (homLinearEquiv _ _ g) r _).mpr rfl⟩

end

variable [CharZero K]

local notation "Ω" => AlgebraicClosure K

private lemma realizesRosati {T : Points K} (hT : T.IsAV) (P : BiLine A.spec T)
    (h : P.IsDuality) (u : A.spec ⟶ T) (hp : P.IsPolarization u) :
    Points.Hom.IsIsogeny u ∧
    ∃ p : Polar A,
      (∀ d, P.IsRosati u d ↔ d = p.dagger K) ∧
      let i := algebraMap K Ω
      ∀ δ, (P.bc i).IsRosati (u.bc i) δ ↔ δ = p.dagger Ω := by
  let B := hT.av
  obtain ⟨P, rfl⟩ := Biext.spec_surjective (H := B.toGS) P
  obtain ⟨u, rfl⟩ := GS.spec_surjective (Y := B.toGS) u
  let p : Polar A := ⟨_, (P.spec_isPolarization_linear u P.linear_isAdjoint).mp hp⟩
  exact ⟨cancel_iso p P u h rfl, p, criterion p P u h rfl K, criterion p P u h rfl Ω⟩

public lemma rosati {T : Points K} (P : BiLine A.spec T) (u : A.spec ⟶ T)
    (hT : T.IsAV) (h : P.IsDuality) (hp : P.IsPolarization u) :
    let i := algebraMap K Ω
    Points.Hom.IsIsogeny u ∧
      (∃! d, P.IsRosati u d) ∧
      (∃! δ, (P.bc i).IsRosati (u.bc i) δ) ∧
      ∀ δ d, (P.bc i).IsRosati (u.bc i) δ → P.IsRosati u d → A.spec.Descends δ d := by
  obtain ⟨a, p, b, c⟩ := realizesRosati hT P h u hp
  refine ⟨a, ⟨_, (b _).mpr rfl, fun _ => (b _).mp⟩,
    ⟨_, (c _).mpr rfl, fun _ => (c _).mp⟩, ?_⟩
  intro δ d hδ hd
  rw [(b d).mp hd, (c δ).mp hδ]
  exact p.descends

public lemma Polar.isDagger (p : Polar A) : A.spec.IsDagger (p.dagger Ω) := by
  have h := A.poincare.spec_isDuality.mpr A.poincare_isDuality
  refine ⟨_, A.poincare.spec, p.u.spec, A.dual.spec_isAV, h,
    (A.spec_isPolarization p.u).mpr p.pol,
    (criterion p A.poincare p.u h ?_ Ω _).mpr rfl⟩
  rw [Biext.linear_poincare, Category.comp_id]

public lemma isDagger_iff {δ} :
    A.spec.IsDagger δ ↔ ∃ p : Polar A, δ = p.dagger Ω := by
  constructor
  · rintro ⟨T, P, u, hT, h, hp, r⟩
    obtain ⟨-, p, -, c⟩ := realizesRosati hT P h u hp
    exact ⟨p, (c _).mp r⟩
  · rintro ⟨p, rfl⟩
    exact p.isDagger

public lemma dagger_exists (A : AV K) : ∃ δ, A.spec.IsDagger δ := by
  obtain ⟨p⟩ := Polar.exists A
  exact ⟨_, p.isDagger⟩

omit [CharZero K] in
public lemma Polar.descends_iff (p : Polar A) {d} :
    A.spec.Descends (p.dagger Ω) d ↔ d = p.dagger K := by
  constructor
  · intro e
    exact LinearMap.ext fun x =>
      geometricC_injective A.toGS A.toGS ((e x).trans (p.descends x).symm)
  · rintro rfl
    exact p.descends

public lemma descends_unique {δ} (h : A.spec.IsDagger δ) :
    ∃! d, A.spec.Descends δ d := by
  obtain ⟨p, rfl⟩ := isDagger_iff.mp h
  exact ⟨_, p.descends, fun _ => p.descends_iff.mp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
