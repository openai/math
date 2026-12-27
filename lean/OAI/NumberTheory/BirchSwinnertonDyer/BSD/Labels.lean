module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteIce
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Nonzero labels in the absolute theorem
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


namespace P2.Realization

open _root_.CategoryTheory CategoryTheory P3.Vol Probe

variable (R : Realization) (p : Nat.Primes)
private abbrev Unit := R.W.toQ

private def imageAQ : R.AQ →ₗ[ℚ] (Unit R ⟶ Unit R) :=
  AddMonoidHom.toRatLinearMap
    ⟨⟨fun x => (R.W.actAQ x).coeHom.toQ, by rw [map_zero]; simp⟩,
      fun x y => by dsimp; rw [map_add]; simp⟩

private lemma imageAQ_injective : Function.Injective (imageAQ R) :=
  fun _ _ e => R.W.actAQ_injective (End.coeHom_injective (Lat.toQ_injective e))

open QForm
private abbrev Local (v : Place ℚ) := LocalHom v (Unit R) (Unit R)

private abbrev mod (v : Place ℚ) : Module v.Completion (Local R v) := inferInstance

local instance : Module ℝ (Local R (.infinite ratInf)) := mod R (.infinite ratInf)
local instance : Module ℚ_[p] (Local R (.finite p)) := mod R (.finite p)

private def useReal : End R.W.arch →ₗ[ℝ] Local R (.infinite ratInf) where
  toFun x := x.coeHom.hom
  map_add' _ _ := rfl
  map_smul' r x := by
    change (r • x).coeHom.hom = x.coeHom.hom ≫ R.W.toQ.realScalars r
    rw [End.coeHom_smul, Ban.smul_hom, R.W.realScalars_eq]

private def useFinite : R.F p →ₗ[ℚ_[p]] Local R (.finite p) where
  toFun x := (R.fc p x).coeHom
  map_add' x y := by rw [map_add]; rfl
  map_smul' := R.fc_smul p

variable {ι : Type*} {f : ι → R.AQ}

private theorem linearIndependent_archAQ (h : LinearIndependent ℚ f) :
    LinearIndependent ℝ (fun i => R.W.archAQ (f i)) := by
  apply LinearIndependent.of_comp (useReal R)
  convert! linearIndependent_realize (.infinite ratInf)
    (h.map' (imageAQ R) (LinearMap.ker_eq_bot.mpr (imageAQ_injective R)))
  rename_i i
  exact (Lat.realizeMap_toQ (.infinite ratInf) (R.W.actAQ (f i)).coeHom).symm

private theorem linearIndependent_af (h : LinearIndependent ℚ f) :
    LinearIndependent ℚ_[p] (fun i => R.af p (f i)) := by
  apply LinearIndependent.of_comp (useFinite R p)
  convert! linearIndependent_realize (.finite p)
    (h.map' (imageAQ R) (LinearMap.ker_eq_bot.mpr (imageAQ_injective R)))
  rename_i i
  exact (R.fc_af p (f i)).trans (Lat.realizeMap_toQ (.finite p) _).symm

end P2.Realization

public section

open Common _root_.CategoryTheory CategoryTheory Module
open scoped TensorProduct
local notation "Ω" => AlgebraicClosure ℚ

namespace P4.Pool

variable {C : Context} (P : Pool C)

open P3.Vol in
lemma alpha_injective : Function.Injective P.alpha :=
  haveI : Nontrivial C.R.AQ :=
    -- As in `Stock.lean`.
    ⟨1,0,fun h => by
      replace h := congrArg C.R.W.actAQ h
      rw [map_one,map_zero] at h
      simpa using congrArg Lat.Hom.rank (show 𝟙 C.R.W = 0 from h)⟩
  P.alpha.injective

/-- Indeed, applying independence with the images by alpha of a ℚ-basis,
the corresponding ℝ-basis of sector functions has independent images. -/
theorem theta_injective : Function.Injective P.theta := by
  let b := Module.Free.chooseBasis ℚ Ω
  let b' := (b.baseChange ℝ).map ArchSector.tensorEquiv.toLinearEquiv
  change Function.Injective P.theta.toLinearMap
  apply LinearMap.injective_of_linearIndependent b'.span_eq
  have e : P.theta.toLinearMap ∘ b' = (fun i => C.R.W.archAQ (P.alpha (b i))) := by
    funext i
    change P.theta (ArchSector.tensorEquiv (b.baseChange ℝ i)) = _
    rw [Basis.baseChange_apply, ArchSector.tensorEquiv_apply,
      ArchSector.tensor_tmul, one_smul, theta_eval]
  rw [e]
  exact C.R.linearIndependent_archAQ
    (b.linearIndependent.map' P.alpha.toLinearMap
      (LinearMap.ker_eq_bot.mpr P.alpha_injective))

end P4.Pool

namespace Common.GS.Ambient
open P4 Log

variable {K : Type} [Field K] [NumberField K] {C : Context}

section
open Hodge
variable {p : Nat.Primes} (L : Base p)
    (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ) (σ : K →ₐ[ℚ] L)

/-- Every finite label occurs. Not just in the splitting case.
On a ℚ-basis of K use independence first over ℚ_p and then in L;
the component idempotent is a nontrivial linear combination via trace dual. -/
theorem frost_live : (frost L P j σ).scalar 1 ≠ 0 := by
  let b := Module.finBasis ℚ K
  have h : LinearIndependent L
      (fun i => includeF L C (C.R.af p (P.alpha (j (b.traceDual i))))) :=
    Flat.linearIndependent_one_tmul
      (C.R.linearIndependent_af p
        (b.traceDual.linearIndependent.map' (P.alpha.comp j).toLinearMap
          (LinearMap.ker_eq_bot.mpr (P.alpha_injective.comp j.injective))))
  intro z
  rw [frost,Timbre.split_one,Timbre.flash] at z
  replace z := congrArg (fun f => f.matrix () ()) z
  rw [Raw.matrix_sum, Matrix.sum_apply] at z
  let i : Fin (finrank ℚ K) := ⟨0,finrank_pos⟩
  exact ((map_ne_zero σ).mpr (b.ne_zero i)) (Fintype.linearIndependent_iff.mp h (σ ∘ b) z i)
end

open scoped Classical
variable (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ) (σ : K →ₐ[ℚ] ℂ)

theorem prism_live_iff_sector :
    (prism P j σ).scalar 1 ≠ 0 ↔ ∃ γ : ArchSector, γ.emb.comp j = σ := by
  change P.thetaHom (light j σ 1) ≠ 0 ↔ _
  constructor
  · intro h
    by_contra! H
    have z : light j σ 1 = 0 :=
      LocallyConstant.ext fun γ => (light_apply ..).trans (ite_eq_right (H γ))
    rw [z, ← P.thetaMap_apply, map_zero] at h
    exact h rfl
  · rintro ⟨γ,rfl⟩ z
    replace z := congrArg (fun f => f.matrix () ()) z
    change P.theta _ = 0 at z
    replace z := P.theta_injective (z.trans (map_zero P.theta).symm)
    replace z := DFunLike.congr_fun z γ
    rw [light_apply,ite_eq_left rfl] at z
    exact one_ne_zero z

private lemma extend :
    ∃ g : GalAbs ℚ, ∀ x, qbarComplex (g (j x)) = σ x := by
  let := j.toRingHom.toAlgebra
  let := σ.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K Ω := .tower_top (K := ℚ) _
  let τ : Ω →ₐ[K] ℂ := IsAlgClosed.lift
  obtain ⟨g,h⟩ := exists_gal_precomp qbarComplex (τ.restrictScalars ℚ)
  exact ⟨g,fun x => (h _).trans (τ.commutes x)⟩

private lemma gal_neg_I {g : GalAbs ℚ}
    (h : g iQbar ≠ iQbar) : g iQbar = -iQbar := by
  have : (g iQbar)^2 = iQbar^2 := by rw [← map_pow, iQbar_sq, map_neg, map_one]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp this).resolve_left h

/-- At infinity exactly the labels agreeing on i (all if i isn't in K). Thus
at least one per conjugate pair. -/
theorem prism_live_iff :
    (prism P j σ).scalar 1 ≠ 0 ↔ ∀ x, j x = iQbar → σ x = Complex.I := by
  rw [prism_live_iff_sector]
  constructor
  · rintro ⟨γ,rfl⟩ x hx
    rw [AlgHom.comp_apply,hx,ArchSector.emb_I]
  intro H
  obtain ⟨g,h⟩ := extend j σ
  by_cases hi : g iQbar = iQbar
  · exact ⟨⟨g,hi⟩,AlgHom.ext h⟩
  have hi' : iQbar ∉ j.fieldRange := by
    rintro ⟨x,hx⟩
    apply hi
    apply qbarComplex.injective
    change qbarComplex _ = qbarComplex _
    change j x = _ at hx
    rw [qbarComplex_iQbar, ← hx, h, H x hx]
  rw [← InfiniteGalois.fixedField_fixingSubgroup j.fieldRange,
    IntermediateField.mem_fixedField_iff] at hi'
  push Not at hi'
  obtain ⟨g',hg',hne⟩ := hi'
  have hi'' : (g*g') iQbar = iQbar := by
    rw [AlgEquiv.mul_apply,gal_neg_I hne,map_neg,gal_neg_I hi,neg_neg]

  refine ⟨⟨g*g',hi''⟩, AlgHom.ext fun x => ?_⟩
  change qbarComplex (g (g' (j x))) = _
  rw [show g' (j x) = j x from hg' ⟨j x,x,rfl⟩, h]

end Common.GS.Ambient
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
