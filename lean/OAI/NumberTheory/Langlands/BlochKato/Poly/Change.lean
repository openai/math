module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Common
public import OAI.NumberTheory.Langlands.FRep.SelmerScalar
public import OAI.NumberTheory.Langlands.GaloisLevel

import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteCocyclesBaire

/-! # Coefficient extension of the tower -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open Langlands

open Langlands.FRep Langlands.FinPlace
open scoped TensorProduct

lemma bijective_of_levels {F k V W : Type} [Field F] [NumberField F] [Field k]
    [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    {ρ : Representation k (AbsGal F) V} {σ : Representation k (AbsGal F) W}
    (hρ : ρ.Smooth) (hσ : σ.Smooth) (f : V →ₗ[k] W)
    (h : ∀ l : NFLevel F, ∃ e : ρ.fixed l.emb.range ≃ₗ[k] σ.fixed l.emb.range,
        ∀ x, f x.val = (e x).val) :
    Function.Bijective f := by
  constructor
  · refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
    obtain ⟨l, _, hl⟩ := NFLevel.exists_normal_level (S := {g | ρ g x = x}) (hρ x)
    obtain ⟨e, he⟩ := h l
    let y : ρ.fixed l.emb.range := ⟨x, fun g => hl g.property⟩
    have : e y = 0 := Subtype.ext ((he y).symm.trans hx)
    exact congrArg Subtype.val ((map_eq_zero_iff _ e.injective).mp this)
  · intro x
    obtain ⟨l, _, hl⟩ := NFLevel.exists_normal_level (S := {g | σ g x = x}) (hσ x)
    obtain ⟨e, he⟩ := h l
    obtain ⟨y, hy⟩ := e.surjective ⟨x, fun g => hl g.property⟩
    exact ⟨_, (he y).trans (congrArg Subtype.val hy)⟩

variable {F K k : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [NontriviallyNormedField k] (l : Type) [NormedField l] [NormedAlgebra k l]

section Tower

variable (X : FRep k (AbsGal F))

omit [NumberField F] in
def extGerm : X.Germ →ₛₗ[algebraMap k l] (X.baseChange l).Germ :=
  let g : (AbsGal F → X) →ₛₗ[algebraMap k l] (AbsGal F → X.baseChange l) :=
    { toFun := fun c s => (1 : l) ⊗ₜ[k] c s
      map_add' := fun _ _ => funext fun _ => TensorProduct.tmul_add ..
      map_smul' := fun a c => funext fun s => by
        change (1 : l) ⊗ₜ[k] (a • c s) = algebraMap k l a • ((1 : l) ⊗ₜ[k] c s)
        rw [TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
  X.germBoundaries.liftQ ((X.baseChange l).germ.comp g) (by
    rintro c ⟨x,hx⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, germ_eq_zero]
    exact ⟨(1 : l) ⊗ₜ[k] x, hx.mono fun s hs => by
      change (1 : l) ⊗ₜ[k] c s = _
      rw [hs, TensorProduct.tmul_sub]; rfl⟩)

omit [NumberField F] in
lemma extGerm_germ (c) :
    extGerm l X (X.germ c) = (X.baseChange l).germ (fun g => (1 : l) ⊗ₜ[k] c g) := rfl

lemma extGerm_galAt (i : ClosureHom F K) (c) :
    extGerm l X (X.galAtGerm i c) =
      (X.baseChange l).galAtGerm i ((X.galRes i).extendH1 l c) := by
  apply ((X.baseChange l).galResGerm_bijective i).1
  have h (z) :
      (X.baseChange l).galResGerm i (extGerm l X z) =
        extGerm l (X.galRes i) (X.galResGerm i z) := by
    induction z using Germ.inductionOn
    rfl
  rw [h, galResGerm_at, galResGerm_at]
  induction c using H1.inductionOn
  rfl

variable [PeriodRings] (p : ℕ) [Fact p.Prime]
  [Algebra ℚ_[p] k] [Algebra ℚ_[p] l] [IsScalarTower ℚ_[p] k l]
  (T : Finset (FinPlace F))

def extTower :
    l ⊗[k] (X.selmerTowerSpace p T) →ₗ[l] (X.baseChange l).selmerTowerSpace p T :=
  extendLinear ((extGerm l X).restrict (by
    intro x hx
    obtain ⟨m, c, hc, rfl⟩ := (X.mem_selmerTowerSpace p T x).mp hx
    rw [extGerm_galAt]
    exact (X.baseChange l).selmerLevel_le p T m.emb
      ⟨_, (((X.galRes m.emb).baseChangePair_selmerOver p l _).extend_mem c).mpr hc, rfl⟩))

lemma extTower_tmul (a x) :
    (extTower l X p T (a ⊗ₜ[k] x)).val = a • extGerm l X x := rfl

variable [CompleteSpace k]

lemma extTower_bijective (hf : ∀ m : NFLevel F, (X.galRes m.emb).FiniteCocycles l) :
    Function.Bijective (extTower l X p T) := by
  refine bijective_of_levels
    ((X.smooth_selmerTower p T).extendScalars l)
    ((X.baseChange l).smooth_selmerTower p T) _ fun m => ?_
  let i := m.emb
  let U := above i.base T
  let d := (X.selmerFixedEquiv p T i).baseChange k l _ _ ≪≫ₗ
    (X.selmerTower p T).extendFixed l i.range
  let b := (X.galRes i).baseChangePair_selmerOver p l U
  let g := (X.baseChange l).selmerFixedEquiv p T i
  refine ⟨d.symm ≪≫ₗ b.equiv (hf m) ≪≫ₗ g, fun x => ?_⟩
  obtain ⟨z,rfl⟩ := d.surjective x
  change _ = (g (b.equiv (hf m) (d.symm (d z)))).val
  rw [d.symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add, Submodule.coe_add, map_add, ih, jh, map_add, map_add]; rfl
  | tmul a y =>
    apply Subtype.ext
    change _ = (X.baseChange l).galAtGerm i ((b.equiv (hf m) (a ⊗ₜ[k] y)).val)
    rw [BaseChangePair.equiv_apply]
    change (extTower l X p T (a ⊗ₜ[k] (X.selmerFixedEquiv p T i y).val)).val =
      (X.baseChange l).galAtGerm i (a • (X.galRes i).extendH1 l y)
    rw [extTower_tmul, selmerFixedEquiv_apply, extGerm_galAt, map_smul]

end Tower

variable {H : Type} [Group H] (X : FRep k (H × AbsGal F))

omit [NumberField F] in
lemma extGerm_joint (q z) :
    extGerm l (down X) (joint X q z) =
      joint (X.baseChange l) q (extGerm l (down X) z) := by
  induction z using Germ.inductionOn
  rfl

variable [PeriodRings] (p : ℕ) [Fact p.Prime]
  [Algebra ℚ_[p] k] [Algebra ℚ_[p] l] [IsScalarTower ℚ_[p] k l]

lemma tower_baseChange
    [CompleteSpace k] [IsUltrametricDist k] [IsAlgClosure k l] (hc : (down X).IsContinuous) :
    ((tower p X).baseChange l).Iso (tower p (X.baseChange l)) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have h := extTower_bijective l (down X) p ∅ fun m =>
    IsContinuous.finiteCocycles l (fun x f => (hc x f).comp m.emb.galMap.continuous)
  refine ⟨.mk (.ofBijective _ h) fun q => LinearMap.ext fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add, map_add, ih, jh]
  | tmul a x =>
    apply Subtype.ext
    change a • extGerm l (down X) (joint X q x.val) =
      joint (X.baseChange l) q (a • extGerm l (down X) x.val)
    rw [extGerm_joint, map_smul]

end OAI.NumberTheory.Langlands.BlochKato.Poly
