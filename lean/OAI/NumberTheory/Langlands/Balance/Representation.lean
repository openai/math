module

public import OAI.NumberTheory.Langlands.Balance.Good
import OAI.NumberTheory.Langlands.Balance.Perron
public import OAI.NumberTheory.Langlands.FRepMatrix
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Sample

/-!
## Semisimplicity gives eventual balance via simple decomposition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Balance

open _root_.Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

open FRep

variable {G : Type*} [Group G] {m n k : Type}
  [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k]

@[instance_reducible]
def rep (f : G →* GLm n) : FRep ℂ G := ofMatrix ((Units.coeHom _).comp f)

theorem rho (f : G →* GLm n) (g) (x : n → ℂ) :
    (rep f).ρ g x = (f g).val *ᵥ x := rfl

theorem rep_dim (f : G →* GLm n) : (rep f).dim = Fintype.card n :=
  Module.finrank_fintype_fun_eq_card ℂ (η := n)

theorem exists_rep (X : FRep ℂ G) : ∃ f : G →* GLm (Fin X.dim), X.Iso (rep f) := by
  let b := Module.finBasis ℂ X
  exact ⟨(X.toMatrix b).toHomUnits, X.iso_ofMatrix b⟩

variable {f h : G →* GLm n}

theorem mat_unit (e : (n → ℂ) ≃ₗ[ℂ] (n → ℂ)) :
    IsUnit (LinearMap.toMatrix' e.toLinearMap) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y h
  apply e.injective
  simpa only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe] using h

private theorem change_basis (hf : Good f) (i : (rep h).Iso (rep f)) : Good h := by
  obtain ⟨e⟩ := i
  let p := (mat_unit e.toLinearEquiv).unit
  apply hf.conjugate p
  refine MonoidHom.ext fun g => ?_
  rw [conj_apply, mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, show p.val = LinearMap.toMatrix' (show
    (n → ℂ) →ₗ[ℂ] (n → ℂ) from e.toLinearEquiv.toLinearMap) from rfl]
  refine ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  exact e.comm g _

theorem Good.iso {h : G →* GLm m} (hf : Good f) (i : (rep h).Iso (rep f)) : Good h := by
  have c := i.dim
  rw [rep_dim, rep_dim] at c
  let e := Fintype.equivOfCardEq c.symm
  let r : GLm n →* GLm m := Units.map (reindexAlgEquiv ℂ ℂ e).toAlgHom.toMonoidHom
  have hr (x) : r (star x) = star (r x) := Units.ext (by ext; rfl)
  apply change_basis (hf.map r hr)
  apply i.trans
  refine ⟨FRep.Equiv.mkOf _ _ (LinearEquiv.funCongrLeft ℂ ℂ e.symm) (fun g x => ?_)⟩
  change ((f g).val *ᵥ x) ∘ e.symm =
    (f g).val.submatrix e.symm e.symm *ᵥ (x ∘ e.symm)
  rw [submatrix_mulVec_equiv]; simp [Function.comp_assoc]

private theorem atomic (simp : ∀ S : (rep f).Subrep, S = ⊥ ∨ S = ⊤) : Good f := by
  obtain ⟨l, hl⟩ := exists_sample ℂ (fun g => (f g).val)
  refine ⟨l, fun L le => balance (f := ⇑f) ?_⟩
  intro x M hM hx
  let U : Submodule ℂ (n → ℂ) := {
    carrier := {y | ∀ g, M *ᵥ (f g).val *ᵥ y = 0}
    add_mem' := fun hy hz g => by rw [mulVec_add, mulVec_add, hy g, hz g, add_zero]
    zero_mem' := fun _ => by rw [mulVec_zero, mulVec_zero]
    smul_mem' := fun c _ hy g => by rw [mulVec_smul, mulVec_smul, hy g, smul_zero]
  }
  let S : (rep f).Subrep := ⟨U, fun g y hy h => by
    rw [rho, mulVec_mulVec y, ← Units.val_mul, ← map_mul]
    exact hy _⟩
  rcases simp S with e|e
  · have hy : (show (rep f) from x) ∈ S := hl (fun N => M *ᵥ N *ᵥ x = 0)
      (fun g hg => hx g (le hg)) (by rw [zero_mulVec, mulVec_zero])
      (fun _ _ h k => by rw [add_mulVec, mulVec_add, h, k, add_zero])
      (fun _ _ h => by rw [smul_mulVec, mulVec_smul, h, smul_zero])
    rw [e] at hy; exact hy
  · have z (y : rep f) : M *ᵥ y = 0 := by
      have hy : y ∈ S := by rw [e]; trivial
      simpa using hy 1
    exact (hM (ext_of_mulVec_single fun i => by rw [zero_mulVec]; exact z _)).elim

private def block : GLm m × GLm n →* GLm (m ⊕ n) :=
  MonoidHom.toHomUnits {
    toFun x := fromBlocks x.1.val 0 0 x.2.val
    map_one' := fromBlocks_one
    map_mul' := fun x y => by simp [fromBlocks_multiply] }

private theorem block_star (x : GLm m × GLm n) :
    block (star x) = star (block x) := by
  apply Units.ext
  change fromBlocks x.1.valᴴ 0 0 x.2.valᴴ = (fromBlocks x.1.val 0 0 x.2.val)ᴴ
  rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]

private theorem block_iso (a : G →* GLm m) (b : G →* GLm n) :
    (rep (block.comp (a.prod b))).Iso ((rep a).prod (rep b)) := by
  refine ⟨FRep.Equiv.mkOf _ _ (LinearEquiv.sumArrowLequivProdArrow m n ℂ ℂ) ?_⟩
  intro g x
  rw [rho, show ((block.comp (a.prod b)) g).val =
    fromBlocks (a g).val 0 0 (b g).val from rfl,
    fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)

private def Pre (X : FRep ℂ G) : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] (f : G →* GLm n), (rep f).Iso X → Good f

private theorem pre {X : FRep ℂ G} (h : X.Semisimple) : Pre X := by
  refine h.induction (P := Pre) ?_ ?_ ?_
  · intro X Y e h n _ _ f i
    exact h f (i.trans e.symm)
  · intro n _ _ f i
    have c := i.dim
    rw [rep_dim, dim_zero] at c
    have := Fintype.card_eq_zero_iff.mp c
    exact ⟨[], fun _ _ => ⟨1, PD.ext (Subsingleton.elim ..)⟩⟩
  · intro X Y sx _ ih n _ _ f i
    obtain ⟨a, ha⟩ := exists_rep X
    obtain ⟨b, hb⟩ := exists_rep Y
    have ga : Good a := atomic (ha.simple.mp sx).eq_bot_or_top
    apply (Good.map₂ block block_star ga (ih b hb.symm)).iso
    exact i.trans ((ha.prod hb).trans (block_iso a b).symm)

theorem good (hf : (rep f).Semisimple) : Good f :=
  pre hf f (Iso.refl _)

end OAI.NumberTheory.Langlands.Balance
