module

public import OAI.NumberTheory.Langlands.ClosureHom.Open
public import OAI.NumberTheory.Langlands.OpenSubgroup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ClosureHom

open Langlands

variable {K L : Type} [Field K] [Field L] [PerfectField L]
    (f : ClosureHom K L) (h : f.base.Finite)

/-- `galMap` as an isomorphism onto the open subgroup. -/
def openRangeEquiv : AbsGal L ≃ₜ* f.openRange h :=
  let g := f.galMap.codRestrict (f.openRange h) (fun _ => ⟨_, rfl⟩)
  have hi : Function.Injective g :=
    fun _ _ e => f.injective_galMap h (congrArg Subtype.val e)
  have hs : Function.Surjective g :=
    fun ⟨_, hy⟩ => by obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩
  have hc : Continuous g := g.continuous
  have hq := hc.isClosedMap.isQuotientMap hc hs
  (MulEquiv.ofBijective g ⟨hi, hs⟩).toContinuousMulEquiv
    (fun _ => hq.isCoinducing.isOpen_preimage)

@[simp]
lemma openRangeEquiv_coe (τ) : (f.openRangeEquiv h τ : AbsGal K) = f.galMap τ := rfl

@[simp]
lemma galMap_openRangeEquiv_symm (σ) :
    f.galMap ((f.openRangeEquiv h).symm σ) = (σ : AbsGal K) :=
  congrArg Subtype.val ((f.openRangeEquiv h).apply_symm_apply σ)

end OAI.NumberTheory.Langlands.ClosureHom
