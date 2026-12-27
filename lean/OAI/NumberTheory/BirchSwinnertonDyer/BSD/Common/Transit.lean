module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compare

/-!
# Downward transition among finite-level Selmer groups
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Function CRep

variable {k n m : ℕ} (h : k * n = m)

namespace Slice

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] (M : CRep ℤ Γ)

def down (h : k * n = m) : (lev m).rep M ⟶ (lev n).rep M := by
  let f := k • (lev m).incl M
  have hf (x : (lev m).rep M) : f x ∈ (lev n).cut M := by
    change n • k • x.val = 0
    rw [← mul_smul,mul_comm,h]
    exact x.property
  exact Hom.ofAdd (f.hom.toAddMonoidHom.codRestrict _ hf)
    (fun σ x => Subtype.ext (f.comm σ x)) (f.cont.subtype_mk _)

lemma down_val (x : (lev m).rep M) : ((down M h) x).val = k • x.val := rfl

lemma down_sq :
    down M h ≫ (lev n).incl M = (lev m).incl M ≫ (k • 𝟙 M) := rfl

lemma down_H1 (x : ((lev m).rep M).H1) :
    ((lev n).incl M).H1 ((down M h).H1 x) = k • ((lev m).incl M).H1 x := by
  rw [← LinearMap.comp_apply, ← Hom.H1_comp, down_sq, Hom.H1_comp,
    Hom.H1_nsmul, Hom.H1_id]
  rfl

end Slice

namespace GS

open BSDSpec.Abelian

variable {K : Type} [Field K] [NumberField K] [Places K] (G : GS K)

section
variable [G.LocallyFiniteType]

def selDown (h : k * n = m) : G.SelLev m →+ G.SelLev n :=
  ((Slice.down G.galPts h).H1.toAddMonoidHom.comp (G.selSlice (.lev m)).subtype).codRestrict
    (G.selSlice (.lev n)) fun x => by
      change (Slice.down _ h).H1 x.val ∈ G.selSlice _
      rw [mem_selSlice, Slice.down_H1]
      exact G.sha.nsmul_mem x.property _

lemma val_selDown (x : G.SelLev m) :
    (G.selDown h x).val = (Slice.down _ h).H1 x.val := rfl

lemma selObs_selDown (x : G.SelLev m) :
    G.selObsSlice (.lev n) (G.selDown h x) = k • G.selObsSlice (.lev m) x :=
  Subtype.ext (Slice.down_H1 ..)

lemma mapsBase_down_iff {C C' : Completions K}
    (u : Sel G.spec C (G.spec.ntors m) → Sel G.spec C' (G.spec.ntors n)) :
    Sel.MapsBase (k • 𝟙 G.spec) u ↔
      ∀ x, G.specSelLev C' n (u x) = G.selDown h (G.specSelLev C m x) := by
  refine ((G.match_slice (.lev m)).mapsBase_iff (G.match_slice (.lev n))
    (k • 𝟙 G) (Slice.down _ h) ?_ u).trans ?_
  · rw [Slice.down_sq]; rfl
  refine forall_congr' fun _ => ?_
  symm
  exact Subtype.ext_iff

end

variable [G.FiniteType] [G.IsSmooth] [G.GeomConnected] [NeZero n] [NeZero m]

lemma selDown_selKummer (x : G.pts K) :
    G.selDown h (G.selKummer m x) = G.selKummer n x := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (G.selKummer m x).val
  obtain ⟨t,ht,ht'⟩ := (G.selKummer_eq_mk_iff m x z).mp hz.symm
  symm
  apply Subtype.ext
  rw [val_selDown, ← hz, Hom.H1_mk, selKummer_eq_mk_iff]
  refine ⟨k • t,by rwa [← mul_smul,mul_comm,h],?_⟩
  rw [map_nsmul,← ht']
  rfl

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
