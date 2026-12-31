module

public import OAI.NumberTheory.Langlands.FRep.Fixed
public import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Taking invariants of induced representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped _root_.OAI.GroupTheory.Langlands

open Function

variable {k : Type} [Field k] {G H G' H' : Type*} [Group G] [Group H] [Group G'] [Group H']

theorem relIndex_sup_normal (S N : Subgroup G) [N.Normal] :
    S.relIndex (S ⊔ N) = S.relIndex N := by
  rw [sup_comm]
  let e := Subgroup.quotientSubgroupOfEmbeddingOfLE S (show N ≤ N ⊔ S from le_sup_left)
  refine (Nat.card_congr (Equiv.ofBijective e ⟨e.injective, ?_⟩)).symm
  rintro ⟨⟨x,hx⟩⟩
  obtain ⟨n,hn,s,hs,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨n,hn⟩ : N), QuotientGroup.eq.mpr ?_⟩
  change n⁻¹ * (n * s) ∈ S
  rwa [inv_mul_cancel_left]

namespace FRep

open GroupTheory.Langlands

variable (X : FRep k H) (f : H →* G) [f.range.FiniteIndex]

theorem fixed_ker_iso (hf : Surjective f) :
    (X.fixed f.ker).Iso ((X.ind f).comp f) := by
  symm
  let m : ((X.ind f).comp f).Hom (X.fixed f.ker) :=
    { toFun := fun x => ⟨X.indEval f 1 x, fun ⟨h,hh⟩ => by
        change f h = 1 at hh
        change X.ρ h _ = _
        rw [← indEval_apply, hh]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      isIntertwining' := fun h => LinearMap.ext fun x => Subtype.ext (by
        change X.indEval _ _ ((X.ind f).ρ (f h) x) = X.ρ h _
        rw [indEval_ρ, one_mul, indEval_apply]
        rfl) }
  refine ⟨m.ofBijective ⟨?_, ?_⟩⟩
  · intro x y h
    have : X.indEval f 1 x = X.indEval f 1 y := congr_arg Subtype.val h
    refine ind_ext fun g => ?_
    obtain ⟨z,rfl⟩ := hf g
    rw [indEval_apply, indEval_apply, this]
  · intro y
    choose s hs using (show Surjective f from hf)
    let v (g : G) := X.ρ (s g) y.1
    have hv (h : H) : v (f h) = X.ρ h y.1 := by
      let a := s (f h)
      have ha : f a = f h := hs _
      have hk : a⁻¹ * h ∈ f.ker := by simp [ha]
      change X.ρ a _ = _
      conv_lhs => rw [← y.2 ⟨_,hk⟩]
      change X.ρ a (X.ρ (a⁻¹ * h) y.1) = _
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    have hv' (h : H) (g : G) : v (f h * g) = X.ρ h (v g) := by
      obtain ⟨z,rfl⟩ := hf g
      rw [← map_mul, hv, hv, map_mul, Module.End.mul_apply]
    refine ⟨indMk v hv', Subtype.ext ?_⟩
    change X.indEval f 1 (indMk v hv') = _
    rw [indEval_mk, ← map_one f, hv, map_one, Module.End.one_apply]

theorem dim_ind_surjective (hf : Surjective f) :
    (X.ind f).dim = X.fixedDim f.ker :=
  (X.fixed_ker_iso f hf).symm.dim

theorem dim_ind_eq_index_mul_fixedDim :
    (X.ind f).dim = f.range.index * X.fixedDim f.ker := by
  have := finiteIndex_range_of_surjective f.rangeRestrict_surjective
  change (X.ind (f.range.subtype.comp f.rangeRestrict)).dim = _
  rw [← (X.ind_trans _ _).dim, dim_ind _ f.range.subtype_injective,
    dim_ind_surjective _ _ f.rangeRestrict_surjective, f.range.range_subtype, f.ker_rangeRestrict]

theorem fixed_ker_ind {p : G →* G'} [p.range.FiniteIndex] (hp : Surjective p) :
    ((X.ind f).fixed p.ker).Iso ((X.ind (p.comp f)).comp p) :=
  ((X.ind f).fixed_ker_iso p hp).trans ((X.ind_trans f p).comp p)

theorem fixed_ker_ind_square {p : G →* G'} (hp : Surjective p)
    (q : H →* H') [q.range.FiniteIndex] (i : H' →* G') [i.range.FiniteIndex]
    (h : p.comp f = i.comp q) :
    ((X.ind f).fixed p.ker).Iso (((X.ind q).ind i).comp p) := by
  have := finiteIndex_range_of_surjective hp
  refine (X.fixed_ker_ind f hp).trans (Iso.comp p (Iso.trans ?_ (X.ind_trans q i).symm))
  suffices ∀ (u v : H →* G') [u.range.FiniteIndex] [v.range.FiniteIndex],
      u = v → (X.ind u).Iso (X.ind v) from this _ _ h
  rintro u v _ _ rfl
  rfl

theorem fixedDim_ind (N : Subgroup G) [N.Normal] :
    (X.ind f).fixedDim N = (f.range ⊔ N).index * X.fixedDim (N.comap f) := by
  let p := QuotientGroup.mk' N
  have hp : Surjective p := QuotientGroup.mk'_surjective N
  have hk : p.ker = N := QuotientGroup.ker_mk' N
  have := finiteIndex_range_of_surjective hp
  rw [← hk, ← dim_fixed, (X.fixed_ker_ind f hp).dim, dim_comp,
    dim_ind_eq_index_mul_fixedDim, ← MonoidHom.map_range, Subgroup.index_map,
    p.range_eq_top_of_surjective hp, Subgroup.index_top, mul_one]
  rfl

theorem relIndex_mul_fixedDim_ind (N : Subgroup G) [N.Normal] :
    f.range.relIndex N * (X.ind f).fixedDim N =
      f.range.index * X.fixedDim (N.comap f) := by
  rw [fixedDim_ind, ← relIndex_sup_normal, ← mul_assoc, Subgroup.relIndex_mul_index le_sup_left]

end FRep
end OAI.NumberTheory.Langlands
