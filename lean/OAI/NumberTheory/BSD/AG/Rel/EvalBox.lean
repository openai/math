module
public import OAI.NumberTheory.BSD.AG.Rel.Eval

/-!
# Direct image of a box; embeddings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}


namespace Direct

open Function


def box (H : Line Y.sp) (L : Line X.sp) : Line (Y ×ₛ X).sp :=
  H.pull Map.fst.hom + L.pull Map.snd.hom

theorem nsmul_box (H : Line Y.sp) (L : Line X.sp) (n : ℕ) :
    n • box H L = box (n • H) (n • L) := by simp [box,smul_add]

variable {H : Line Y.sp} (r : Rigid H)
include r

theorem fiber_box (L : Line X.sp) (y : Y.K) : fiber (box H L) y = L := by
  unfold fiber box
  rw [Line.add_pull]
  change H.pull (Map.const y).hom + L = _
  rw [r.pull_const,zero_add]

variable [Basic] [Good X]

theorem uniform_box (L : Line X.sp) : Uniform (box H L).vb := by
  let K (t : X.T) := LinearMap.ker ((LinearMap.proj t).comp (Γ L).subtype)
  obtain ⟨A,hA⟩ := Finset.exists_inf_le K
  refine uniform_vb_iff.mpr ⟨A,fun y f hf h => ?_⟩
  rw [fiber_box r] at hf
  have : (⟨f,hf⟩ : Γ L) ∈ A.inf K := Submodule.mem_finsetInf.mpr h
  exact funext fun t => hA t this

omit [Basic] [Good X] r in
/-- Any sampled section gives a box coefficient map. -/
theorem box_coeff (H : Line Y.sp) (L : Line X.sp) (s : Γ' L) :
    ∃ f : H.vb.pull Map.fst.hom ⟶ᵥ (box H L).vb,
      ∀ y x v, fib f (y,x) v () = v () * s.val x := by
  obtain ⟨_,s,hs,rfl⟩ := s
  have h : (box H L - H.pull Map.fst.hom).Section (Map.snd.hom.val s) := by
    rw [box,add_sub_cancel_left]
    exact hs.pull _
  refine ⟨Line.hom h,fun y x v => ((Line.hom h).fiber_scalar ((Y ×ₛ X).point (y,x)) v).trans ?_⟩
  rw [Line.hom_scalar]
  exact mul_comm ..

theorem ok_box (L : Line X.sp) : OK (box H L).vb := by
  classical
  let I := Fin (Module.finrank k (Γ' L))
  let b : Module.Basis I k (Γ' L) := Module.finBasis k _
  choose f hf using fun i => box_coeff H L (b i)
  let E := VB.pi (fun _ : I => H.vb)
  let D : SecData (box H L) := ⟨E, VB.Hom.copi f⟩
  refine isSec_iff.mp ⟨D,fun y => ?_⟩
  let e : Fib E ≃ (I → k) :=
    { toFun v i := v ⟨i,()⟩
      invFun c iz := c iz.1
      left_inv _ := rfl
      right_inv _ := rfl }
  let j : Fib E ≃ Γ' L := e.trans b.equivFun.symm.toEquiv
  have hj (v : Fib E) : D.row y v = (j v).val := by
    funext x
    let p := (Y ×ₛ X).point (y,x)
    change (VB.Hom.copi f).fiber p v () = (b.equivFun.symm (e v)).val x
    rw [VB.Hom.copi_fiber, Module.Basis.equivFun_symm_apply, Submodule.coe_sum,
      Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hf i y x (fun u => v ⟨i,u⟩)
  rw [fiber_box r]
  constructor
  · intro u v h
    rw [hj,hj] at h
    exact j.injective (Subtype.ext h)
  · ext s
    constructor
    · rintro ⟨v,rfl⟩; rw [hj]; exact (j v).property
    · intro h
      exact ⟨j.symm ⟨s,h⟩,by rw [hj,j.apply_symm_apply]⟩

omit r

/-- Geometric presentation hypothesis used in the kernel argument. -/
def Prepared (Y X : Shape) [Good X] : Prop :=
  ∀ V : VB (Y ×ₛ X).sp, ∃ (W : VB (Y ×ₛ X).sp) (f : V ⟶ᵥ W), f.Inj ∧ OK W ∧ Uniform W

theorem prepared_of_box {H : Line Y.sp} (hr : Rigid H) {L : Line X.sp}
    (h : ∀ V : VB (Y ×ₛ X).sp, ∃ (n d : ℕ)
      (f : V ⟶ᵥ VB.pi (fun _ : Fin d => (n • box H L).vb)), f.Inj) :
    Prepared Y X := by
  intro V
  obtain ⟨n,d,h'⟩ := h V
  rw [nsmul_box] at h'
  obtain ⟨f,hf⟩ := h'
  exact ⟨_,f,hf,(ok_box (hr.nsmul n) _).copies _,(uniform_box (hr.nsmul n) _).copies _⟩

theorem Prepared.uniform (p : Prepared Y X) (V : VB (Y ×ₛ X).sp) : Uniform V :=
  let ⟨_,_,hf,_,hW⟩ := p V
  hW.sub hf

end Direct
end OAI.NumberTheory.BSD.C11.AuxGeom
