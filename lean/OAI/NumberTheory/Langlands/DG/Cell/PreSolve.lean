module

public import OAI.NumberTheory.Langlands.DG.Cell.Saddle
public import OAI.NumberTheory.Langlands.DG.DGCat.CycleComp

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory

variable {C : DGCat} {W X Y : C.Obj} (U : ∀ X, Submodule ℚ (C.hom X W))
    (I : ∀ {A B} {x : C.hom B W}, x ∈ U B → ∀ y : C.hom A B, C.comp x y ∈ U A)
include I

theorem pre_boundary (f : C.Z X Y) (g : C.Z Y X)
    (e : C.π g ≫ C.π f = 𝟙 Y)
    {x : C.hom Y W} {n} (hx : Deg n x) (dx : (C.hom _ _).d x = 0)
    (mx : x ∈ U Y) :
    ∃ t, Deg (n-1) t ∧ t ∈ U Y ∧
      C.preChain g W (C.preChain f W x) + (C.hom _ _).d t = x := by
  obtain ⟨t,ht,dt⟩ := C.π_eq_iff.mp (show C.π (C.zid Y) = C.π (C.zcomp f g) from e.symm)
  refine ⟨sign n • C.comp x t,(C.comp_deg hx ht).smul _, Submodule.smul_mem _ _ (I mx t),?_⟩
  change (C.hom _ _).d t = C.id Y - C.comp f.1 g.1 at dt
  rw [C.preChain_apply,C.preChain_apply,C.assoc,map_smul,C.d_comp _ hx,dx,map_zero,
      LinearMap.zero_apply,zero_add,dt,smul_smul,map_sub,C.comp_id]
  simp

theorem pre_solve (f : C.Z X Y) (hf : IsIso (C.π f))
    {n r s} (e : Obstruction (C.preChain f W) n r s)
    (mr : r ∈ U Y) (ms : s ∈ U X) :
    Solvable (C.preChain f W) (U Y) (U X) n r s := by
  obtain ⟨g,hg⟩ := C.π_surjective (inv (C.π f))
  obtain ⟨t,ht,mt,dt⟩ := pre_boundary U I f g
    (by rw [hg, IsIso.inv_hom_id]) e.h₁ e.d₁ mr
  rw [show 1+n-1=n by omega] at ht
  let p := C.preChain g W s + t
  have hp : Deg n p := ((C.preChain g W).deg e.h₂).add ht
  have mp : p ∈ U Y := add_mem (I ms g.1) mt
  have dp : (C.hom _ _).d p = r := by
    unfold p
    rw [map_add,(C.preChain g W).d,e.d₂,dt]
  let q := s - C.preChain f W p
  have hq : Deg n q := e.h₂.sub ((C.preChain f W).deg hp)
  have mq : q ∈ U X := sub_mem ms (I mp f.1)
  have dq : (C.hom _ _).d q = 0 := by
    unfold q
    rw [map_sub,e.d₂,(C.preChain f W).d,dp,sub_self]
  obtain ⟨v,hv,mv,dv⟩ := pre_boundary U I g f
    (by rw [hg, IsIso.hom_inv_id]) hq dq mq
  refine ⟨p+C.preChain g W q,v,hp.add ((C.preChain g W).deg hq),hv,
    add_mem mp (I mq g.1),mv,?_,?_⟩

  · rw [map_add,dp,(C.preChain g W).d,dq,map_zero,add_zero]
  · rw [map_add,add_assoc,dv]
    exact add_sub_cancel ..

omit I in
theorem pre_quasi (f : C.Z X Y) (hf : IsIso (C.π f)) (W) :
    (C.preChain f W).QuasiIso := by
  rw [Chain.quasiIso_iff]
  intro n r s hr dr hs ds
  obtain ⟨u,v,hu,hv,_,_,du,dv⟩ := pre_solve (fun _ => ⊤)
    (fun _ _ => trivial) f hf ⟨hr,hs,dr,ds⟩ trivial trivial
  exact ⟨u,v,hu,hv,du,dv⟩

end Cell
end OAI.NumberTheory.Langlands.DG
