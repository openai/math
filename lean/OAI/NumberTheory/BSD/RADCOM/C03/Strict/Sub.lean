module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Draft
public import OAI.NumberTheory.BSD.RADCOM.Cat.SubTransfer
public import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Strictification: choosing subobjects and quotients

Rename the output object to ensure strict generic compatibility.
For quotients use as roof candidate the input roof followed by
projection. For subobjects use the roof restriction to the preimage,
which also involves a subobject in the domain of the roof; as a
subobject of a bundle this does not require an additional choice of
roof.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

structure Incl (X : D.Ob) (U : D.Cut) (f : D.Arr) : Prop where
  tgt : f.tgt = X
  mono : f.Mono
  im : f.im = U
  eta : R.eta.arr f = (R.eta.ob X).incl (R.eta.cut U)
  full : U = X.full → f = X.id

variable {X : D.Ob} {U : D.Cut}

theorem exists_incl (hu : U ≤ X.full) : ∃ f, R.Incl X U f := by
  by_cases h : U = X.full
  · subst U
    refine ⟨X.id, by wt, by wt, im_id _, ?_, fun _ => rfl⟩
    rwₒ [Map.arr_id, Map.cut_full, StrictZero.incl_full]
  obtain ⟨d,_⟩ := R.J.exists_normal_subData
  obtain ⟨f,t,_,m,e⟩ := d.exists_incl hu
  let j := (R.eta.ob X).incl (R.eta.cut U)
  have tj : j.tgt = R.eta.ob X := tgt_incl ..
  have mj : j.Mono := mono_incl ..

  have a : (R.eta.arr f).im = j.im := by
    rwₒ [← Map.cut_im, e]
    exact (im_incl (by wt)).symm
  obtain ⟨k,s,i,g⟩ := R.rename_iso (X := f.src) (by wt)
    (iso_into (by wt) mj (by wt) a)
  refine ⟨f ⊚ k.inv, by wt, by wt, ?_, ?_, fun h' => (h h').elim⟩
  · rwₒ [i.inv.epi.im_comp, e]
  · change _ = j
    have b : j ⊚ R.eta.arr k = R.eta.arr f := by rwₒ [g, comp_into mj _ a.le]
    have : (R.eta.arr k).tgt = j.src := by rw [g,tgt_into]
    rwₒ [Map.arr_comp, Map.arr_inv, ← b, comp_assoc, Iso.comp_inv, comp_id]

def baseIncl (X : D.Ob) (U : D.Cut) : D.Arr :=
  (R.exists_incl (show U ⊓ X.full ≤ X.full from inf_le_right)).choose

theorem incl_base (hu : U ≤ X.full) : R.Incl X U (R.baseIncl X U) := by
  have h : R.Incl X (U ⊓ X.full) (R.baseIncl X U) := (R.exists_incl inf_le_right).choose_spec
  rwa [inf_of_le_left hu] at h


structure FinalIncl (X : D.Ob) (U : D.Cut) (f : D.Arr) : Prop
    extends R.Incl X U f where
  basic : R.Good X → f = R.baseIncl X U
  roof_eq : ¬R.Good f.src → f ⊚ R.roof f.src =
    R.roof X ⊚ R.baseIncl (R.roof X).src ((R.roof X).comap U)

theorem exists_finalIncl [Std W] (hu : U ≤ X.full) : ∃ f, R.FinalIncl X U f := by
  let f := R.baseIncl X U
  have hf : R.Incl X U f := R.incl_base hu
  have t := hf.tgt
  have m := hf.mono
  by_cases b : R.Good f.src
  · exact ⟨f,hf,fun _ => rfl,fun nb => (nb b).elim⟩
  by_cases h : U = X.full
  · refine ⟨f,hf,fun _ => rfl,fun _ => ?_⟩
    rwₒ [hf.full h, src_id, id_comp, h, comap_full,
      (R.incl_base le_rfl).full rfl, comp_id]
  let n := R.baseIncl (R.roof X).src ((R.roof X).comap U)
  have hn : R.Incl (R.roof X).src ((R.roof X).comap U) n := R.incl_base (by wt)
  have tn := hn.tgt
  have q : (R.roof X ⊚ n).im = f.im := by
    rwₒ [im_comp, hn.im, (R.roof_epi X).map_comap, hf.im]

  obtain ⟨k,s,i,g,r⟩ := R.rename (i := (R.eta.ob f.src).id)
    (epi_into m (by wt) q) (by
      rw [src_into,src_comp]
      exact R.sub_good (by wt) hn.mono (R.roof_good X))
    (by wt) (by wt)
  rw [tgt_into] at s r
  refine ⟨f ⊚ k.inv, ⟨by wt, by wt, ?_, ?_, fun h' => (h h').elim⟩,
    fun gx => (b (R.sub_good (by wt) m gx)).elim, fun _ => ?_⟩
  · rwₒ [i.inv.epi.im_comp,hf.im]
  · have hi : (R.eta.arr k).inv = (R.eta.ob f.src).id := by
      rw [g]
      exact Iso.inv_eq_of_right (by wt) (by wt) (by simp)
    rwₒ [Map.arr_comp, Map.arr_inv, hi, comp_id, hf.eta]
  · rwₒ [src_comp,src_inv,← r b,comp_assoc,← comp_assoc k.inv,
      i.inv_comp,id_comp,comp_into m _ q.le]

@[instance_reducible] def reg [Std W] : D.Reg where
  incl _ _ hu := (R.exists_finalIncl hu).choose
  incl_tgt _ _ hu := (R.exists_finalIncl hu).choose_spec.tgt
  incl_mono _ _ hu := (R.exists_finalIncl hu).choose_spec.mono
  incl_im _ _ hu := (R.exists_finalIncl hu).choose_spec.im


structure Proj (X : D.Ob) (U : D.Cut) (f : D.Arr) : Prop where
  src : f.src = X
  epi : f.Epi
  ker : f.ker = U
  eta : R.eta.arr f = (R.eta.ob X).proj (R.eta.cut U)
  bot : U = ⊥ → f = X.id
  roof_eq : ¬R.Good f.tgt → R.roof f.tgt = f ⊚ R.roof X

theorem exists_proj [Std W] (hu : U ≤ X.full) : ∃ f, R.Proj X U f := by
  by_cases h : U = ⊥
  · subst U
    refine ⟨X.id, by wt, by wt, ker_id _, ?_, fun _ => rfl, fun _ => ?_⟩
    · rwₒ [Map.arr_id,Map.cut_bot,StrictZero.proj_bot]
    · rwₒ [tgt_id,id_comp]
  obtain ⟨d,_⟩ := R.J.exists_normal_quotData
  obtain ⟨f,t,_,e,g⟩ := d.exists_proj hu
  let p := (R.eta.ob X).proj (R.eta.cut U)
  have tp : p.src = R.eta.ob X := src_proj ..
  have a : p.ker = (R.eta.arr f).ker := by
    rwₒ [← Map.cut_ker,g]
    exact ker_proj (by wt)
  have ep : p.Epi := epi_proj ..

  obtain ⟨k,s,i,v,r⟩ := R.rename (p := f ⊚ R.roof X) (by wt)
    (by rw [src_comp]; exact R.roof_src X)
    (iso_outOf ep (by wt) (by wt) a) (by wt)
  rw [tgt_comp] at s r
  refine ⟨k ⊚ f, by wt, by wt, ?_, ?_, fun h' => (h h').elim, ?_⟩
  · rwₒ [i.mono.ker_comp,g]
  · rwₒ [Map.arr_comp,v,outOf_comp _ _ a.ge]
  · rw [tgt_comp, comp_assoc]
    exact fun nb => (r ((R.good_iso (by wt) i).not.mpr nb)).symm

@[instance_reducible] def ab [Std W] : D.Ab where
  toReg := R.reg
  proj _ _ hu := (R.exists_proj hu).choose
  proj_src _ _ hu := (R.exists_proj hu).choose_spec.src
  proj_epi _ _ hu := (R.exists_proj hu).choose_spec.epi
  proj_ker _ _ hu := (R.exists_proj hu).choose_spec.ker

variable [Std W]

theorem incl (hu : U ≤ X.full) : let := R.ab; R.FinalIncl X U (X.incl U) := by
  let := R.ab
  have h : R.FinalIncl X (U ⊓ X.full) (X.incl U) :=
    (R.exists_finalIncl inf_le_right).choose_spec
  rwa [inf_of_le_left hu] at h

theorem proj (hu : U ≤ X.full) : let := R.ab; R.Proj X U (X.proj U) := by
  let := R.ab
  have h : R.Proj X (U ⊓ X.full) (X.proj U) :=
    (R.exists_proj inf_le_right).choose_spec
  rwa [inf_of_le_left hu] at h


theorem strictZero : let := R.ab; D.StrictZero := by
  let := R.ab
  exact ⟨fun _ => R.eq_zero, fun _ => (R.incl le_rfl).full rfl,
    fun _ => (R.proj bot_le).bot rfl⟩

theorem strictSub : let := R.ab; R.eta.StrictSub := by
  let := R.ab
  exact ⟨fun _ _ _ _ hu => (R.incl hu).eta⟩

theorem strictQuot : let := R.ab; R.eta.StrictQuot := by
  let := R.ab
  exact ⟨fun _ _ _ _ hu => (R.proj hu).eta⟩

theorem roof_sub (hu : U ≤ X.full) :
    letI := R.ab
    ¬R.Good (X.sub U) →
    X.incl U ⊚ R.roof (X.sub U) = R.roof X ⊚ (R.roof X).src.incl ((R.roof X).comap U) := by
  let := R.ab
  intro h
  rwₒ [(R.incl _).basic (R.roof_good X)]
  exact (R.incl hu).roof_eq h

theorem roof_quot (hu : U ≤ X.full) :
    letI := R.ab
    ¬R.Good (X.quot U) → R.roof (X.quot U) = X.proj U ⊚ R.roof X :=
  (R.proj hu).roof_eq

end Draft
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
