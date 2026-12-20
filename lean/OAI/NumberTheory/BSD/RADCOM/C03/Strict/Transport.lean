module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Sub
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Tag
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.SES

/-!
# Strictification: transport Coh axioms to the equivalent sheet
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

open OAI.NumberTheory.HeckeWeil.AR

section
variable [D.Ab]

def charge : D.Charge :=
  Charge.ofSES (W.d ∘ R.J.ob) fun f g h => by
    have e := W.d_shortExact (R.J.shortExact_arrT h)
    rw [Map.tgt_arr,Map.src_arr,Map.tgt_arr,h.mid] at e
    exact e.symm

theorem charge_obj (X) : R.charge.obj X = W.d (R.J.ob X) :=
  Charge.ofSES_obj ..

omit [D.Ab] in
theorem rank (X) : (R.eta.ob X).rk = W.r (R.J.ob X) := by
  have t := R.bridge.on X
  have h := (R.bridge_iso X (by wt)).rk_eq
  rw [t.src,t.tgt] at h
  exact h.symm

theorem vanishing {X : D.Ob} {U} (hu : U ≤ X.full) :
    R.eta.cut U = ⊥ ↔ W.η.cut (R.J.cut U) = ⊥ := by
  have i := X.mono_incl U
  rw [← im_incl hu, Map.cut_imT, Map.cut_imT, Map.cut_imT, ← Cut.len_eq_zero,
    ← Cut.len_eq_zero (U := (W.η.arr (R.J.arr (X.incl U))).im),
    len_im,len_im, (R.eta.mono_arrT i).len_eq, (W.η.mono_arrT (R.J.mono_arrT i)).len_eq,
    Map.src_arr,Map.src_arr,Map.src_arr,R.rank,rk_eta]


omit [D.Ab] in
theorem bot {X : D.Ob} {U} (hu : U ≤ X.full) :
    R.J.cut U = ⊥ ↔ U = ⊥ := by
  rwₒ [← R.J.cut_bot,Map.cut_inj _ _ hu]

theorem bundle_iff (X : D.Ob) :
    R.Good X ↔ ∀ ⦃U⦄, U ≤ X.full → R.eta.cut U = ⊥ → U = ⊥ := by
  rw [Good,W.bundle_iff]
  refine ⟨fun h _ hu e => (R.bot hu).mp (h (by wt) ((R.vanishing hu).mp e)), ?_⟩
  intro h V v e
  obtain ⟨U,u,rfl⟩ := R.J.cut_surj (by wt) v
  exact (R.bot u).mpr (h u ((R.vanishing u).mpr e))

theorem pos (X : D.Ob) (h : (R.eta.ob X).rk = 0)
    (ne : X.full ≠ ⊥) : 0 < R.charge.obj X := by
  rw [charge_obj]
  rw [R.rank] at h
  apply W.tor_pos h
  rw [← R.J.cut_fullT]
  exact (R.bot le_rfl).not.mpr ne


theorem torsion (X : D.Ob) :
    ∃ U, U ≤ X.full ∧ R.eta.cut U = ⊥ ∧ R.Good (X.quot U) := by
  obtain ⟨V,v,e,b⟩ := W.exists_torsion (R.J.ob X)
  obtain ⟨U,u,rfl⟩ := R.J.cut_surj (by wt) v
  refine ⟨U,u,(R.vanishing u).mpr e,?_⟩
  have h := W.bundle_iso ((R.J.link X).quot U).iso_on
    ((R.J.link X).quot U).isIso
  rwₒ [Map.Link.src_quot,Map.Link.tgt_quot,Map.src_link,Map.tgt_link,
    Map.link_cut] at h
  exact h.mpr b

omit [D.Ab] in
theorem cover (X : D.Ob) : ∃ p : D.Arr, p.tgt = X ∧ R.Good p.src ∧ p.Epi := by
  obtain ⟨p,t,b,e⟩ := W.exists_cover (R.J.ob X)
  obtain ⟨l,h⟩ := Map.EssSurj.ess_surj (F := R.J) p.src
  obtain ⟨q,v,k⟩ := R.J.arr_surj (X := l.src) (Y := X) (by wt) (by wt)
    (g := p ⊚ l.iso) (by wt)
  refine ⟨q,v.tgt,?_,?_⟩
  · rw [Good,v.src,W.bundle_iso l.iso_on l.isIso,h]
    exact b
  · rwₒ [← R.J.epi_arr_iff,k]
    wt


omit [D.Ab] in
theorem flat {X : D.Ob} (b : R.Good X) : X.Flat := by
  intro f g h
  have t := h.mid
  rwₒ [← Map.Link.exact_arr_iff (R.J.link f.src * R.J.link X)
    (R.J.link f.tgt * R.J.link X) (R.J.link g.tgt * R.J.link X),
    Map.Link.arr_mul, Map.Link.arr_mul, Map.link_arr, Map.link_arr,
    Map.link_arr, R.J.arr_id]
  exact (Bundle.flat b) (R.J.exact_arrT h)

def overOfAb [Std W] [D.RightExact] [D.Rectangle] : Over W.G where
  C := D
  η := R.eta
  charge := R.charge
  Bundle := R.Good
  bundle_iff := R.bundle_iff
  pos := R.pos
  torsion := R.torsion
  cover := R.cover
  one := (W.bundle_iso R.J.unit_on R.J.iso_unit).mpr W.bundle_one
  mul := R.good_mul
  flat := R.flat
  d_mul {A} h B := by
    rw [charge_obj,charge_obj,charge_obj,R.rank,R.rank]
    rwₒ [W.d_iso (R.J.split_on ..), W.d_mul h]

end


variable [Std W] [D.RightExact] [D.Rectangle]

def over : Over W.G :=
  let := R.ab
  R.overOfAb

omit [D.RightExact] [D.Rectangle] in
theorem strict_eta :
    letI := R.ab
    let := R.tag
    R.eta.Strict := by
  let := R.ab
  let := R.tag
  exact { toStrictSub := R.strictSub, toStrictQuot := R.strictQuot,
          toStrictTag := R.strictTag }

@[instance_reducible] def strict : R.over.coh.Strict where
  tag := R.tag
  zero := R.strictZero
  strict := R.strict_eta
  roof := R.roof
  roof_tgt := R.roof_tgt
  roof_src := R.roof_src
  roof_epi := R.roof_epi
  roof_id := R.roof_id
  rename := R.rename
  compare := R.compare
  roof_mul := R.roof_mul
  roof_plus := R.roof_plus
  roof_tag := R.roof_entry
  roof_quot := R.roof_quot
  roof_sub := R.roof_sub

end Draft
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
