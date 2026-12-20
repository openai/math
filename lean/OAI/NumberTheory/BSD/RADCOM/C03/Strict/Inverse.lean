module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Transport
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Signature
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-!
# Strictification: return map with generic equality

Choose links for the equivalence J whose comparisons go under η to
the specified bridge comparing ηJ to new eta. Existence uses the
rename flexibility. Then the quasi-inverse using those links returns
exactly along the generic functor, including splitting comparisons.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Draft
variable {W : Coh} {D : Sheet} [D.Tensor] (R : Draft W D)

@[wt] theorem bridge_src (X) : (R.bridge.app X).src = W.η.ob (R.J.ob X) :=
  (R.bridge.on X).src
@[wt] theorem bridge_tgt (X) : (R.bridge.app X).tgt = R.eta.ob X :=
  (R.bridge.on X).tgt
@[wt] theorem bridge_app_iso (X) : (R.bridge.app X).Iso := R.bridge_iso X (by wt)

theorem natural (f) :
    R.eta.arr f ⊚ R.bridge.app f.src =
      R.bridge.app f.tgt ⊚ W.η.arr (R.J.arr f) :=
  R.bridge.natural' f (by wt) (by wt)


theorem exists_inverseLink (A) :
    ∃ l : R.J.Link, l.tgt = A ∧ W.η.arr l.iso = R.bridge.app l.src := by
  obtain ⟨l,t⟩ := Map.EssSurj.ess_surj (F := R.J) A
  obtain ⟨f,s,i,e⟩ := R.rename_iso (X := l.src)
    (i := W.η.arr l.iso ⊚ (R.bridge.app l.src).inv) (by wt) (by wt)
  refine ⟨⟨f.tgt,A,by wt,l.iso ⊚ (R.J.arr f).inv,by wt,by wt⟩,rfl,?_⟩
  change W.η.arr (l.iso ⊚ _) = R.bridge.app f.tgt
  have h := R.natural f
  rwₒ [s,e,comp_assoc,(R.bridge_app_iso _).inv_comp,comp_id] at h
  rwₒ [Map.arr_comp,Map.arr_inv,h,comp_assoc,Iso.comp_inv,comp_id]

variable {c : W.C.Map D} [c.Sym] [c.Total]

/-- The desired property of the quasi-inverse counit. -/
structure GoodCounit (ε : (R.J.comp c).Trans W.C.idMap) : Prop where
  iso : ε.IsIso
  monoidal : ε.Monoidal
  aligned (A) : W.η.arr (ε.app A) = R.bridge.app (c.ob A)


namespace GoodCounit
variable {R}
variable {ε : (R.J.comp c).Trans W.C.idMap} (h : R.GoodCounit ε)
include h

omit [c.Total] in
theorem eta_ob (A) : R.eta.ob (c.ob A) = W.η.ob A := by
  have q := congrArg Arr.tgt (h.aligned A).symm
  rwa [bridge_tgt,Map.tgt_arr,(ε.on A).tgt,Map.inclusion_ob] at q

theorem eta_arr (f) : R.eta.arr (c.arr f) = W.η.arr f := by
  have t := h.eta_ob f.src
  have x := ε.on f.src
  have y := ε.on f.tgt
  apply (R.bridge_app_iso (c.arr f).src).epi.cancel (by wt) (by wt)
  rwₒ [R.natural,Map.tgt_arr,Map.src_arr,← h.aligned,← h.aligned,
    ← Map.arr_comp,← Map.arr_comp]
  exact congrArg W.η.arr (ε.natural' f (by wt) (by wt)).symm


omit [c.Total] in
theorem eta_unit (m : R.bridge.Monoidal) :
    R.eta.arr c.unit = W.η.unit := by
  have t := h.eta_ob 1
  apply (R.bridge_app_iso c.unit.src).epi.cancel (by wt) (by wt)
  have x := ε.on 1
  have a := m.unit
  have b := h.monoidal.unit
  rwₒ [Map.unit_eq_one,one_comp,Map.comp_unit] at a b
  rwₒ [R.natural,Map.src_unit,Map.tgt_unit,a,← h.aligned,b,comp_assoc,
    ← Map.arr_comp]

theorem eta_split (m : R.bridge.Monoidal) (A B) :
    R.eta.arr (c.split A B) = W.η.split A B := by
  have t := h.eta_ob (A * B)
  apply (R.bridge_app_iso (c.split A B).src).epi.cancel (by wt) (by wt)
  have x := ε.on A
  have y := ε.on B
  have z := ε.on (A * B)
  have a := m.split (c.ob A) (c.ob B) (by wt) (by wt)
  have b := h.monoidal.split A B (by wt) (by wt)
  rwₒ [Map.split_id,id_comp,Map.comp_split] at a b
  rwₒ [R.natural,Map.src_split,Map.tgt_split,a,← h.aligned,
    ← h.aligned,← h.aligned,b]

  rwₒ [comp_assoc,comp_assoc,← comp_assoc,Map.split_nat_on _ _ _ (Y := A) (W := B),
    comp_assoc, ← Map.arr_comp (f := R.J.arr (c.split A B)), ← Map.arr_comp]

variable [Std W] [D.RightExact] [D.Rectangle] [c.PP] [c.IsEquiv]

theorem replacement (m : R.bridge.Monoidal) : Nonempty (Replacement W) := by
  refine ⟨@Replacement.mk W R.over R.strict c (inferInstance : c.Total) (inferInstance : c.PP)
    (inferInstance : c.Sym) (inferInstance : c.IsEquiv) h.eta_ob h.eta_arr
    (h.eta_unit m) (h.eta_split m) ?_ ?_⟩
  · exact fun A => W.bundle_iso (ε.on A) (h.iso A (by wt))
  · let := R.ab
    intro A
    change R.charge.obj (c.ob A) = _
    rw [charge_obj]
    exact W.d_iso (ε.on A) (h.iso A (by wt))

end GoodCounit
end Draft
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
