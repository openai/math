module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Replace
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Turning a neutral-category return into a strict return on constants

Purely categorical. Given a functor Φ from the ultrapower to the
original category, and a monoidal isomorphism Φ.diag ≅ H, where H is
strictly monoidal, get a return strictly fixing arrows fixed by H.
-/
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Map Arr

noncomputable section
variable {C D : Sheet} [C.Tensor] [D.Tensor]
  (G : C.Map D) (F : D.Map C) (H : C.Map C)
  [G.Total] [G.Sym] [F.Total] [F.Sym] [H.Total] [H.Sym]

omit [C.Tensor] [D.Tensor] [G.Sym] [F.Sym] [H.Total] [H.Sym] in
private theorem section_for_diag (inj : Function.Injective G.ob)
    (η : (F.comp G).Trans H) (hi : η.IsIso) :
    ∃ s : F.Section, ∀ X, (s.compare.pre G).app X = η.app X := by
  let link (X : C.Ob) : F.Link :=
    ⟨G.ob X, H.ob X, by wt, η.app X, η.on X, hi X (by wt)⟩
  let l := Function.extend G.ob link F.link
  have eq (X) : l (G.ob X) = link X := inj.extend_apply ..
  have src (Y) : (l Y).src = Y := by
    by_cases h : ∃ X, G.ob X = Y
    · obtain ⟨X,rfl⟩ := h
      rw [eq]
    · rw [show l Y = F.link Y from dite_eq_right h]
      wt
  let s : F.Section := ⟨l,fun _ => src _⟩
  refine ⟨s,fun X => ?_⟩
  rwₒ [Trans.pre_app, Section.compare_app,
    show s.l (G.ob X) = link X from eq X]

/-- Strictify the square over an object-injective monoidal functor G,
via objectwise replacement. -/
public theorem replace_along
    [C.Length] [D.Length] [D.Reg] [F.PP] [F.LengthPreserving]
    [G.StrictMul]
    (inj : Function.Injective G.ob)
    (η : (F.comp G).Trans H) (hi : η.IsIso) (hm : η.Monoidal) :
    ∃ (f : D.Map C) (_ : f.Total) (_ : f.Sym) (_ : f.PP) (_ : f.LengthPreserving),
      (∀ X, f.ob (G.ob X) = H.ob X) ∧
      (∀ a, f.arr (G.arr a) = H.arr a) ∧
      f.unit = H.unit ∧
      (∀ X Y, f.split (G.ob X) (G.ob Y) = H.split X Y) := by
  obtain ⟨s,hs⟩ := section_for_diag G F H inj η hi
  let t := (s.compare.pre G).comp (η.inv hi (by intros; wt))
  have mt : t.Monoidal := (s.monoidal_compare.pre G).comp (hm.inv ..)
  have idt : t.IsId := by
    intro X d
    unfold t
    rwₒ [Trans.comp_app, Trans.inv_app, hs, Iso.comp_inv, Trans.tgt_app]
  have len : s.replace.LengthPreserving := by
    apply LengthPreserving.of_rk
    intro X _
    have e := (s.isIso_compare X (by wt)).rk_eq
    rwₒ [Trans.src_app, Trans.tgt_app, F.rk_ob] at e
    exact e.symm
  refine ⟨s.replace, inferInstance, inferInstance, inferInstance, len,
    fun _ => (idt.ob (by wt)).symm, fun _ => (idt.arr (by wt) (by wt)).symm, ?_, ?_⟩
  · rwₒ [idt.unit mt, comp_unit, G.unit_eq_one, ← Ob.id_one, arr_id, comp_id]
  · intro X Y
    rwₒ [idt.split mt, comp_split, G.split_id, arr_id, comp_id]

variable [UPTheory] {ι : Type} (U : Ultrafilter ι)
  [C.Length] [C.Reg] [C.Rectangle] [C.ProductLength]

public theorem ret_of_iso
    (Φ : (UP U (fun _ => C)).Map C)
    [Φ.Total] [Φ.PP] [Φ.LengthPreserving] [Φ.Sym]
    [H.StrictMul]
    (η : (Φ.comp (UP.diag U C)).Trans H) (hi : η.IsIso) (hm : η.Monoidal) :
    ∃ r : C.Ret U, ∀ a, H.arr a = a → r.Keeps a := by
  obtain ⟨f,total,sym,pp,len,ob,arr,unit,split⟩ :=
    replace_along _ Φ H (UP.injective_diag_ob U) η hi hm
  refine ⟨{
    φ := f
    unit := unit.trans H.unit_eq_one
    Fixed X := H.ob X = X
    ob_eq h := (ob _).trans h
    split_eq hx hy := (split _ _).trans (by rwₒ [H.split_id, hx, hy])
  }, fun a ha => ⟨?_, ?_, (arr a).trans ha⟩⟩
  · have h := congrArg Arr.src ha
    rw [src_arr] at h
    exact h
  · have h := congrArg Arr.tgt ha
    rw [tgt_arr] at h
    exact h

end
end OAI.NumberTheory.BSD.RADCOM.Sheet
