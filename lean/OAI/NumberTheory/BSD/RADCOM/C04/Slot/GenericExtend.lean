module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap

/-!
# Generic morphism extension

A tape morphism extends iff evaluation kernels are respected eventually
in width, separately for each box. Generic version; also uniqueness both
integral and generic.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Arr Filter

namespace RFLaws

variable {C : Sheet} {P : GoodSet} {F G : C.RF}
  (h : F.RFLaws P) (k : G.RFLaws P)
  (epi : ∀ B, ∀ᶠ w in atTop, (F.eval B w).Epi)
  (sep : ∀ B, (G.slot B).TailSep)
include h epi

include sep in
theorem hom_ext {f g : SlotV → C.Arr} (hf : F.IsHom G f) (hg : F.IsHom G g)
    (eq : ∀ w, f (.tape w) = g (.tape w)) :
    f = g := by
  funext i
  cases i with
  | tape w => exact eq w
  | slot B w =>
    exact congrFun ((sep B).ext_cancel (hf.slot B) (hg.slot B)
      (h.eval_hom B) (epi B) (fun w ↦ by rw [hf.eval, hg.eval, eq])) w

include k sep in
theorem isHom_of_eval {m : SlotV → C.Arr}
    (tape : F.tape.IsHom G.tape (fun w ↦ m (.tape w)))
    (slot : ∀ B, (F.slot B).IsHom (G.slot B) (fun w ↦ m (.slot B w)))
    (eval : ∀ B w, m (.slot B w) ⊚ F.eval B w = G.eval B w ⊚ m (.tape w)) :
    F.IsHom G m := by
  refine isHom_rf tape slot eval ?_
  intro B A w
  by_cases le : A ≤ B
  · refine congrFun ((sep A).ext_cancel ((slot A).comp (h.res_hom B A))
      ((k.res_hom B A).comp (slot B)) (h.eval_hom B) (epi B) (fun u ↦ ?_)) w
    rw [comp_assoc, h.res_eval le, eval, comp_assoc, eval, ← comp_assoc, k.res_eval le]
  · rw [h.res_zero le, k.res_zero le, comp_zero, zero_comp,
      (slot A |>.on w).tgt, (slot B |>.on w).src]

include k in
theorem extend (iso : ∀ B, ∃ p, (G.slot B).IsoRad p)
    {t : ℝ → C.Arr} (ht : F.tape.IsHom G.tape t)
    (ker : ∀ B, ∀ᶠ w in atTop, (t w).map (F.eval B w).ker ≤ (G.eval B w).ker) :
    ∃ m, F.IsHom G m ∧ ∀ w, m (.tape w) = t w := by
  choose p i using iso
  have sep B := (i B).tailSep (k.valid.slot B)
  have ex B := (i B).factor (h.slot_laws B) (k.slot_laws B) (h.eval_hom B)
    ((k.eval_hom B).comp ht) (epi B) ((ker B).mono fun w le ↦ by
      rwₒ [ker_comp, ← Arr.map_le_iff_le_comap]
      exact le)
  choose m hom eq using ex
  let f : SlotV → C.Arr
    | .tape w => t w
    | .slot B w => m B w
  exact ⟨f, h.isHom_of_eval k epi sep ht hom eq, fun _ ↦ rfl⟩

end RFLaws

variable {W : Coh} {P : GoodSet} {F G : W.C.RF}

theorem IsHom.generic_map_evalKer {f : SlotV → W.G.Arr}
    (hf : (W.η.table F).IsHom (W.η.table G) f) (h : F.Valid) (k : G.Valid)
    (B : Box) (w : ℝ) :
    (f (.tape w)).map (F.evalKer B w) ≤ G.evalKer B w := by
  unfold evalKer
  have on : f (.tape w) :ₒ W.η.ob (F.T w) ⟶ W.η.ob (G.T w) := hf.on _
  have sq := hf.eval B w
  rw [eval_table, eval_table] at sq
  rwₒ [Arr.map_le_iff_le_comap, ← ker_comp, ← sq]
  exact ker_le_ker_comp ..

theorem IsHom.map_evalKer {f : SlotV → W.C.Arr}
    (hf : F.IsHom G f) (h : F.Valid) (k : G.Valid) (B : Box) (w : ℝ) :
    (W.η.arr (f (.tape w))).map (F.evalKer B w) ≤ G.evalKer B w :=
  (hf.map W.η h k).generic_map_evalKer h k B w

theorem IsTape.generic_tailSep {X : W.C.Radial} (h : X.IsTape P) :
    (W.η.table X).TailSep where
  valid := h.valid.map _
  mono u := by
    obtain ⟨p,hp⟩ := P.exists_mem
    exact ((eventually_ge_atTop u).mono fun _ hw ↦ ⟨p,h.mono_arr_rad W.η hp hw⟩).frequently

namespace PeriodRF
variable [W.Here] (h : F.PeriodRF P)
include h

theorem generic_tailSep (B : Box) : (W.η.table (F.slot B)).TailSep :=
  let ⟨_,hp⟩ := P.exists_mem
  (h.generic_isoRad hp B).tailSep ((h.valid.slot B).map _)

variable (k : G.PeriodRF P)
include k

theorem generic_extend {t : ℝ → W.G.Arr}
    (ht : (W.η.table F.tape).IsHom (W.η.table G.tape) t)
    (ker : ∀ B, ∀ᶠ w in atTop, (t w).map (F.evalKer B w) ≤ G.evalKer B w) :
    ∃ f, (W.η.table F).IsHom (W.η.table G) f ∧ ∀ w, f (.tape w) = t w :=
  let ⟨p,hp⟩ := P.exists_mem
  (h.toRFLaws.map W.η).extend (k.toRFLaws.map W.η) h.eventually_epi_eval
    (fun B ↦ ⟨p,k.generic_isoRad hp B⟩) ht ker

theorem generic_hom_ext {f g : SlotV → W.G.Arr}
    (hf : (W.η.table F).IsHom (W.η.table G) f) (hg : (W.η.table F).IsHom (W.η.table G) g)
    (eq : ∀ᶠ w in atTop, f (.tape w) = g (.tape w)) :
    f = g :=
  (h.toRFLaws.map W.η).hom_ext h.eventually_epi_eval k.generic_tailSep hf hg
    (congrFun (k.tape.generic_tailSep.ext hf.tape hg.tape eq))

theorem hom_ext {f g : SlotV → W.C.Arr}
    (hf : F.IsHom G f) (hg : F.IsHom G g)
    (eq : ∀ᶠ w in atTop, f (.tape w) = g (.tape w)) :
    f = g := by
  have e := h.generic_hom_ext k (hf.map W.η h.valid k.valid) (hg.map W.η h.valid k.valid)
    (eq.mono fun _ he ↦ congrArg W.η.arr he)
  exact funext fun i ↦ (k.bundle i).ext (hf.on i) (hg.on i) (congrFun e i)

end PeriodRF
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
