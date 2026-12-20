module

public import OAI.NumberTheory.BSD.C06.XP.Split
public import OAI.NumberTheory.BSD.C06.XP.Decode
public import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Comparison between base and split at zero

Also compatibility of frame splitting with the ratio isomorphisms.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem
public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}

variable [stage.GradeAPI] [EncodeAPI]

namespace XP
variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F : ∀ i, LexMod (widthChart E (s i)) C}
  {G : LexMod (widthChart E t) C}

variable {M M' : Line (stage E Kalg true t)}
variable {L L' : ∀ i, Line (stage E Kalg true (s i))}
variable (x : IsBox F G) (h : FParts s t)

omit [stage.GradeAPI] in
include h in
theorem parts_rel_square
    (eq : M = ∑ i, (L i).pull (boxProj E t (s i)))
    (eq' : M' = ∑ i, (L' i).pull (boxProj E t (s i)))
    (r : ∀ i, stage.Rel (L i) (L' i))
    (q : stage.Rel M M')
    (e : VB.FramePerm M.vb (VB.prodTensor fun i => (L i).vb.pull (boxProj E t (s i))))
    (e' : VB.FramePerm M'.vb (VB.prodTensor fun i => (L' i).vb.pull (boxProj E t (s i)))) :
    e'.iso.hom.comp q.iso.vb.hom =
      (VB.Hom.prodTensor fun i => (r i).iso.vb.hom.pull (boxProj E t (s i))).comp e.iso.hom := by
  have hs := decodeHom_parts h.sub eq eq' (fun i => (r i).iso.vb.hom) e e'
  simpa only [stage.Rel.iso_vb_hom, fun i => encodeHom_decodeHom_one (r i), Finset.prod_const_one] using hs

theorem evalZero_base :
    G.evalZero.trans x.base =
      (x.splitTo h (fun _ => 0) 0 (fun _ => .zero) (by simp)).trans
        (Obj.Iso.tensor fun i => (F i).evalZero) := by
  have sq := parts_rel_square h (tagLine_eq h (fun _ => 0) 0 (fun _ => .zero) (by simp)) (by simp)
    (fun i => rel_tag_zero E (s i)) (rel_tag_zero E t)
    (splitFrame E h (fun _ => 0) 0 (fun _ => .zero) (by simp))
    (Line.basePartsFrame (fun i => boxProj E t (s i)))
  exact Obj.Iso.ext_hom (x.via_naturality (fun _ => .ofTag 0) (.ofTag 0) _
    (fun i => (widthChart E (s i)).baseObj) (widthChart E t).baseObj _ (fun _ => _) _ sq)

end XP

namespace XP₂
variable {s₁ : Scope} {s₂ : Scope} {t : Scope}
variable {F₁ : LexMod (widthChart E s₁) C} {F₂ : LexMod (widthChart E s₂) C}
  {G : LexMod (widthChart E t) C}

variable {M M' : Line (stage E Kalg true t)}
variable {L₁ L₁' : Line (stage E Kalg true s₁)} {L₂ L₂' : Line (stage E Kalg true s₂)}
variable (x : IsBox₂ F₁ F₂ G) (h : FParts₂ s₁ s₂ t)

omit [stage.GradeAPI] in
include h in
theorem parts_rel_square
    (eq : M = L₁.pull (boxProj E t s₁) + L₂.pull (boxProj E t s₂))
    (eq' : M' = L₁'.pull (boxProj E t s₁) + L₂'.pull (boxProj E t s₂))
    (r₁ : stage.Rel L₁ L₁') (r₂ : stage.Rel L₂ L₂')
    (q : stage.Rel M M')
    (e : VB.FramePerm M.vb ((L₁.vb.pull (boxProj E t s₁)).tensor (L₂.vb.pull (boxProj E t s₂))))
    (e' : VB.FramePerm M'.vb ((L₁'.vb.pull (boxProj E t s₁)).tensor (L₂'.vb.pull (boxProj E t s₂)))) :
    e'.iso.hom.comp q.iso.vb.hom =
      ((r₁.iso.vb.hom.pull (boxProj E t s₁)).tensor (r₂.iso.vb.hom.pull (boxProj E t s₂))).comp e.iso.hom := by
  have hs := decodeHom_parts₂ h.left h.right eq eq' r₁.iso.vb.hom r₂.iso.vb.hom e e'
  simpa only [stage.Rel.iso_vb_hom, encodeHom_decodeHom_one r₁, encodeHom_decodeHom_one r₂, mul_one] using hs

theorem evalZero_base :
    G.evalZero.trans x.base =
      (x.splitTo h 0 0 0 .zero .zero (by simp)).trans
        (F₁.evalZero.tens F₂.evalZero) := by
  have sq := parts_rel_square h (tagLine_eq h 0 0 0 .zero .zero (by simp)) (by simp)
    (rel_tag_zero E s₁) (rel_tag_zero E s₂) (rel_tag_zero E t)
    (splitFrame E h 0 0 0 .zero .zero (by simp))
    (Line.basePartsFrame₂ (boxProj E t s₁) (boxProj E t s₂))
  exact Obj.Iso.ext_hom (x.via_naturality (.ofTag 0) (.ofTag 0) (.ofTag 0) _
    (widthChart E s₁).baseObj (widthChart E s₂).baseObj (widthChart E t).baseObj _ _ _ _ sq)

end XP₂

end OAI.NumberTheory.BSD.LexMod
