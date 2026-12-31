module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.OK.Seeds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Quotient by a ball

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust


namespace OK

variable (h : a.OK)

section
omit [AddCommGroup T] [IsOrderedAddMonoid T]

/-- Stalk projection to fog quotient. -/
def wFade (r t) : (F.w t).cx ⟶d ((a.fog r).w t).cx :=
  let j := Sub.inclusion (h.cover t)
  let p := (a.b r).cut a.parent
  (p.comp j).codRestrict _ (fun x => ⟨j.f x,x.2,rfl⟩)

lemma wFade_val (r t x) :
    ((h.wFade r t).f x).val = ((a.b r).cut a.parent).f ⟨x.val,h.cover t x.2⟩ := rfl

lemma wFade_zero (r t x) : (h.wFade r t).f x = 0 ↔ x ∈ (h.weft t).b r := by
  rw [Subtype.ext_iff, wFade_val]
  exact Sub.cut_zero ..

lemma wFade_surj (r t) : Surjective (h.wFade r t).f := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x.val,hx⟩,rfl⟩

end

private def fadeDraft (h : a.OK) (r K) : F.Draft (a.fog r) K 0 where
  map {_ u} e :=
    ((a.fog r).rf K u).comp ((h.wFade r u).comp
      (Sub.inclusion (F.mono ((add_zero _).symm.le.trans e))))
  pre _ _ _ := rfl
  post _ _ _ := rfl

/-- Operator projection to fog quotient. -/
@[no_expose] def fade (h : a.OK) (r K) : F.Op (a.fog r) K 0 :=
  (h.fadeDraft r K).op

lemma fade_rf (r K t x) :
    ((h.fade r K).diag t).f ((F.rf K t).f x) =
      ((a.fog r).rf K t).f ((h.wFade r t).f x) :=
  (h.fadeDraft r K).op_rf _ x

lemma fade_restrict {L r} (m : (a.fog r).Covers K L) :
    (h.fade r K).restrict m = h.fade r L := by
  refine Fabric.Op.ext_diag fun t => ?_
  ext x
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  rw [fade_rf]
  exact ((h.fade r K).restrict_rf_apply m (add_zero t).le x).trans (by
    change (m.map t).f (((h.fade r K).diag t).f _) = _
    rw [fade_rf]
    rfl)

lemma fade_surj (r K t) : Surjective ((h.fade r K).diag t).f := by
  intro x
  obtain ⟨x,rfl⟩ := (a.fog r).rf_surj _ _ x
  obtain ⟨x,rfl⟩ := h.wFade_surj _ _ x
  exact ⟨_,h.fade_rf _ _ _ x⟩

lemma fade_zero (r K t x) : ((h.fade r K).diag t).f x = 0 ↔ x ∈ (h.ball K t).b r := by
  let i := (F.pieceIncl a.parent).map K t
  let seq := F.pieceVertical (h.b_le r)
  have comm (y) : ((h.fade r K).diag t).f (i.f y) = (seq.right.map K t).f y := by
    obtain ⟨y,rfl⟩ := (F.piece a.parent).rf_surj _ _ y
    unfold i
    erw [Fabric.Goes.map_rf, fade_rf]
    rfl
  have comm' (z) :
      ((F.pieceIncl (a.b r)).map K t).f z = i.f ((seq.left.map K t).f z) := by
    obtain ⟨z,rfl⟩ := (F.piece _).rf_surj _ _ z
    rfl
  rw [h.mem_ball_piece]
  constructor
  · have e : Surjective i.f := (F.pieceIncl_bijective h.cover K t).2
    obtain ⟨x,rfl⟩ := e x
    rw [comm]
    intro hz
    obtain ⟨z,rfl⟩ := (seq.ex K t x).mp hz
    exact ⟨z,comm' z⟩
  · rintro ⟨z,rfl⟩
    rw [comm', comm]
    exact seq.zero K t z

end OK

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
