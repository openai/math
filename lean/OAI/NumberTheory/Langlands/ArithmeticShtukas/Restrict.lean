module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Certified

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FundamentalCurve Filter
variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : LabelKit}
variable {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
variable [T.ProductLaws]

lemma Audition.Laws.mono {A : Audition S L R} {E E'}
    (h : A.Laws E) (he : E' ⊆ E) : A.Laws E' where
  direct J _ _ _ := by
    filter_upwards [h.direct J] with m hm
    intro _ _ _ hz _ _ hb hc j w
    obtain ⟨x,hx,h⟩ := hm hz hb hc j w
    exact ⟨x,hx,fun d hd => h d (he hd)⟩
  brief := by
    filter_upwards [h.brief] with m hm
    intro _ _ _ hz _ hb w
    obtain ⟨x,hx,h⟩ := hm hz hb w
    exact ⟨x,hx,fun d hd => h d (he hd)⟩

lemma Pit.Certified.mono [GenericKit.{0}] [VelocityKit.{0}]
    {P : Pit S L R} {E E'} (h : P.Certified E) (he : E' ⊆ E) : P.Certified E' where
  laws := h.laws.mono (Set.image_mono he)
  air := h.air
  signal d hd := h.signal d (he hd)
  anchor M w := (h.anchor M w).imp fun _ hh d hd => hh d (he hd)
  hum m ι _ w := (h.hum m ι w).imp fun _ hh d hd => hh d (he hd)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
