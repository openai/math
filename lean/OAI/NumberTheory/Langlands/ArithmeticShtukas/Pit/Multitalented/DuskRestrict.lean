module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Multitalented

/-! Restrict to a smaller crowd. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit

open LatticeModifications FundamentalCurve
variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : LabelKit}
variable {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
variable [GenericKit.{0}] [VelocityKit.{0}] [T.ProductLaws]

theorem Multitalented.subset {P : Pit S L R} {E E' : Set P.Mic} {G : Subgroup T.K}
    (h : P.Multitalented E G) (i : E' ⊆ E) : P.Multitalented E' G where
  direct := h.direct.mono fun _ hs {_ _ _} hz {_ _} ok stat j w =>
    let ⟨x, air, fixed, hx⟩ := hs hz ok stat j w
    ⟨x, air, fixed, fun d hd => hx d (i hd)⟩
  brief ι _ _ := (h.brief ι).mono fun _ hs {_ _ _} hz {_} step w =>
    let ⟨x, air, fixed, hx⟩ := hs hz step w
    ⟨x, air, fixed, fun d hd => hx d (i hd)⟩
  air := h.air
  signal d hd := h.signal d (i hd)
  anchor M w :=
    let ⟨x, fx, hx⟩ := h.anchor M w
    ⟨x, fx, fun d hd => hx d (i hd)⟩
  hum m ι _ w :=
    let ⟨x, fx, hx⟩ := h.hum m ι w
    ⟨x, fx, fun d hd => hx d (i hd)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
