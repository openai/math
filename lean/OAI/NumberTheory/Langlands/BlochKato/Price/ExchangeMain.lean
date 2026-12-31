module

public import OAI.NumberTheory.Langlands.BlochKato.Price.GlueAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Exchange.External
public import OAI.NumberTheory.Langlands.BlochKato.Price.Kiosk
public import OAI.NumberTheory.Langlands.BlochKato.Price.DualityAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.Exchange.Pure
import OAI.NumberTheory.Langlands.BlochKato.Price.Exchange.Stages

/-!
# Pricing the external product
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price
open Function Exchange

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}

/-- Conclusion of the external-product clause in `price:thm:gluing`.

`E.pre` is the external product pre-room. Both natural inclusions are
faithful and price-preserving for a *single* pricing on `E.pre`, also
achieving the inclusion-exclusion width in finite case. -/
@[expose] public def PricedExternal (C : Room k s) (D : Room k t) : Prop :=
  let E := external C.toPre D.toPre
  ∃ (Q : Charge E.pre) (g : ∀ (a : k) x, Q.h (a • x) = ‖a‖ * Q.h x),
    let R : Room k (s ∪ t) := ⟨E.pre, Q, g⟩
    C.AdditiveWidth D R ∧
    (∃ f : C.Hom R, f.toHom = E.incl1 ∧ f.Faithful) ∧
    (∃ f : D.Hom R, f.toHom = E.incl2 ∧ f.Faithful)

namespace Exchange

variable (C : Room k s) (D : Room k t)

private lemma incl1_site (i : s) :
    Injective ((external C.toPre D.toPre).incl1.site i) := by
  let P (W : Cell C.toPre D.toPre i) := Injective (W.incl1 i.property)
  change P ((external C.toPre D.toPre).site ⟨i, .inl i.property⟩)
  unfold external
  dsimp only
  rw [dite_eq_left i.property]
  split
  next h => exact injective_tmul_e D _ ⟨i, h⟩
  next => exact fun _ _ h => h

private lemma incl2_site (i : t) :
    Injective ((external C.toPre D.toPre).incl2.site i) := by
  let P (W : Cell C.toPre D.toPre i) := Injective (W.incl2 i.property)
  change P ((external C.toPre D.toPre).site ⟨i, .inr i.property⟩)
  unfold external
  dsimp only
  split
  next h =>
    rw [dite_eq_left i.property]
    exact injective_e_tmul C _ ⟨i, h⟩
  next => exact fun _ _ h => h

variable {C D}

public theorem priced_of [DualityAPI] (api : KioskAPI)
    (overlap : (s ∩ t).Nonempty) (m : C.Match D) :
    PricedExternal C D := by
  let E := external C.toPre D.toPre
  obtain ⟨Q, sew, width⟩ := Loom.pricing api E overlap m
  refine ⟨Q, ground Q sew, width.additive overlap,
    ⟨⟨E.incl1, ?_⟩, rfl, incl1_site C D, injective_tmul_u D _⟩,
    ⟨⟨E.incl2, ?_⟩, rfl, incl2_site C D, injective_u_tmul C _⟩⟩
  · intro x
    exact (sew x D.u).trans (by rw [D.h_u, mul_one])
  · intro y
    exact (sew C.u y).trans (by rw [C.h_u, one_mul])

end Exchange

public theorem PricedExternal.glue {C : Room k s} {D : Room k t}
    (h : PricedExternal C D) :
    ∃ E, C.Embeds E ∧ D.Embeds E ∧ C.AdditiveWidth D E := by
  obtain ⟨_, _, w, ⟨f, _, hf⟩, g, _, hg⟩ := h
  exact ⟨_, ⟨f, hf⟩, ⟨g, hg⟩, w⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
