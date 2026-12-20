module

public import OAI.NumberTheory.BSD.Central.Deck.Rotation
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Scale.API

/-!
Lawfulness of rich rotations, from the core and scaling APIs.
-/

namespace OAI.NumberTheory.BSD.Deck

public theorem fillRotation [CoreAPI] [ScaleAPI] : Rotation where
  isLawful R _ := {
    code_neutral h := h.neutral
    code_good h := h.good
    code_clear h := R.code_clear h
    code_tr h := h.tr
    code_inf h := h.inf
    code_sup h := h.sup
    code_map f h := h.map f
    code_comap f h := h.comap f
    code_tens h := h.tens
    tr_one _ := R.tr_one ..
    tr_tr h := h.core.tr_tr
    tr_clear h := R.tr_clear h
    tr_inf h k := h.core.tr_inf k.core
    tr_sup h k := h.core.tr_sup k.core
    tr_map f h := h.core.tr_map f
    tr_comap f h := h.core.tr_comap f
    tr_tens h k := h.core.tr_tens k.core
    len_tr h := h.core.len_tr
    price_tr h := h.core.price_tr
    lawBetween_tr h := h.lawBetween_tr
    penalized_tr h := h.penalized_tr
  }

end OAI.NumberTheory.BSD.Deck
