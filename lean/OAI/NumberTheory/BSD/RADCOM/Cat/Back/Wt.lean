module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-! Typing rules for duality; includes tensor rules.
Pushes through ob tensor and plus; not sub/quot. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

attribute [wt] Arr.src_back Arr.tgt_back Arr.src_front Arr.tgt_front
  Ob.perp_le Ob.orth_le
  Ob.back_one Ob.back_mul Ob.back_zero Ob.back_plus
  Ob.front_one Ob.front_mul Ob.front_zero Ob.front_plus
  Ob.front_back Ob.back_front Arr.front_back Arr.back_front
  Ob.Apart.back Ob.Apart.front

variable {C : Sheet} [BackAPI]

@[wt] theorem Arr.Mono.back {f : C.Arr} (h : f.Mono) : f.back.Epi :=
  (epi_back _).mpr h

@[wt] theorem Arr.Epi.back {f : C.Arr} (h : f.Epi) : f.back.Mono :=
  (mono_back _).mpr h

@[wt] theorem Arr.Iso.back {f : C.Arr} (h : f.Iso) : f.back.Iso :=
  (iso_back _).mpr h

@[wt] theorem Ob.Flat.back [C.Tensor] {X : C.Ob} (h : X.Flat) : X.back.Flat :=
  (flat_back _).mpr h

@[wt] theorem Arr.Mono.front {f : C.Back.Arr} (h : f.Mono) : f.front.Epi :=
  (epi_front _).mpr h

@[wt] theorem Arr.Epi.front {f : C.Back.Arr} (h : f.Epi) : f.front.Mono :=
  (mono_front _).mpr h

@[wt] theorem Arr.Iso.front {f : C.Back.Arr} (h : f.Iso) : f.front.Iso :=
  (iso_front _).mpr h

@[wt] theorem Ob.Flat.front [C.Tensor] {X : C.Back.Ob} (h : X.Flat) : X.front.Flat :=
  (flat_front _).mpr h

end OAI.NumberTheory.BSD.RADCOM.Sheet
