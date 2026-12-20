module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Defs

/-!
# Local flatness
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet
variable [EvalTheory] {W : Coh} [W.Strict]

/-- Killed at d and multiplicative evaluated length law with all
such killed objects. This will imply tensor exact on the killed
category. -/
structure Flat (v : W.Place) (d : ℝ) (X : W.C.Ob) : Prop where
  killed : v.Killed d X
  len_mul {Y} (hy : v.Killed d Y) (ω : v.Ev) :
    ω.len.obj (X*Y) = ω.len.obj X * ω.len.obj Y / d

/-- Supplied operations for local flatness. -/
structure FlatOps (v : W.Place) : Prop where
  flat_spec_quot {d A X} (h : 0 ≤ d) (hx : v.Dom A X) :
    v.Flat d ((v.red d A).quot (v.spec d A X))
  flat_red {d A} (h : 0 ≤ d) (ha : W.Bundle A) :
    v.Flat d (v.red d A)
  iso {d X Y} {f : W.C.Arr} (h : v.Flat d X) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    v.Flat d Y
  mul {d X Y} (h : v.Flat d X) (hy : v.Flat d Y) :
    v.Flat d (X*Y)
  mono_id_mul {d X} (h : v.Flat d X) {f : W.C.Arr} (hm : f.Mono) (hk : v.Killed d f.tgt) :
    (X.id * f).Mono
  exact_id_mul {d X} (h : v.Flat d X) {f g : W.C.Arr}
    (he : Exact f g) (hk : v.Killed d g.src) (hk' : v.Killed d g.tgt) :
    Exact (X.id * f) (X.id * g)
  len_full_mul {d X} (h : v.Flat d X) {A} (ha : v.Killed d A) {U} (hu : U ≤ A.full)
    (ω : v.Ev) :
    ω.len (X.full * U) = ω.len.obj X * ω.len U / d

end OAI.NumberTheory.BSD.RADCOM.Coh.Place

namespace OAI.NumberTheory.BSD.RADCOM

class EvalFlatTheory [EvalTheory] : Prop where
  ops {W : Coh} [W.Strict] (v : W.Place) : v.FlatOps

namespace Coh.Place
open Sheet

variable [EvalTheory] [EvalFlatTheory] {W : Coh} [W.Strict]

theorem flatOps (v : W.Place) : v.FlatOps := EvalFlatTheory.ops v

theorem flat_spec_quot (v : W.Place) {d A X} (h : 0 ≤ d) (hx : v.Dom A X) :
    v.Flat d ((v.red d A).quot (v.spec d A X)) :=
  (v.flatOps).flat_spec_quot h hx

theorem flat_red (v : W.Place) {d A} (h : 0 ≤ d) (ha : W.Bundle A) :
    v.Flat d (v.red d A) :=
  (v.flatOps).flat_red h ha

namespace Flat
variable {v : W.Place}

theorem iso {d X Y} {f : W.C.Arr} (h : v.Flat d X) (hf : f :ₒ X ⟶ Y) (hi : f.Iso) :
    v.Flat d Y :=
  (v.flatOps).iso h hf hi

theorem mul {d X Y} (h : v.Flat d X) (hy : v.Flat d Y) :
    v.Flat d (X*Y) :=
  (v.flatOps).mul h hy

theorem mono_id_mul {d X} (h : v.Flat d X) {f : W.C.Arr} (hm : f.Mono) (hk : v.Killed d f.tgt) :
    (X.id * f).Mono :=
  (v.flatOps).mono_id_mul h hm hk

theorem exact_id_mul {d X} (h : v.Flat d X) {f g : W.C.Arr}
    (he : Exact f g) (hk : v.Killed d g.src) (hk' : v.Killed d g.tgt) :
    Exact (X.id * f) (X.id * g) :=
  (v.flatOps).exact_id_mul h he hk hk'

theorem len_full_mul {d X} (h : v.Flat d X) {A} (ha : v.Killed d A) {U} (hu : U ≤ A.full)
    (ω : v.Ev) :
    ω.len (X.full * U) = ω.len.obj X * ω.len U / d :=
  (v.flatOps).len_full_mul h ha hu ω

end Flat
end Coh.Place
end OAI.NumberTheory.BSD.RADCOM
