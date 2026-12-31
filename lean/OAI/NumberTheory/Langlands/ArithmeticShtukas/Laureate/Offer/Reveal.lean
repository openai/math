module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Offer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Torch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Hue.Slide

/-!
# Recognizing lifted color actions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand Hall

variable {I : Type} {X Y : Venue I}
variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Z : Type}
variable {x : Z → K → X.A.Obj}
variable {f : Leg X.toPier Y.toPier}
  {t : Hue V x X.j} {κ : I → Hue V x X.η}
  {u : Hue V x (Y.j.comp f.a)}

variable [Stable Y.C] [Stable Y.P] {J : Type}
  {q : J → Price Y.C.triCat} {r : J → Price Y.P.triCat}

/-- Colors forced for any passport. -/
lemma Offer.reveal {v : Lift X Y} (o : Offer κ f u) (n : Nods t κ)
    (a : Y.Fits) (l : (v.withLeg f).Fits)
    {i} (ys : Speed q r 1 (Y.u i))
    (br : ∀ y, Bright q (Y.j.ob ∘ f.a.ob ∘ x y)) :
    t.To u v.c v.blue⁻¹ := by
  have d := (o.hiking n a l.leg l.mint i).slide (l.yellow i)
  change t.To _ ((Y.u i).comp v.c)
    (pre X.j (v.yellow i) * hike f v.p v.mint i) at d
  have e : link f i * pre X.η v.mint =
      post (Y.u i) v.blue * (pre X.j (v.yellow i) * post v.p (X.bond i)) :=
    l.square i
  rw [hike,mul_assoc,← mul_inv_rev,e,mul_inv_rev,← mul_assoc,
    mul_inv_cancel_left] at d
  refine ⟨l.blue.symm, ?_⟩
  intro y A B h
  rw [map_inv,map_inv]
  refine Across.symm ((br y).reflect ys A B (l.blue.vertex _) (l.blue.vertex _) ?_)
  have k := d.across y h
  rw [map_inv,map_inv,vertex_post,vertex_post,(Y.u i).comp_h_map] at k
  simpa only [inv_inv] using! k.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
