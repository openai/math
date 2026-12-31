module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Plant
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Torch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Hue.Slide

/-!
# Recognizing pinned arrows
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

variable [Stable X.C] [Stable X.P] [Stable Y.P] {J : Type}
  {q : J → Price X.C.triCat} {r : J → Price X.P.triCat} {s : J → Price Y.P.triCat}

lemma Offer.recognize {v : Lift X Y} (o : Offer κ f u)
    (blue : t.To u v.c v.blue⁻¹)
    (a : X.Fits) (b : Y.Fits) (l : (v.withLeg f).Fits)
    (xs : ∀ i, Speed q r 1 (X.u i)) (ps : Speed r s 1 v.p)
    (br : ∀ y, Bright q (X.j.ob ∘ x y)) :
    Nods t κ := by
  intro i
  have d := (o.witness b l.leg blue l.mint i).slide (l.yellow i).symm
  have e : link f i * pre X.η v.mint =
      post (Y.u i) v.blue * (pre X.j (v.yellow i) * post v.p (X.bond i)) :=
    l.square i
  change t.To _ (v.p.comp _) (pre X.j (v.yellow i)⁻¹ * (_ * (_ * pre X.η v.mint))) at d
  rw [e,map_inv, map_inv, inv_mul_cancel_left, inv_mul_cancel_left] at d
  refine ⟨a i, ?_⟩
  intro y A B h
  apply ((br y).map (xs i)).reflect ps A B ((a i).vertex _) ((a i).vertex _)
  have k := d.across y h
  rw [vertex_post,vertex_post,v.p.comp_h_map] at k
  exact k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
