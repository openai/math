module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Offer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Reed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock

/-!
# Lifting via flute
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open DG.Brand Hall

variable {I : Type} {X Y : Venue I}
variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R}
variable {x : Unit → K → X.A.Obj}
variable {f : Leg X.toPier Y.toPier}
  {t : Hue V x X.j} {κ : I → Hue V x X.η}
  {u : Hue V x (Y.j.comp f.a)}

variable {J : Type}

lemma Bright.soft {D : DGCat.{0}} [Stable D] {t : Tune V D} {p : J → Price D.triCat}
    (b : Bright p t.obj) : t.Soft := by
  intro X Y
  obtain ⟨i,a,h,k⟩ := b X Y 1 one_pos
  exact (p i).toCuts.noNeg_heart ⟨_,h⟩ ⟨_,k⟩

variable [Stable Y.C] [Stable Y.P] {q : J → Price Y.C.triCat} {r : J → Price Y.P.triCat}

lemma Flute.win [Nonempty I] (s : Flute t) (n : Nods t κ)
    (ys : ∀ i, Speed q r 1 (Y.u i))
    (a : Y.Fits) (b : f.Fits) (o : Offer κ f u)
    {p : Enh X.P Y.P} {m : Brand (Enh X.O Y.P)}
    (mint : m.Fits (Y.d.comp f.o) (p.comp X.d))
    (br : Bright q (tune u).obj) :
    ∃ v : Lift X Y, (v.withLeg f).Fits := by
  have hikers := o.hiking n a b mint
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨c,w,h⟩ := s.lift br.soft (fun x y _ _ => br.faithful (ys i) x y) (hikers i)
  obtain ⟨y,z⟩ := Offer.mintCube b mint h.fits fun j => by
    have g : Bright r (tune (u.push (Y.u j))).obj := br.map (ys j)
    exact s.compare g.soft (h.push _) (hikers j)
  exact ⟨_,z⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
