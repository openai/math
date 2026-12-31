module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Offer

/-!
# Offered color action lifts by telescope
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

variable [Stable X.A] [Stable X.C] [Stable X.P] [Stable Y.C] [Stable Y.P]
  {J : Type} {pa : J → Price X.A.triCat} {pc : J → Price X.C.triCat}
  {pp : J → Price X.P.triCat} {qc : J → Price Y.C.triCat} {qp : J → Price Y.P.triCat}

lemma Telescope.win [Nonempty I] (s : Telescope pa pc t) (n : Nods t κ)
    (xs : ∀ i, Speed pc pp 1 (X.u i)) (ys : ∀ i, Speed qc qp 1 (Y.u i))
    (rc : Rich .full qc) (rp : Rich .full qp)
    (a : Y.Fits) (b : f.Fits) (o : Offer κ f u)
    {p : Enh X.P Y.P} {m : Brand (Enh X.O Y.P)} {k : ℝ}
    (mint : m.Fits (Y.d.comp f.o) (p.comp X.d)) (ps : Speed pp qp k p) :
    ∃ v : Lift X Y, (v.withLeg f).Fits ∧ Speed pc qc k v.c ∧ Speed pp qp k v.p ∧
      t.To u v.c v.blue⁻¹ := by
  have hikers := o.hiking n a b mint
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨c,w,d,h⟩ := s.lift rc rp (ys i) ((xs i).pre ps) (hikers i)
  obtain ⟨y,z⟩ := Offer.mintCube b mint h.fits fun j =>
    s.compare rp (d.post (ys j)) ((xs j).pre ps) (h.push _) (hikers j)
  refine ⟨⟨c,p,y,w⁻¹,m⟩,z,d,ps,?_⟩
  simpa only [inv_inv]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
