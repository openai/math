module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Offer

/-!
# Offered action plants new pins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand Hall

variable {I : Type} {X : Pier} {C P : DGCat.{0}} {j : Enh X.A C} {d : Enh X.O P}
  {Y : Venue I}
variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Z : Type}
variable {x : Z → K → X.A.Obj}
variable {f : Leg X Y.toPier}
  {t : Hue V x j} {κ : I → Hue V x X.η}
  {u : Hue V x (Y.j.comp f.a)}

variable {c : Enh C Y.C} {w : Brand (Enh X.A Y.C)}
variable {p : Enh P Y.P} {m : Brand (Enh X.O Y.P)}

lemma Offer.witness (a : Y.Fits) (b : f.Fits) (o : Offer κ f u)
    (blue : t.To u c w) (mint : m.Fits (Y.d.comp f.o) (p.comp d)) (i : I) :
    t.To (((κ i).push d).push p) ((Y.u i).comp c)
      (post (Y.u i) w * (link f i * pre X.η m)) := by
  have h := blue.push (Y.u i)
  refine ⟨h.fits.trans ((linkFits a b i).trans
    ((mint.pre X.η).adjust (Y.d.comp_assoc ..) (p.comp_assoc ..))), ?_⟩
  intro y A B g
  have e := vertex_natural mint ((κ i).act y g)
  rw [Y.d.comp_h_map,p.comp_h_map] at e
  simp only [map_mul, vertex_pre]
  exact (h.across y g).trans ((o i y g).trans e)


variable [Stable X.A] [Stable C] [Stable P] [Stable Y.C] [Stable Y.P]
  {J : Type} {pa : J → Price X.A.triCat} {pc : J → Price C.triCat}
  {pp : J → Price P.triCat} {qc : J → Price Y.C.triCat} {qp : J → Price Y.P.triCat}

lemma Telescope.plant (s : Telescope pa pc t)
    (rc : Rich .full pp) (rp : Rich .full qp)
    (ys : ∀ i, Speed qc qp 1 (Y.u i)) (a : Y.Fits) (b : f.Fits) (o : Offer κ f u)
    (blue : t.To u c w) (cs : Speed pc qc 1 c)
    (mint : m.Fits (Y.d.comp f.o) (p.comp d)) (ps : Speed pp qp 1 p) :
    ∃ U B, let A : Venue I := ⟨X,C,P,j,d,U,B⟩
      A.Fits ∧ Nods (X := A) t κ ∧ (∀ i, Speed pc pp 1 (U i)) ∧
      ∃ y, ((Lift.mk (X := A) c p y w⁻¹ m).withLeg f).Fits := by
  have h := o.witness a b blue mint
  choose U B us n using fun i => s.lift rc rp ps (cs.pre (ys i)) (h i)
  choose y yf ye using fun i =>
    s.compare rp (cs.pre (ys i)) ((us i).pre ps) (h i) ((n i).push p)
  refine ⟨U,B,fun i => (n i).fits, n, us, y, b, yf, blue.fits.symm, mint, fun i => ?_⟩
  change link f i * pre X.η m = post (Y.u i) w⁻¹ * (pre j (y i) * post p (B i))
  rw [ye,map_inv,inv_mul_cancel_left]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
