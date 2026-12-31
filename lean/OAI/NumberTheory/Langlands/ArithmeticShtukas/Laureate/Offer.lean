module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Hue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Lift

/-!
# Offering a color action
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

/-- Pins agree on the color action. -/
def Nods (t : Hue V x X.j) (κ : I → Hue V x X.η) : Prop :=
  ∀ i, t.To ((κ i).push X.d) (X.u i) (X.bond i)

/-- Path from color to pin after upgrade. -/
def link {A : Pier} (f : Leg A Y.toPier) (i : I) : Brand (Enh A.A Y.P) :=
  pre f.a (Y.bond i) * post Y.d f.tag

lemma linkFits {A : Pier} {f : Leg A Y.toPier} (a : Y.Fits) (b : f.Fits) (i : I) :
    (link f i).Fits ((Y.u i).comp (Y.j.comp f.a)) (Y.d.comp (f.o.comp A.η)) :=
  (((a i).pre f.a).adjust ((Y.u i).comp_assoc _ _) (Y.d.comp_assoc _ _)).trans (b.post Y.d)

/-- Offer of color action compatible with pin arrows. -/
def Offer {Q : Pier} {x : Z → K → Q.A.Obj}
    (κ : I → Hue V x Q.η) (f : Leg Q Y.toPier) (u : Hue V x (Y.j.comp f.a)) :
    Prop :=
  ∀ i y ⦃A B⦄ (h : V.arr A B),
    Across (vertex (x y A) (link f i)) (vertex (x y B) (link f i))
      ((Y.u i).h.map (u.act y h)) (Y.d.h.map (f.o.h.map ((κ i).act y h)))


namespace Offer

variable {p : Enh X.P Y.P} {m : Brand (Enh X.O Y.P)}

/-- Path from pin override back to actor. -/
def hike (f : Leg X.toPier Y.toPier) (p : Enh X.P Y.P)
    (m : Brand (Enh X.O Y.P)) (i : I) : Brand (Enh X.A Y.P) :=
  post p (X.bond i) * (pre X.η m)⁻¹ * (link f i)⁻¹

lemma hiking (o : Offer κ f u) (n : Nods t κ) (a : Y.Fits) (b : f.Fits)
    (mint : m.Fits (Y.d.comp f.o) (p.comp X.d)) (i : I) :
    t.To (u.push (Y.u i)) (p.comp (X.u i)) (hike f p m i) := by
  have q := (n i).push p
  refine ⟨(q.fits.trans ?_).trans (linkFits a b i).symm, ?_⟩
  · exact (mint.pre X.η).symm.adjust (p.comp_assoc ..) (Y.d.comp_assoc ..)
  · intro y A B h
    simp only [hike, map_mul, map_inv, vertex_pre]
    have e := vertex_natural mint ((κ i).act y h)
    rw [Y.d.comp_h_map,p.comp_h_map] at e
    exact ((q.across y h).trans e.symm).trans (o i y h).symm


lemma mintCube {c : Enh X.C Y.C} {w : Brand (Enh X.A Y.C)}
    (b : f.Fits) (mint : m.Fits (Y.d.comp f.o) (p.comp X.d))
    (blue : w.Fits (c.comp X.j) (Y.j.comp f.a))
    (yellow : ∀ i, ∃ a, Fits a ((Y.u i).comp c) (p.comp (X.u i)) ∧
      pre X.j a * hike f p m i = post (Y.u i) w) :
    ∃ y, ((Lift.mk c p y w⁻¹ m).withLeg f).Fits := by
  choose y g e using yellow
  refine ⟨y,b,g,blue.symm,mint,fun i => ?_⟩
  change link f i * pre X.η m = post (Y.u i) w⁻¹ * (pre X.j (y i) * post p (X.bond i))
  rw [map_inv, ← e]
  simp [hike,mul_assoc]

end Offer

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
