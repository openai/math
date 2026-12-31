module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Reed

/-!
# Sounding the action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open DG.Brand Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R}
variable {S : Store.{0}} {W : Stock K S}
variable {D E : DGCat.{0}}
variable {j : Enh (Db W.C) (Db V.C)} {t : Hue V (stem W) j}
  {a : K → Brand (Db V.C).Obj}
  {m : Enh (Db W.C) D} {u : Hue V (stem W) m} {F : Enh (Db V.C) D}
  {p : K → Brand D.Obj} {w : Brand (Enh (Db W.C) D)}

namespace Reed

variable (r : Reed t a)
include r

lemma sounds (s : t.To u F w) :
    (tune u).Sounds F (fun X => push F (a X) * vertex (W.wearing X) w) where
  fits X := ((r.fits X).push F).trans (s.fits.vertex _)
  across f := ((r.across f).push F).trans (s.across () f)


lemma resound (s : (tune u).Sounds F p) {X Y} (f : V.arr X Y) :
    Across ((push F (a X))⁻¹ * p X) ((push F (a Y))⁻¹ * p Y)
      (F.h.map (t.act () f)) (u.act () f) :=
  ((r.across f).push F).symm.trans (s.across f)

variable [Db.Law] [Stable D] [W.Sound]

lemma play (h : (tune u).Soft) (s : (tune u).Sounds F p)
    (k : ∀ {X Y} (f : W.arr X Y) (g : V.arr X Y),
      t.act () g = j.h.map (printWire W f) → u.act () g = m.h.map (printWire W f)) :
    ∃ w, t.To u F w := by
  let z X := (push F (a X))⁻¹ * p X
  have e (X) : Fits (z X) ((F.comp j).ob (W.wearing X)) (m.ob (W.wearing X)) :=
    ((r.fits X).push F).symm.trans (s.fits X)
  have n : Resonant W (F.comp j) m :=
    fun X Y => (h X Y).of_iso (e X).iso.symm (Iso.refl _)
  obtain ⟨v,f,l⟩ := weave n z e (fun _ _ b => by
    obtain ⟨g,d⟩ := r.full b
    rw [F.comp_h_map, ← d, ← k _ _ d]
    exact r.resound s g)
  refine ⟨v,f, ?_⟩
  intro _ X Y g
  rw [l,l]
  exact r.resound s g


variable [V.Sound]

lemma compare (h : (tune u).Soft) {G z} (s : t.To u F w) (k : t.To u G z) :
    ∃ b, Fits b F G ∧ pre j b * z = w := by
  obtain ⟨b,f,l⟩ := (r.sounds s).compare (r.sounds k) h
  have n : Resonant W (F.comp j) m :=
    fun X Y => (h X Y).of_iso (s.fits.vertex _).iso.symm (Iso.refl _)
  refine ⟨b,f,weave_ext n ((f.pre j).trans k.fits) s.fits (fun X => ?_)⟩
  rw [map_mul,vertex_pre]
  suffices push F (a X) * (vertex (j.ob (W.wearing X)) b * vertex (W.wearing X) z)
      = push F (a X) * vertex (W.wearing X) w from mul_left_cancel this
  rw [← mul_assoc, naturality f (r.fits X),mul_assoc]
  exact l X

end Reed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
