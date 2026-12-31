module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Kiosk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Serial
public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Driven

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply

/-! ## Kiosk luster

Promises made to buyers: invoice admissibility, wages, optics.
-/

/-- Solo slot optics. -/
structure Lucid (d : ℕ) (X : RatSlot) : Prop where
  lens (G : Grid) : d ≤ G.d → LensLaw G X
  eval (t : ℚ) : TriCat.Exact (X.Γ t)
  bound (t : ℚ) {u : ℍ} (safe : 1 ≤ u.im) : (X.P u).MapBounded X.Q (X.Γ t)


variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L}

variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}

variable [Db.Law] {Q : Type} [Fintype Q] {d : Unit ⊕ Q → ℕ}
  (c : Crown p r d) (f : Hall.Leg r.pier (turret p d).toPier)

structure Glows (s : Stroke S) (h : Form c.cup) (b : Binder h) : Prop where
  shines : c.Shines
  fits : (c.pass f).Fits
  luminous : b.Luminous (typeface c f) c.lyre s
  color : Lucid (d (.inl ())) (typeface c f).C
  mono : Lucid (d (.inl ())) (pin r.o (typeface c f).N).slot
  driven (G : Grid) : d (.inl ()) ≤ G.d → ∀ n, Camera.Driven G (screen c f n)
  auth {z : _} : (gold p).Icc 0 0 z → ∃ X, Nonempty ((Vat.plain p).ob X ≅ z)
  hub (m : Enh r.a.D h.cat) :
    Nonempty (m.h ⋙ h.p.h ≅ c.cup.j.h) →
      ∀ t : Zone F, (r.a.price t).Display (b.pay t) m.h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
