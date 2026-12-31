module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Letters
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Viewer

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply

/-! ## Slot grammar

Fix one derby and prize. One left probe coordinate and a collection
of right coordinates. Color and pin each have their own eval and
coefficient rooms; eval at pixel (u,0).

This gives the borough cast at any hub/price binder, with
a parameter for e.g. house essential image.
-/

@[expose] section

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L}

variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}

variable [Db.Law] {Q : Type} [Fintype Q] {d : Unit ⊕ Q → ℕ}
  (c : Crown p r d) (f : Hall.Leg r.pier (turret p d).toPier)

/-- Probe pixel in the left-zero-right line. -/
abbrev pixel {Q : Type} (d : Unit ⊕ Q → ℕ) (u : ℚ) : Probe.Line ℚ d :=
  Probe.bundle d (Sum.elim (fun _ => u) 0)

abbrev readout (u : ℚ) : Hall.Passport c.cup.venue (guild p) :=
  ((guild p).viewAt (Probe.corner d (pixel d u).level)).comp (c.pass f)

/-- Literal pair of receipts. -/
abbrev typeface : Fonts c.cup where
  N := ⟨(Db y.W.C).triCat, Db.price y.W.C, fun t => (readout c f t).o.h⟩
  M := ⟨(Db p.Z.C).triCat, gold p, fun t => (readout c f t).c.h⟩
  fiber i := (Vat.bell p i).h

abbrev stand : Stand c.cup.C.triCat where
  P := (typeface c f).C.P
  Coef := (typeface c f).C.Coef
  Q := (typeface c f).C.Q
  Γ := (typeface c f).C.Γ

/-- Receiver through a reading expansion by `n`. -/
abbrev screen (n : S.Move) : Camera.Receiver (typeface c f).C :=
  c.receiver (stand c f) n (pixel d)

abbrev borough (s : Stroke S) (h : Form c.cup) (b : Binder h)
    (plain : h.cat.Obj → Prop) : Bill.Cast :=
  b.cast (typeface c f) c.lyre s plain

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
