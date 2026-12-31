module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Bill

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Inkwell
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Quill
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Static

/-!
# Writing the receipts
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open _root_.CategoryTheory DG LatticeModifications Supply PIT Cuisine Emission Cache Shuttle Galley Podium
open Pelican Bill

set_option backward.isDefEq.lazyProjDelta false
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a : Room K r} {F G : Face}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable {t : Trolley (a.perch F G) M}

structure Script (t : Trolley (a.perch F G) M) where
  ink : Inkwell a F G
  book : t.Voucher t.hull
  blue (p) : Quill (t.rack.SAt p) (a.perch F G).j (t.hull.SAt p)
  red (q) : t.HotY q → Quill (t.rack.T q) (a.perch F G).j (t.hull.T q)

lemma script (ink : Inkwell a F G) (h : Issued t) : Nonempty (Script t) := by
  obtain ⟨book⟩ := h.voucher
  obtain ⟨i⟩ := h.realizes.S
  exact ⟨⟨ink, book, fun _ => (Quill.make i).post _,
    fun _ g => Quill.make (Classical.choice (h.realizes.T _ g))⟩⟩

namespace Script

variable (s : Script t)

@[instance_reducible] def blueLease (v : Cell a F) (p) (h : t.HotX (seed G v) p) :
    rentS t v p :=
  resetY (s.book.Y _ _ h) ((s.blue p).atCarrier _ (s.ink.pen v))

@[instance_reducible] def redLease (v : Cell a F) (q) (h : t.HotY q) :
    rentT t v q :=
  resetX (s.book.X _ _ h) ((s.red q h).atCarrier _ (s.ink.pen v))

lemma crossBlue {v w} (e : a.bow.Arrow F (big r) v w)
    (p) (hv : t.HotX (seed G v) p) (hw : t.HotX (seed G w) p) :
    ∃ f : a.bow.Arrow G (big r) (outS (s.blueLease v p hv)) (outS (s.blueLease w p hw)),
      f.shoot = route t e p ∧
      (skuS t p).src.h.map ((a.dock F (big r)).send e) ≫ (badgeS (s.blueLease w p hw)).hom =
        (badgeS (s.blueLease v p hv)).hom ≫ (a.dock G (big r)).send f := by
  obtain ⟨f,j,k⟩ := moreY s.book hv hw (step G e)
  have g := (s.blue p).slip _ _ _ _ _ (s.ink.draw e)
  exact ⟨f, j, paste g k⟩

abbrev badgeRaw {v : Cell a F} {q} (z : rentT t v q) :
    ((t.rack.T q).pre (shrink a F)).src.ob (carrier v) ≅
      (a.dock F (cache r)).cell (outT z).y (outT z).X :=
  z.iso

lemma crossRed {v w} (e : a.bow.Arrow F (big r) v w)
    (q) (h : t.HotY q) :
    ∃ f : a.bow.Arrow F (cache r) (outT (s.redLease v q h)) (outT (s.redLease w q h)),
      f.shoot = Freight.haul (t.wy q) (move e) ∧
      ((t.rack.T q).pre (shrink a F)).src.h.map ((a.dock F (big r)).send e)
        ≫ (badgeRaw (s.redLease w q h)).hom =
        (badgeRaw (s.redLease v q h)).hom ≫ (a.dock F (cache r)).send f := by
  obtain ⟨f,j,k⟩ := s.book.moveX h (step G e)
  have g := (s.red q h).slip _ _ _ _ _ (s.ink.draw e)
  exact ⟨f, j, paste g k⟩

omit [Serre.Available] in
lemma sendSquare {X Y Z : DGCat.{0}} (g : Enh X Y) (j : Enh Y Z)
    {x x' : X.Obj} {y y' : Y.Obj}
    {i : g.ob x ⟶ y} {i' : g.ob x' ⟶ y'}
    {p : x ⟶ x'} {q : y ⟶ y'}
    (h : g.h.map p ≫ i' = i ≫ q) :
    (j.comp g).h.map p ≫ j.h.map i' = j.h.map i ≫ j.h.map q := by
  rw [DGCat.Obj.comp_h_map, ← j.h.map_comp, h, j.h.map_comp]

def seat : Seat t where
  rentS := s.blueLease
  rentT := s.redLease
  acrossS := s.crossBlue
  acrossT e b q h := by
    obtain ⟨f,j,k⟩ := s.crossRed e q h
    exact ⟨(Bill.up r).drift f, j,
      paste (sendSquare _ (grow a F) k) (b.turns f)⟩

end Script

/-- Issue at fixed slots with the seed through cache. Shrinking is needed to use the
voucher. The T slot also returns through enlargement (arrow formula). -/
public theorem billed (t : Trolley (a.perch F G) M) {s}
    (g : (a.years (cache r)).Gift a.U F a.recd s)
    (b : (Winch.boost (Bill.down r)).Tight (a.dock F (big r)) (a.dock F (cache r)))
    (h : Issued t) : Nonempty (Seat t) := by
  obtain ⟨k⟩ := inkwell G g b
  obtain ⟨x⟩ := script k h
  exact ⟨x.seat⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
