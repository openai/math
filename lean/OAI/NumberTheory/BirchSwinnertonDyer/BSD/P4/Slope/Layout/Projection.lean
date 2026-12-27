module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Layout.Heat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.See


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope.Layout
open SharedCat Rect P3.Stars Log Category Snake

variable {n : ℕ} {C : Context} {p : Site} {D : Layout C p.cfg n} {Y : Primary}

variable {l u c d : Line} {A : Staff p.cfg} {i : Zig n}
  {W : D.Traveler} {P : D.desks} {y : p.Admits Y}
  (L : Lock W P y)

/-! ## Flash

Projection at an individual face via the lease.
Compatible with cutoff `Stencil.cut` by frame laws.
Kills mu by arithmetic `mu_see`.
-/

namespace Covers

variable (s : D.K.Look i)

lemma cut (h : D.Covers c A) (g : D.Covers d A) (cd : c ≤ d) :
    ((Stencil.simple Y).cut D cd).fire W (h.rich y) (g.rich y) s ≫ (g.tag L s).hom =
      (h.tag L s).hom ≫ (P.raw.obj i).carry le_rfl .. :=
  h.carry g L s ((g.high (D.patch s)).cut (cd _))
    (((Stencil.simple Y).cut D cd).send (h.rich y) (g.rich y) _) rfl

abbrev flash (h : D.Covers c A) (I : Slab) :=
  (h.tag L s).hom ≫ (P.raw.obj i).see _ _ _ I

lemma cut_flash (h : D.Covers c A) (g : D.Covers d A) (cd : c ≤ d) (I : Slab) :
    ((Stencil.simple Y).cut D cd).fire W (h.rich y) (g.rich y) s ≫ g.flash L s I =
      h.flash L s I := by
  rw [flash, ← assoc, h.cut L s g cd, assoc]
  exact (h.tag L s).hom ≫= (P.strong i).carry_see ((g.high (D.patch s)).cut (cd _)) _

private lemma pull {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X Y X' Y' Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'}
    (e : IsSES f g) (a : X' ≅ X) (b : Y' ≅ Y)
    (w : f' ≫ b.hom = a.hom ≫ f) :
    IsSES f' (b.hom ≫ g) :=
  e.of_iso a.symm b.symm (Iso.refl _)
    (by rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← assoc, ← w, assoc,
      Iso.hom_inv_id, comp_id])
    (by simp)

lemma ses (h : D.Covers l A) (g : D.Covers u A) (le : l ≤ u) :
    IsSES (((Stencil.simple Y).cut D le).fire W (h.rich y) (g.rich y) s)
      (g.flash L s (D.Q.slab (D.patch s) l u)) :=
  pull ((P.strong i).see_ses (le _) (g.high (D.patch s))) (h.tag L s) (g.tag L s)
    (h.cut L s g le)

lemma snuff (h : D.Covers c A) (b : ((Stencil.simple Y).less l u).Solid D c A)
    (le : l ≤ u) :
    ((Stencil.simple Y).mu D le c).fire W b (h.rich y) s ≫
      h.flash L s (D.Q.slab (D.patch s) l u) = 0 := by
  let t := D.patch s
  let f := (Stencil.simple Y).mu D le c
  exact h.null L s _ (f.send b (h.rich y) t)
    ((Backdrop.nominal C).mu_see Y ((Backdrop.nominal C).star (D.Q.star t))
      (le (faceTop t)) (c (faceTop t)) (a := account A (faceTop t)) (b := account A (faceTop t))
      (b.high t) ((h.rich y).high t) ((f.fits t).refl _))

end Covers

variable (D Y)

abbrev thin (l u) := (Stencil.simple Y).less l u
abbrev foil (l u) := (thin Y l u).less l u

/-- Sufficient bill conditions for both twists, all with one pole account.
Rows l and c need functoriality; intermediate row u only needs pointwise
sections. The foil at l is not needed. -/
structure Tickets (l u c : Line) (A : Staff p.cfg) : Prop where
  peak : D.Peak l u c
  low : D.Invoice Y l A
  mid : D.Covers u A
  high : D.Invoice Y c A
  thinLow : D.Bill ((thin Y l u).pour l) (account A)
  thinMid : (thin Y l u).Solid D u A
  thinHigh : D.Bill ((thin Y l u).pour c) (account A)
  foilMid : (foil Y l u).Solid D u A
  foilHigh : D.Bill ((foil Y l u).pour c) (account A)

variable {D Y}

lemma Peak.tickets (k : D.Peak l u c) (y : p.Admits Y) :
    ∃ A, D.Tickets Y l u c A := by
  have t : D.Solvent (thin Y l u) := (D.simple y).less k.low k.down
  have f : D.Solvent (foil Y l u) := t.less k.low k.down
  refine Filter.Eventually.exists (f := bank p.cfg) ?_
  filter_upwards [k.low.invoice y, D.covered u, k.top.invoice y,
    (t l k.low).funds, D.liquid ((thin Y l u).pour u), (t c k.top).funds,
    D.liquid ((foil Y l u).pour u), (f c k.top).funds]
    with A h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨k, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

namespace Tickets

variable (H : D.Tickets Y l u c A)

include H in
lemma gap : l ≤ c := H.peak.gap.trans H.peak.more

/-- Projection along the panorama. -/
abbrev projection : H.high.bill.pan W ⟶ H.peak.crease.pan P :=
  H.high.present L ≫ H.peak.crease.see P H.high.perch

variable (s : D.K.Look i)

lemma projection_app :
    (H.projection L).app s = H.high.covers.flash L s (D.Q.slab (D.patch s) l u) := rfl

lemma columnCore :
    Stack
      (((Stencil.simple Y).cut D H.gap).fire W H.low.bill.rich H.high.bill.rich s)
      (((thin Y l u).cut D H.gap).fire W H.thinLow.rich H.thinHigh.rich s)
      (((thin Y l u).mu D H.peak.gap c).fire W H.foilHigh.rich H.thinHigh.rich s)
      (((Stencil.simple Y).mu D H.peak.gap c).fire W H.thinHigh.rich H.high.bill.rich s)
      (H.high.covers.flash L s (D.Q.slab (D.patch s) l u)) := by
  let F := Stencil.simple Y
  let G := thin Y l u
  have h := H.peak.gap
  have k := H.peak.more
  have x := H.low.bill.rich
  have z := H.high.bill.rich
  have m := H.mid.rich y
  have b := H.thinLow.rich
  have t := H.thinHigh.rich
  refine ⟨F.mono W s H.gap x z, G.mono W s H.gap b t, H.high.covers.snuff L s t h,
    _, _, _, _, _, _, _, _,
    F.cuts W s h k x m z, G.cuts W s h k b H.thinMid t,
    F.shelf W s h k H.thinMid t x m z,
    G.shelf W s h k H.foilMid H.foilHigh.rich b H.thinMid t, ?_⟩
  rw [H.mid.cut_flash L s H.high.covers k]
  exact H.low.covers.ses L s H.mid h

lemma column :
    Stack
      ((((Stencil.simple Y).cut D H.gap).pan W H.low.bill H.high.bill).app s)
      ((((thin Y l u).cut D H.gap).pan W H.thinLow H.thinHigh).app s)
      ((((thin Y l u).mu D H.peak.gap c).pan W H.foilHigh H.thinHigh).app s)
      ((((Stencil.simple Y).mu D H.peak.gap c).pan W H.thinHigh H.high.bill).app s)
      ((H.projection L).app s) := by
  rw [Heat.pan_app, Heat.pan_app, Heat.pan_app, Heat.pan_app, projection_app]
  exact H.columnCore L s

include L in
lemma snow {m} (w : D.K.Long m) :
    Snow 4 (m + 1) (H.peak.crease.pan P) :=
  fun j hj => stack (H.low.bill.snow W w) (H.high.bill.snow W w)
    (H.thinLow.snow W w) (H.thinHigh.snow W w)
    _ _ _ _ (H.projection L) (fun s => H.column L s) j (by omega)

end Tickets

include L in
/-- Five-link bound. -/
theorem path_bound {m} (w : D.K.Long m) : Snow 5 m P.V := by
  refine paid_off L w fun _ _ _ k => ?_
  obtain ⟨_, h⟩ := k.tickets y
  exact h.snow L w

end BSD.P4.Slope.Layout

end OAI.NumberTheory.BirchSwinnertonDyer
