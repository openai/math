module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Market.Meter

/-!
# Cue at a shot

A grip lands on the cell of the **left-unit padded** spool.
A cue uses unpadded spool and composes with the cord to that cell.
The two prices agree as words after undoing the left unit.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply PIT Emission Probe Galley
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section

open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Galley.Bow x} {F : Face} {L : Layout S}
    {A : Dock z F L} {v : z.Y F L} {μ : S.Move}

open Luff
variable [Db.Law]
variable [PrismLaw] [PricingAPI] [InkLaw] [U.CI] [S.Pulls] [Rollout.Tools]

def lanyard (t : (unit v μ).Tight A) (X : x.Spool) : Brand A.D.Obj :=
  have := t.cord_iso X
  sig (asIso (cord A v μ X))

lemma pad (t : (unit v μ).Tight A) (X : x.Spool) :
    ∃ k : A.cell v (tUnit _ ⊗ₒ X) ≅ A.cell v X, k.inv = A.band v (tLUnit X).inv ∧
      lanyard t X = sig (t.grip X) * sig k := by
  refine ⟨⟨A.band v (tLUnit X).hom,A.band v (tLUnit X).inv,?_,?_⟩,rfl,?_⟩
  · rw [← t.port.band_seq, IsoA.hom_inv, t.port.band_aid]
  · rw [← t.port.band_seq, IsoA.inv_hom, t.port.band_aid]
  · rw [← sig_trans]
    simp only [lanyard]
    congr 1
    apply Iso.ext
    rw [asIso_hom, Iso.trans_hom, Tight.grip_hom]
    rfl

end

open Podium Pelican Glyph Sweep UpperHalfPlane

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {g : SSP.Gate a.br.W o.br.W}
    {Λ : Type} [Db.Law]
    {u : Arc e g} {p : SSP.Prize Λ g e.b.base (core r)}
    [Probe.PricingAPI] {s : ℕ → ℕ} {d : ℕ} {x y : Podium.Panel}
open Laureate Resolve

section

open Camera Replay

namespace Market

variable {Y : Market u p s d y} (ty : Y.Equipped)
  [PrismLaw] [InkLaw] [Rollout.Tools] [S.Pulls] [a.U.CI]

abbrev Equipped.cue (v : a.bow.Y y.F (big r)) : a.br.Spool → Brand Y.run.a.D.Obj :=
  lanyard (μ := boost r * squeeze r) (ty.salary.hand v).left

variable {G : Grid} {v : a.bow.Y y.F (big r)} {coat : Y.Dress} {l : Y.Light}

lemma Shot.plays (shot : Y.Shot G v) (paid : coat.Paid) (fits : (Y.leading v l).Fits) :
    (styled (c := Y.crown) (Y.leading v l) coat.passport (ty.cue v) shot.pose.meter).Plays
      shot.pose (squeeze r) (stroke r) := by
  have h := ty.salary.hand v
  exact ty.prize.scores shot.pose shot.seen _ _ (boost_core r) (boost_squeeze r)
    _ h coat.v.cover paid.ready paid.pos _ rfl (paid.fits.comp fits) _
    (left_boost r) (reaches r)
    (Luff.Tight.cord_iso (v := v) h.left)

end Market

end

/-!
# Receipt-positive viewing

The film works for any calibrated raw receipt: price at the source,
against the grip (padding removed when translating to unit cue).
-/

section

open Camera Replay
open scoped Ac
open Probe

namespace Market

variable {X : Market u p s d x} {Y : Market u p s d y} {G : Grid}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {b : Booking M e x y} {h : Offer M e g s d x y}

abbrev receiver (Y : Market u p s d y) := screen Y.crown Y.leg (squeeze r)

section
variable (X Y G b h) (ty : Y.Equipped) (shot : Y.Shot G b.main)

/-- The calibration condition at `Z`: specify the receipt source
and the raw grip price of the year. -/
def Calibrated (Z : X.run.a.D.Obj) (W : a.br.Spool)
    (i : (h.cashSA.eval Z).src ≅ shot.pose.source (tUnit _ ⊗ₒ W)) : Prop :=
  ∃ word : Brand a.br.C.Obj,
    word.Fits ((X.read (G.label 0)).a.ob Z) (Brine.wearing W) ∧
    sig i = vertex Z (h.priceTag b) *
      push (Y.crew.lead b.main).a word * sig ((ty.salary.hand b.main).left.grip W)

variable {X Y G b h} {D : Bill.Duplex M X.cast Y.cast (G.label 0)}
    {f : ℝ} {P : Partner Y.cast.C f}

def Watches (h : Offer M e g s d x y)
    (F : Film D.last P Y.cast.colors) : Prop :=
  ∀ Z W i, Calibrated X Y G b h ty shot Z W i →
    Cooled G X.cast.H (X.source.obj Z) ∧
    (shot.pose.receipt _ _ (fun m =>
       Y.run.a.band b.main (tLUnit W).inv ≫ i.inv ≫ (h.cashSA.eval Z).cash m)).Bridges
      Y.receiver D.lastTap F (X.source.obj Z)

end

variable [PrismLaw] [InkLaw] [Rollout.Tools] [S.Pulls] [a.U.CI]
    {D : Bill.Duplex M X.cast Y.cast (G.label 0)} {coat : Y.Dress} {l : Y.Light}
    {tap : M → (h.slip.κ.tgt ⟶ h.slip.κ.tgt)} (book : CueSheet X Y b h D coat l tap)
    (ty : Y.Equipped) (shot : Y.Shot G b.main)

include book in
lemma calibrated_redeems (Z W i) (c : Calibrated X Y G b h ty shot Z W i) :
    Redeems (c := Y.crown) shot.pose X.panel (clapper b h tap)
      (Y.leading b.main l) (ty.cue b.main)
      h.wingS.bodyA (h.priceTag b) Z _ _
      (fun m => Y.run.a.band b.main (tLUnit W).inv ≫ i.inv ≫ (h.cashSA.eval Z).cash m) := by
  obtain ⟨w,fit,price⟩ := c
  obtain ⟨k,kf,p⟩ := pad (μ := boost r * squeeze r) (ty.salary.hand b.main).left W
  let L := (Y.leading b.main l).a
  refine ⟨_,fit,sig (Iso.refl (h.cashSA.eval Z).tgt),?_⟩
  have qi : sig (i ≪≫ k) =
      vertex Z (h.priceTag b) * (push L w * ty.cue b.main W) := by
    change ty.cue b.main W = _ at p
    rw [sig_trans,p,price,mul_assoc _ _ (sig k), ← mul_assoc _ (push L w)]
  intro m
  rw [← qi, across]
  have cash : (clapper b h tap).cue ≫ (clapper b h tap).tap m = h.slip.κ.cash m :=
    book.taps.cash m
  rw [cash, ← kf, Iso.trans_hom, Category.assoc, k.hom_inv_id_assoc,
    i.hom_inv_id_assoc, Iso.refl_hom]
  exact Category.comp_id ((h.cashSA.eval Z).cash m)

include book in
lemma roll [ApertureAPI] [FundingAPI] (tx : X.Equipped)
    (z : Y.crown.lyre.Tuned) (f : ℝ) (floor : Stitch.Floor f) :
    ∃ F : Film D.last (Y.mate z f) Y.cast.colors,
      F.Local ∧ Watches ty shot h F := by
  have ready : Y.crown.lyre.Ready (Atlas.stand Y.panel) (stroke r) :=
    (z.projects ((typeface Y.crown Y.leg).seat I) _).toPreserves
  obtain ⟨F,loc,e⟩ := Heard.film (c := Y.crown) (X := X.panel) (Y := Y.panel)
    shot.pose ready book.heard rfl (shot.plays ty book.paid book.fits)
      (shot.fee ty floor)
  refine ⟨F,loc,?_⟩
  intro Z W i c
  exact ⟨tx.cooled Z W c.choose_spec.1.iso,
    e _ _ _ _ (calibrated_redeems book ty shot Z W i c)⟩

end Market

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
