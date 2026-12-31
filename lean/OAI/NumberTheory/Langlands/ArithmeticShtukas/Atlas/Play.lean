module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Supply
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Listen

/-!
# Return-wing clearance

The return markers use a first ferry (insert after breeze), then
a bunk (lay). The first is quoted at the negative marker displacement;
its rated lift goes though a comparison after inflation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply PIT Galley Podium Pelican Glyph Sweep UpperHalfPlane

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {g : SSP.Gate a.br.W o.br.W}
    {Λ : Type} [Db.Law]
    {u : Arc e g} {p : SSP.Prize Λ g e.b.base (core r)}
    [Probe.PricingAPI] {s : ℕ → ℕ} {d : ℕ} {x y : Podium.Panel}
open Laureate Resolve

section

section
omit [Db.Law] [Probe.PricingAPI]
variable {F F' : Face} (m : Marker a o g F F')

lemma graft_forward (t : F → ℂ) :
    m.graft.left.forward t = t - Lab.rc (-m.displacement) := by
  rcases m with ⟨_|v,y,mv,mw⟩
  · funext i
    change t i = t i - Complex.ofReal (-((0 : ℚ) : ℝ))
    simp
  · funext i
    change _ = t i - Complex.ofReal (-((v.width i : ℚ) : ℝ))
    rw [Complex.ofReal_neg,sub_neg_eq_add]
    rfl

lemma graft_move (t : Zone F) :
    m.graft.left.forward (plus t (-m.displacement)).val = t.val := by
  rw [graft_forward]
  exact add_sub_cancel_right _ _

lemma graft_ferry :
    m.graft.left.wind.ν * squeeze r = squeeze r * boost r := by
  rcases m with ⟨_|v,y,mv,mw⟩ <;> exact boost_squeeze r

end

namespace Market

abbrev littleRun (_ : Market u p s d x) := e.derby x.F (small r)

variable {X : Market u p s d x} {k : X.crew.Key}
  (t : X.Equipped) {F : Face} (m : Marker a o g x.F F) (hk : k.Good)

include t

lemma inflate_quote :
    Quote (r := X.littleRun) (r' := X.run) X.crew.inflate 1 0 :=
  strap_boost (r := X.littleRun) (r' := X.run) t.salary.inflate

include hk

lemma graft_comparison :
    ∃ l r, ((m.T₁ X.crew k).comp X.crew.inflate).Compares (m.little X.crew) l r := by
  have h := hk.latch.postLeg (t.salary.little_fits m)
  rw [Leg.comp_refl, ← Leg.comp_assoc] at h
  exact ⟨_,_,h⟩

lemma graft_pass :
    ∃ (c : ℝ) (l : X.LoopLift),
      Rated (c := X.cup) (c' := X.cup) (l.withLeg (m.T₁ X.crew k)) c (-m.displacement) := by
  obtain ⟨i,j,G⟩ := graft_comparison t m hk
  have q := strap_quote (r := X.littleRun) (r' := X.run) (t.salary.graft m) (graft_move m)
  have p := q.upgrade (inflate_quote t) t.convertible.right.iso G
  obtain ⟨l,f,k⟩ := t.prize.ferries m.graft (t.salary.graft m)
    _ (boost_core r) (graft_ferry m) _ (t.salary.T₁_fits m hk)
    ⟨_,_,G⟩ _ p.fund
  exact ⟨_,l,p.rate f k⟩

lemma return_pass :
    ∃ F : Passport X.venue X.venue,
      F.toLeg = m.T X.crew k ∧ ∃ c,
      Rated (c := X.cup) (c' := X.cup) F c (-m.displacement) := by
  obtain ⟨_,l,p⟩ := graft_pass t m hk
  let v : Outfit g := ⟨_,_,m.w.bill⟩
  obtain ⟨q,f⟩ := t.lift_loop (v := v) (t.salary.bunk m)
  have h := p.then_trip f
  rw [zero_add] at h
  exact ⟨_,rfl, _,h⟩

lemma return_leg [Price.MultiPullAPI] [SealLaw] [SeatLaw] {Y : Market u p s d y}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {b : Booking M e x y} {h : Offer M e g s d x y}
    {δ : ℝ} (margin : Margin X.cup.priceP δ)
    (g : h.Stamped b X.arch X.crew k Y.crew δ) :
    ∃ d : Stop h.slip.K X.book X.book, d.Fits h.wingT.bodyA h.wingT.bodyO := by
  choose F leg charge using fun q => return_pass t (h.slip.mark q) hk
  have clear : Qualified F := static (c := X.cup) (c' := X.cup)
    t.ready t.clear margin fun q =>
      ⟨_,(norm_neg _).trans_lt (g.narrow q),charge q⟩
  obtain ⟨z,_,fare⟩ := t.fare
  exact clear.visit (E := .refl _) leg (g.fliesT z) g.valid.route fare t.fits t.fits
    (Passport.fits_refl _) h.slip.q₀

end Market

end

/-!
# Outgoing wing

Build the paying leg from excursion to the ligand raise, ending
with the evaluation at the actual corner.
-/

section

attribute [local irreducible] Hall.Leg.comp Hall.Leg.raise

namespace Market

variable {X : Market u p s d x} {Y : Market u p s d y} {k : X.crew.Key}

abbrev tower (_ : Market u p s d x) := (guild p).raise (Probe.shape ℚ (x.deg s d))

def sight (A : Passport X.venue X.tower) (d : x.F → ℝ) : Prop :=
  Aim (c := X.cup) (p := p) X.stencil d A

variable (sX : X.Equipped) (sY : Y.Equipped) (hk : k.Good)

include sX hk in
lemma lantern {F : Face} (m : Marker a o g x.F F) :
    ∃ A : Passport X.venue X.tower, sight (X := X) A (-m.displacement) ∧
      A.toLeg = m.G X.arch.antenna X.crew k ∧ (m.x = none → A = X.pass) := by
  have route q :
      (m.graft.left.inlet X.arch.leftA).stencil.route q =
        X.stencil.route q + Lab.rc (-m.displacement) := by
    have f := m.graft.left.forward_route X.arch.leftA q
    rw [graft_forward] at f
    exact (sub_eq_iff_eq_add).mp f
  by_cases hx : m.x = none
  · rcases m with ⟨mx,_,_,_⟩
    change mx = none at hx
    subst mx
    refine ⟨X.pass,?_,rfl,fun _ => rfl⟩
    exact aim_of_arrival (c := X.cup) sX.prize.halo.fits sX.prize.halo.arrives route
  obtain ⟨l,f,a⟩ := sX.prize.arrays (m.inlet X.arch.antenna X.crew) _
    (sX.left.inlet_left m) (sX.right.inlet_right m X.crew)
    (sX.salary.G_fits m hk) (sX.salary.G_compares m hk)
  exact ⟨_,aim_of_arrival (c := X.cup) f a route,rfl,fun h => (hx h).elim⟩

abbrev Light (Y : Market u p s d y) := Laureate.Lift (guild p) Y.venue

include sY in
lemma sleeve {F : Face} (m : Marker a o g F y.F) :
    ∃ l : Y.Light, Sleeve (c := Y.cup) (l.withLeg (m.L Y.crew)) := by
  have f := sY.salary.guide_ready m
  obtain ⟨l,fit⟩ := sY.prize.hangs m.guide m.v.bill f _ (boost_core r) (boost_squeeze r)
  exact ⟨l,fit,_,f.right,rfl⟩

variable {M : Type} [GeneralizedBooleanAlgebra M]
    {b : Booking M e x y} {h : Offer M e g s d x y}

abbrev leading (Y : Market u p s d y) (v) (l : Y.Light) :=
  l.withLeg (Y.crew.lead v)

abbrev read (X : Market u p s d x) (t : ℚ) : Passport X.venue (guild p) :=
  readout X.crown X.leg t

abbrev goal (Y : Market u p s d y) (_ : Market u p s d x) :=
  Y.venue.raise (Probe.shape ℚ (x.deg s d))

abbrev lastLeg (Y : Market u p s d y) (X : Market u p s d x) (b : Booking M e x y) :
    Passport (Y.goal X) Y.venue :=
  Y.venue.viewAt (Probe.corner _ b.xstop)

variable [Price.MultiPullAPI] [S.Pulls] [o.U.CI] [WinchLaw] [InkLaw] [Price.Brody] [Probe.ComparisonAPI]

include sX sY hk in
lemma sortie {δ : ℝ} (margin : Margin X.cup.priceP δ)
    (g : h.Stamped b X.arch X.crew k Y.crew δ) {t : ℚ} (eq : b.xstop = pixelBias x t) :
    ∃ (l : Y.Light) (F : h.slip.r → Passport X.venue (Y.goal X)),
      (Y.leading b.main l).Fits ∧
      Qualified F ∧
      (∀ q, (F q).toLeg = (h.slip.mark q).S X.arch.antenna X.crew k Y.crew) ∧
      (Y.lastLeg X b).comp (F h.slip.q₀) = (Y.leading b.main l).comp (X.read t) := by
  choose A aim legs root using fun q => lantern sX hk (h.slip.mark q)
  choose l sl using fun q => sleeve sY (h.slip.mark q)
  let L q := (l q).withLeg ((h.slip.mark q).L Y.crew)
  obtain ⟨w,rent⟩ := g.rent
  let q := h.slip.q₀
  have first : L q = Y.leading b.main (l q) := by
    unfold L
    rw [rent]
  refine ⟨l q,fun k => excursion (c := X.cup) (c' := Y.cup) (A k) (L k), ?_, ?_, ?_, ?_⟩
  · rw [← first]
    exact (sl q).fits
  · exact excursion_clear (c := X.cup) (c' := Y.cup)
      sX.prize.currency sX.ready sX.cover sY.clear Y.crew.top.right margin
      (fun k => ⟨_,(norm_neg _).trans_lt (g.narrow k),aim k⟩) sl
  · intro j
    unfold Marker.S
    rewrite [← legs j]
    rfl
  · refine (view_excursion (c := X.cup) (c' := Y.cup)
      (A q) (L q) (Probe.corner _ b.xstop)).trans ?_
    have no : (h.slip.mark q).x = none := by rw [rent]
    rewrite [first,root q no, eq]
    rfl

include sX sY hk in
lemma crossing [SealLaw] [SeatLaw] {δ : ℝ} (margin : Margin X.cup.priceP δ)
    (g : h.Stamped b X.arch X.crew k Y.crew δ) {t : ℚ} (eq : b.xstop = pixelBias x t) :
    ∃ (l : Y.Light), (Y.leading b.main l).Fits ∧
      ∃ pin, Admission h.slip.K X.book Y.book h.wingS.bodyA h.wingS.bodyO
        h.slip.κ.src ((Y.leading b.main l).comp (X.read t)) (h.priceTag b) pin := by
  obtain ⟨l,F,fit,clear,legs,root⟩ := sortie sX sY hk margin g eq
  obtain ⟨z,_,fare⟩ := sY.fare
  exact ⟨l,fit,_,clear.admission (E := Y.lastLeg X b) legs (g.fliesS z)
    g.valid.route fare sX.fits sY.fits (Passport.fits_viewAt _ _)
    _ g.valid.src root⟩

end Market

end

/-!
# The two-wing duplex

Use the two legacy lifts and the stage law to redeem the clapper.
The playback statement preserved for film is `CueSheet`.
-/

section

namespace Market

/-- Definitional identification: the book-and-dye cast is this panel. -/
abbrev panel (X : Market u p s d x) : Atlas.Panel X.venue (medal p) where
  book := X.book
  g := X.read
  pin := X.dial.price
  color := X.cast.C.P
  silver := X.cast.base.Q
  gold := X.cast.C.Q
  stage := X.cast.price
  shift := X.cast.shift

variable {X : Market u p s d x} {Y : Market u p s d y} {k : X.crew.Key}
  {M : Type} [GeneralizedBooleanAlgebra M]
    {b : Booking M e x y} {h : Offer M e g s d x y}

structure CueSheet (X : Market u p s d x) (Y : Market u p s d y)
    (b : Booking M e x y) (h : Offer M e g s d x y)
    {t : ℚ} (D : Bill.Duplex M X.cast Y.cast t)
    (coat : Y.Dress) (l : Y.Light)
    (tap : M → (h.slip.κ.tgt ⟶ h.slip.κ.tgt)) : Prop where
  matched : D.Matched b.Ω
  paid : coat.Paid
  fits : (Y.leading b.main l).Fits
  taps : Taps b.Ω h.slip.κ tap
  heard : Heard (X := X.panel) (Y := Y.panel) D (clapper b h tap)
    (Y.leading b.main l) coat.passport h.wingS.bodyA (h.priceTag b)

attribute [local irreducible] Passport.comp

lemma Equipped.read_fits (sX : X.Equipped) (t : ℚ) : (X.panel.g t).Fits :=
  (Passport.fits_viewAt (guild p) (Probe.corner (x.deg s d) (pixel _ t).level)).comp sX.prize.halo.fits

theorem play [Price.MultiPullAPI] [SealLaw] [SeatLaw]
    [S.Pulls] [o.U.CI] [WinchLaw] [InkLaw] [Price.Brody] [Probe.ComparisonAPI]
    (sX : X.Equipped) (sY : Y.Equipped) (hk : k.Good)
    {δ : ℝ} (margin : Margin X.cup.priceP δ)
    (g : h.Stamped b X.arch X.crew k Y.crew δ) {t : ℚ} (eq : b.xstop = pixelBias x t)
    {fx : X.Dress} {fy : Y.Dress} (ix : fx.Paid) (iy : fy.Paid) :
    ∃ D : Bill.Duplex M X.cast Y.cast t,
      HeardBack X Y b h D fx.dye fy.dye ∧
      TriCat.Exact D.pin.L ∧
      ∃ l tap, CueSheet X Y b h D fy l tap := by
  obtain ⟨l,fit,pin,ok⟩ := crossing sX sY hk margin g eq
  obtain ⟨tap,taps⟩ := g.valid.taps
  have switch : Bill.Switch (D := h.slip.K.triCat) b.Ω tap :=
    ⟨taps.add.bot,taps.top,fun _ _ => taps.mul ..,fun _ _ d => taps.add.add d⟩
  obtain ⟨D,m,f,r⟩ := plays (X := X.panel) (Y := Y.panel) (c := clapper b h tap)
    sX.fits sY.fits (guildFits p) gold_pure (sX.read_fits t) fit ix.fits iy.fits
    switch (return_leg sX hk margin g) ok
  refine ⟨D, ⟨tap,taps,f.spin fx.spin fy.spin⟩, ?_, l,tap,m,iy,fit,taps,r⟩
  obtain ⟨i⟩ := f.line
  exact ((DGCat.Obj.exact _).comp (DGCat.Obj.exact _)).of_iso i.symm

end Market

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
