module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.LastLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Last.Exchange

/-!
# From pen receipts to G payments (F.D10)

`Last.License.shop`: convert local receipts, using calibrated exchange
and the last-mile lemma at full mode.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Last

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Place Aurora G G.Lyre G.Head Band.Pre
open scoped Matrix

variable [Zoom]

private theorem spin_eq (ℓ : Coin) : spin ℓ.H = compass ℓ.J ℓ.unit ℓ.du ℓ.C := by
  unfold compass spin Coin.H Coin.eye Coin.u Coin.B
  simp only [smul_smul, div_eq_mul_inv]

variable [Request] [Design] [Forecast] {b : Book} {σ : Skin b.page}

section
variable (σ) (a : Atlas b) (c : a.Cell) (t : Target b.page) {k : K} (ne : k ≠ 0)
include ne

private theorem reed_eq (T z) :
    σ.b.reed (t.spoke k T 0) = σ.b.reed (t.spoke k T z) := by
  simp only [Roll.reed, t.anchor_spoke ne, t.hard_eq_strum ne]

private theorem banner_eq (T z p) :
    banner σ a c t k T p = (coin σ a c t p (σ.b.reed (t.spoke k T z))).map := by
  simp only [Coin.map, banner, Coin.weight, spin_eq, coin, inv_div, ← reed_eq σ t ne T z]
  congr 3
  ring

end

namespace License

variable [E.Size] [Socket] [Pen.Press]
variable {o : Office b} (l : License o σ)
include l

theorem rates {c t k T z p} (knot : k ≠ 0)
    (range : o.g.Range b.f (t.spoke k T z))
    (win : p ∈ o.a.window c) (spot : p ∈ Spot o.toJar t.hue) :
    Rates σ o.a c t k T p := by
  have v := l.soft spot.2
  have reed := l.streams.reed _ (l.roll ▸ range) (t.sec_spoke knot T z)
  have h := l.calibrated win v reed
  constructor
  · rw [banner_eq _ _ _ _ knot T z]
    exact h.price_map
  · rw [banner_eq _ _ _ _ knot T z]
    simpa only [transfer, neg_neg] using h.inv_map
  · rw [banner_eq _ _ _ _ knot T z]
    exact h.det_map
  · exact (l.tip win v).1
  · simpa only [spin_eq, coin] using h.pointer.spin_det
  · exact (reed_eq σ t knot T z).trans_ne reed.ne_zero

variable (m : Mint o Show.Valid σ) {s : Sun o} (h : s.Right)
include m h

private theorem tune : Tune b σ s.t s.k s.T s.z :=
  let a := m.meta s h
  ⟨l.toRuler, l.roll ▸ a.2.2, a.1, h.knot⟩

variable [ArcTheory] [ElemTheory]

private theorem calibration (p) (spot : s.spot p) : Calibration s σ p := by
  have v := l.soft spot.2.2
  have r := l.tune m h
  obtain ⟨cost, eye⟩ := l.tip spot.1 v
  refine ⟨?_, eye, ?_⟩
  · rw [Ore.cane, neg_sub, sub_eq_add_neg, add_comm]
    exact r.reed.mul cost
  · rw [l.roll]
    intro spr tone q patch eq
    refine ⟨?_, l.gradient spot.1 v r tone patch eq⟩
    exact Eq.trans (congrArg (· * _) (l.dye 0 _ _ _)) (r.payment tone spot.1)

variable {q : Part → ℝ} (price : ∀ i, Price (q i) (s.L i)) (v : K)
include price

local notation "ℓ" p:max => coin σ o.a s.c s.t p (σ.b.reed s.spoke)
local notation "P" => (∑ i, q i) - bannerFee b
local notation "loc" p:max => b.ann.pocketChart p
local notation "a" => Sky.rest v
local notation "g" => o.oracle.venue a
local notation "Λ" => o.oracle.Λ
local notation "y" => s.chip.y a
local notation "F₀" => s.chip.F a

private def claim (σ : Skin b.page) (s : Sun o) (v : K) (p : K4) : Claim where
  yaw := o.yaw (Sky.rest v) (b.ann.pocketChart p)
  dye := o.dyeG (Sky.rest v, 0, b.ann.pocketChart p) s.spoke
  test := (coin σ o.a s.c s.t p (σ.b.reed s.spoke)).test
  drop ξ := s.drop v ξ p
  bright := s.bright σ p

private theorem receipt {p} (spot : s.spot p) :
    Receipt b σ s.t s.k s.T s.z Λ g y F₀ P (loc p) (claim σ s v p) := by
  have w := l.soft spot.2.2
  have r := l.tune m h
  have shade := l.shade r spot.2 v 0
  have c := l.calibrated spot.1 w r.reed
  obtain ⟨quiet, met⟩ := l.background spot.1 spot.2 a
  refine ⟨w, quiet, met, shade.price, c.price_test, l.approx w, c.null_test,
    m.lifts s h v spot, ?_⟩
  intro ξ dial
  let F := s.pre.seats (s.seat v ξ p) s.label
  have bll := m.bill s h price (l.calibration m h) v dial spot
  have e : b.i 5 ≤ b.i 11 := by eprice [b.yr.pos]
  constructor
  · rw [sub_eq_add_neg _ (bannerFee b)]
    exact c.density (f := F) e (allowance b) shade.low bll.ink
  · have out : s.bright σ p = (ℓ p).map *ᵥ s.pair := by
      rw [Sun.bright, banner_eq _ _ _ _ h.knot s.T s.z]; rfl
    change ∀ i, Price (P + _) (_ - _ * KC.ofK (s.bright σ p i))
    rw [out, sub_eq_add_neg _ (bannerFee b)]
    exact c.bill (f := F) (by eprice [b.yr.pos]) e (allowance b) bll.symm bll.ink
      (bll.trans.mono (by gcongr 1; eprice [b.yr.pos])) bll.pair

private theorem concert : Concert b σ s.t s.k s.T s.z Λ g y F₀ P := by
  have r := l.tune m h
  obtain ⟨⟨_, hs, _, t⟩, floor⟩ := m.ticket s h
  refine ⟨l.speak hs t floor r a, r, fun X₀ θ nz => ?_⟩
  obtain ⟨lvl, _, p, spot, rfl⟩ := m.reach s h (v := v) (X := X₀) (θ := θ) nz
  exact ⟨l.cut lvl, _, l.receipt m h price v spot⟩

omit price h in
theorem shop [SW.Theory] [IntegrationTheory] [GenericTheory] [FourierTheory] [ClockTheory] :
    Shop o σ where
  rates _ := l.rates
  sale s h _ price v _ win spot := by
    have c := l.concert m h price v
    rw [hear, ite_eq_left (s.t.cartInt_spoke.mp c.tune.int), ear, ite_eq_left ⟨h.knot, spot⟩]
    exact c.redeem (l.receipt m h price v ⟨win, spot⟩)

end License
end

/-! ## Honest era calibration -/

section

open ZoomCalc Place Aurora G G.Lyre G.Head Band.Pre Elastic Elastic.Symbol

variable [Request] [Design] [Forecast] [Zoom]

private theorem quiet {b : Book} (h : b.Ready) {x} (hx : x ∈ b.ann.tube)
    {g : MF} (symm : (g x).IsSymm)
    (met : Set.EqOn (nominal b.ann) g (disc (10 * b.d) x)) :
    Quiet b.d x b.lam g := by
  have wd : b.w ≤ b.d := by rw [h.width]; unfold Book.fare; eprice [b.yr.pos]
  have gx : g x = KC.cmat (b.ann.gCart x) := (met mem_disc_self).symm
  refine ⟨?_, ?_, h.lam.ofK.mono (neg_le_neg wd), symm, ?_⟩
  · have c := h.regular.cart_reg
    have fair : FairZ b.w x (nominal b.ann) :=
      ⟨by rw [h.width]; unfold Book.fare; eprice [b.yr.pos],
        (c.hol _ hx).cmat, fun y hy => (c.val _ hx y hy).cmat⟩
    exact (fair.mono (by linarith only [pos b, wd])).congr met
  · rw [gx, ← KC.cmat_inv]
    exact (h.regular.cart_inv_reg.val _ hx _ mem_disc_self).cmat.mono (neg_le_neg wd)
  · rw [gx, ← KC.c_det]
    simpa using h.regular.cart_det hx

variable [Size] [Flute] {i : G.Issue}
local notation "b" => Book.openSet i.y i.h

omit [Size] in
private theorem cut (e : EChi) {x} (h : Fuzzy (b).stepup ((b).ann.level x)) :
    (i.alter e).kit.cut x = 1 := by
  have p : 0 < 1e-20 * i.d.Ldiam := i.bar_pos true
  apply i.plateau
  change Fuzzy (1e-19 * i.d.Ldiam) (i.h.level x) at h
  linarith only [h.two_mul (h.nonneg (by linarith only [p]))]

variable [Touch.Battery] [FrameTheory] [Boards] [Quill] [Wicket] [Ingot]
variable [G.Shell] {z : Slip} {o : Office (Book.openSet i.y i.h)}

private theorem bg (h : Guide i z o.oracle o.toJar)
    {x} (hx : x ∈ i.area)
    (tube : x ∈ (b).ann.tube) (a) :
    Quiet (b).d x o.oracle.Λ (o.oracle.venue a) ∧
      o.oracle.venue a x = nominal (b).ann x := by
  have eq : Set.EqOn (nominal (b).ann) (o.oracle.venue a) (disc (10 * (b).d) x) := by
    intro y hy
    symm
    ext1 j k
    refine h.legacy.venue_exact a y (Lookup.area_halo (h.credible.suite.area_wide x hx ?_)) j k
    exact High.mono hy (by change _ ≤ 10 * (i.y.f * db i.y.page); eprice [i.y.pos])
  rw [h.legacy.lambda]
  exact ⟨quiet h.ready tube (h.legacy.venue_symm ..) eq, (eq mem_disc_self).symm⟩

variable [Geo.Camera] [Pen.Press] [G.Heads] [G.Streams]
variable [PaneTheory] [AuroraWeatherTheory]

private theorem instruments (h : Guide i z o.oracle o.toJar)
    {e} (u : i.Usage (some e)) (dawn : Weather.Dawn o.a) :
    Instruments (i.alter e) o.a := by
  obtain ⟨_, _, recd⟩ := h.sprite
  exact {
    f := rfl
    wide := rfl
    pitch := h.credible.receipt.pitch
    well := h.credible.receipt.well
    package := h.credible.suite.piece _ u
    streams := h.credible.ready.streams
    pane := PaneTheory.pane recd.toRecord
    venue := recd.toVenue
    law := dawn.law
    ready := h.ready
    tariff := recd.tariff }

variable [G.Bank] [Socket] [Charter] [Calder] [Engine.World]
variable [Axis.Theory] [ClockTheory] [GraftTheory] [ArcTheory]

private theorem license (h : Office.Honest i z o) :
    License o (i.alter o.eChi) := by
  have p := h.package
  have I := instruments p.guide p.usage p.dawn
  refine ⟨I, p.guide.roll, (p.guide.soft _ _ _).mp, cut _, ?_, ?_⟩
  · intro _ _ _ win spot a
    exact bg p.guide ((p.guide.soft _ _ o.eChi).mp spot.2).1.1 (I.tube win) a
  · intro _ _ _ valid feedback floor _ _ _ _ r a
    have run := p.coupled.runsG (eh_enc ..) r.gh
    exact sound p.sound (h.hot.place valid Season.warm_valid (by simp))
      r.has (run.has.mpr r.has) (run.windows.symm.subset rfl)
      (fun _ e => (p.coupled.extra.mp e).1) (run.buzz _) feedback floor
      (Lookup.ready_venue p.guide.legacy _ a)

omit [Zoom]

/-- The last-mile payment law. -/
theorem payment [ElemTheory] [SW.Theory] [IntegrationTheory] [GenericTheory] [FourierTheory] :
    LastLaw where
  shop h m := (license h).shop m

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Last.payment

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Last
