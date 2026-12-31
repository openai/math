module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintLicense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Program.SynthesisBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Coupon

/-!
# The effective physical dictionary at an ordinary pen

Contract. At the level of the priced years.

* Meter: charged commands using physical 24-way transactions
  (and optionally isolated pairs) plus metric corrections.
  See `Shop`. Manufacture the prescribed effective density;
  after mask averaging, before tile averaging.
* Also a formula for the isolated interaction, a power response,
  used for the calibration background.
* A support theorem via coverage.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

namespace Mint

namespace Shop

variable [Request] [Design] [Forecast] {y : Year} {ι : Type}

/-- The dose we purchase. -/
abbrev slip (s : Shop y ι) (kind : Bool) (i : ι) (ct : K)
    (ink : Pen.Ink K KC) : WZ.Slip (staff y) :=
  ⟨s.key, s.snap i, s.Λ, s.venue i, kind, s.batch kind, false, s.drum i, ink, ct⟩

def Receipt [Pen.Chief] (s : Shop y ι) (kind : Bool) (i : ι) (ct : K)
    (ink : Pen.Ink K KC) (F : MF) : Prop :=
  ∃ c : WZ.Coupon (s.slip kind i ct ink), c.Good ∧ c.vac = F

end Shop

/-- Data to measure a power response. -/
structure Power (s : Pen.Staff) where
  i : s.Lane
  e : Bool
  rate : Bool → KC
  w : Bool → K4 → KC

namespace Power

def κ (s : Pen.Staff) : K :=
  2 * Pen.Badge.step s.lanes * Program.beacon

variable {s : Pen.Staff}

/-- Using an isolated response with both leaves marked; both stamps
here have a simple central formula at the chosen wing. -/
structure SetUp (p : Power s) (l : WZ.Slip s) : Prop where
  constant : Price 0 l.Λ
  nominal : l.venue = l.snap.nominal
  solo : l.solo = true
  neg : l.neg = false
  muted : l.muted = true
  in_batch : s.batch p.i = l.book
  pol : (l.snap.mill.paint p.i).pol 0 = 0
  drum (n) : l.drum p.i p.e 0 n ≠ 0
  rate (n) : p.rate n ≠ 0
  lifts (n) : Lifts (p.w n)
  price (n x) : Price (-l.k.w 1999) (p.w n x)
  stamp (n z x) : l.ink p.i p.e n (z,x) = p.rate n * p.w n x
  blank (j) : s.batch j = l.book → j ≠ p.i → l.ink j p.e false = 0

def cost (p : Power s) (l : WZ.Slip s) : KC :=
  (l.snap.mill.α ^ 4 : KC)⁻¹ * l.snap.mill.n ^ 2 *
    ∏ n, l.drum p.i p.e 0 n * p.rate n

def target (p : Power s) (snap : Pen.Snap s K) (q : Pen.Spot) : KM :=
  let f := snap.wing p.e
  let v := fun i => (f.jac q.z q.a i 3 : KC)
  let price := -κ s * (snap.stave.glow p.e q.z q.l) ^ 2 *
    |f.opt q.z q.a 0| / |(f.jac q.z q.a).det|
  (price * ∏ n, p.w n (f.chart.pos q.a)) • Matrix.vecMulVec v v

end Power
end Mint

open Mint

class Theory [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] : Prop where
  serves {y : Year} {ι : Type} {s : Shop y ι} : s.Setup → s.Licensed → s.Holds s.Receipt →
    s.Serves
  κ (s : Pen.Staff) : 0 < Power.κ s ∧ ExactPrice 0 (Power.κ s)
  power {s : Pen.Staff} {p : Power s} {l : WZ.Slip s}
      {c : WZ.Coupon l} : c.Good → p.SetUp l →
    ∀ {q}, l.snap.face p.e q → 0.4 ≤ (l.snap.wing p.e).canvas q.a →
    IntK (l.ct - l.snap.clkT p.e q) →
    Price (l.k.w 9000) ((p.cost l)⁻¹ • c.vac (l.snap.hit p.e q) - p.target l.snap q)

/-! ## Support through the aperture

We can infer support of the effective response on the whole
spacetime patch, not just at pose points or on the apron where
we ask for high accuracy. Doesn't require ledger or broker.
Use validity of coupons (coverage by any shade coating all live
nonzero strikes on the distinguished leaf) and blade geometry.
-/

namespace Mint.Sleeve

variable {s : Pen.Staff} {k : Pen.Key} {ι : Type} {u : Sleeve s ι}

def shadeOn (u : Sleeve s ι) (i : ι) : WZ.Shade :=
  fun e z l => e = u.e i ∧ u.shade ⟨i,z,l⟩

namespace Licensed
open SlotAperture
variable (h : u.Licensed k)
include h

theorem shadeOn_good (i) : (u.shadeOn i).Good (u.snap i) where
  wide := ⟨k.w 2, fun _ _ _ _ _ hz hl g =>
    ⟨g.1, h.shade.near g.2 hz.sub_symm hl.sub_symm⟩⟩
  mate := by
    rintro e q q' _ _ hm hz ⟨rfl,g⟩
    exact ⟨rfl, h.shade.shift (h.shade.deck g hm)
      (show IntK (q'.z-q.z) by rw [← neg_sub]; exact hz.neg)⟩

/-- Covered at a face ⇒ here (with exact tile shift). -/
theorem here {i ct x} (g : (u.shadeOn i).cover (u.snap i) ct x) :
    u.Here i ct x := by
  obtain ⟨_,q,hq,rfl,hc,rfl,hr⟩ := g
  change IntK (ct - u.clock ⟨i,q.z,q.l⟩) at hc
  let n := Wing.sign (u.e i) * (ct - u.clock ⟨i,q.z,q.l⟩)
  have hn : IntK n :=
    IntK.mul (by cases u.e i; exact .one; exact .neg .one) hc
  refine ⟨q.z+n,q.l,q.a.2,⟨h.shade.shift hr ?_,?_⟩,?_,?_⟩
  · change IntK (q.z+n-q.z)
    rwa [add_sub_cancel_left]
  · exact (ShadeLE.of_le (by norm_num)).trans hq.canvas
  · dsimp only [n, clock]
    cases u.e i <;> dsimp [Wing.sign] <;> ring
  · change (u.wing i).hit (q.z+n) q.a = (u.wing i).hit q.z q.a
    rw [Wing.hit, Wing.hit, Wing.enter, Wing.enter,
      (h.legal i).periods.skew _ _ (cartInt_k.mpr hn)]

variable [Stave.Theory] [DSL.ChartTheory] [Pen.SpotTheory] {i : ι}

/-- Reading a nonzero program on a live spot keeps us in the shade. -/
theorem shade_record {f ink} (hi : u.Hired i f ink) {e j q}
    (hl : (u.snap i).live e j q)
    (hf : ((u.snap i).record e j q).flare ≠ 0)
    (hn : ink e ((u.snap i).record e j q).take ≠ 0) :
    u.shadeOn i e q.z q.l := by
  obtain ⟨rfl,-⟩ := hi.support hn
  refine ⟨rfl, ?_⟩
  let a := (u.snap i).sample (u.e i) j q
  have g : u.shade ⟨i,a.1,a.2.1⟩ := by
    have hg : slice (u.dim f) i a ≠ 0 := by
      rw [← hi.record h]
      exact mul_ne_zero ((map_ne_zero (algebraMap K KC)).mpr hf) hn
    exact (dim_ne hg).1
  unfold a at g
  rw [Pen.Snap.sample] at g
  split at g
  · exact g
  have api := (h.built i).spotAPI
  have hp := api.payment (q := q) (api.face hl.1).lit j
  have le : k.w 2 < k.w 44999 := by
    linarith only [k.gap 2 44999 (by decide) (by decide), k.pos 2]
  exact h.shade.near g (hp.z0_sub.high le).sub_symm (hp.l0_sub.high le).sub_symm

/-- Positive program and corresponding coverage. -/
theorem covered {l : WZ.Slip s} (hs : l.snap = u.snap i) (hn : l.neg = false)
    {f} (hp : u.Posted l.book i f l.ink)
    {x} (hx : l.covered x) : u.Here i l.ct x := by
  apply h.here
  rw [← hs]
  apply hx _ (hs.symm ▸ h.shadeOn_good i)
  intro j hj e q hl _ hf hi
  rw [hn] at hi
  rw [hs] at hl hf hi
  exact h.shade_record (hp j hj) hl hf hi

/-- Support of the coupon's response. -/
theorem support [Pen.Chief] {l : WZ.Slip s} (hs : l.snap = u.snap i) (hn : l.neg = false)
    {f} (hp : u.Posted l.book i f l.ink)
    {c : WZ.Coupon l} (hc : c.Good) {x} (hx : c.vac x ≠ 0) : u.Here i l.ct x :=
  h.covered hs hn hp (hc.vac_covered hx)

end Licensed
end Mint.Sleeve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict
