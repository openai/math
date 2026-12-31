module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.EastWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Echo climate pairing

ADS `dann`: compatibility of an earlier movement with the transition
wave bank. This is used to justify that the earlier-effective
movement edges are legal during the activation of transition modes.
Probe transfer uses a stronger width tag in the legacy. The geometric
part uses the common-pitch velocity test developed in
`R.Silo.Binder.Passport.EastWind`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped XPay

open ZoomCalc E.Engine Geo G G.Head Silo Silo.Tabs DSL

variable [Request] [Design] [Forecast] [Zoom] {i : Issue} {z : Slip} {o : Oracle}

/-- Transfer oracle pigments to a wharf's weather. -/
theorem Legacy.cold (leg : Legacy i z o) (g : Wharf i)
    (plan : ∀ s ∈ g.cold, Wx.Plan i.y i.ann s)
    {l f} (hf : f ∈ (o.cue l).cue) :
    g.Cold (Function.uncurry f) where
  uniform := by
    have le : 1000 * charge i.y ≤ g.w := by xpay i.y.pos []
    exact ⟨(leg.width_cue hf).lifts,
      fun x _ a h => (leg.width_cue hf).hol x a (fun _ ha => disc_anti le (h ha))⟩
  test := by
    intro s hs a p h
    apply leg.arc_cue hf _ a
    refine ⟨(plan s hs).pose h, ?_⟩
    exact Fuzzy.trans ((plan s hs).field h.zone) (.of_le
      (mul_le_mul_of_nonneg_right (by norm_num) i.y.nextScale.Hdiam_pos.le))

private theorem fees {t} (e : Earlier i.ann i.y t) :
    |t.fee| ≤ i.priceTag ∧ |t.k| ≤ 4 := by
  rcases e.shapes with h | h | h
  all_goals
    rw [h.2.1, h.2.2]
    refine ⟨?_, by norm_num⟩
    rw [abs_of_nonneg]
    all_goals simp only [Slip.nextDialPrices, Dial.fees, Bool.false_eq_true, ↓reduceIte]
    all_goals eprice [i.y.pos]

variable [Pen.Press] [Camera] [Flute] [Heads] [Pair] [Geo.Wind] [ChartTheory] [Tabs.Theory]

theorem Ride.mate {l t w m band σ} (h : Ride i z l t w m band σ) (leg : Legacy i z o)
    (cred : i.Credible) (zx : z.x = i.y.f) (next : i.y.page.Next z.page)
    (g : Wharf i) (plan : ∀ s ∈ g.cold, Wx.Plan i.y i.ann s) :
    g.Mate (palette (fun v => ruling (w v)) band) := by
  have cold (f) (hf : Cue (weather i) f) : g.Cold f := by
    apply leg.cold g plan (f := Function.curry f) (l := l)
    rw [leg.signal]; exact hf
  constructor
  · have le : charge i.y ≤ g.toll := by eprice [i.y.pos]
    exact ⟨_, _, _, h.quality, le, le⟩
  · exact ⟨_, h.span, (h.funded.ready.installed h.funded.standard h.funded.valid band).mono
      (fun _ hf => cold _ hf)⟩
  · apply h.span.trans
    change z.year.x = _ at zx
    change i.y.page.Next z.year.menu at next
    xpay i.y.pos [next, zx]
  · have e := h.earlier
    exact (Passport.portrait cred h.funded e.ann e.dial e.pitch
      (fees e).1 (fees e).2 i.area).pull Prod.snd
        (fun f hf => cold _ hf) le_rfl (Set.Subset.refl _)
        (fun _ _ _ _ => Set.Subset.refl _) h.span

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
