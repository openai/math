module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetFerrule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetCastoff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetGalley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetPupil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.ExtraSmall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeVigil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Paying for the renewal zones

Here we collect local estimates on the ensemble query (`Market`),
and via the clearance, chord and comparison arguments in
`Vigil` obtain the sweep geometry contracts
`Range`, `Ramp`, and `Sunray`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open ZoomCalc Room Room.Zones Room.CapStage Zinc AxK Silo

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks]
variable [Aperture] [Vista] [Bell] [Rider]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust] [ExtraSmall]
variable [Forecast.Ready] [AxK.Theory] [Peaks.OK]

section
open scoped KSolve
variable [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble}

private theorem shelf (hp : p.OK) (hg : g.OK p) :
    Shelf g.coupon Calendar.slow := by
  have dc := hp.depot
  have hd := dc.d_small.trans (show (1e-100 : K) ≤ 1e-6 by norm_num)
  have hs : p.hall.s ≤ p.hall.d := by
    rw [dc.s_eq, dc.d_eq, ← season.one]
    exact season.anti (show _ ≤ T.sVal by eprice [])
  have grain : p.hall.d ≤ (K.real Grain.p)^30 / 1000 := by
    apply hp.margin.trans
    simpa only [map_div₀, map_pow, map_ofNat] using
      K.real_strictMono.monotone ExtraSmall.tiny
  have f : ∀ x, 0.1 ≤ p.hall.R x → far p.hall x := by
    intro x hx
    by_contra! h
    have tiny' := dc.main_tiny (show p.hall.level x ≤ _ by
      have h' := lt_of_not_ge h
      have t : 0 < p.hall.d ^ s 630 := pow_pos dc.d_pos _
      ksolve [t, h'])
    ksolve [hx, tiny'.1]
  have hall : g.coupon.y.hall = p.hall := hg.y.hall
  exact {
    toTiny := tiny hp hg
    small := hall.symm ▸ hd
    spin_small := hall.symm ▸ hs.trans hd
    grain := hall.symm ▸ grain
    far := hall.symm ▸ f _
    cut_le := Wallet.cut_le
    cut_ge := Wallet.cut_ge
    cut_delta := Wallet.cut_delta
    hood_iff := fun h ha => Wallet.hood_iff ha (by ksolve [h.radius.1])
    flat := fun h => Wallet.cut_flat_polar h.radius.1
  }

end

variable [PiecerAll] [Iron] [Loom] [Facia] [Keel] [Press] [Head]
variable [HarmonyLoom] [Harmony] [Lock] [Meridian]
variable [Treasury] [Bank] [Ferrule] [Film] [Wallet.Keys] [Stamped]
variable [ArcTheory]

private theorem market [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {g : Ensemble} (hp : p.OK) (hg : g.OK p) :
    Market g.coupon Calendar.slow := by
  have b := Ferrule.brass hp hg
  have im (P d) (x : Pin) := Wallet.pupil (g.coupon.day d) x.1 P x.2
  exact {
    toShelf := shelf hp hg
    rich := Treasury.rich hp hg
    gold := Bank.gold hp hg
    sealed := Meridian.sealed hp hg
    safe d := by
      have m := Lock.frame hp (hg.day d)
      cases d <;> exact m
    polish := fun hx h => (Stamped.issues h hp hg).polish rfl hx
    minor := by
      intro X hx hr P d x
      have m := (Wallet.Keys.well X.role hp (hg.day d) X.index hx).minor hr x.1 P x.2
      cases d <;> exact m
    eye_pick := (im _ _ _).eye
    awake := (im _ _ _).awake
    deep := (im _ _ _).deep
    exact_eye := (im _ _ _).exact_slot
    alive := Wallet.castoff_alive hp hg
    sways := Wallet.castoff_sways hp hg
    capped_cost := capped_cost
    lifts_cost := b.lifts_cost
    attains := attains_cost
    le_cost := value_le_cost
    slope := fun h hw hv => ⟨b.active_hol h hw hv, b.active_dif h hw hv⟩
  }

theorem sunray [Saint] [ElemTheory] [GenericAPI.SizeTheory] : Sunray where
  leads hp hg hu pair _ tolls := led hp hg hu pair tolls (market hp) Wallet.peak_le

variable [GenericTheory] [IntegrationTheory]

theorem range [Pole.Survey] [Wallet.Slipway] : Range where
  high hp hg hu := Register.high ⟨market hp hg, hu⟩
  low hp hg hl := Register.low ⟨market hp hg, hl⟩
  holds hp hg birth solo :=
    ⟨fun hu => Register.holds ⟨market hp hg, hu⟩ birth solo (by decide),
     fun hl => Register.holds ⟨market hp hg, hl⟩ birth solo (by decide)⟩

theorem ramp : Ramp where
  face hp hg _ earn _ same _ lev :=
    Permit.rangePermit ⟨⟨market hp hg, (badge same).licensed earn⟩, badge same, earn, lev⟩
  floor hp hg earn _ := (market hp hg).floor earn.1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Wax.sunray
  SmoothBranching.ADS.Ext.Relay.Wax.range
  SmoothBranching.ADS.Ext.Relay.Wax.ramp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax
