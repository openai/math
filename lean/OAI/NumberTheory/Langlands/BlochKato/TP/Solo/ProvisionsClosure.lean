module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Provisions
public import OAI.NumberTheory.Langlands.ED.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.RoyalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.PowerClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.EnergizedClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.ShipClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.VisaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.IntegralAPI.Closure
import OAI.NumberTheory.Langlands.ED.StandardCode.CodeClosure
import OAI.NumberTheory.Langlands.ED.Standard
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StationaryClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Chime.Born.RealizeProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.TowerClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Send
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.ArithClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.ScaleProof
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.LocalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.RCClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Funds.FundsClosure
import OAI.NumberTheory.Langlands.Period.Canonical.DualityClosure
import OAI.NumberTheory.Langlands.BlochKato.LocalZeroClosure
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure
import OAI.NumberTheory.Langlands.Period.MonodromyClosure
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.VestmentClosure

/-!
# Provisioning

* Use an energized tower, so we can always provide an experimental site
  (Craft, with analysis technology) responding to markers.
* Single-mode inputs: use the arithmetic of separating one coefficient.
  Includes comparison preparation via the two-rotor method.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open scoped ED.Standard Period.Canonical LocalWD.Canonical

open scoped ED.StandardCode
open FundamentalCurve Studio Crown
open scoped InnerProductSpace

public theorem provisioned : Provisioned := by
  have := Edges.IntegralAPI.proved
  have := enoughLocal
  have := haveEdgeCosts
  obtain ⟨c, p, B, v, T, v', w, feasible, hb⟩ := energized
  have still := T.still
  have hw := powered T.rates

  have launch {d : Type} [Fintype d] (χ : Chime T.K d) (q : LieQuotient T.K)
      (born : χ.Born T.heightRep q.proj) (sp : χ.Spare) :
      ∃ C : Launch.Craft T.rates χ, Air C := by
    have s : χ.Sound := by obtain ⟨_, i, _⟩ := born; exact i.sound
    have har := hb χ (born.realized T.heightSpectrum q (fun _ _ h => h)) s
    obtain ⟨C, extra⟩ :=
      Launch.ship _ χ (cargo_visak T.rates χ) s sp feasible har
    have lights {i : Unit} [e : Epoch i] (U : Scale.Zoom (epoch := e) C.D.E) :
        Launch.Lights T.rates χ (C.W.aura U) :=
      ⟨⟨C.fixture, C.ok⟩, C.fuse, C.face⟩
    refine ⟨C, extra, s, sp, fun U => lights U, ?_⟩
    intro i e U
    exact (treasury T.rates).troupe.morning.atDawn (lights U) ⟨C.G, C.g, C.works, C.bal⟩

  refine ⟨c, p, B, v, T, v', w, HaveEdgeCosts.costs T, ⟨hw, ?_, ?_⟩, launch, ?_⟩
  · obtain ⟨x, q, one, fixed⟩ := still
    refine ⟨Unit, inferInstance, Chime.byVectors (fun _ => x),
      launch _ q (Chime.born_byVectors _ T.unitary_heightRep _ ?_) ⟨(), ?_⟩⟩
    · exact fun z h _ => fixed z (by rwa [map_one] at h)
    · change ⟪x, T.heightRep.ρ 1 x⟫_ℂ = 1
      simp [one, inner_self_eq_norm_sq_to_K]
  · let := Epoch.standard
    exact (treasury T.rates).troupe.pixel.tax
  · have := localZero
    have := bearingTheory
    have := AnalyticOrders.proved
    intro p _ ι V g s wt upper
    obtain ⟨D, J, d, a, b, b', r, e, e', f, h, n, m, U, c, W, t, u, r', single, adv⟩ :=
      send T.unitary_heightRep T.tp_active still BKF.source Funds.dyadic
        Funds.fleet scaleSelmer_proved supply g s wt upper
    exact ⟨D, J, d, a, b, b', r, e, e', f, h, n, m, U, c, W, t, u, r', single,
      launch _ c.q single.festal.born single.festal.legal.spare,
      fun {_} [_] => vestment T.rates c adv⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
