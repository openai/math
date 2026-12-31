module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathFrontierPreheat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib.Success
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Manifest.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc.RouteBeaconClear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.RouteBeaconFull

/-!
# Heating a station

Theater readiness and spectral test contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Kiln

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Cyl
open scoped unitInterval Topology ContDiff

/-- The twist rate for testing at an interior station. At joins the
rate changes, and we require a rank jump. -/
def rate (c : Calib) (n : ℕ) (t : I) : ℝ := Circuit.beta (c.D n t)

theorem rate_cont {c : Calib} {h : Calib.High} {k : ℕ} {a : Road} {m : Manifest}
    (hc : Calib.Success c h k a m) (n : ℕ) : Continuous (rate c n) :=
  continuous_iff_continuousAt.2 fun t =>
    (Circuit.beta_continuousAt ((Real.exp_pos _).trans_le (hc.D_large n t))).comp
      (hc.D_cont n).continuousAt

/-- Admissible input. The segment index is infinite at level zero,
the carrier huge even at level one (the calibration level). The
background must agree with the raw data up to errors negligible for the
carrier; the nodes need only agree up to a calibration infinitesimal. -/
structure Fuel (k : ℕ) (a : Road) (m : Manifest) (c : Calib)
    (n : Hy ℕ) (t : Hy I) (s : Hy Site) : Prop where
  late : ¬ Std 0 n
  std : Std 1 n
  huge : Huge 1 s.K
  fits : Ev (c.Fits k a m n t s)
  cd_g : Ev (IsCd ∞ s.g)
  cd_T : Ev (IsCd ∞ s.T)
  near_g : CdNegl s.K (s.g - a.raw n t)
  near_T : CdNegl s.K (s.T - m.d n t)
  vertex (i : Hy UnitID) : Ev (s.has i) →
    dist (s.node i) (c.nodes n t i) ≺[Budget.level 1] 1
  timed : Ev (∀ i, s.has i → Timed n s.K (s.wait i))

theorem has_stationShadow (t : Hy I) : ∃ r : Hy I, Std 1 r ∧ NearAt 1 (𝓝 r) t := by
  obtain ⟨r, h, _, he⟩ := nearAt_of_isCompact (x := t) (k := 1) (.const Set.univ)
    (.of_forall fun [_i : UIdx] => isCompact_univ) (.of_forall (Set.mem_univ _))
  exact ⟨r, h, he⟩

/-- Calibration-level standard part. -/
def stationShadow (t : Hy I) : Hy I := (has_stationShadow t).choose

theorem stationShadow_spec (t : Hy I) :
    Std 1 (stationShadow t) ∧ NearAt 1 (𝓝 (stationShadow t)) t :=
  (has_stationShadow t).choose_spec

/-- The station world at a fuelled site. Uses an anchor at the shadow. -/
def Fuel.world {k : ℕ} {a : Road} {m : Manifest} {c : Calib}
    {n : Hy ℕ} {t : Hy I} {s : Hy Site} (h : Fuel k a m c n t s)
    (box : ℕ → I → House.Box) : Theater where
  site := s
  huge := h.huge
  box := box n t
  anchor := {
    raw := a.raw n (stationShadow t)
    dRaw := m.d n (stationShadow t)
    toll := m.toll n
    exact := a.raw n t
  }

/-- Charged world. Readiness persists when strength is divided between
siblings, or for the special solo tests at the right endpoint. Clearance
includes neighboring segments in order to inherit a station at a join. -/
structure Charged (m : Manifest) (c : Calib) (n : Hy ℕ) (t : Hy I) (w : Theater) : Prop where
  full : w.Full
  clear : Ev (∀ n' : ℕ, n ≤ n'+1 → n' ≤ n+1 → w.site.way.Centered (m.δ n'))
  circle (d : Hy (Bool → ℝ)) (β : Hy ℝ) :
    Ev (Circuit.MildSplit n w.site.height d) → Ev (|β - rate c n t| ≤ 0.1) →
    w.ClearCircle w.anchor.toll d β
  jump (d : Hy (Bool → ℝ)) : Ev (t = 1) → Ev (Circuit.Solo n w.site.height d) →
    w.ClearJump w.anchor.toll d (rate c n 1) (rate c (n+1) 0)

/-- Read a calibration and charge a world. -/
class API : Prop where
  heat {k a m box c h n t s} (ha : Road.Good k a) (hm : Manifest.OK k a m box)
    (hc : Calib.Success c h k a m) (hs : Fuel k a m c n t s) :
    Charged m c n t (hs.world box)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Kiln
