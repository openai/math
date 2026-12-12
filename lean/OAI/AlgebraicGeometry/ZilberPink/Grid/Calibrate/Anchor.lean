module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Parameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
import OAI.AlgebraicGeometry.ZilberPink.Grid.Calibrate.Balance
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FilteredBounds
import all OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RankTwoProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShortCalibration
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustnessProof
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.ChangeSlotProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.CostDecayProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgeBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBoundsResults
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ProbeProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.IdealProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.GateStabilityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.RegistryProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelFourCurveProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm.CayleyMonodromyProofs

/-!
Rank-two transport (*Arithmetic estimates* G.10), quantitative version on a band of width up to 3.

Adapts release PeriodBounds modules:
* PeriodBounds.HodgeBounds.ShortCalibration (gate),
* PeriodBounds.HodgeBounds.ShortRecovery and LaurentControl (lower bound, rank recovery),
* PeriodBounds.SurfaceMetric.RankTwoProof (the rank-two application).
Inherits their credits, modifications with quantitative rates.
Reuses helpers including private ones via `import all`.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Calibration
open OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence

/-- Quantitative anchor propagation with speed exponent c. -/
@[expose] public def AnchorRate (c p : ℝ) : Prop :=
  ∀ (e : Engine) (t : Therm), t.width ≤ 1 → 10 ≤ e.k →
  let r := Real.log e.k
  ∀ (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ*p^20 ≤ ε^3 →
  1 ≤ (δ*δ)*r → p / √r ≤ ε →
  ∀ a b : ComplexState e.arena t Unit, a.Maxwell → b.Maxwell →
  OrbitBound (pair a b) (Real.exp (c*e.k)) →
  Vec.gauge.H a b ≤ (δ*δ)/p * (r/e.k) →
  ∀ K : Region, width (Labels (K.all (Unit × Bool))) ≤ 3*r →
  ∀ hot side : Bool,
  let d := fun i => dist ((pick a b i).restrict (K.all _))
    (e.arena.anchor _ (cond hot t.l t.u))
  d (!side) ≤ ε*√r → d side ^ 2 ≤ 160*ε*r

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.GlobalRecentering.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Primed.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Guarded.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Ideals.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Expo.FinitePricing.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.CoverDepthLaw.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Mission.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Rudder.holds

open Filter SurfaceMetric HodgeBounds ShearCalibration AnnularComparison Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit

lemma glazed {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
    {t L D d δ} (bal : Balance F t L D 3 d δ δ) (kick : StepEstimate D)
    (hk : 1 < F.k) (hd : 0 < δ)
    {X : Type} [Alphabet X] [AddCommGroup X] (wx : width X ≤ 3 * Real.log F.k)
    (hot : Bool) {π : Equiv.Perm (X × X)} {x : F.A (X × X)}
    (cx : Caps t.l t.u x) (shortStepChain : BoundedStepChain t F.k D (δ*δ) L x x π) :
    ∀ᶠ c : F.ink.Listener in F.ink.season.L,
      Echoes c π (debut F.ink.G t 0 x) (F.ink.G.tile (X × X) (edge t hot)) d := by
  obtain ⟨loops, lanes, fast⟩ := fastLoops OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.NegativeDrift.holds OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopError.holds kick hk hd shortStepChain
  let r := F.ink
  have rigid z (cz : Caps t.l t.u z)
      (lz : ∀ rev, Trail (Lane F δ t D (δ*δ)) L z z (loops rev)) :
      Rigid r d δ (hum loops) (debut r.G t 0 z) := by
    have h := bal wx wx 0 le_rfl (by norm_num)
      z cz loops lz 1 (hum loops) (fun _ => .of_forall fun _ => rfl) r
    rwa [show lead (X := X) (Y := X) 1 = (idG : (X × X) ⇝ (X × X)) from rfl, run_id] at h
  have anch := rigid _ (caps_extreme hot) fun rev =>
    (lanes rev).mapVertices (fun _ => F.A.anchor (X × X) (extreme t hot))
      (fun _ _ _ h => h.anchor hot)
  rw [debut_extreme] at anch
  filter_upwards [rigid x cx lanes,anch] with c xx base
  obtain ⟨p,paint,acc⟩ := fast c.n
  obtain ⟨u,matchG⟩ := Guarded.hatch acc
  rw [← funext matchG] at acc
  have move : dist (hallO F.C _) (run u (hallO F.C _)) ≤ δ * uMac F.k c.n := by
    rw [acc.unchanged.fixes, dist_self]
    exact (mul_pos hd (uMac_pos hk c.n)).le
  exact ⟨_,p,paint,u,acc,xx u (.of_forall matchG) move,base u (.of_forall matchG) move⟩

lemma recover {b c a d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (s : c^2 + b^2 ≤ a^2) (h : a ≤ b + 40*d*√r) (u : a ≤ 2*√r) :
    c^2 ≤ 160*d*r := by
  linear_combination s + sq_nonneg (a-b) + 2*a*h + (80*d*√r)*u + 160*d*(Real.sq_sqrt hr)

lemma wring {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
    {t L D d δ} (bal : Balance F t L D 3 d δ δ) (kick : StepEstimate D)
    (hk : 1 < F.k) (hd : 0 < δ) (he : 0 < d) (tw : t.width ≤ 1)
    {X : Type} [Alphabet X] [AddCommGroup X] (wx : width X ≤ 3 * Real.log F.k)
    {hot : Bool} {π : Equiv.Perm (X × X)} {y x : F.A X}
    (cy : Caps t.l t.u y) (cx : Caps t.l t.u x)
    (shortStepChain : BoundedStepChain t F.k D (δ*δ) L (y ⊠ x) (y ⊠ x) π)
    {I : Type} [Fintype I] [DecidableEq I]
    {K : Region} {m : X ≃ (I → Word K) × Unit} {e : X ≃ (I → Word K)}
    (ma : Made hot K m e π 4) (mb : Made hot K m e π⁻¹ 4)
    (small : t.width * idealFrac (Nat.card I) 4 F.k ≤ 5*d)
    (ext : dist x (F.A.anchor X (across t hot)) ≤ d * √(Real.log F.k)) :
    dist y (F.A.anchor X (across t hot)) ^ 2 ≤ 160*d * Real.log F.k := by
  have cal := glazed bal kick hk hd wx hot (cy.pack cx) shortStepChain
  rw [debut_pack _ le_rfl cy cx] at cal
  have tw0 := t.width_nonneg
  refine recover he (Real.log_pos hk).le (by positivity) (caps_sq hot cy) ?_ ?_
  · rw [← brim_dim K hot e, ← debut_dist F.ink.G le_rfl cy (caps_extreme hot), debut_extreme]
    apply lower_payout F.ink.jointEstimate Fact.out hk he small cal ma mb
    rw [AnnularComparison.cutExt, brim_eq, debut_dist _ le_rfl cx (caps_across hot)]
    exact ext
  · calc
      _ ≤ 1 * √(4 * Real.log F.k) := by
        gcongr
        linarith [Real.log_pos hk]
      _ = _ := by rw [Real.sqrt_mul (by norm_num), one_mul,
        show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]

open RankTwoMonodromy

public theorem anchor (c : ℝ) : ∃ p : ℕ, 0 < p ∧ AnchorRate c p := by
  obtain ⟨s⟩ := Rudder.model
  obtain ⟨γ,eγ⟩ := s.parabolic
  obtain ⟨g,hg⟩ := Keel.gown s.fleet.toModel
  have hc : Coast g s.p :=
    ⟨Hull.model_reg s.fleet.toModel, s.fleet.hol, Or.inr ⟨_,s.fleet,hg⟩⟩
  obtain ⟨D₀,L,onDeck⟩ := deck_shortStepChain (d := c+1) s.fleet γ UpperHalfPlane.I
  obtain ⟨D,lg,kick⟩ := ((eventually_ge_atTop (max 1 D₀)).and (kicks OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Anchorage.holds
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Harbors.holds OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.SquareFrame.holds OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.EdgeShort.holds)).exists
  obtain ⟨C,bal⟩ := balanced
  obtain ⟨p,big⟩ := exists_nat_gt (max D (max L (max C (max 3 (max (g.area.real Set.univ)
    (idealConst (Nat.card I) 4))))))
  obtain ⟨d,l,bp,pa,v,icon⟩ := show D ≤ p ∧ (L:ℝ) ≤ p ∧ (C:ℝ) ≤ p ∧
      (3:ℝ) ≤ p ∧ g.area.real Set.univ ≤ p ∧ idealConst (Nat.card I) 4 ≤ p from by
    simpa only [max_le_iff] using big.le
  obtain ⟨d1,d0⟩ := max_le_iff.mp lg
  have pp : (0:ℝ) < p := by linarith
  refine ⟨p, by exact_mod_cast pp, ?_⟩
  intro e t tw k10 r ε δ he le hd small enough avail a b mx my speed fee K narrow hot side y ext
  have hk : 1 < e.k := by linarith
  have rk : 0 < r := Real.log_pos hk
  have sp : 10 * Real.exp (c * e.k) ≤ Real.exp ((c+1) * e.k) := by
    rw [add_mul, one_mul, Real.exp_add, mul_comm]
    gcongr
    linarith [Real.add_one_le_exp e.k]
  have cost : g.area.real Set.univ * Vec.gauge.H a b / 4 ≤ δ*δ*(r/e.k) := calc
    _ ≤ g.area.real Set.univ * ((δ*δ)/p * (r/e.k)) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left fee (by positivity)) (by norm_num)
    _ ≤ ((p:ℝ)*4) * ((δ*δ)/p * (r/e.k)) / 4 := by gcongr; linarith
    _ = _ := by field_simp
  obtain ⟨ρ,f,o,center,off⟩ := launch s OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm.Four.holds hg hc Vec.Meter.canonical
    side mx my speed sp cost K
  have loop := BoundedStepChain.weaken (onDeck hk.le o) hk.le d0 le_rfl
  rw [center] at loop
  exact wring
    (bal p bp e.fuel t L D 3 ε δ δ hk (tw.trans (d1.trans d)) l d1 d (by norm_num) pa
      he le hd le_rfl small enough)
    kick hk hd he tw narrow (StateSpace.caps_restrict ..) (StateSpace.caps_restrict ..) loop
    (off γ 4 (Or.inl rfl) eγ hot)
    (by rw [← map_inv]; exact off _ (-4) (Or.inr rfl)
          (by rw [map_inv, Subgroup.coe_inv, eγ, zpow_neg]; rfl) hot)
    ((mul_le_mul_of_nonneg_right tw (idealFrac_nonneg ..)).trans
      (by rw [one_mul]; exact ((div_le_div_of_nonneg_right icon
           (Real.sqrt_nonneg _)).trans avail).trans (by linarith))) ext

end OAI.AlgebraicGeometry.ZilberPink.Grid.Calibration
