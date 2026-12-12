module

import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreClose
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.RadialEstimate
public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridLine
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lane
import OAI.AlgebraicGeometry.ZilberPink.Grid.Calibrate.Balance
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FixedScaleAccuracy
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs


@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration

open Grid OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration SurfaceMetric Arena OAI.NumberTheory.Transcendence.Schanuel Circuit
open Filter Real
open scoped _root_.Topology Alphabet

abbrev MatrixFamily (L : TensorBand) := ∀ l i d, Matrix (L.strip l i d) (L.strip l i d) ℂ
variable {k : ℝ} {a : ThermalData k} {L : TensorBand} {t : Therm}

def twins (r : Bool → MatrixFamily L) : L.MetricVelocity :=
  fun l i d => (CompositeHeights.double (r false l i d) (r true l i d)).val

abbrev GridW (a : ThermalData k) (t : Therm) := ℤ → ComplexState a.engine.arena t Unit

def witness (L : TensorBand) (W : GridW a t) : a.c.fuel.A L.X :=
  (StateSpace.cfamily fun _ : L.n => W 0).restrict (L.R.all _)

lemma caps_witness (L : TensorBand) (W : GridW a t) :
    Caps t.l t.u (witness L W) := by
  have := OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds
  exact StateSpace.caps_restrict ..

abbrev cue (a : ThermalData k) (η : ℝ) (r : MatrixFamily L) : LoopOperators a.c.fuel η L.X L.X :=
  fun n i => r (TensorBand.span n) i (TensorBand.tone k η n i)

def GridPath (W : GridW a t) (D ε : ℝ) (N : ℕ) (x y : a.c.fuel.A L.X) (r : MatrixFamily L) : Prop :=
  ∀ η, Trail (Lane a.c.fuel η t D ε) N
    (x ⊠ witness L W) (y ⊠ witness L W) (cue a η r)

def Test (W : GridW a t) (D ε : ℝ) (N : ℕ) (x : a.c.fuel.A L.X) (w : L.MetricVelocity) : Prop :=
  ∃ r, w = twins r ∧ ∀ b, GridPath W D ε N x x (r b)

variable {W : GridW a t} {D D' ε ε' : ℝ} {N N' : ℕ} {x y z : a.c.fuel.A L.X}
  {r r' : MatrixFamily L} {w : L.MetricVelocity}

lemma GridPath.refl : GridPath W D ε N x x (1 : MatrixFamily L) := fun _ => .refl ..

lemma GridPath.mul (h : GridPath W D ε N y z r) (h' : GridPath W D ε N' x y r') :
    GridPath W D ε (N+N') x z (r*r') := fun _ => (h _).mul (h' _)

lemma GridPath.mono (h : GridPath W D ε N x y r) (d : D ≤ D') (e : ε ≤ ε') (n : N ≤ N') :
    GridPath W D' ε' N' x y r := by
  have := OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds
  exact fun _ => ((h _).mono n).imp (fun _ _ _ l => l.mono d e)

lemma Test.mono (h : Test W D ε N x w) (d : D ≤ D') (e : ε ≤ ε') (n : N ≤ N') :
    Test W D' ε' N' x w := by
  obtain ⟨r,rfl,h⟩ := h
  exact ⟨r,rfl,fun _ => (h _).mono d e n⟩

def bank (L : TensorBand) (W : GridW a t) (J : ℝ) : ℝ :=
  Protocol.markerError L.I W L.R + 2*(J+t.width)*√(L.rank*log 2)

private lemma save (L : TensorBand) (W : GridW a t) {J : ℝ} (hJ : 0 ≤ J)
    (G : Glow a.c.fuel.A) :
    dist (debut G t J (witness L W)) (ArithmeticLayout.bill L.rack G t J) ≤ bank L W J := by
  -- BoundaryPeriods.playing_distance specialization
  have := OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
  have := OAI.NumberTheory.Transcendence.PeriodBounds.CyclicCoordinates.Claims.holds
  have h := ArithmeticLayout.dist_echo_bill (G := G) hJ L.rack (m := fun _ => witness L W)
    (fun _ => caps_witness ..)
  rw [TensorBand.rack,duetRack,ArithmeticLayout.solo_echo,Fintype.sum_unique] at h
  have hs : carrySet L.cut ⊆ carrySet (L.R.chop (AllReal (fun _ : Unit => L.n)) 0) := by
    rintro _ ⟨⟨x,y⟩, rfl⟩
    refine ⟨(L.rack.flat x,L.rack.flat y), ?_⟩
    dsimp
    rw [← map_add]
    rfl
  exact h.trans (add_le_add le_rfl (carryCost_le
    ((Set.ncard_le_ncard hs).trans (chop_bytes _ _)) (add_nonneg hJ t.width_nonneg)))

def Checks (C : ℕ) : Prop :=
  ∀ {k : ℝ} {a : ThermalData k} {L : TensorBand} {t : Therm} {W : GridW a t} {D η δ : ℝ} {N : ℕ}
  {x : a.c.fuel.A L.X} {w : L.MetricVelocity} {J p d ε r : ℝ},
  Test W D (δ*η) N x w → Caps t.l t.u x →
  1 ≤ D → D ≤ p → t.width ≤ p → N ≤ p → C ≤ p →
  width L.X ≤ p * log k → 0 ≤ J → J ≤ p →
  0 < d → d ≤ 1 → 0 < η → η ≤ δ → δ*p^20 ≤ d^3 → 1 ≤ (δ*η)*log k →
  bank L W J ≤ d*√(log k) →
  5*d ≤ ε → r ≤ δ →
  Adapter.LocalMatch L a η J t.width w (a.c.fuel.A.shift x (-t.l)) ε r

theorem check : ∃ C : ℕ, Checks C := by
  have := OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
  obtain ⟨C,h⟩ := Calibration.balanced
  refine ⟨C, ?_⟩
  intro k a L t W D η δ N x w J p d ε r T cap d₁ d₂ w₁ Np Cp wx j j' d₀ done
    pos small low high bank target base I
  obtain ⟨b,rfl,trip⟩ := T
  have k₁ : 1 < k := one_lt_two.trans_le a.c.large
  have cap₂ := caps_witness L W
  have rig := h p Cp a.c.fuel t N D p d δ η k₁ w₁ Np d₁ d₂ (d₁.trans d₂) le_rfl
    d₀ done pos small low high wx wx J j j' _ (cap.pack cap₂)
    (fun u => cue a η (b u)) (fun u => trip u _) 1
    (fun n i => render 1 (fun u => cue a η (b u) n i)) (fun n => .of_forall fun _ => rfl) I

  rw [show lead 1 = (idG : (L.X × L.X) ⇝ (L.X × L.X)) from rfl, run_id] at rig
  have move := frozen_move I.jointEstimate k₁ (I.season.rings_act (thaw I.G J (a.c.fuel.A.shift x (-t.l))))
    (I.jointEstimate.step L.cut j (add_nonneg j t.width_nonneg)) d₀ (v := debut I.G t J (x ⊠ witness L W)) ?_
  · filter_upwards [rig,move] with c hc m u mat cost
    have mu := (uMac_pos k₁ c.n).le
    exact (m u (hc u (.of_forall mat)
      (cost.trans (mul_le_mul_of_nonneg_right base mu)))).trans
        (mul_le_mul_of_nonneg_right target mu)
  · rw [debut_pack _ j cap cap₂,
        show thaw I.G J (a.c.fuel.A.shift x (-t.l)) = debut I.G t J x by
          rw [debut,thaw,shift_shift,sub_eq_add_neg,add_comm], dist_pack_left]
    exact (save L W j I.G).trans bank

end OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration
