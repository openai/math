module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.GridTest
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Arc
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
Square refund at one pose. Clock-independent amplitude and radial calculus.
Uses square theorem Exterior.Frame, Exterior.SliceFrame. Cf Tail.Lines,Level.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter
open OAI.Analysis.Harmonic

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights Jet VolumeComparison Puiseux Grid
open OAI.NumberTheory.Transcendence.Schanuel Presentation
open Filter Real
open scoped Matrix.Norms.L2Operator _root_.Topology Alphabet
open DiagramBounds FourierGates Circuit Exterior

section
variable (L : TensorBand) {k : ℝ} (a : ThermalData k) (η J T : ℝ)

abbrev Lo := (AllReal fun _ : Unit => L.n) → Word (L.R.low 0)
abbrev Hi := (AllReal fun _ : Unit => L.n) → Word (L.R.high 0)

def volume (k : ℝ) : ℝ :=
  √((J^2 * width (Lo L) + (J+T)^2 * width (Hi L)) / log k)

/-- Single note. Sized before thawing, macro units. -/
structure RadialCap (x : a.c.fuel.A L.X) (r : ℝ) : Prop where
  caps : Arena.Caps 0 T x
  soft : dist (a.c.fuel.A.shift x J) (a.c.fuel.A.anchor _ 0) / √(log k) < r

abbrev Crest (I : a.c.fuel.SynchronizedShift a.c.fuel.A) (b : Study.Cast I)
    (x : a.c.fuel.A L.X) :
    AuxiliaryCompletion a.c.fuel.C a.c.fuel.Bin (L.axis a.c η b.n) :=
  TorchScene.peak a.c.fuel b.n (TensorBand.slot a.c η b.n) L.cut J (J+T)
    (b.act (thaw I.G J x)).val

/-- Calibration input at a single gate value. -/
def LocalMatch (w : L.MetricVelocity) (x : a.c.fuel.A L.X) (δ r : ℝ) : Prop :=
  ∀ I : a.c.fuel.SynchronizedShift a.c.fuel.A, ∀ᶠ (b : Study.Cast I) in I.season.L,
    ∀ G : L.axis a.c η b.n ⇝ L.axis a.c η b.n,
      (∀ i, G.mat i = w (TensorBand.span b.n) i (TensorBand.tone k η b.n i)) →
      dist (hallO a.c.fuel.C _) (run G (hallO a.c.fuel.C _)) ≤ r * uMac k b.n →
      dist (Crest L a η J T I b x) (run G (Crest L a η J T I b x)) ≤ δ * uMac k b.n

/-- Numeric vertical test. -/
def Sight (w : L.Signal) (δ : ℝ) : Prop :=
  ∀ x : Circle, ∃ (B : BlaschkeData) (D P : ℕ), Nonempty (TensorBand.SliceFrame w B x D P) ∧
    ∀ y : ℝ, 0 ≤ y →
      √2 * volume L J T k ≤ √(inflation B.cp * y) + L.tintLoss B D P k η (J+T) →
      2*(volume L J T k)^2 ≤ y + δ

end

/-- Numeric readiness. -/
structure Rest (N : ℕ) (η J T A δ : ℝ) (t : unitInterval) (τ : ℝ) : Prop where
  j : 0 ≤ J
  temp : 0 ≤ T
  ample : 0 ≤ A
  speed : Pool.fee N * η * √2 ≤ δ/4
  pos : 0 < δ
  after : 0 < (t : ℝ)
  room : ((t : ℝ)*A)^2 + 2*δ + 2*blur A δ ≤ τ^2
  slack : 0 ≤ τ

variable {p : Pool} {o : Extras} {l : ℕ} {L : TensorBand} {k : ℝ} {a : ThermalData k}
  {η J T A δ : ℝ} {N : ℕ}

/-- Gate and notes adapter hypothesis. -/
structure Lit (w : L.Signal) (x : Spin → a.c.fuel.A L.X)
    (N : ℕ) (η J T A δ : ℝ) : Prop where
  volume_le : volume L J T k ≤ A
  gentle (θ) : RadialCap L a J T (x θ) (volume L J T k + δ/4)
  sight : volume L J T k ≠ 0 → Sight L (k := k) η J T w δ
  quiet (θ) : volume L J T k ≠ 0 →
    LocalMatch L a η J T (w θ) (x θ) δ (Pool.fee N * η * √2)

lemma RadialCap.radial {z : a.c.fuel.A L.X} {r : ℝ} (h : RadialCap L a J T z r)
    (j : 0 ≤ J) (t : 0 ≤ T) (I : a.c.fuel.SynchronizedShift a.c.fuel.A) :
    ∀ᶠ (b : Study.Cast I) in I.season.L,
      dist (b.act (thaw I.G J z)).val (AuxiliaryCompletion.o a.c.fuel.C a.c.fuel.Bin _) / uMac a.c.fuel.k b.n ≤ r := by
  have := OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
  have e := I.promises.dist_lim (I.season.plays_act (thaw I.G J z))
    (I.promises.tile L.X (le_refl 0))
  rw [thaw,← I.G.record_anchor _ le_rfl,
      I.G.dist_record (thaw_input j h.caps)
        (Arena.caps_anchor _ le_rfl (add_nonneg t j))] at e
  simp only [ThermalInput.sheet,ThermalInput.flask_zero] at e
  simp only [RecoveryOrders.mac,div_mul_eq_div_div]
  exact (e.div_const _).eventually (ge_mem_nhds h.soft)

lemma amp_eq (L : TensorBand) (a : ThermalData k) (n : ℕ) (j : 0 ≤ J) (h : 0 ≤ T) :
    L.amp a.c n J (J+T) = volume L J T k := by
  -- Tail.Lines
  have hk : 1 < k := one_lt_two.trans_le a.c.large
  rw [volume,← sqrt_sq (show 0 ≤ L.amp a.c n J (J+T) from
    div_nonneg dist_nonneg (uMac_pos hk n).le)]
  apply congrArg
  unfold TensorBand.amp
  rw [div_pow,uMac_sq hk.le,TorchScene.amp,
    ThermalInput.stepRead_sq_zero _ _ _ j (add_nonneg j h),ThermalInput.unit_sq]
  rw [show a.c.fuel.k = k from rfl]
  have := Real.log_pos hk
  have : 0 < k := zero_lt_one.trans hk
  field_simp

namespace MeshData

variable {g : MeshData p o l L} {K : Type} [Field K] [NumberField K]
  {σ : qbar →+* ℂ} {φ : K →+* qbar} {ℓ : PrescribedBranch K} {t : unitInterval} {τ : ℝ}

open MeasureTheory

lemma refund {x : Spin → a.c.fuel.A L.X}
    (h : p.TestedData o l k η σ φ ℓ N)
    (r : Rest N η J T A δ t τ)
    (lit : Lit (g.signalAt σ ℓ.S) x N η J T A δ) :
    g.PaidTip σ φ η a ℓ J T x t τ := by
  intro I
  let s := g.lab σ φ η a ℓ J T x I
  let V := volume L J T k
  let w := g.signalAt σ ℓ.S
  let u := J + T
  have dp := r.pos
  have ap := r.ample
  have hk := h.fit.k_gt
  have ju : J ≤ u := le_add_of_nonneg_right r.temp
  have v (n) : s.amp n = V := amp_eq _ _ _ r.j r.temp
  have o_eq (n) :
      s.o n = AuxiliaryCompletion.put a.c.fuel.Bin (hallO a.c.fuel.C (L.axis a.c η n)) := by
    unfold Study.o TorchScene.o
    rw [← Hall.hallO_pair, ← Hall.hallO_pair]
  have scale n : Pool.fee N * η * signal k n =
      (Pool.fee N * η * √2) * uMac k n := by
    rw [uMac,mul_assoc (_ * η),mul_div_cancel₀ _ (by positivity)]
  have ride n θ :
      ∃ (G : L.axis a.c η n ⇝ L.axis a.c η n),
        (∀ i, G.mat i = w θ (TensorBand.span n) i (TensorBand.tone k η n i)) ∧
        s.moved n θ = run G (s.edge n) ∧
        dist (hallO a.c.fuel.C _) (run G (hallO a.c.fuel.C _)) ≤
          (Pool.fee N * η * √2) * uMac k n ∧
        dist (s.o n) (run G (s.o n)) ≤ δ/4 * uMac k n := by
    obtain ⟨G,m,e,o⟩ := g.hammer a h n (fun _ => θ)
    rw [scale] at o
    refine ⟨G,m,?_,o,?_⟩
    · rw [Study.edge, ← AuxiliaryCompletion.put_run,e]; rfl
    · rw [o_eq, ← AuxiliaryCompletion.put_run,AuxiliaryCompletion.dist_put]
      exact o.trans (mul_le_mul_of_nonneg_right r.speed (uMac_pos hk _).le)

  obtain ⟨track,even⟩ := g.pitch a h J u
  refine PositiveSlice.tip (s := s) ?_ hk dp r.after r.slack r.room
  constructor
  · exact r.j
  · exact r.j.trans ju
  · exact fun n => (v n).le.trans lit.volume_le
  · intro θ
    filter_upwards [(lit.gentle θ).radial r.j r.temp I,
      eventually_imp_distrib_left.mpr (fun ne => lit.quiet θ ne I)]
      with b rad calm
    change s.radial b θ ≤ V + δ / 4 at rad
    obtain ⟨G,m,e,x,y⟩ := ride b.n θ
    have pm : 0 < uMac a.c.fuel.k b.n := uMac_pos hk _
    refine ⟨by rw [v]; linarith only [rad,dp],
      G,e,?_,y.trans (mul_le_mul_of_nonneg_right (by linarith) pm.le)⟩
    by_cases zero : V = 0
    · have me := s.amp_eq b.n
      rw [v,zero,eq_div_iff pm.ne',zero_mul] at me
      rw [zero,zero_add,s.radial_eq,← dist_eq_zero.mp me.symm, div_le_iff₀ pm] at rad
      apply (dist_triangle4 _ (s.o b.n) (run G (s.o b.n)) _).trans
      rw [(isometry_run _).dist_eq,dist_comm _ (s.peak ..)]
      change _ ≤ δ * uMac k _
      change _ ≤ δ/4 * uMac k _ at rad
      linarith only [rad,y,dist_nonneg (x := s.peak b θ) (y := s.o b.n)]
    · exact calm zero G m x
  · intro n z
    rw [v]
    have nn : 0 ≤ ∫ w, s.diag n (pair z w) ^ 2 ∂OAI.Analysis.Harmonic.circleMeasure :=
      integral_nonneg fun _ => sq_nonneg _
    by_cases zero : V = 0
    · rw [zero]; linarith only [dp,nn]
    obtain ⟨B,D,P,⟨tint⟩,ok⟩ := lit.sight zero z
    refine ok _ nn ?_
    have low := tint.trace (track n) a.flagTemplateLaws.out h.fit.pos r.j ju
    rw [amp_eq _ _ _ r.j r.temp] at low
    exact low
  · intro n
    exact (continuous_const.dist (track n).cont).div_const _
  · intro ε pos
    have bound n θ : |s.diag n θ| ≤ 2*A + δ := by
      obtain ⟨G,-,e,-,y⟩ := ride n θ
      have m := s.amp_eq n
      have p := uMac_pos hk n
      change 0 < uMac a.c.fuel.k n at p
      rw [v,eq_div_iff p.ne'] at m
      rw [s.diag_eq,e,abs_of_nonneg (div_nonneg dist_nonneg p.le),div_le_iff₀ p]
      apply (dist_triangle4 _ (s.o n) (run G (s.o n)) _).trans
      rw [(isometry_run G).dist_eq, dist_comm _ (s.o n),← m]
      have vv : V ≤ A := lit.volume_le
      change _ ≤ δ/4 * uMac a.c.fuel.k _ at y
      linarith only [y, mul_le_mul_of_nonneg_right vv p.le,mul_pos dp p]
    obtain ⟨d,pos,ev⟩ := even (ε/(4*A+2*δ)) (by positivity)
    refine ⟨d,pos,fun n θ θ' near => ?_⟩
    rw [sq_sub_sq,abs_mul]
    rw [← div_mul_cancel₀ ε (show (4*A+2*δ) ≠ 0 by positivity)]
    rw [mul_comm (_/_)]
    exact mul_le_mul ((abs_add_le ..).trans
      (by linarith only [bound n θ,bound n θ'])) (ev n θ θ' near)
        (abs_nonneg _) (by positivity)

private lemma pad (n : Groups.FI) (a : ThermalData k)
    (r : Rest N η J T A δ t τ)
    (w : TensorBand.Signal ⟨n,Region.point 0⟩) :
    Lit w (fun _ => a.c.fuel.A.anchor _ 0) N η J T A δ := by
  have := OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
  let L : TensorBand := ⟨n,Region.point 0⟩
  have wx : width L.X = 0 := by simp [L,TensorBand.X,Region.width_columns]
  have v : volume L J T k = 0 := by
    simp [L,volume,Lo,Hi,Region.width_columns,Region.low,Region.high,Region.point,Region.len]
  refine ⟨v.trans_le r.ample,fun _ => ?_,fun e => (e v).elim,fun _ e => (e v).elim⟩
  refine ⟨Arena.caps_anchor _ le_rfl r.temp,?_⟩
  change dist (a.c.fuel.A.shift (a.c.fuel.A.anchor L.X 0) J) _ / _ < volume L J T k + _
  rw [a.c.fuel.A.shift_anchor,a.c.fuel.A.dist_anchor,wx,v]
  have := r.pos
  simp; linarith

/-- Play the single keyboard on its band; pad automatically. -/
theorem play {s : TestPlan} {f : ℝ → PrescribedBranch K} {β : ℝ} {x : Spin → a.c.fuel.A L.X}
    (h : p.TestedData o l k η σ φ (f β) N)
    (r : Rest N η J T A δ t τ)
    (lit : Lit (g.signalAt σ (f β).S) x N η J T A δ)
    (hs : s.Fits L.R) :
    (g.sale φ s N f k η).Plays β a (σ.comp φ) L.R J T t τ (keys L a x) :=
  g.plays σ (g.lit σ a h.cover h.rate h.fit h.degree h.air)
    hs (refund h r lit) (refund h r (pad _ _ r _))

end MeshData
end OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter
