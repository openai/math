module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.Sampling
import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.Angle

/-!
HodgeEstimate sampled signals, grid test and tint.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
open scoped OAI.Analysis.Harmonic

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

open VolumeComparison MeasureTheory Exterior DiagramBounds
variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {p : Pool} {N d : ℕ} {rs rw : ℝ}
variable [Current] {o : Extras} {R : FourierArray m V p.tax}
variable {M : Matrix L.n L.n ℤ} {g : MeshData p o (depth d) L}

private def halo (p : Pool) : CircleQuotient where
  turn y := (y ^ p.e.val)⁻¹
  measure := (Measure.measurePreserving_inv _).comp (circle_pow p.e)
  quotient := by
    have c : Continuous (fun y : Circle => (y ^ p.e.val)⁻¹) := by fun_prop
    refine c.isClosedMap.isQuotientMap c (fun y => ⟨phaseRoot p.e y⁻¹,?_⟩)
    dsimp only; rw [phaseRoot_pow,inv_inv]

structure Stage (Φ : Set Move) (p : Pool) (rs rw : ℝ) (φ : Move) (S : Bool → ℝ) : Prop where
  mem : φ ∈ Φ
  air : p.Aired (Port.restrictQ φ) S
  space : exp (-S true) ≤ rs
  small : 8 * exp (-S false) ≤ rw
  ceiling : rw ≤ 1

variable {S : Bool → ℝ}

omit [Current] in
lemma signal (h : Stage Φ p rs rw φ S) (θ : FourierGates.Spin) :
    ∃ t : Signal p, t.φ = φ ∧ t.place = p.tint S θ ∧ t.s = swirl (S true) θ ∧
      p.PuiseuxDomain t.σ t.place ∧
      ∃ τ, Puiseux.q (τ / p.e.val) = t.z ∧ Puiseux.q τ = FourierGates.rim (S false) ((θ false) ^ p.e.val) ∧ ‖Puiseux.q τ‖ = exp (-S false) := by
  have l := h.air.lake θ
  obtain ⟨z,r⟩ := q_surj l.nz
  let τ := z * p.e.val
  have a : Puiseux.q (τ / p.e.val) = p.tint S θ false := by
    rw [show τ / p.e.val = z from mul_div_cancel_right₀ _ (by exact_mod_cast p.e.pos.ne')]
    exact r
  refine ⟨⟨_,_,l.wet⟩,rfl,rfl,?_,l,τ,a,?_⟩
  · change (exp (-(S true / ((1:ℕ):ℝ))) : ℂ) * _ = _
    rw [Nat.cast_one, div_one]; rfl
  rw [← Puiseux.q_div_pow τ p.e,a,norm_pow]
  refine ⟨?_,Jet.norm_tint_pow (CompositeHeights.mesh p.e) S θ false⟩
  change ((exp (-(S false / p.e.val)):ℂ) * _) ^ _ = _
  rw [mul_pow,← Complex.ofReal_pow, ← exp_nat_mul, ← neg_div, mul_div_cancel₀ _
    (by exact_mod_cast p.e.pos.ne'),FourierGates.rim,Circle.coe_pow]

omit [Current] in
lemma signal_pulse {θ} {T : Signal p} (v : T.φ = φ) (x : T.place = p.tint S θ) :
    pulse g T = g.signalAt (Port.restrictQ φ) S θ := by
  subst φ
  unfold pulse; rw [x]

def glass (L : TensorBand) (d : ℕ) := rangeBound (Fintype.card L.n) d

def UniformSlices (N c d : ℕ) (S : Bool → ℝ) (w : L.Signal) : Prop :=
  ∀ x, ∃ B : BlaschkeData, ‖B.cp‖ = exp (-S false) ∧ B.dark ≤ (N+1:ℝ) * (2*S false) ∧
    Nonempty (TensorBand.SliceFrame w B x (6*c) (glass L d))

variable [FiniteDimensional ℚ E]

lemma HodgeEstimate.shiny (C : HodgeEstimate R M Φ N d rs rw g) (h : Stage Φ p rs rw φ S) :
    UniformSlices N p.tax d S (g.signalAt (Port.restrictQ φ) S) := by
  intro x
  let s := FourierGates.rim (S true) x
  have hs : ‖s‖ ≤ rs := (norm_swirl (S true) (fun _ => x)).trans_le h.space
  obtain ⟨j⟩ := C.sessions h.mem s
  obtain ⟨B,z,y,dark,o⟩ := lakeshore C.bridge h.mem hs h.small h.ceiling j.coastal (halo p)
  let rim θ := g.signalAt (Port.restrictQ φ) S (DiagramBounds.pair x θ)
  have bound θ : ∃ a : Frame R.F,
      Plane.Lit (field φ) s (B.cp / (B.halo.turn θ : ℂ)) a ∧
      rim θ = twins (fun rev => wrap R (R.frame j.i) (j.r rev) a) := by
    obtain ⟨T,v,u,r,l,τ,q,w,n⟩ := signal h (DiagramBounds.pair x θ)
    obtain ⟨safe,_,t⟩ := rear C.bridge h.mem hs (n.trans_le (by linarith [h.small,exp_pos (-S false)]))
    obtain ⟨_,a,i,e⟩ := j.sound T v r l τ q safe t
    refine ⟨_,?_,(signal_pulse v u).symm.trans e⟩
    rw [show B.cp / (B.halo.turn θ : ℂ) = Puiseux.q τ by
      rw [z,y,w]; change _ / (↑(_⁻¹ : Circle) : ℂ) = _
      rw [Circle.coe_inv,div_inv_eq_mul]; rfl]
    exact (R.toKit.lit a i).push _
  obtain ⟨W,sky⟩ := sky j.coastal o (R.toKit.lit j.cp j.i) j.r rim bound
  refine ⟨B, by simp [z,Complex.norm_exp],dark,⟨⟨dbl j.r,1,pocket L M,fun rev => ?_,W,sky,
    accuracy _ _ (pocket_flip L M) j.fast⟩⟩⟩
  unfold glass
  simpa using PeriodCalibration.ready L M d C.det C.size 1 rev

def GridCalibration {k : ℝ} {a : ThermalData k} {t : Therm}
    (V : TensorPresentation O L.n) (d : ℕ) (φ : Move) (S : Bool → ℝ) (w : L.Signal)
    (W : GridW a t) (D e cost : ℝ) : Prop :=
  ∀ θ, ∃ x, Caps t.l t.u x ∧ Test W D e (tours d) x (w θ) ∧
    ∃ τ, ‖Puiseux.q τ‖ = exp (-S false) ∧
      ∀ y, V.Hit φ (swirl (S true) θ) τ y → dist x (y.rawSong W L.R) ≤ cost

lemma HodgeEstimate.sung (C : HodgeEstimate R M Φ N d rs rw g) (h : Stage Φ p rs rw φ S)
    (t : Trial V p N) (high : S false ≤ t.D*t.k) :
    GridCalibration V d φ S (g.signalAt (Port.restrictQ φ) S) t.W t.D t.e
      (halfStep t.k t.C * (4*(exp (-S false)/rw))) := by
  intro θ
  have hs := (norm_swirl (S true) θ).trans_le h.space
  obtain ⟨j⟩ := C.sessions h.mem (swirl (S true) θ)
  obtain ⟨T,v,l,r,x,τ,q,_,n⟩ := signal h θ
  have pos := exp_pos (-S false)
  have sm := h.small
  obtain ⟨safe,_,u⟩ := rear C.bridge h.mem hs (n.trans_le (by linarith))
  rw [← signal_pulse v l, ← n]
  refine ⟨sonar V t.W u,caps_color _ caps_neon, j.test t T v r x q safe
    (cross C.bridge h.mem hs sm h.ceiling n t.large high) u, τ,rfl,fun _ hit =>
    interpolate C.bridge t.good h.mem hs (by linarith) ((div_le_iff₀ (by linarith)).mpr (by linarith)) u hit⟩

open GridEstimates

variable {I : Type}

def slush (k : ℝ) := 4 * exp (-k/4)

def charge (d c M : ℕ) := 2 * (2^(depth d) * c) + M

structure GridTest (L : TensorBand) (V : TensorPresentation O L.n) (F : Leaf I)
    (d c N M : ℕ) (k C b₀ b₁ X : ℝ) (b : MeshSignal L.I L.R) : Prop where
  bill (u : ℕ) : charge d c M ≤ u → b.p.Charged b.l X u
  picks {i} (t : Pick F i) {β} : β ∈ Set.Icc b₀ b₁ →
    let w := b.tone t.σ k C β
    b.p.Aired t.σ (pitch k C β) ∧
    UniformSlices N c d (pitch k C β) w ∧
    ∀ {a : ThermalData k} {l : Therm} {W : GridW a l} {D e},
      GridTimeBounds V W c C D e N →
      GridCalibration V d t.aut.toRingHom (pitch k C β) w W D e (slush k)

lemma publicize {F : Leaf I} {c M : ℕ} {k C b₀ b₁ X : ℝ} (big : 16 ≤ k) (C1 : 1 ≤ C)
    (h : V.CenteredVariation d) (sc : Steps c)
    (pro : Provision O F L d c k C b₀ b₁ X p N M) :
    ∃ b, GridTest L V F d c N M k C b₀ b₁ X b := by
  obtain ⟨rfl,net,bill,air⟩ := pro
  obtain ⟨_,_,_,_,g,showcase⟩ := joint_construction net sc h
  refine ⟨⟨_,_,_,g⟩,?_,?_⟩
  · intro u l
    refine ⟨(Nat.le_add_right _ M).trans l,bill.budget,bill.low.trans
      (mul_le_mul_of_nonneg_right ?_ (by linarith [bill.budget]))⟩
    exact_mod_cast ((Nat.le_add_left ..).trans l : M ≤ u)
  intro i t β hβ
  have k0 : 0 ≤ k := by linarith
  have e : t.aut.toRingHom ∈ moves F := ⟨i,t,rfl⟩
  have s : Stage (moves F) p (exp (-(k^b₀))) (exp (-k/4)) t.aut.toRingHom (pitch k C β) := by
    refine ⟨e,air _ e _ hβ,exp_le_exp.mpr (neg_le_neg
      (rpow_le_rpow_of_exponent_le (by linarith) hβ.1)),?_,exp_le_one_iff.mpr (by linarith)⟩
    rw [GridEstimates.pitch,exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _), ← exp_add]
    nlinarith [add_one_le_exp (-k/4+C*k)]
  refine ⟨s.air, showcase.shiny s,fun {a l W D e} ok => ?_⟩
  let r : Trial V p N := ⟨_,a,l,W,C,D,e,ok,k0,C1.trans ok.deep⟩
  have q : slush k = halfStep k C * (4*(exp (-(pitch k C β false))/exp (-k/4))) := by
    unfold slush halfStep
    rw [GridEstimates.pitch,mul_left_comm _ 4, ← exp_sub, ← exp_add]
    congr 2; ring
  rw [q]; exact showcase.sung s r (mul_le_mul_of_nonneg_right ok.deep k0)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
