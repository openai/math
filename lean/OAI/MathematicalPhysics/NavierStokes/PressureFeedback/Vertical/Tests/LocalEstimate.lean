module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Tests.Packet
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical.Tests

open Relay PressureFeedback Analysis.AsymptoticField Set Sieve
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]
variable [param : Params]

/-!
## Local test problem

Paper III RR, packet test stage. On a little box in the workspace, we
prove the following.

* Assuming: `Setup` (geometry and size estimates for coefficients);
  `Rates` (stability estimates available at the frozen symbols, with
  weights); frequencies fitting.
* Given: profiles a,q (velocity, gradient) satisfying `Constraints`.
* If the tested residual of the equation is `Cheap` at price d,
  then the two profiles are themselves `Cheap` at price [811.93] d.

See `local_estimate`.
-/

section

/-! ### Profiles -/

/-- Horizontal and angular directions on a slice. -/
def planar : Set Plane :=
  {v | (0, v) ∈ Deck.cap 0 0 ∧ v.1 2 = 0}

/-- Complex notation and scalarized. -/
abbrev Profile := 𝓡 → Fin 3 → Fn

/-- Regularity of a profile with probe modes restricted to D. -/
structure Valid (g : Deck) (D : Set 𝓡) (U : Set AsymptoticVector3) (a : Profile) : Prop where
  ni (i) : NearlyInternalOn (fun z => a z.1 i z.2) (g.span ×ˢ Box U)
  reg : ∀ t ∈ g.span, ∀ i, RegularOn (a t i) (Box U)
  jet : ∃ C, ∀ t ∈ g.span, ∀ i, ∀ p ∈ Box U, JetBound planar (a t i) p C
  band : ∀ t ∈ g.span, ∀ i, Band D U (a t i)
  quiet : ∀ t ∈ g.span, ∀ i, ∀ x ∈ U, x ∉ g.lanes →
    ∀ θ η, a t i (x, θ) = a t i (x, η)

def slope (e : Ship) (j : Fin 3) (i : Index) : Fn :=
  fun p => e.reed.grad i p.1 j

/-- Total derivative in labels on each phase section. -/
def total (e : Ship) (j : Fin 3) (f : Fn) : Fn :=
  dirDerivWithin univ (asymptoticUnitVec j, 0) f + ∑ i, slope e j i * dirDerivWithin univ (angle i) f

/-- Sectionwise divergence and curl constraints, in scalar complex notation. -/
structure Constraints (e : Ship) (g : Deck) (U : Set AsymptoticVector3) (a q : Profile) : Prop where
  div : ∀ t ∈ g.span, EqOn (∑ j, total e j (a t j)) 0 (Box U)
  curl : ∀ t ∈ g.span, ∀ i j, EqOn (total e i (q t j)) (total e j (q t i)) (Box U)

/-! #### Equation -/

def G (g : Deck) (t : 𝓡) (i j : Fin 3) : Fn :=
  fun p => ((g.F (t, p))ᵀ * g.F (t, p)) i j

def B (g : Deck) (t : 𝓡) (i j : Fin 3) : Fn :=
  fun p => g.B (t, p) i j

/-- Time primitive with discount. -/
def memory (g : Deck) (δ : Sound.Discount) (a : Profile) : Profile :=
  fun t i p => intervalIntegral g.start t (fun s => (δ t s : 𝓒) * a s i p)

/-- Left-hand side of the equation (would vanish in the exact homogeneous case). -/
def residual (g : Deck) (δ : Sound.Discount) (a q : Profile) : Profile :=
  fun t i =>
    (∑ j, G g t i j * a t j) + q t i +
    ∑ j, B g t i j * memory g δ a t j

/-! ### Setting and packet prices -/

/-- Permitted amplification in `local_estimate`. -/
abbrev amp := ShearAmplifier.cap 811.93

/-- Cost at which the packet-testing error terms are small (`amp * loss < 1`). -/
abbrev loss := (ShearAmplifier.cap 811.94)⁻¹

/-- Multiplier cost for probe-dependent parts of coefficients. -/
abbrev tau := Real.exp (param.B 848.5 - Expo.gain / 2)

def slopeChange (e : Ship) (j : Fin 3) (i : Index) (L : 𝓡) (x : AsymptoticVector3) (s : 𝓡) :=
  slope e j i (line L (x, 0) s) - slope e j i (x, 0)

/-- Geometry needed on the testing workspace. Independent of mode regime. -/
structure Setup (e : Ship) (g : Deck) (U : Set AsymptoticVector3)
    (L : 𝓡) : Prop extends OpenBox L U where
  step : JetStep (Box U) planar
  lanes : ∀ x ∈ U, x ∉ g.lanes → ∀ y ∈ U, y ∉ g.lanes
  short : ‖g.stop - g.start‖ ≤ 1
  slopes (j i) : ∀ x ∈ U, Slow (slopeChange e j i L x)
    (loss / ‖FinalInsertion.Master.pitch i‖ / ShearAmplifier.cap 801)
  metric : ∀ t ∈ g.span, ∀ i j, Coefficient U L loss tau (G g t i j)
  flux : ∀ t ∈ g.span, ∀ i j, Coefficient U L loss tau (B g t i j)

/-- Price multiplier, function of probe mode and time. -/
abbrev Weight := 𝓡 → 𝓡 → ℝ

/-- Choice of mode regime (mode set D, discount δ, usage weights w and frequency floor),
with frozen stability and room in the prices for mixing errors. -/
structure Rates (e : Ship) (g : Deck) (U : Set AsymptoticVector3) (D : Set 𝓡) (δ : Sound.Discount)
    (w : Weight) (floor : ℝ) : Prop where
  recover : Recover D
  cut : ∀ t ∈ g.span,
    NearlyInternalOn (δ t) (uIcc g.start t) ∧ ∀ s ∈ uIcc g.start t, ‖δ t s‖ ≤ 1
  min : ∃ c > 0, ∀ m ∈ D, ∀ t ∈ g.span, c ≤ w m t
  mono : ∀ m ∈ D, MonotoneOn (w m) g.span
  ratio : ∀ m ∈ D, ∀ k ∈ D, ∀ t ∈ g.span, tau * w k t ≤ loss * w m t
  stable : ∀ m ∈ D, ∀ x ∈ U, Sound.Stable e g x m δ (w m) floor

/-- Bound on `Y` for all windows and probe modes in D, with weights.
Frequencies ξ,L fixed all along. -/
def Cheap (g : Deck) (U : Set AsymptoticVector3) (D : Set 𝓡) (w : Weight) (ξ L : 𝓡)
    (a : Profile) (X : ℝ) :=
  ∀ t ∈ g.span, ∀ i, ∀ m ∈ D, ∀ φ, Window φ → ∀ p ∈ Box U,
    ‖Y ξ L φ m (a t i) p‖ ≤ X * w m t

/-! #### The tested signal -/

/-- `Y` at one spatial point, giving a signal in the frozen problem. -/
def sample (ξ L : 𝓡) (φ : 𝓡 → 𝓒) (m : 𝓡) (x : AsymptoticVector3) (a : Profile) : Sound.Sheet :=
  fun t θ i => Y ξ L φ m (a t i) (x, θ)

variable {e : Ship} {g : Deck} {U : Set AsymptoticVector3} {D : Set 𝓡} {δ : Sound.Discount}
variable {w : Weight} {floor : ℝ} {ξ L : 𝓡} {a q : Profile}

lemma Rates.pos (r : Rates e g U D δ w floor) {m t}
    (hm : m ∈ D) (ht : t ∈ g.span) : 0 < w m t := by
  obtain ⟨_, h, b⟩ := r.min
  exact h.trans_le (b _ hm _ ht)

lemma Valid.signal (v : Valid g D U a) (s : Setup e g U L)
    {x} (hx : x ∈ U) {φ} (h : Window φ) {m} (hm : m ∈ cInt) :
    Sound.Signal g x m (sample ξ L φ m x a) where
  ni := NearlyInternalOn.pi fun i =>
    (s.toOpenBox.family (f := fun t => a t i) (ξ := ξ) (m := m) h (v.ni i)).compRight
      (.prod (.const _) .id) (fun _ _ => ⟨hx, trivial⟩)
  reg _ ht := RegularOn.pi fun i =>
    (s.toOpenBox.reg (ξ := ξ) (m := m) h (v.reg _ ht i)).holdLeft hx
  jet := by
    obtain ⟨C, b⟩ := v.jet
    exact ⟨C, fun t ht θ => JetBound.pi (b t ht 0 (x, θ) ⟨hx, trivial⟩).nonneg fun i =>
      (s.toOpenBox.jet (ξ := ξ) (m := m) h (v.reg t ht i) (b t ht i)
        (p := (x, θ)) ⟨hx, trivial⟩).right (fun _ hv => ⟨hv, rfl⟩)⟩
  periodic j t ht θ := by
    funext i
    have band := (v.band t ht i).op (s.toOpenBox.packet (ξ := ξ) h)
    have period := band.wrap.op (proj m) j (x, θ) ⟨hx, trivial⟩
    rw [show (x, θ) + angle j = (x, θ + Pi.single j 1) by simp [angle]] at period
    exact period
  mode t ht θ z := by
    funext i
    have band := (v.band t ht i).op (s.toOpenBox.packet (ξ := ξ) h)
    have wave := band.wrap.pure band.ni (p := (x, θ)) ⟨hx, trivial⟩ hm z
    rw [turn_pair] at wave
    exact wave
  quiet out t ht θ η := by
    funext i
    refine (projector m).through (f := W ξ L φ (a t i)) (g := W ξ L φ (a t i))
      (x := (x, θ)) (y := (x, η)) fun z _ => (vertical ξ L φ).through fun r hr => ?_
    change a t i (line L (turn (x, θ) z) r) = a t i (line L (turn (x, η) z) r)
    have mem := (s.lines (turn_mem (p := (x, θ)) ⟨hx, trivial⟩ z) (path_sub hr)).1
    simp only [line_pair, turn_pair] at mem ⊢
    exact v.quiet t ht i _ mem (s.lanes _ hx out _ mem) _ _

/-! #### Least simultaneous price -/

private lemma price_test (r : Rates e g U D δ w floor) (a : Profile) :
    AbsorptionTest (Cheap g U D w ξ L a) := by
  unfold Cheap
  repeat' refine AbsorptionTest.all fun _ => ?_
  exact (AbsorptionTest.bound _).scaleRight (r.pos ‹_› ‹_›).le

private lemma exists_cheap (o : OpenBox L U) (r : Rates e g U D δ w floor)
    (v : Valid g D U a) : ∃ X, Cheap g U D w ξ L a X := by
  obtain ⟨C, b⟩ := v.jet
  obtain ⟨c, hc, l⟩ := r.min
  refine ⟨C/c, fun t ht i m hm φ h p hp => ?_⟩
  have v' := v.reg t ht i
  have j := o.jet (ξ := ξ) (m := m) h v' (b t ht i) hp
  calc
    _ ≤ C := j.bound [] (by simp)
    _ = C/c*c := (div_mul_cancel₀ C hc.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (l m hm t ht) (div_nonneg j.nonneg hc.le)

end

/-!
## Testing div-curl

On one slice, compare total derivative through the test vs. the frozen
symbol of the derivative. Budget is relative to a bound on the tested
quantity itself.

* Coordinate derivative: horizontal handled by interpolation (so the
  box must have enough horizontal room); vertical handled by window IBP.
* Carrier slopes: variation across the vertical window is again cheap
  (after multiplication by the carrier pitch); angle derivative handled
  again by interpolation. This gives the individual defect terms of
  `Sound.Mist`; each is itself an angle derivative, for mean zero.
-/

section
open Sound

/-! ### Mist closure -/

section
variable {b d : ℝ} {f g : Ang → 𝓒}

omit param in
private lemma around (n : NearlyInternal f) (θ : Ang) (i : Index) :
    NearlyInternalOn (fun z => f (θ + Pi.single i z)) (uIcc 0 1) := by
  simp_rw [← show ∀ z : 𝓡, (z • angle i).2 = Pi.single i z by simp [smul_angle]]
  exact n.comp (.add (.const _) (NearlyInternalOn.id.smul (.const _)).snd) fun _ _ => trivial

private lemma mist_sub (hf : Mist b d f) (hg : Mist b d g) :
    Mist b d (fun θ => f θ - g θ) := by
  obtain ⟨u, a, h⟩ := hf
  obtain ⟨v, c, k⟩ := hg
  refine ⟨fun i θ => u i θ - v i θ, fun i =>
    ⟨(a i).1.sub (c i).1, fun θ => ?_, fun θ => um_sub ((a i).2.2 θ) ((c i).2.2 θ)⟩,
    fun θ => ?_⟩
  · rw [intervalIntegral_sub (around (a i).1 _ _)
      (around (c i).1 _ _), (a i).2.1, (c i).2.1, sub_self]
  · rw [Finset.sum_sub_distrib, sub_sub_sub_comm]
    exact um_sub (h θ) (k θ)

private lemma mist_add (hf : Mist b d f) (hg : Mist b d g) :
    Mist b d (fun θ => f θ + g θ) := by
  simpa using mist_sub hf (mist_sub (mist_sub hg hg) hg)

private lemma mist_sum {f : Fin 3 → Ang → 𝓒} (h : ∀ j, Mist b d (f j)) :
    Mist b d (fun θ => ∑ j, f j θ) := by
  simp only [Fin.sum_univ_three]
  exact mist_add (mist_add (h 0) (h 1)) (h 2)
end

/-! ### Per direction -/

variable {e : Ship} {g : Deck} {U : Set AsymptoticVector3} {D : Set 𝓡} {δ : Sound.Discount}
variable {w : Weight} {floor : ℝ} {ξ L : 𝓡} {a q : Profile}

omit param in
private lemma mean {f : Fn} (o : IsOpen (Box U)) (r : RegularOn f (Box U)) (per : Wrap U f)
    {x} (hx : x ∈ U) (θ : Ang) (i) :
    intervalIntegral 0 1 (fun s => dirDerivWithin univ (angle i) f (x, θ + Pi.single i s)) = 0 := by
  let p : Plane := (x, θ)
  have hp : p ∈ Box U := ⟨hx, trivial⟩
  have eq (s : 𝓡) : p + s • angle i = (x, θ + Pi.single i s) := by
    rw [smul_angle]
    exact Prod.ext (add_zero x) rfl
  have mem : MapsTo (fun s : 𝓡 => p + s • angle i) (uIcc 0 1) (Box U) :=
    fun s _ => by dsimp; rw [eq]; exact ⟨hx, trivial⟩
  have k := intervalIntegral_dirDerivWithin_segment r.ni r.diff mem
  rw [per i p hp, sub_self] at k
  simp_rw [← eq]
  exact (intervalIntegral_congr fun _ hs => (dirDerivWithin_of_mem_nhds
    (o.mem_nhds (mem hs)) _).symm).trans k

private lemma sample_dirDerivWithin (o : Setup e g U L) (v : Valid g D U a)
    {φ} (h : Window φ) {t} (ht : t ∈ g.span) {x} (hx : x ∈ U)
    {m} (hm : m ∈ cInt) (θ : Ang) (i k) :
    dirDerivWithin univ (Pi.single i 1) (sample ξ L φ m x a t) θ k =
      Y ξ L φ m (dirDerivWithin univ (angle i) (a t k)) (x, θ) := by
  have hp : (x, θ) ∈ Box U := ⟨hx, trivial⟩
  have reg := v.reg t ht k
  have r := (o.toOpenBox.reg (ξ := ξ) (m := m) h reg)
  have sr := (v.signal (ξ := ξ) o hx h hm).reg t ht
  rw [o.toOpenBox.derivative h reg hp,
    ← (sr.regAt Filter.univ_mem).cdr.dirDerivWithin_apply]
  exact (r.regAt (o.room.mem_nhds hp)).cdr.sliceRight uniqueDiffOn_univ (mem_univ _)
    (Filter.Eventually.of_forall fun _ => trivial) [Pi.single i 1]

private abbrev slow := cpowN (-param.B 801)

variable [Separated param]

private lemma angle_planar (i) : slow • angle i ∈ planar := by
  rw [smul_angle]
  refine ⟨⟨by simp [dirs, Real.exp_nonneg], fun j => ?_⟩, rfl⟩
  change ‖(Pi.single i slow : Ang) j‖ ≤ _
  by_cases e : j = i
  · subst j
    rw [Pi.single_eq_same]
    unfold slow Deck.angleRate
    split <;> trop
  · simp [e, Real.exp_nonneg]

private lemma horiz_planar (j : Fin 3) (h : j ≠ 2) :
    slow • ((asymptoticUnitVec j, 0) : Plane) ∈ planar := by
  simp [planar, Deck.cap, dirs, Real.exp_nonneg]
  refine ⟨fun i => ?_, Or.inr (by simp [asymptoticUnitVec, Ne.symm h])⟩
  by_cases e : i = j
  · subst i; rw [ite_eq_right h, show asymptoticUnitVec j j =
      1 by simp [asymptoticUnitVec], norm_one, mul_one]; trop
  · simp [asymptoticUnitVec, e, Real.exp_nonneg]

section

variable (o : Setup e g U L) (v : Valid g D U a)
variable {t m : 𝓡} (ht : t ∈ g.span) {x : AsymptoticVector3} (hx : x ∈ U)
variable (k : Fin 3) {A d : ℝ}
variable (bound : ∀ φ, Window φ → ∀ p ∈ Box U, ‖Y ξ L φ m (a t k) p‖ ≤ A)

include o v ht hx bound

omit [Separated param] in
private lemma diff_cost {φ} (h : Window φ) (θ : Ang) {u : Plane} (hu : slow • u ∈ planar) :
    ‖Y ξ L φ m (dirDerivWithin univ u (a t k)) (x, θ)‖ ≤ ShearAmplifier.cap 801 * A := by
  have hp : (x, θ) ∈ Box U := ⟨hx, trivial⟩
  have reg := v.reg t ht k
  obtain ⟨_, b⟩ := v.jet
  have j := (o.toOpenBox.reg h reg).interp o.room Subset.rfl o.step
    (fun _ => o.toOpenBox.jet h reg (b t ht k)) (bound φ h) _ hp
  have q := j.bound [_] (by simpa using hu)
  rw [cds_singleton, dirDerivWithin_univ, map_smul, norm_smul, norm_cpowN, Real.exp_neg] at q
  rw [o.toOpenBox.derivative h reg hp, dirDerivWithin_univ]
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp q

variable (hA : 0 ≤ A) (hd : loss * A ≤ d) {φ : 𝓡 → 𝓒} (h : Window φ)
include hd h

/-- Freezing the slope of a phase. Error is still an angle derivative of
something periodic (same modified test window across angles). -/
private lemma slope_error (j i) :
    let a' := dirDerivWithin univ (angle i) (a t k)
    let b := e.reed.grad i x j
    let u := fun θ => (b : 𝓒) * Y ξ L φ m a' (x, θ) -
      Y ξ L φ m (slope e j i * a') (x, θ)
    NearlyInternal u ∧
      (∀ θ : Ang, intervalIntegral 0 1 (fun z => u (θ + Pi.single i z)) = 0) ∧
      (∀ θ, ‖u θ‖ ≤ d / ‖FinalInsertion.Master.pitch i‖) := by
  intro a' b u
  have pp : 0 < ‖FinalInsertion.Master.pitch i‖ := norm_pos_iff.mpr (cpowN_pos _).ne'
  obtain ⟨ψ, z, hw, hz, shift⟩ := shift_Y h (o.slopes j i _ hx)
    (by unfold loss; positivity) ξ L m
  have eq (θ) : u θ = (-z) * Y ξ L ψ m a' (x, θ) := by
    rw [neg_mul, ← shift (f := slope e j i * a' - (b : 𝓒) • a')]
    · rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, neg_sub]
      rfl
    · intro y s _
      simp [line_pair, turn_pair, slope, slopeChange, b, sub_mul]
      exact Algebra.smul_def _ _
  let F := Y ξ L ψ m (a t k)
  have reg := v.reg t ht k
  have rF : RegularOn F (Box U) := o.toOpenBox.reg hw reg
  have ni : NearlyInternal (fun θ => dirDerivWithin univ (angle i) F (x, θ)) :=
    (rF.cds_univ o.room [angle i]).ni.holdLeft hx
  have eq' (θ) : u θ = (-z) * dirDerivWithin univ (angle i) F (x, θ) :=
    (eq θ).trans (congrArg _ (o.toOpenBox.derivative hw reg ⟨hx, trivial⟩ (angle i)))
  refine ⟨by rw [funext eq']; exact (NearlyInternalOn.const _).mul ni, fun θ => ?_, fun θ => ?_⟩
  · have w := (v.band t ht k).wrap
    have per : Wrap U F := (w.op (o.toOpenBox.packet hw)).op (proj m)
    simp only [eq']
    rw [intervalIntegral_const_mul (around ni θ i), mean o.room rF per hx, mul_zero]
  · rw [eq, norm_mul, norm_neg]
    apply le_trans (mul_le_mul_of_nonneg_left
      (diff_cost o v ht hx k bound hw θ (angle_planar i)) (norm_nonneg _))
    rw [hz, ← mul_assoc, div_mul_cancel₀ _ (Real.exp_pos _).ne', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hd pp.le

include hA
variable (fit : Fits floor ξ L)
include fit

private lemma coord_error (θ : Ang) (j : Fin 3) :
    ‖cI * ((ξ * asymptoticUnitVec 2 j : 𝓡) : 𝓒) * Y ξ L φ m (a t k) (x, θ) -
      Y ξ L φ m (dirDerivWithin univ (asymptoticUnitVec j, 0) (a t k))
        (x, θ)‖ ≤ max floor ‖ξ‖ * d := by
  have pay : ‖L‖ * A ≤ max floor ‖ξ‖ * d := by
    have le : ‖L‖ ≤ max floor ‖ξ‖ * loss := by
      rw [loss, mul_comm, le_inv_mul_iff₀ (Real.exp_pos _)]
      exact fit.2
    refine (mul_le_mul_of_nonneg_right le hA).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (le_max_of_le_right (norm_nonneg _))
  apply le_trans _ pay
  by_cases e : j = 2
  · subst j
    have hp : (x, θ) ∈ Box U := ⟨hx, trivial⟩
    rw [show asymptoticUnitVec 2 2 = 1 by simp [asymptoticUnitVec], mul_one,
      ← show vertDir = (asymptoticUnitVec 2, 0) from rfl,
      o.toOpenBox.vertical h (v.reg t ht k) hp, sub_sub_cancel, norm_mul]
    have b := bound _ (diff_window h) _ hp
    simpa using mul_le_mul_of_nonneg_left b (norm_nonneg L)
  · rw [show asymptoticUnitVec 2 j = 0 by simp [asymptoticUnitVec, e],
      mul_zero, map_zero, mul_zero, zero_mul, zero_sub, norm_neg]
    exact (diff_cost o v ht hx k bound h θ (horiz_planar _ e)).trans
      (mul_le_mul_of_nonneg_right (le_trans (by trop) fit.1) hA)

private lemma test_derivative (hm : m ∈ cInt) (j : Fin 3) :
    Mist (max floor ‖ξ‖) d (fun θ =>
      Sound.D e x ξ j (sample ξ L φ m x a t) θ k -
      Y ξ L φ m (total e j (a t k)) (x, θ)) := by
  refine ⟨_, slope_error o v ht hx k bound hd h j, fun θ => ?_⟩
  dsimp only [Sound.D]
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    total, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, sample_dirDerivWithin o v h ht hx hm, Algebra.smul_def,
    Finset.sum_sub_distrib]
  rw [add_sub_add_comm, add_sub_cancel_right]
  exact coord_error o v ht hx k bound hA hd h fit θ j

end

/-- Transfer to frozen constraints, with errors at price `d` where
`loss * A ≤ d` (so no degradation from this step). -/
lemma test_constraints (o : Setup e g U L) (fit : Fits floor ξ L)
    (v : Valid g D U a) (v' : Valid g D U q) (c : Constraints e g U a q)
    {t} (ht : t ∈ g.span) {m} (hm : m ∈ cInt) {A d : ℝ} (ha : 0 ≤ A)
    (b : ∀ i φ, Window φ → ∀ p ∈ Box U, ‖Y ξ L φ m (a t i) p‖ ≤ A)
    (b' : ∀ i φ, Window φ → ∀ p ∈ Box U, ‖Y ξ L φ m (q t i) p‖ ≤ A)
    (hd : loss * A ≤ d) {x} (hx : x ∈ U) {φ} (h : Window φ) :
    let a' := sample ξ L φ m x a t
    let q' := sample ξ L φ m x q t
    let thin := Mist (max floor ‖ξ‖) d
    thin (fun θ => ∑ j, Sound.D e x ξ j a' θ j) ∧
      ∀ i j, thin (fun θ => Sound.D e x ξ i q' θ j - Sound.D e x ξ j q' θ i) := by
  dsimp only
  constructor
  · apply Eq.mp _ (mist_sum fun j =>
      test_derivative o v ht hx j (b j) ha hd h fit hm j)
    congr 1
    ext θ
    rw [Finset.sum_sub_distrib, ← Finset.sum_apply, ← map_sum,
      o.toOpenBox.congr h (c.div t ht) ⟨hx, trivial⟩, map_zero, Pi.zero_apply, sub_zero]
  · intro i j
    have g k := test_derivative o v' ht hx k (b' k) ha hd h fit hm
    apply Eq.mp _ (mist_sub (g j i) (g i j))
    congr 1
    ext θ
    rw [o.toOpenBox.congr h (c.curl t ht i j) ⟨hx, trivial⟩, sub_sub_sub_cancel_right]

end

/-!
## Testing the equation and closing the estimate

`memory` preserves bounds on the priced bands, via
Fubini for the test `Y`. Cheap estimates propagate in time by
monotonicity of mode weights. Now `Coefficient.error` estimates
both terms in the equation the same way.
-/

section

variable {e : Ship} {g : Deck} {U : Set AsymptoticVector3} {D : Set 𝓡} {δ : Sound.Discount}
variable {w : Weight} {floor : ℝ} {ξ L : 𝓡} {a q : Profile}

/-! ### Memory -/

omit param in
lemma sub_span {t : 𝓡} (ht : t ∈ g.span) : uIcc g.start t ⊆ g.span := by
  rw [uIcc_of_le ht.1]
  exact Icc_subset_Icc_right ht.2

private def term (δ : Sound.Discount) (a : Profile) (t : 𝓡) (i : Fin 3) (s : 𝓡) : Fn :=
  (δ t s : 𝓒) • a s i

section
variable (o : Setup e g U L) (r : Rates e g U D δ w floor) (v : Valid g D U a)
variable {t : 𝓡} (ht : t ∈ g.span)
include r v ht

private lemma terms (i : Fin 3) :
    NearlyInternalOn (Function.uncurry (term δ a t i)) (uIcc g.start t ×ˢ Box U) :=
  (r.cut t ht).1.ofReal.liftLeft.mul
    ((v.ni i).mono (prod_mono (sub_span ht) Subset.rfl))

private lemma memory_band (i : Fin 3) : Band D U (memory g δ a t i) :=
  Band.ci (terms r v ht i) fun _ hs => (v.band _ (sub_span ht hs) i).smul _

include o

private lemma commute (i : Fin 3) {φ} (h : Window φ) {p} (hp : p ∈ Box U) (ξ m) :
    Y ξ L φ m (memory g δ a t i) p =
      intervalIntegral g.start t (fun s => δ t s • Y ξ L φ m (a s i) p) := by
  refine Eq.trans (o.toOpenBox.fubini (f := term δ a t i) h (terms r v ht i) hp) <|
    intervalIntegral_congr fun s _ => ?_
  rw [term, map_smul, Algebra.smul_def (δ t s)]
  rfl

omit ht in
private lemma memory_price {X : ℝ} (hx : 0 ≤ X) (c : Cheap g U D w ξ L a X) :
    Cheap g U D w ξ L (memory g δ a) X := by
  intro t ht i m hm φ h p hp
  have n : NearlyInternalOn (fun s => Y ξ L φ m (a s i) p) (uIcc g.start t) :=
    (o.toOpenBox.family (f := fun s => a s i) h (v.ni i)).holdRight hp |>.mono (sub_span ht)
  rw [commute o r v ht i h hp]
  refine norm_intervalIntegral_le_short ((r.cut _ ht).1.smul n)
    ((norm_mono (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 _)).trans o.short) ?_
  intro s hs
  have le : s ≤ t := (show s ∈ Icc _ _ from (uIcc_of_le ht.1) ▸ hs).2
  have hs' := sub_span ht hs
  rw [norm_smul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) ((r.cut _ ht).2 _ hs))
  exact (c _ hs' i _ hm _ h _ hp).trans
    (mul_le_mul_of_nonneg_left (r.mono _ hm hs' ht le) hx)

private lemma sample_memory {x} (hx : x ∈ U) {φ} (h : Window φ) {m} (hm : m ∈ cInt) (ξ θ) :
    intervalIntegral g.start t (fun s => δ t s • sample ξ L φ m x a s θ) =
      sample ξ L φ m x (memory g δ a) t θ := by
  have ni : NearlyInternalOn (fun s => sample ξ L φ m x a s θ) (uIcc g.start t) :=
    (v.signal o hx h hm).ni.holdRight (mem_univ _) |>.mono (sub_span ht)
  funext i
  exact (intervalIntegral_clm ((r.cut _ ht).1.smul ni) (.proj i)).symm.trans
    (commute o r v ht i h (p := (x, θ)) ⟨hx, trivial⟩ ξ m).symm

end

omit param in
private lemma compare {s u s' u' q : 𝓒} {A B : ℝ}
    (h : ‖s + q + u‖ ≤ A) (hs : ‖s - s'‖ ≤ B) (hu : ‖u - u'‖ ≤ B) :
    ‖s' + q + u'‖ ≤ max A B := by
  rw [show s' + q + u' = s + q + u - ((s - s') + (u - u')) by abel]
  exact um_sub' h (um_add hs hu)

/-- Tested equation. Commute memory out, then freeze both coefficients. -/
lemma equation (o : Setup e g U L) (r : Rates e g U D δ w floor)
    (v : Valid g D U a) {X : ℝ} (hx : 0 ≤ X) (c : Cheap g U D w ξ L a X)
    {d} (res : Cheap g U D w ξ L (residual g δ a q) d)
    {x} (xbox : x ∈ U) {φ} (h : Window φ) {m} (hm : m ∈ D) :
    Sound.Soft g (w m) (Sound.error g x δ
      (sample ξ L φ m x a) (sample ξ L φ m x q)) (max d (loss * X)) := by
  intro t ht θ
  unfold Sound.error
  rw [sample_memory o r v ht xbox h (r.recover.int hm), max_mul_of_nonneg _ _ (r.pos hm ht).le,
    mul_assoc]
  refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i => ?_
  · exact le_max_of_le_right (mul_nonneg (by unfold loss; positivity)
      (mul_nonneg hx (r.pos hm ht).le))

  let p := (x, θ)
  have hp : p ∈ Box U := ⟨xbox, trivial⟩
  have price : ∀ k ∈ D, tau * (X * w k t) ≤ loss * (X * w m t) := by
    intro k hk
    rw [mul_left_comm _ X, mul_left_comm loss X]
    exact mul_le_mul_of_nonneg_left (r.ratio _ hm _ hk _ ht) hx

  have err (F : Fin 3 → Fn) (f : Profile)
      (coeff : ∀ j, Coefficient U L loss tau (F j))
      (band : ∀ j, Band D U (f t j)) (cheap : Cheap g U D w ξ L f X) :
      ‖Y ξ L φ m (∑ j, F j * f t j) p -
        ∑ j, F j (reset p) * Y ξ L φ m (f t j) p‖ ≤ loss * (X * w m t) := by
    rw [map_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty
      fun j _ => ?_
    exact (coeff j).error o.toOpenBox (by unfold loss; positivity) (Real.exp_pos _)
      r.recover (band j) (A := fun k => X * w k t) hm price
      (fun k hk _ h' y hy => cheap t ht j k hk _ h' y hy) h hp

  have hres := res t ht i m hm φ h p hp
  rw [residual, map_add, map_add, Pi.add_apply, Pi.add_apply] at hres
  exact compare hres
    (err _ _ (o.metric _ ht i) (v.band t ht) c)
    (err _ _ (o.flux _ ht i) (memory_band r v ht) (memory_price o r v hx c))

/-! ### Local estimate -/

variable [Separated param]

/-- Local packet bound: both profiles controlled by the residual. -/
theorem local_estimate (s : Setup e g U L) (r : Rates e g U D δ w floor)
    (fit : Fits floor ξ L)
    (v : Valid g D U a) (v' : Valid g D U q) (c : Constraints e g U a q)
    {d : ℝ} (hd : 0 ≤ d)
    (res : Cheap g U D w ξ L (residual g δ a q) d) :
    Cheap g U D w ξ L a (amp * d) ∧ Cheap g U D w ξ L q (amp * d) := by
  have low : 0 ≤ amp * d := mul_nonneg (Real.exp_pos _).le hd
  refine ((price_test r a).both (price_test r q)).absorb_max low
    (show amp * loss < 1 by trop) ?_ ?_
  · obtain ⟨A, hA⟩ := exists_cheap (ξ := ξ) s.toOpenBox r v
    obtain ⟨B, hB⟩ := exists_cheap (ξ := ξ) s.toOpenBox r v'
    exact ⟨max A B, (price_test r a).mono hA (le_max_left _ _),
      (price_test r q).mono hB (le_max_right _ _)⟩
  rintro X hi ⟨ca, cq⟩
  have hx := low.trans hi.le
  let pay := max d (loss * X)
  have pos : 0 ≤ pay := le_max_of_le_left hd
  have freq : 0 < max floor ‖ξ‖ :=
    (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr s.nz)).trans_le fit.2
  have sample_bounds : ∀ m ∈ D, ∀ x ∈ U, ∀ φ, Window φ →
      Sound.Soft g (w m) (sample ξ L φ m x a) (amp * pay) ∧
      Sound.Soft g (w m) (sample ξ L φ m x q) (amp * pay) := by
    intro m hm x xin φ h
    have mi := r.recover.int hm
    apply r.stable m hm x xin ξ freq
      (v.signal s xin h mi) (v'.signal s xin h mi)
      pay pos (equation s r v hx ca res xin h hm)
    intro t ht
    have wt := (r.pos hm ht).le
    apply test_constraints s fit v v' c ht mi (mul_nonneg hx wt)
      (fun i => ca t ht i m hm) (fun i => cq t ht i m hm) _ xin h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) wt
  rw [mul_assoc, ← mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  constructor <;> intro t ht i m hm φ h p hp
  · exact (norm_le_pi_norm _ i).trans ((sample_bounds m hm _ hp.1 φ h).1 _ ht p.2)
  · exact (norm_le_pi_norm _ i).trans ((sample_bounds m hm _ hp.1 φ h).2 _ ht p.2)

end

end PressureFeedback.Vertical.Tests

end

end OAI.MathematicalPhysics.NavierStokes
