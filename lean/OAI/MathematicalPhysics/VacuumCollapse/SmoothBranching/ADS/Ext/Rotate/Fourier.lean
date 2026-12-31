module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Matching clock profiles via their modes

For liftable periodic profiles, matching as functions of the clock
reduces to comparing modes. We can apply this pointwise in spacetime
or phase space.

`Map.freq` gives the mode correspondence. For example, a clock flip
*and* conjugation give two sign reversals, so no frequency change.

At the end we deduce a criterion (`OpsMatch.of_horn`) for the
case of calibrated axis plans. We ask for a matching of single-mode
kernels only where the output mode can have support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc

variable [Zoom] {i : Type}

namespace Map

variable (φ : Map) (flip : Bool)

/-- Mode on the second side corresponding to mode `k` on the
first side. -/
@[expose]
def freq (k : Clock i) := bif xor φ.star flip then -k else k

@[simp] theorem freq_zero : φ.freq flip (0 : Clock i) = 0 := by simp [freq]

theorem freq_neg (k : Clock i) : φ.freq flip (-k) = -φ.freq flip k := by
  unfold freq
  cases xor φ.star flip <;> rfl

@[simp] theorem freq_freq (k : Clock i) : φ.freq flip (φ.freq flip k) = k := by
  unfold freq
  cases xor φ.star flip <;> simp

@[simp] theorem freq_eq_zero {k : Clock i} : φ.freq flip k = 0 ↔ k = 0 := by
  unfold freq
  cases xor φ.star flip <;> simp

variable [Finite i] {k : Clock i}

theorem cartInt_freq_of (hk : CartInt k) : CartInt (φ.freq flip k) := by
  unfold freq
  cases xor φ.star flip
  · exact hk
  · exact hk.neg

@[simp] theorem cartInt_freq : CartInt (φ.freq flip k) ↔ CartInt k :=
  ⟨fun hk => by simpa using φ.cartInt_freq_of flip hk, cartInt_freq_of φ flip⟩

variable {flip}

theorem wave_freq {θ θ' : Clock i} (hk : CartInt k) (ht : Mirror flip θ θ') :
    waveZ (φ.freq flip k) θ' = φ.scalar (waveZ k θ) := by
  rw [freq, scalar_apply]
  cases flip
  · rw [mirror_false.mp ht]
    cases φ.star <;> simp
  have hp : waveZ k θ' = waveZ (-k) θ := by
    have h1 : waveZ k (-θ) = waveZ (-k) θ := by rw [waveZ_neg_right, waveZ_neg_left]
    rcases mirror_true.mp ht with rfl | rfl
    · exact h1
    · rw [sub_eq_add_neg, add_comm, periodicZ_waveZ hk (-θ) 1 .one, h1]
  cases φ.star
  · simpa using congrArg (starRingEnd KC) hp
  · simpa using hp

end Map

variable [Finite i] {φ : Map} {flip : Bool}

section

variable [IntegrationTheory]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [SMul ℂ S] [RepsSMul KC ℂ B S]
  (L : B →ₗ[K] B) (hL : ∀ z : KC, ∀ b, L (z • b) = φ.scalar z • L b)
  {f g : Clock i → B}

include hL

theorem coeff_match (hf : Lifts f)
    (h : ∀ ⦃θ θ'⦄, Mirror flip θ θ' → g θ' = L (f θ))
    {k} (hk : CartInt k) :
    fourierCoeffZ g (φ.freq flip k) = L (fourierCoeffZ f k) := by
  rw [fourierCoeffZ_apply, fourierCoeffZ_apply, ← Map.freq_neg]
  refine unitZ_match (flip := flip) L ?_ ?_
  · exact (LiftsOn.id.linear (pairZLinear (-k))).wave.smul hf
  · intro θ θ' ht
    rw [hL, h ht, φ.wave_freq hk.neg ht]

theorem match_of_coeff [ClockTheory] [IsScalarTower K KC B]
    (pf : PeriodicZ f) (hf : Lifts f)
    (pg : PeriodicZ g) (hg : Lifts g)
    (h : ∀ k, CartInt k → fourierCoeffZ g (φ.freq flip k) = L (fourierCoeffZ f k)) :
    ∀ ⦃θ θ'⦄, Mirror flip θ θ' → g θ' = L (f θ) := by
  let t (θ' : Clock i) := bif flip then -θ' else θ'
  let q (θ' : Clock i) := L (f (t θ'))
  have ht : Lifts t := by
    unfold t
    cases flip
    · exact LiftsOn.id
    · exact LiftsOn.id.neg
  have ta (x y) : t (x + y) = t x + t y := by
    unfold t; cases flip <;> simp [add_comm]
  have ti {x} (hx : CartInt x) : CartInt (t x) := by
    unfold t; cases flip
    · exact hx
    · exact hx.neg
  have pq : PeriodicZ q := by
    intro x y hy; unfold q; rw [ta, pf _ _ (ti hy)]
  have hq : Lifts q := (ht.post hf).linear L
  have eq : ∀ ⦃θ θ'⦄, Mirror flip θ θ' → q θ' = L (f θ) := by
    intro θ θ' ht
    apply congrArg L
    unfold t
    cases flip
    · exact congrArg f (mirror_false.mp ht)
    · change f (-θ') = _
      rcases mirror_true.mp ht with rfl | rfl
      · rw [neg_neg]
      · rw [neg_sub, sub_eq_add_neg]; exact pf θ (-1) (CartInt.one.neg)
  have ep : (fun z : Clock i × K => g z.1) = (fun z => q z.1) := by
    refine Clock.ext_mode (LiftsOn.id.fst.post hg) (fun _ => pg)
      (LiftsOn.id.fst.post hq) (fun _ => pq) fun k hk => ?_
    funext x
    have hk' := φ.cartInt_freq_of flip hk
    change fourierCoeffZ g k = fourierCoeffZ q k
    rw [← φ.freq_freq flip k, h _ hk', coeff_match L hL hf eq hk']
  have e : g = q := funext fun θ => congrFun ep (θ, 0)
  rw [e]
  exact eq

end

variable [IntegrationTheory] {k : Clock i}

namespace ProfileMatch

variable {U : Set K4} {f f' : MP i}

theorem mode (h : ProfileMatch φ U (Mirror flip) f f')
    (hf : ∀ x ∈ U, Lifts (fun θ => f (θ, x))) (hk : CartInt k) :
    FieldMatch φ U (Clock.mode f k) (Clock.mode f' (φ.freq flip k)) := by
  intro x hx
  exact coeff_match φ.mat.toLinearMap φ.mat_smul (hf x hx) (fun _ _ ht => h ht hx) hk

theorem of_mode [ClockTheory]
    (pf : ∀ x ∈ U, PeriodicZ (fun θ => f (θ, x)))
    (hf : ∀ x ∈ U, Lifts (fun θ => f (θ, x)))
    (pf' : ∀ x ∈ U, PeriodicZ (fun θ => f' (θ, φ.iso.pos x)))
    (hf' : ∀ x ∈ U, Lifts (fun θ => f' (θ, φ.iso.pos x)))
    (h : ∀ k, CartInt k → FieldMatch φ U (Clock.mode f k) (Clock.mode f' (φ.freq flip k))) :
    ProfileMatch φ U (Mirror flip) f f' := by
  intro θ θ' ht x hx
  exact match_of_coeff φ.mat.toLinearMap φ.mat_smul (pf x hx) (hf x hx) (pf' x hx) (hf' x hx)
    (fun k hk => h k hk hx) ht

end ProfileMatch

namespace WaveMatch

variable {Y : Avg.Port} {c : K} {d : ℕ} {f f' : OP i}

omit [IntegrationTheory] in
private theorem semilin (φ : Map) (r : K) (z b : KC) :
    (r • φ.scalar.toLinearMap) (z • b) = φ.scalar z • (r • φ.scalar.toLinearMap) b := by
  simp only [smul_eq_mul, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_mul,
    mul_smul_comm]

theorem mode (h : WaveMatch φ Y c (Mirror flip) d f f')
    (hf : ∀ x ∈ Y, Lifts (fun θ => f (θ, x))) (hk : CartInt k) :
    PhaseMatch φ Y c d (Clock.mode f k) (Clock.mode f' (φ.freq flip k)) := by
  intro x hx
  exact coeff_match _ (semilin φ (c ^ d)) (hf x hx) (fun _ _ ht => h ht hx) hk

theorem of_mode [ClockTheory]
    (pf : ∀ x ∈ Y, PeriodicZ (fun θ => f (θ, x)))
    (hf : ∀ x ∈ Y, Lifts (fun θ => f (θ, x)))
    (pf' : ∀ x ∈ Y, PeriodicZ (fun θ => f' (θ, φ.lift c x)))
    (hf' : ∀ x ∈ Y, Lifts (fun θ => f' (θ, φ.lift c x)))
    (h : ∀ k, CartInt k →
      PhaseMatch φ Y c d (Clock.mode f k) (Clock.mode f' (φ.freq flip k))) :
    WaveMatch φ Y c (Mirror flip) d f f' := by
  intro θ θ' ht x hx
  exact match_of_coeff _ (semilin φ (c ^ d)) (pf x hx) (hf x hx) (pf' x hx) (hf' x hx)
    (fun k hk => h k hk hx) ht

end WaveMatch

/-! ## Calibrated horns -/

open Axis

/-- Conditions on a mode input. -/
structure InBand (m : Plan i) (k : Clock i) (y : MF) : Prop where
  lifts : Lifts y
  face : m.OnFace k y
  zero : k ∉ m.range → y = 0

/-- Kernel criterion point-by-point on possible output support.
Test only on pairs of matching mode fields in band. -/
@[expose]
def KernelMatch (φ : Map) (U : Set K4) (flip : Bool)
    (m m' : Plan i) (u u' : Kernel i) : Prop :=
  ∀ (k : Clock i), CartInt k →
    ∀ ⦃y y'⦄, InBand m k y → InBand m' (φ.freq flip k) y' →
      FieldMatch φ U y y' →
      ∀ x ∈ U, (k ∈ m.here x ∨ φ.freq flip k ∈ m'.here (φ.iso.pos x)) →
        u' (φ.freq flip k) y' (φ.iso.pos x) = φ.mat (u k y x)

variable [ClockTheory] {U : Set K4} {m m' : Plan i} {f f' : MP i}

omit [IntegrationTheory] in
theorem inBand_mode (h : m.Basic f) (hk : CartInt k) : InBand m k (Clock.mode f k) where
  lifts := ClockTheory.lifts_mode h.lifts k
  face := by
    by_cases hk' : k ∈ m.range
    · exact h.face k ⟨hk, hk'⟩
    rw [h.spectrum k hk hk']
    exact Plan.OnFace.zero
  zero := h.spectrum k hk

theorem ProfileMatch.of_here (hf : m.Basic f) (hf' : m'.Basic f')
    (h : ∀ k, CartInt k → ∀ x ∈ U,
      (k ∈ m.here x ∨ φ.freq flip k ∈ m'.here (φ.iso.pos x)) →
        Clock.mode f' (φ.freq flip k) (φ.iso.pos x) = φ.mat (Clock.mode f k x)) :
    ProfileMatch φ U (Mirror flip) f f' := by
  refine .of_mode (fun _ _ => hf.periodic _) (fun x _ => ?_)
    (fun _ _ => hf'.periodic _) (fun x _ => ?_) ?_
  · exact (LiftsOn.id.pair (.const x)).post hf.lifts
  · exact (LiftsOn.id.pair (.const _)).post hf'.lifts
  · intro k hk x hx
    by_cases hx' : k ∈ m.here x
    · exact h _ hk x hx (.inl hx')
    by_cases hx'' : φ.freq flip k ∈ m'.here (φ.iso.pos x)
    · exact h _ hk x hx (.inr hx'')
    rw [hf.away hk hx', map_zero, hf'.away (φ.cartInt_freq_of flip hk) hx'']

variable [Axis.Theory]

theorem KernelMatch.play {u u' : Kernel i} (h : KernelMatch φ U flip m m' u u')
    (b : Clock.Bounded m.range) (s : m.Safe u)
    (b' : Clock.Bounded m'.range) (s' : m'.Safe u')
    (hf : m.Basic f) (hf' : m'.Basic f')
    (g : ProfileMatch φ U (Mirror flip) f f')
    (ho : m.Basic (u.play f)) (ho' : m'.Basic (u'.play f')) :
    ProfileMatch φ U (Mirror flip) (u.play f) (u'.play f') := by
  refine .of_here ho ho' fun k hk => ?_
  have hk' := φ.cartInt_freq_of flip hk
  rw [Axis.Theory.mode_play b s hf hk, Axis.Theory.mode_play b' s' hf' hk']
  exact h k hk (inBand_mode hf hk) (inBand_mode hf' hk')
    (g.mode (fun x _ => (LiftsOn.id.pair (.const x)).post hf.lifts) hk)

/-- Vac operator matches reduce to comparing kernels on possible support. -/
theorem OpsMatch.of_horn {h h' : Horn i} (c : m.Calibrated h) (c' : m'.Calibrated h')
    (hc : KernelMatch φ U flip m m' h.C h'.C)
    (ht : KernelMatch φ U flip m m' h.T h'.T) :
    OpsMatch φ U (Mirror flip) m.zone m'.zone h.ops h'.ops where
  C hf hf' g :=
    let a := Plan.basic_of_sane hf
    let a' := Plan.basic_of_sane hf'
    hc.play c.bounded c.C_safe c'.bounded c'.C_safe a a' g
      (c.C_response a).1 (c'.C_response a').1
  T hf hf' g :=
    ht.play c.bounded c.T_safe c'.bounded c'.T_safe hf hf' g
      (c.T_response hf).1 (c'.T_response hf').1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate
