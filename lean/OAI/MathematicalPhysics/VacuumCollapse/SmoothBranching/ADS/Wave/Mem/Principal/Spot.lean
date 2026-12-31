module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalFogCap

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Two-path accounting: finite and wave outputs

At a spot we compare two inputs, possibly along paths with independent
rotations of the angular coordinate. We track size and difference through
the algebra of scalar/mode expressions used in solving and testing the
leading system. Ordinary uses include sup norm estimates, angular
regularity, and Lipschitz constants; also sharp Fog estimates on changes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open scoped ComplexConjugate
open scoped OClear ZoomCalc.KGrow

variable [Zoom] {X : Type}

structure Spot (X : Type) where
  b : Budget
  hb : haze ≤ b
  [wispy : Wispy b]
  n : ℕ
  cost : K
  small : cost ≲ₖ[b] 1
  see : Bool → K → X
  tilt : Bool → K → K

attribute [instance] Spot.wispy

def Spot.view {A : Type} (s : Spot X) (f : X → K → A) (ψ : K) (i : Bool) (t : K) : A :=
  f (s.see i t) (ψ + s.tilt i t)

section Scalar

variable {A R S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

structure Streak (s : Spot X) (M : K) (z : Bool → K → A) : Prop where
  fog (i) : Fog s.b s.n M (z i)
  diff : Fog s.b s.n (s.cost*M) (fun t => z true t - z false t)

structure Gem [Reps X R] [Reps A S] (s : Spot X) (M : K) (f : X → K → A) : Prop where
  per (x) : PeriodicAngle (f x)
  lifts : Lifts (Function.uncurry f)
  streak (ψ) : Streak s M (s.view f ψ)

abbrev Token [Reps X R] [Reps A S] (s : Spot X) (M : K) (u : X → A) :=
  Gem s M (fun x _ => u x)

variable {s : Spot X} {M N : K}

/-! ## Twins -/
namespace Streak

variable {z w : Bool → K → A}

theorem mono (h : Streak s M z) (le : M ≲ₖ[s.b] N) : Streak s N z :=
  ⟨fun i => (h.fog i).mono le, h.diff.mono (.mul .rfl le)⟩

theorem congr (h : Streak s M z) (e : ∀ i, Set.EqOn (z i) (w i) delta) :
    Streak s M w :=
  ⟨fun i => (h.fog i).congr (e i), h.diff.congr fun _ ht => by dsimp only; rw [e _ ht,e _ ht]⟩

variable [GenericTheory]

theorem const {a : A} (ha : Cart.size a ≲ₖ[s.b] M) : Streak s M (fun _ _ => a) :=
  ⟨fun _ => .const ha, by simp only [sub_self]; exact .zero⟩

theorem constK {a : K} (ha : a ≲ₖ[s.b] M) : Streak s M (fun _ _ => a) :=
  ⟨fun _ => .constK ha, by simp only [sub_self]; exact .zero⟩

theorem zero : Streak s M (fun _ _ => (0:A)) :=
  ⟨fun _ => .zero, by simp only [sub_self]; exact .zero⟩

variable [ArcTheory]

theorem neg (h : Streak s M z) : Streak s M (fun i t => - z i t) :=
  ⟨fun i => (h.fog i).neg, h.diff.neg.congr fun _ _ => by simp [sub_eq_add_neg, add_comm]⟩

theorem add (h : Streak s M z) (g : Streak s M w) :
    Streak s M (fun i t => z i t + w i t) :=
  ⟨fun i => (h.fog i).add (g.fog i), (h.diff.add g.diff).congr fun _ _ =>
    (add_sub_add_comm ..).symm⟩

theorem sub (h : Streak s M z) (g : Streak s M w) :
    Streak s M (fun i t => z i t - w i t) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem smul {z : Bool → K → K} (h : Streak s M z) (g : Streak s N w) :
    Streak s (M*N) (fun i t => z i t • w i t) where
  fog i := (h.fog i).smul (g.fog i)
  diff := by
    have u := h.diff.smul (g.fog true)
    have v := (h.fog false).smul g.diff
    rw [mul_assoc] at u
    rw [mul_left_comm] at v
    exact (u.add v).congr fun t _ => by
      simp only [sub_smul, smul_sub, sub_add_sub_cancel]

theorem mul {z w : Bool → K → K} (h : Streak s M z) (g : Streak s N w) :
    Streak s (M*N) (fun i t => z i t * w i t) :=
  h.smul g

end Streak

/-! ## Scalar arithmetic -/

variable [Reps X R] [Reps A S]

namespace Gem

variable {f g : X → K → A}

theorem mono (h : Gem s M f) (le : M ≲ₖ[s.b] N) : Gem s N f :=
  ⟨h.per,h.lifts,fun ψ => (h.streak ψ).mono le⟩

theorem congr (h : Gem s M f) (eq : ∀ x ψ, f x ψ = g x ψ) : Gem s M g := by
  rwa [← show f = g by ext x ψ; exact eq x ψ]

theorem left (h : Gem s M f) (x : X) : Lifts (f x) :=
  h.lifts.comp (.pair (.const x) .id) (Set.mapsTo_univ ..)

theorem right (h : Gem s M f) (ψ : K) : Lifts (f · ψ) :=
  h.lifts.comp (.pair .id (.const ψ)) (Set.mapsTo_univ ..)

theorem fog (h : Gem s M f) (ψ i) : Fog s.b s.n M (s.view f ψ i) :=
  (h.streak ψ).fog i

theorem token {f : X → A} (l : Lifts f) (p : Streak s M (fun i t => f (s.see i t))) :
    Token s M f :=
  ⟨fun _ => .const _, l.comp (.fst .id) (Set.mapsTo_univ ..),fun _ => p⟩

theorem tl {f : X → A} (h : Token s M f) : Lifts f := h.right 0

theorem ts {f : X → A} (h : Token s M f) : Streak s M (fun i t => f (s.see i t)) :=
  h.streak 0

theorem bound (h : Gem s M f) (i) {t} (ht : t ∈ delta) (ψ) :
    Cart.size (f (s.see i t) ψ) ≲ₖ[s.b] M := by
  simpa only [Spot.view,sub_add_cancel] using (h.fog (ψ - s.tilt i t) i).bound ht

variable [GenericTheory]

theorem val {f : X → K → K} (h : Gem s M f) (i) {t} (ht : t ∈ delta) (ψ) :
    f (s.see i t) ψ ≲ₖ[s.b] M := by
  simpa only [Spot.view,sub_add_cancel] using (h.fog (ψ - s.tilt i t) i).val ht

theorem const {a : A} (ha : Cart.size a ≲ₖ[s.b] M) : Gem s M (fun _ _ => a) :=
  token (.const a) (.const ha)

theorem constK {a : K} (ha : a ≲ₖ[s.b] M) : Gem s M (fun _ _ => a) :=
  token (.const a) (.constK ha)

theorem zero : Gem s M (fun _ _ => (0:A)) := token (.const _) .zero

theorem one : Gem s 1 (fun _ _ => (1:K)) := constK .rfl

theorem two : Gem s 1 (fun _ _ => (2:K)) := constK (by kgrow [])

variable [ArcTheory]

section

variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem neg (h : Gem s M f) : Gem s M (fun x ψ => - f x ψ) :=
  ⟨fun x => (h.per x).neg,h.lifts.neg,fun ψ => (h.streak ψ).neg⟩

theorem add (h : Gem s M f) (g' : Gem s M g) : Gem s M (fun x ψ => f x ψ + g x ψ) :=
  ⟨fun x => (h.per x).add (g'.per x),h.lifts.add g'.lifts,
    fun ψ => (h.streak ψ).add (g'.streak ψ)⟩

theorem sub (h : Gem s M f) (g' : Gem s M g) : Gem s M (fun x ψ => f x ψ - g x ψ) := by
  simp only [sub_eq_add_neg]
  exact h.add g'.neg

theorem sum {ι : Type*} {v : Finset ι} {f : ι → X → K → A}
    (h : ∀ j ∈ v, Gem s M (f j)) : Gem s M (fun x ψ => ∑ j ∈ v, f j x ψ) := by
  classical
  induction v using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j v hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem smul {f : X → K → K} (h : Gem s M f) (g' : Gem s N g) :
    Gem s (M*N) (fun x ψ => f x ψ • g x ψ) :=
  ⟨fun x => (h.per x).smul (g'.per x),h.lifts.smul g'.lifts,
    fun ψ => (h.streak ψ).smul (g'.streak ψ)⟩

end

variable {f g : X → K → K}

theorem mul (h : Gem s M f) (g' : Gem s N g) :
    Gem s (M*N) (fun x ψ => f x ψ * g x ψ) := h.smul g'

theorem mulL (h : Gem s 1 f) (g' : Gem s N g) :
    Gem s N (fun x ψ => f x ψ * g x ψ) := by simpa only [one_mul] using h.mul g'

theorem mulR (h : Gem s M f) (g' : Gem s 1 g) :
    Gem s M (fun x ψ => f x ψ * g x ψ) := by simpa only [mul_one] using h.mul g'

theorem pow (h : Gem s M f) (k : ℕ) : Gem s (M^k) (fun x ψ => (f x ψ)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one
  | succ _ ih => simp only [pow_succ]; exact ih.mul h

theorem half (h : Gem s M f) : Gem s M (fun x ψ => f x ψ / 2) := by
  simp only [div_eq_mul_inv]
  exact h.mulR (constK (by kgrow []))

end Gem

/-! ## Rational functions -/

structure Rich (s : Spot X) (M : K) (f : X → K → K) : Prop extends Gem s M f where
  nz (x ψ) : f x ψ ≠ 0
  cover (i ψ) : M ≲ₖ[s.b] f (s.see i 0) ψ

abbrev Coin (s : Spot X) (M : K) (a : X → K) := Rich s M (fun x _ => a x)

namespace Rich

variable {f g : X → K → K}

theorem mono (h : Rich s M f) (le : M ≐ₖ[s.b] N) : Rich s N f :=
  ⟨h.toGem.mono le.1,h.nz,fun i ψ => le.2.trans (h.cover i ψ)⟩

theorem congr (h : Rich s M f) (eq : ∀ x ψ, f x ψ = g x ψ) : Rich s M g := by
  rwa [← show f = g by funext x ψ; exact eq x ψ]

theorem low (h : Rich s M f) (ψ i) : M ≲ₖ[s.b] s.view f ψ i 0 := h.cover i _

variable [GenericTheory]

theorem const {a : K} (ha : a ≠ 0) : Rich s a (fun _ _ => a) :=
  ⟨Gem.constK .rfl, fun _ _ => ha, fun _ _ => .rfl⟩

theorem one : Rich s 1 (fun _ _ => (1:K)) := const one_ne_zero

theorem ne (h : Rich s M f) : M ≠ 0 := by
  intro e; subst M; exact h.nz _ _ ((h.fog 0 true).eq_zero zero_mem_delta)

variable [ArcTheory]

theorem val' (h : Rich s M f) (i) {t} (ht : t ∈ delta) (ψ) :
    f (s.see i t) ψ ≐ₖ[s.b] M := by
  simpa only [Spot.view,sub_add_cancel] using
    (h.fog (ψ - s.tilt i t) i).same (h.low ..) ht

theorem mul (h : Rich s M f) (g' : Rich s N g) :
    Rich s (M*N) (fun x ψ => f x ψ * g x ψ) :=
  ⟨h.toGem.mul g'.toGem, fun _ _ => mul_ne_zero (h.nz _ _) (g'.nz _ _),
    fun _ _ => (h.cover ..).mul (g'.cover ..)⟩

theorem inv (h : Rich s M f) : Rich s M⁻¹ (fun x ψ => (f x ψ)⁻¹) where
  per x ψ _ hk := congrArg _ (h.per x ψ hk)
  lifts := h.lifts.inv (fun _ _ => h.nz _ _)
  nz _ _ := inv_ne_zero (h.nz _ _)
  cover i ψ := (h.val' i zero_mem_delta ψ).inv.2
  streak ψ := by
    have l i := (h.fog ψ i).inv (h.low ..)
    refine ⟨l, ?_⟩
    have w := ((h.streak ψ).diff.neg.mul (l true)).mul (l false)
    rw [mul_assoc s.cost,mul_inv_cancel₀ h.ne,mul_one] at w
    refine w.congr fun t _ => ?_
    dsimp only [Spot.view]
    rw [neg_sub,inv_sub_inv' (h.nz _ _) (h.nz _ _), mul_comm (_ - _)]

theorem pow (h : Rich s M f) (k : ℕ) : Rich s (M^k) (fun x ψ => (f x ψ)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one
  | succ _ ih => simp only [pow_succ]; exact ih.mul h

theorem div (h : Rich s M f) (g' : Rich s N g) :
    Rich s (M/N) (fun x ψ => f x ψ / g x ψ) := by
  simp only [div_eq_mul_inv]; exact h.mul g'.inv

end Rich

variable [GenericTheory] [ArcTheory]

theorem Gem.div {f g : X → K → K} (h : Gem s M f) (g' : Rich s N g) :
    Gem s (M/N) (fun x ψ => f x ψ / g x ψ) := by
  simp only [div_eq_mul_inv]; exact h.mul g'.inv.toGem

section
variable [ElemTheory]

theorem Rich.root {f : X → K → K} (h : Rich s (N^2) f) (pos : ∀ x ψ, 0 < f x ψ) :
    Rich s N (fun x ψ => (f x ψ).sqrt) := by
  have p x ψ := K.sqrt_pos.mpr (pos x ψ)
  have same i ψ : (f (s.see i 0) ψ).sqrt ≐ₖ[s.b] N := by
    kgrow [h.val' i zero_mem_delta ψ, K.sq_sqrt (pos (s.see i 0) ψ).le]
  refine ⟨⟨?_, h.lifts.sqrt, ?_⟩, fun x ψ => (p x ψ).ne', fun i ψ => (same i ψ).2⟩
  · exact fun x ψ _ hk => congrArg _ (h.per x ψ hk)
  intro ψ
  let z := s.view f ψ
  have r i : Fog s.b s.n N (fun t => (z i t).sqrt) :=
    ((h.fog ψ i).sqrt (h.low ..) (pos ..)).mono (same i _).1
  refine ⟨r, ?_⟩
  have base : N ≲ₖ[s.b] (z true 0).sqrt + (z false 0).sqrt :=
    (same true _).2.trans (.of_le (p ..).le (le_add_of_nonneg_right (p ..).le))
  have d := (h.streak ψ).diff.div ((r true).add (r false)) base
  rw [sq, mul_div_assoc,mul_self_div_self] at d
  refine d.congr fun t _ => ?_
  dsimp only
  exact (div_eq_iff (add_pos (p ..) (p ..)).ne').mpr (by
    dsimp only [Spot.view]
    rw [mul_comm, ← sq_sub_sq, K.sq_sqrt (pos ..).le, K.sq_sqrt (pos ..).le])

end

/-! ## Complex -/
namespace Streak

omit [Reps X R]

theorem re {z : Bool → K → KC} (h : Streak s M z) :
    Streak s M (fun i t => KC.re (z i t)) :=
  ⟨fun i => (h.fog i).re,h.diff.re.congr fun _ _ => by simp⟩

theorem im {z : Bool → K → KC} (h : Streak s M z) :
    Streak s M (fun i t => KC.im (z i t)) :=
  ⟨fun i => (h.fog i).im,h.diff.im.congr fun _ _ => by simp⟩

theorem ofK {z : Bool → K → K} (h : Streak s M z) :
    Streak s M (fun i t => KC.ofK (z i t)) :=
  ⟨fun i => (h.fog i).ofK,h.diff.ofK.congr fun _ _ => by simp⟩

theorem «conj» {z : Bool → K → KC} (h : Streak s M z) :
    Streak s M (fun i t => conj (z i t)) :=
  ⟨fun i => (h.fog i).«conj»,h.diff.«conj».congr fun _ _ => by simp⟩

theorem cmul {z w : Bool → K → KC} (h : Streak s M z) (g : Streak s N w) :
    Streak s (M*N) (fun i t => z i t * w i t) where
  fog i := (h.fog i).cmul (g.fog i)
  diff := by
    have u := h.diff.cmul (g.fog true)
    have v := (h.fog false).cmul g.diff
    rw [mul_assoc] at u
    rw [mul_left_comm] at v
    exact (u.add v).congr fun t _ => by
      simp only [sub_mul, mul_sub, sub_add_sub_cancel]

end Streak

namespace Gem

theorem re {f : X → K → KC} (h : Gem s M f) :
    Gem s M (fun x ψ => KC.re (f x ψ)) :=
  ⟨fun x ψ _ hk => congrArg _ (h.per x ψ hk), h.lifts.re, fun ψ => (h.streak ψ).re⟩

theorem im {f : X → K → KC} (h : Gem s M f) :
    Gem s M (fun x ψ => KC.im (f x ψ)) :=
  ⟨fun x ψ _ hk => congrArg _ (h.per x ψ hk), h.lifts.im, fun ψ => (h.streak ψ).im⟩

theorem ofK {f : X → K → K} (h : Gem s M f) :
    Gem s M (fun x ψ => KC.ofK (f x ψ)) :=
  ⟨fun x ψ _ hk => congrArg _ (h.per x ψ hk), h.lifts.ofK, fun ψ => (h.streak ψ).ofK⟩

theorem «conj» {f : X → K → KC} (h : Gem s M f) :
    Gem s M (fun x ψ => conj (f x ψ)) :=
  ⟨fun x ψ _ hk => congrArg _ (h.per x ψ hk), h.lifts.«conj», fun ψ => (h.streak ψ).«conj»⟩

theorem cmul {f g : X → K → KC} (h : Gem s M f) (g' : Gem s N g) :
    Gem s (M*N) (fun x ψ => f x ψ * g x ψ) :=
  ⟨fun x => (h.per x).mul (g'.per x), h.lifts.mul g'.lifts,
    fun ψ => (h.streak ψ).cmul (g'.streak ψ)⟩

end Gem

/-! ## Averaging -/

section
variable [AddCommGroup S] [Module ℝ S] [RepsCart A S] [IntegrationTheory]

omit [Reps X R] in
theorem Streak.avg {f : Bool → K → K → A}
    (h : ∀ ψ, Streak s M (fun i t => f i t ψ))
    (l : ∀ i t, t ∈ delta → Lifts (f i t)) :
    Streak s M (fun i t => integralZ circleZ (f i t)) where
  fog i := by
    simpa only [circleZ_mass, one_mul] using
      fog_integralZ (μ := circleZ) (fun ψ _ => (h ψ).fog i)
        (fun t ht => (l i t ht).restrict _)
  diff := by
    simpa only [circleZ_mass, one_mul, integralZ_sub] using
      fog_integralZ (μ := circleZ) (fun ψ _ => (h ψ).diff)
        (fun t ht => ((l _ t ht).sub (l _ t ht)).restrict _)

theorem Gem.avg {f : X → K → K → A}
    (h : ∀ t, Gem s M (fun x ψ => f x ψ t))
    (l : Lifts (fun p : (X × K) × K => f p.1.1 p.1.2 p.2)) :
    Gem s M (fun x ψ => integralZ circleZ (f x ψ)) where
  per x ψ _ hk := integralZ_congr fun t _ => (h t).per x ψ hk
  lifts := .integralZ_finite (l.restrict _)
  streak ψ := Streak.avg (fun t => (h t).streak ψ)
    (fun _ _ _ => l.comp (.pair (.const (_, _)) .id) (Set.mapsTo_univ ..))

theorem Gem.mean {f : X → K → A} (h : Gem s M f) :
    Token s M (fun x => integralZ circleZ (f x)) :=
  Gem.token (.integralZ_finite (h.lifts.restrict _)) <|
    (Streak.avg h.streak
      (fun _ _ _ => (h.left _).comp (.add .id (.const _)) (Set.mapsTo_univ ..))).congr
      fun _ _ _ => circleZ_translate _ (h.per _) (h.left _)

end

/-! ## Classical kernels

An elementary estimate on the regularizing parametrization:
$(1-\cos v)^2/2 ≤ \cos(\sin v)-\cos v$ by the cosine quadratic bound.
-/

section

omit [Zoom] [GenericTheory] [ArcTheory]

open Real in
private theorem mild {x : ℝ} (hx : 0 ≤ x) (hi : x ≤ 2) : x*(log x)^2 ≤ 2 := by
  rcases hx.eq_or_lt with rfl|h
  · norm_num
  rcases le_total 0 (log x) with p|n
  · have l := (log_le_sub_one_of_pos h).trans (show x - 1 ≤ 1 by linarith)
    simpa only [one_pow,mul_one] using
      mul_le_mul hi (pow_le_pow_left₀ p l 2) (sq_nonneg _) zero_le_two
  · have e := quadratic_le_exp_of_nonneg (neg_nonneg.mpr n)
    rw [exp_neg, exp_log h, neg_sq] at e
    rw [mul_comm, ← le_div_iff₀ h,div_eq_mul_inv]
    linarith

open Real in
private theorem mild_sin (v : ℝ) :
    ((1-cos v)*log |2*sin ((v-sin v)/2)|)^2 ≤ 4 := by
  let y := 2*sin ((v-sin v)/2)
  have hy : |y| ≤ 2 := by
    unfold y
    rw [abs_mul,abs_of_pos zero_lt_two]
    exact mul_le_of_le_one_right zero_le_two (abs_sin_le_one _)
  have eq : cos (sin v) - cos v = sin ((v+sin v)/2)*y := by
    unfold y
    rw [← neg_sub, Real.cos_sub_cos]
    ring
  have d : cos (sin v) - cos v ≤ |y| := by
    rw [eq]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  have g : (1-cos v)^2 ≤ 2*|y| := by
    linarith only [d, sin_sq_add_cos_sq v,
      one_sub_sq_div_two_le_cos (x := sin v)]
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right g (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mild (abs_nonneg _) hy) zero_le_two).trans (by norm_num)

end

omit [GenericTheory] [ArcTheory] in
theorem clog_weight (v : K) {b : Budget} : clogWeight v ≲ₖ[b] 1 := by
  have h : (clogWeight v)^2 ≤ 4 := by
    unfold clogWeight
    by_cases e : |2*K.sin ((v-K.sin v)/2)| = 0
    · rw [e]; norm_num
    have r := Reads.rep v
    have t := Reads.ofNat (A := K) 2
    exact (((Reads.one.sub r.cos).mul ((t.mul ((r.sub r.sin).div t
      two_ne_zero).sin).abs.log e)).pow 2).le (.ofNat 4) (.of_forall (mild_sin _))
  kgrow [KBound.of_le (b := b) (sq_nonneg _) h]

omit [GenericTheory] [ArcTheory] in
theorem hit_bound (v : K) {b : Budget} : 1-K.cos v ≲ₖ[b] 1 :=
  .sub .rfl (.of_abs_le (by rw [abs_one]; exact K.abs_cos_le_one _))

namespace Gem

variable {f : X → K → A}

omit [GenericTheory] [ArcTheory] in
theorem shift (h : Gem s M f) (a : K) : Gem s M (fun x ψ => f x (ψ-a)) where
  per x ψ _ hk := by dsimp only; rw [add_sub_right_comm,h.per x _ hk]
  lifts := h.lifts.comp (.pair (.fst .id) (.sub (.snd .id) (.const a))) (Set.mapsTo_univ ..)
  streak ψ := (h.streak (ψ-a)).congr fun _ _ _ => by
    simp only [Spot.view,add_sub_right_comm ψ]

variable [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem scale_unit (h : Gem s M f) {a : K} (ha : a ≲ₖ[s.b] 1) :
    Gem s M (fun x ψ => a • f x ψ) := by
  simpa only [one_mul] using (constK ha).smul h

variable [IntegrationTheory]

theorem hit (h : Gem s M f) : Gem s M (fun x => hit (f x)) :=
  avg (fun t => (h.shift t).scale_unit (hit_bound _))
    (.smul (by oclear) (h.lifts.comp (
        .pair (.fst (.fst .id)) (.sub (.snd (.fst .id)) (by oclear))) (Set.mapsTo_univ ..)))

variable [CLogTheory]

theorem hitLog (h : Gem s M f) (a : K) : Gem s M (fun x => hitLog a (f x)) :=
  avg (fun t => ((h.shift _).scale_unit (hit_bound _)).scale_unit (clog_weight t))
    (.smul (lifts_clogWeight.comp (.snd .id) (Set.mapsTo_univ ..))
      (.smul (by oclear) (h.lifts.comp (
        .pair (.fst (.fst .id)) (.sub (.snd (.fst .id)) (by oclear))) (Set.mapsTo_univ ..))))

theorem thru (h : Gem s M f) : Gem s M (fun x => thruDelay (f x)) :=
  ((h.hitLog _).sub (h.hitLog _)).sub (h.hit.scale_unit (by kgrow []))

end Gem

end Scalar

/-! ## Wave paths

For waves the rough measure is a fixed Sobolev norm, with two orders of
slack on differences to allow for operator variation in angular shift
estimates. In thin accounting this suffices, otherwise we also require
Schwartz bounds. Nominal width q is nonnegative; in fine accounting it
will generally be taken to be zero.
-/
open Pack

variable {s : Spot X} {p q : ℝ} {k : ℕ} {M N : K}

structure Track (s : Spot X) (q : ℝ) (k : ℕ) (M : K) (u : K → Orbital) : Prop where
  band {t} : t ∈ delta → Band q (u t)
  bound {t} : t ∈ delta → sob k (u t) ≲ₖ[s.b] M
  arc : Arc u
  fine : s.b ≠ thin → FogCap s.b s.n M u

structure Curl (s : Spot X) (q : ℝ) (M : K) (u : Bool → K → Orbital) : Prop where
  tr (i) : Track s q 5 M (u i)
  diff : Track s q 3 (s.cost*M) (fun t => u true t - u false t)

variable {R : Type}

structure Orb [Reps X R] (s : Spot X) (q : ℝ) (M : K) (u : X → K → Orbital) : Prop where
  per (x) : PeriodicAngle (u x)
  clear : Clear q (Function.uncurry u)
  curl (ψ) : Curl s q M (s.view u ψ)

-- Use a common set of assumptions throughout the wave calculus.

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory]
set_option linter.unusedSectionVars false

theorem complex_size {b : Budget} (x : KC) : Cart.size x ≐ₖ[b] x.abs := by
  constructor
  · exact .of_le (Cart.size_nonneg _) (Cart.size_le_iff.mpr
      ⟨x.abs_nonneg, by rintro (_|_); exact x.abs_re_le_abs; exact x.abs_im_le_abs⟩)
  · have w := (Cart.size_le_iff.mp (le_refl (Cart.size x))).2
    have a : x.re ≲ₖ[b] Cart.size x := .of_abs_le ((w false).trans (le_abs_self _))
    have i : x.im ≲ₖ[b] Cart.size x := .of_abs_le ((w true).trans (le_abs_self _))
    have s : x.abs^2 ≲ₖ[b] (Cart.size x)^2 := by
      rw [x.sq_abs, x.normSq_apply]; exact (a.pow 2).add (i.pow 2)
    kgrow [s]

namespace Track
variable {u v : K → Orbital}

theorem mono (h : Track s q k M u) (le : M ≲ₖ[s.b] N) : Track s q k N u :=
  ⟨h.band, fun ht => (h.bound ht).trans le, h.arc, fun e => (h.fine e).mono le⟩

theorem widen (h : Track s p k M u) (le : p ≤ q) : Track s q k M u :=
  ⟨fun ht => (h.band ht).mono le le, h.bound, h.arc, h.fine⟩

theorem soft (h : Track s q k M u) {t} (ht : t ∈ delta) : SoftZ (u t) :=
  (h.band ht).softZ

theorem lower (h : Track s q k M u) {j} (le : j ≤ k) : Track s q j M u :=
  ⟨h.band, fun ht => (KBound.of_le (sob_nonneg ..)
    (sob_mono (h.soft ht) le)).trans (h.bound ht), h.arc, h.fine⟩

theorem congr (h : Track s q k M u) (e : Set.EqOn u v delta) : Track s q k M v :=
  ⟨fun ht => e ht ▸ h.band ht, fun ht => e ht ▸ h.bound ht,
    h.arc.congr e, fun a => (h.fine a).congr e⟩

theorem norm (h : Track s q k M u) {t} (ht : t ∈ delta) : knorm2 (u t) ≲ₖ[s.b] M := by
  rw [← sob_zero (h.soft ht)]
  exact (h.lower (Nat.zero_le _)).bound ht

theorem zero : Track s q k M (fun _ => 0) where
  band _ := by oclear
  bound _ := by rw [(sob_eq_zero (by oclear) _).mpr rfl]; exact .zero
  arc y := .const _
  fine _ := FogCap.zero

theorem of_fog (h : FogCap s.b s.n M u) : Track s 0 k M u :=
  ⟨fun ht => (h.cap ht).band,
    fun ht => (schwartzCap_iff_sob.mp (h.cap ht)).2 _, h.arc, fun _ => h⟩

theorem of_thin (e : s.b = thin)
    (band : ∀ t ∈ delta, Band q (u t)) (ar : Arc u)
    (est : ∀ t ∈ delta, sob k (u t) ≲ₖ[thin] M) : Track s q k M u :=
  ⟨band _, fun ht => by rw [e]; exact est _ ht, ar, fun n => (n e).elim⟩

theorem add (h : Track s q k M u) (g : Track s q k M v) :
    Track s q k M (fun t => u t + v t) where
  band ht := (h.band ht).add (g.band ht)
  bound ht := (KBound.of_le (sob_nonneg ..) (sob_add_le
    (h.soft ht) (g.soft ht) k)).trans ((h.bound ht).add (g.bound ht))
  arc y := (h.arc.apply y).add (g.arc.apply y)
  fine e := (h.fine e).add (g.fine e)

theorem csmul (h : Track s q k M u) {a : K → KC} (g : Fog s.b s.n N a) :
    Track s q k (N*M) (fun t => a t • u t) where
  band ht := by oclear [h.band ht]
  bound ht := by rw [sob_smul]; exact ((complex_size _).2.trans (g.bound ht)).mul (h.bound ht)
  arc y := g.arc.mul (h.arc.apply y)
  fine e := (h.fine e).csmul g

theorem neg (h : Track s q k M u) : Track s q k M (fun t => -u t) where
  band ht := by oclear [h.band ht]
  bound {t} ht := by
    rw [← neg_one_smul K, sob_smulK, abs_neg, abs_one, one_mul]
    exact h.bound ht
  arc y := (h.arc.apply y).neg
  fine e := (h.fine e).neg

theorem eval (h : Track s q k M u) (hk : 2 ≤ k) (y : Y) :
    Fog s.b s.n M (fun t => u t y) := by
  by_cases e : s.b = thin
  · rw [e]
    refine .of_thin (h.arc.apply y) (fun t ht => ?_)
    rw [← e]
    exact (complex_size _).1.trans ((abs_sob (h.soft ht) y).up.trans
      ((h.lower hk).bound ht))
  · exact (h.fine e).eval y

theorem ip (h : Track s p k M u) {j} (g : Track s q j N v) :
    Fog s.b s.n (M*N) (fun t => kip2 (u t) (v t)) := by
  by_cases e : s.b = thin
  · have a t (ht : t ∈ delta) := (h.band ht).integrableZ
    have b t (ht : t ∈ delta) := (g.band ht).integrableZ
    rw [e]
    refine .of_thin (arc_kip2 h.arc g.arc a b) (fun t ht => ?_)
    rw [← e]
    exact (complex_size _).1.trans ((KBound.of_le (KC.abs_nonneg _)
      ((a t ht).kip2_abs_le (b t ht))).trans ((h.norm ht).mul (g.norm ht)))
  · exact (h.fine e).pair (g.fine e)

theorem avg {f : K → K → Orbital}
    (h : ∀ x, Track s q k M (fun t => f t x))
    (l : ∀ t ∈ delta, Clear q (f t)) :
    Track s q k M (fun t => oint circleZ (f t)) := by
  have m t (ht : t ∈ delta) := (l t ht).mono (Set.subset_univ circleZ.set)
  refine ⟨fun ht => (m _ ht).band_oint, ?_, ?_, ?_⟩
  · intro t ht
    refine (KBound.of_le (sob_nonneg ..) (sob_integral_le
      (m t ht).lifts (m t ht).band k)).trans ?_
    rcases size_integralZ_le_or_zero ((m t ht).lifts_sob k) with e|⟨x,-,le⟩
    · rw [e]; exact .zero
    · rw [circleZ_mass,abs_one,one_mul,Cart.size_k,Cart.size_k] at le
      exact (KBound.of_abs_le le).trans ((h x).bound ht)
  · exact fun y => arc_integralZ_finite (fun x _ => (h x).arc.apply y)
      (fun t ht => (m t ht).eval (.const y))
  · exact fun e => FogCap.integral_circle (fun x => (h x).fine e)
      (fun t ht => by oclear (width := q) [l t ht])

end Track

section
omit [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory] [FogTrapTheory]
/-- A fee unit for rough widths. -/
def tix (q : ℝ) : K := mon (-q)

theorem tix_zero : tix 0 = 1 := by simp [tix]

theorem tix_pos (q) : 0 < tix q := mon_pos _

theorem tix_price (q) : ExactPrice (-q) (tix q) := .mon _

theorem tix_le (le : p ≤ q) : tix p ≤ tix q := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact (((tix_price q).low.mon_lt_abs (neg_lt_neg lt)).trans_eq
      (abs_of_pos (tix_pos _))).le

theorem tix_paid {b : Budget} (hq : 0 ≤ q) : 1 ≲ₖ[b] tix q :=
  .of_le zero_le_one (tix_zero ▸ tix_le hq)

end

theorem sob_fee {a : Orbital} (h : Band q a) (hq : 0 ≤ q) (j : ℕ) :
    sob j a ≲ₖ[thin] knorm2 a * tix q ^ j := by
  by_cases e : knorm2 a = 0
  · have z := (sob_eq_zero h.softZ 0).mp ((sob_zero h.softZ).trans e)
    rw [(sob_eq_zero h.softZ j).mpr z]
    exact .zero
  obtain ⟨r,hr⟩ := exists_exact e
  have w : ExactPrice (r - j*q) (knorm2 a * tix q ^ j) := by
    rw [sub_eq_add_neg, ← mul_neg]
    exact hr.mul ((tix_price q).pow j)
  exact (price_iff_kbound.mp (price_sob h hq hr.price j)).trans
    (exactPrice_iff_ksame.mp w).2

namespace Track
variable {u : K → Orbital}

theorem pay (h : Track s q k M u) (hq : 0 ≤ q) (j) :
    Track s q j (M * tix q^j) u := by
  by_cases e : s.b = thin
  · refine ⟨h.band, fun ht => ?_, h.arc, fun ne => (ne e).elim⟩
    have g := h.norm ht
    rw [e] at g ⊢
    exact (sob_fee (h.band ht) hq j).trans (g.mul .rfl)
  · refine ((of_fog (h.fine e)).widen hq).mono ?_
    kgrow [tix_paid (b := s.b) hq]

theorem pristine (h : Track s 0 k M u) : FogCap s.b s.n M u := by
  by_cases e : s.b = thin
  · rw [e]
    refine FogCap.basic h.arc (fun t ht => schwartzCap_iff_sob.mpr ⟨h.band ht, fun j => ?_⟩)
    rw [← e]
    simpa only [tix_zero,one_pow,mul_one] using (h.pay le_rfl j).bound ht
  · exact h.fine e

end Track

/-! ## Twin waves -/

namespace Curl
variable {u v : Bool → K → Orbital}

theorem mono (h : Curl s q M u) (le : M ≲ₖ[s.b] N) : Curl s q N u :=
  ⟨fun i => (h.tr i).mono le, h.diff.mono (.mul .rfl le)⟩

theorem widen (h : Curl s p M u) (le : p ≤ q) : Curl s q M u :=
  ⟨fun i => (h.tr i).widen le, h.diff.widen le⟩

theorem zero : Curl s q M (fun _ _ => 0) :=
  ⟨fun _ => .zero, by simp only [sub_self]; exact .zero⟩

theorem add (h : Curl s q M u) (g : Curl s q M v) :
    Curl s q M (fun i t => u i t + v i t) :=
  ⟨fun i => (h.tr i).add (g.tr i),
    (h.diff.add g.diff).congr fun _ _ => (add_sub_add_comm ..).symm⟩

theorem neg (h : Curl s q M u) : Curl s q M (fun i t => -u i t) :=
  ⟨fun i => (h.tr i).neg,
    h.diff.neg.congr fun _ _ => by simp [sub_eq_add_neg,add_comm]⟩

theorem csmul (h : Curl s q M u) {a : Bool → K → KC} (g : Streak s N a) :
    Curl s q (N*M) (fun i t => a i t • u i t) where
  tr i := (h.tr i).csmul (g.fog i)
  diff := by
    have A := ((h.tr true).lower (j := 3) (by decide)).csmul g.diff
    have B := h.diff.csmul (g.fog false)
    rw [mul_assoc] at A
    rw [mul_left_comm] at B
    exact (A.add B).congr fun t _ => by simp only [sub_smul, smul_sub, sub_add_sub_cancel]

theorem eval (h : Curl s q M u) (y : Y) :
    Streak s M (fun i t => u i t y) :=
  ⟨fun i => (h.tr i).eval (by decide) y, h.diff.eval (by decide) y⟩

theorem ip (h : Curl s p M u) (g : Curl s q N v) :
    Streak s (M*N) (fun i t => kip2 (u i t) (v i t)) where
  fog i := (h.tr i).ip (g.tr i)
  diff := by
    have A := h.diff.ip (g.tr true)
    have B := (h.tr false).ip g.diff
    rw [mul_assoc] at A
    rw [mul_left_comm] at B
    exact (A.add B).congr fun t _ => by
      simp only [kip2_sub_left, kip2_sub_right, sub_add_sub_cancel]

theorem avg {f : Bool → K → K → Orbital}
    (h : ∀ x, Curl s q M (fun i t => f i t x))
    (l : ∀ i t, t ∈ delta → Clear q (f i t)) :
    Curl s q M (fun i t => oint circleZ (f i t)) where
  tr i := Track.avg (fun x => (h x).tr i) (l i)
  diff := (Track.avg (fun x => (h x).diff)
    (fun t ht => (l _ t ht).sub (l _ t ht))).congr fun _ _ => oint_sub ..

end Curl

/-! ## Wave algebra -/

section
variable [Reps X R]

namespace Orb
variable {u v : X → K → Orbital}

theorem mono (h : Orb s q M u) (le : M ≲ₖ[s.b] N) : Orb s q N u :=
  ⟨h.per,h.clear,fun ψ => (h.curl ψ).mono le⟩

theorem widen (h : Orb s p M u) (le : p ≤ q) : Orb s q M u :=
  ⟨h.per,h.clear.widen le,fun ψ => (h.curl ψ).widen le⟩

theorem congr (h : Orb s q M u) (eq : ∀ x ψ, u x ψ = v x ψ) : Orb s q M v := by
  rwa [← show u = v by funext x ψ; exact eq x ψ]

theorem band (h : Orb s q M u) (x ψ) : Band q (u x ψ) :=
  h.clear.band (x,ψ) trivial

theorem left (h : Orb s q M u) (x) : Clear q (u x) := by
  oclear [h.clear]

theorem zero : Orb s q M (fun _ _ => 0) :=
  ⟨fun _ => .const _, by oclear,fun _ => .zero⟩

theorem add (h : Orb s q M u) (g : Orb s q M v) :
    Orb s q M (fun x ψ => u x ψ + v x ψ) :=
  ⟨fun x => (h.per x).add (g.per x), h.clear.add g.clear,
    fun ψ => (h.curl ψ).add (g.curl ψ)⟩

theorem neg (h : Orb s q M u) : Orb s q M (fun x ψ => -u x ψ) :=
  ⟨fun x => (h.per x).neg,h.clear.neg,fun ψ => (h.curl ψ).neg⟩

theorem sub (h : Orb s q M u) (g : Orb s q M v) :
    Orb s q M (fun x ψ => u x ψ - v x ψ) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem sum {ι : Type*} {r : Finset ι} {u : ι → X → K → Orbital}
    (h : ∀ j ∈ r, Orb s q M (u j)) : Orb s q M (fun x ψ => ∑ j ∈ r, u j x ψ) := by
  classical
  induction r using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j r hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem csmul (h : Orb s q M u) {a : X → K → KC} (g : Gem s N a) :
    Orb s q (N*M) (fun x ψ => a x ψ • u x ψ) :=
  ⟨fun x => (g.per x).smul (h.per x), by oclear [g.lifts,h.clear],
    fun ψ => (h.curl ψ).csmul (g.streak ψ)⟩

theorem smul (h : Orb s q M u) {a : X → K → K} (g : Gem s N a) :
    Orb s q (N*M) (fun x ψ => a x ψ • u x ψ) :=
  (h.csmul g.ofK).congr fun _ _ => funext fun _ => (KC.smul_def ..).symm

theorem smulL (h : Orb s q M u) {a : X → K → K} (g : Gem s 1 a) :
    Orb s q M (fun x ψ => a x ψ • u x ψ) := by simpa only [one_mul] using h.smul g

theorem eval (h : Orb s q M u) (y : Y) : Gem s M (fun x ψ => u x ψ y) :=
  ⟨fun x ψ _ hk => congrFun (h.per x ψ hk) _, h.clear.eval (.const _),
    fun ψ => (h.curl ψ).eval y⟩

theorem ip (h : Orb s p M u) (g : Orb s q N v) :
    Gem s (M*N) (fun x ψ => kip2 (u x ψ) (v x ψ)) where
  per x ψ _ hk := by dsimp only; rw [h.per x ψ hk,g.per x ψ hk]
  lifts := by
    oclear (width := max p q) [h.clear,g.clear] <;> simp
  streak ψ := (h.curl ψ).ip (g.curl ψ)

theorem avg {f : X → K → K → Orbital}
    (h : ∀ t, Orb s q M (fun x ψ => f x ψ t))
    (l : Clear q (fun p : (X × K) × K => f p.1.1 p.1.2 p.2)) :
    Orb s q M (fun x ψ => oint circleZ (f x ψ)) where
  per x ψ _ hk := congrArg _ (funext fun t => (h t).per x ψ hk)
  clear := by oclear
  curl ψ := Curl.avg (fun t => (h t).curl ψ) (fun _ _ _ => by oclear)

theorem shift (h : Orb s q M u) (a : K) :
    Orb s q M (fun x ψ => u x (ψ-a)) where
  per x ψ _ hk := by dsimp only; rw [add_sub_right_comm,h.per x _ hk]
  clear := by oclear [h.clear]
  curl ψ := by
    have e : s.view (fun x ψ => u x (ψ-a)) ψ = s.view u (ψ-a) :=
      funext fun _ => funext fun _ => by simp only [Spot.view, add_sub_right_comm ψ]
    rw [e]
    exact h.curl _

end Orb

end

/-! ## First-order orbital operators -/

variable [FourierTheory] [ModeTheory] [ElemTheory]

structure Arrow (L : Orbital → Orbital) : Prop where
  clear {X R : Type} [Reps X R] {p} {u : X → Orbital} :
    Clear p u → Clear p (fun x => L (u x))
  adj {u v} : SoftZ u → SoftZ v → kip2 (L u) v = kip2 u (L v)
  order {u} : SoftZ u → ∀ j, sob j (L u) ≲ₖ sob (j+1) u

namespace Arrow
variable {L : Orbital → Orbital}

theorem band (a : Arrow L) {u} (h : Band p u) : Band p (L u) :=
  (a.clear (u := fun _ : K => u) (by oclear)).band 0 trivial

theorem soft (a : Arrow L) {u} (h : SoftZ u) : SoftZ (L u) :=
  let ⟨_,w⟩ := h; (a.band w).softZ

theorem packet (a : Arrow L) : PacketOp L :=
  ⟨a.soft, fun h => ⟨_,a.soft h, fun g => (a.adj h g).symm⟩⟩

theorem cap (a : Arrow L) {b : Budget} {u} (h : SchwartzCap b M u) :
    SchwartzCap b M (L u) :=
  schwartzCap_iff_sob.mpr ⟨a.band h.band, fun j =>
    (a.order h.band.softZ j).up.trans ((schwartzCap_iff_sob.mp h).2 _)⟩

theorem extends_soft (a : Arrow L) :
    ∃ l : Orbital →ₗ[K] Orbital, ∀ u, SoftZ u → l u = L u := by
  let D : Submodule K Orbital := {
    carrier := {u | SoftZ u}
    zero_mem' := by change SoftZ _; oclear
    add_mem' := SoftZ.add
    smul_mem' := fun c _ h => SoftZ.const_smul h c }
  let l : D →ₗ[K] Orbital := {
    toFun := fun u => L u
    map_add' := fun u v => a.packet.map_add u.property v.property
    map_smul' := fun c u => a.packet.map_real u.property c }
  obtain ⟨k,h⟩ := l.exists_extend
  exact ⟨k, fun u hu => LinearMap.congr_fun h ⟨u,hu⟩⟩

theorem fog (a : Arrow L) {b : Budget} [Wispy b] {n u} (h : FogCap b n M u) :
    FogCap b n M (fun t => L (u t)) := by
  obtain ⟨l,e⟩ := a.extends_soft
  have r c (_ : c = thin ∨ c = b) v (hv : SchwartzCap c M v) : SchwartzCap c M (l v) := by
    rw [e v hv.band.softZ]
    exact a.cap hv
  exact (h.linear l r).congr fun _ ht => e _ (h.cap ht).band.softZ

theorem track (a : Arrow L) {u} (h : Track s q (k+1) M u) :
    Track s q k M (fun t => L (u t)) where
  band ht := a.band (h.band ht)
  bound ht := (a.order (h.soft ht) k).up.trans (h.bound ht)
  arc := a.packet.arc h.arc (fun _ => h.soft)
  fine e := a.fog (h.fine e)

theorem curl (a : Arrow L) {u} (hq : 0 ≤ q) (h : Curl s q M u) :
    Curl s q (M * tix q ^ 6) (fun i t => L (u i t)) where
  tr i := a.track ((h.tr i).pay hq _)
  diff := by
    rw [← mul_assoc]
    exact (a.track ((h.diff.pay hq 6).lower (by decide))).congr fun _ ht =>
      a.packet.map_sub ((h.tr _).soft ht) ((h.tr _).soft ht)

theorem orb [Reps X R] (a : Arrow L) {u} (hq : 0 ≤ q) (h : Orb s q M u) :
    Orb s q (M * tix q ^ 6) (fun x ψ => L (u x ψ)) :=
  ⟨fun x ψ _ hk => congrArg _ (h.per x ψ hk), a.clear h.clear,
    fun ψ => a.curl hq (h.curl ψ)⟩

theorem y (i) : Arrow (yOp i) where
  clear h := h.clear_y i
  order h j := sob_coord h j i
  adj h g := by
    rw [yOp_ladder,yOp_ladder,kip2_smul_left,kip2_smul_right,kip2_add_left,kip2_add_right,
      kip2_kCreate _ _ h g, kip2_kAnnih _ _ h g, add_comm (kip2 ..),map_div₀,map_ofNat,KC.conj_ofK]

theorem unit_len (i : Fin 2) : knorm (Pi.single i 1 : Y) = 1 := by
  simp [knorm,pairZ_pi,pairZ_k,Pi.single_apply]

theorem momentum (i) : Arrow (pOp i) where
  clear h := h.clear_p i
  adj h g := by
    rw [pOp_ladder,pOp_ladder,kip2_smul_left,kip2_smul_right,kip2_sub_left,kip2_sub_right,
      kip2_kCreate _ _ h g, kip2_kAnnih _ _ h g, map_div₀,map_ofNat,map_mul,KC.conj_ofK,
      KC.conj_I, neg_mul, neg_div, neg_mul, ← mul_neg, neg_sub]
  order {u} h j := by
    change sob j (-KC.I • fun y => difZ u y (Pi.single i 1)) ≲ₖ _
    rw [sob_smul, KC.abs_neg, KC.abs_I,one_mul]
    simpa only [unit_len,one_mul] using sob_dif h j (Pi.single i 1)

end Arrow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
