module

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.Analysis.AsymptoticField.Periodic
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Pressure
public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.L2


open OAI.Analysis.AsymptoticField.NearlyInternalMeasure OAI.Analysis.AsymptoticField.Tropical
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open Function (uncurry)
open scoped Matrix Matrix.Norms.Elementwise FastCol Fast

set_option autoImplicit false

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]

/-!
## A fiber angular integral

On a slot (`Fiber`), integrate in the slot angles around center over a unit box.
We use a packaged integral to carry around energy. Need:

* supported on the circle, mass one;
* control of the center value of any symbol by slot L², at modest cost;
* integration by parts on the slot.

The cost in the second point will only be used at the final recovery
(not during the energy absorption).
-/

section Circle

private theorem l2_map {X₁ Y : Type} {X₀ Y₀ : ℕ → Type} [Model X₁ X₀] [Model Y Y₀]
    (μ : CMeasure X₁) {φ : X₁ → Y} (n : NearlyInternalOn φ μ.base) {S} (h : MapsTo φ μ.base S) (f) :
    (μ.map n h).l2 f = μ.l2 (fun x => f (φ x)) := by
  unfold CMeasure.l2
  rfl

/-! ### One-axis recovery -/

abbrev unitInterval : CIvl := ⟨0, 1, zero_le_one⟩

private theorem coeff {f : 𝓡 → 𝓒} (nf : NearlyInternal f) (k) :
    ‖pcf 1 f k‖ ≤ unitInterval.vol.l2 f := by
  let g := cchar 1 (-k)
  have ng : NearlyInternalOn g unitInterval.set := (regular_cchar _ _).ni.mono (subset_univ _)
  have n := nf.mono (subset_univ unitInterval.set)
  rw [pcf, inv_one, one_smul, ← unitInterval.intC_eq (ng.mul n)]
  refine (unitInterval.vol.norm_intC_mul_le ng n).trans ?_
  refine mul_le_of_le_one_left (unitInterval.vol.l2_nonneg _) ?_
  refine (unitInterval.vol.l2_le ng zero_le_one (by simp [g])).trans ?_
  simp [CIvl.mass_vol, CIvl.len]

variable {R : Realm X ι} {p : Packet R} {q : ℕ} {T : Tube X}

private theorem recover_axis (h : p.Here q) {i} (hi : R.lev i = q) (x θ a) :
    ‖R.eval x θ a‖ ≤ p.C * unitInterval.vol.l2
      (fun r => R.eval x (θ + r • axis i) a) := by
  let f (r : 𝓡) := R.eval x (θ + r • axis i) a
  have nf : NearlyInternal f := (R.regular_axis _ _ _ _).ni
  rw [show R.eval x θ a = f 0 by simp [f]]
  refine norm_le_of_pcf_decay nf (R.periodic_axis _ _ _ _) zero_lt_one {0}
    (fun k hk => ⟨0, Finset.mem_singleton_self _, ?_⟩) 0
  rw [sub_zero]
  rcases le_or_gt ‖k‖ p.C with le | gt
  · exact mul_le_mul (max_le h.valid.price.le le) (coeff nf k) (norm_nonneg _)
      (zero_le_one.trans h.valid.price.le)
  have band : pcf 1 f k = 0 := R.band _ _ _ _ hk (by rw [hi]; exact h.rate_lt.trans gt)
  rw [band, norm_zero, mul_zero]
  exact mul_nonneg (zero_le_one.trans h.valid.price.le) (unitInterval.vol.l2_nonneg _)

namespace Fiber

variable (f : Fiber p q T)

structure MeasureSpec (μ : CMeasure (Θ ι)) (S : Finset ι) (K : ℝ) : Prop where
  sub : μ.base ⊆ f.circle
  mass : μ.mass = 1
  center (x a) : ‖R.eval x f.center a‖ ≤ K * μ.l2 (fun θ => R.eval x θ a)
  null (i) (hi : i ∈ S) {g} (n : NearlyInternal g)
    (avg : ∀ θ, unitInterval.vol.intC (fun r => g (θ + r • axis i)) = 0) :
    μ.intC g = 0

private theorem build (h : p.Here q)
    (S : Finset ι) (hS : S ⊆ R.slot q) :
    ∃ μ, f.MeasureSpec μ S (p.C ^ S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨CMeasure.dirac f.center, ?_, rfl, ?_, fun i hi => by simp at hi⟩
    · exact singleton_subset_iff.mpr f.mem
    intro x a
    rw [CMeasure.l2, CMeasure.intC_dirac]
    simp [norm_mul, Real.sqrt_mul_self (norm_nonneg _)]
  | @insert i S hi ih =>
    obtain ⟨μ, m⟩ := ih ((Finset.subset_insert _ _).trans hS)
    have lev := R.mem_slot.mp (hS (Finset.mem_insert_self i S))
    let ν := unitInterval.vol
    let φ (y : Θ ι × 𝓡) := y.1 + y.2 • axis i
    have nφ : NearlyInternalOn φ (μ.prod ν).base :=
      NearlyInternalOn.id.fst.add (NearlyInternalOn.id.snd.smul (.const _))
    refine ⟨(μ.prod ν).map nφ (mapsTo_image ..), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact f.shift (m.sub hy.1) lev _
    · change (μ.prod unitInterval.vol).mass = 1
      rw [CMeasure.mass_prod, m.mass, CIvl.mass_vol]
      simp [CIvl.len]
    · intro x a
      rw [l2_map, Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]
      have pos := (zero_lt_one.trans h.valid.price).le
      have n := (R.regular_eval x a).ni
      refine (m.center x a).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg pos _))
      exact μ.l2_le_prod ν (n.mono (subset_univ _)) (n.comp nφ (mapsTo_univ ..)) pos
        fun θ _ => recover_axis h lev x θ a
    · intro j hj g n avg
      change (μ.prod ν).intC (fun y => g (φ y)) = 0
      rcases Finset.mem_insert.mp hj with e | hj
      · subst j
        rw [CMeasure.intC_prod]
        exact (μ.intC_congr fun θ _ => avg θ).trans μ.intC_zero
      · rw [CMeasure.intC_prod_symm _ _ (n.comp nφ (mapsTo_univ ..))]
        refine (ν.intC_congr ?_).trans ν.intC_zero
        intro s _
        change μ.intC (fun θ => g (θ + s • axis i)) = 0
        refine m.null j hj (n.comp (NearlyInternalOn.id.add (.const _)) (mapsTo_univ ..)) ?_
        intro θ
        simpa only [add_right_comm θ _ (s • axis i)] using avg (θ + s • axis i)

/-- Angular integration on a fiber. -/
def vol : CMeasure (Θ ι) :=
  letI : Nonempty (CMeasure (Θ ι)) := ⟨CMeasure.dirac f.center⟩
  Classical.epsilon fun μ => f.MeasureSpec μ (R.slot q) (p.C ^ 1000)

theorem measure (h : p.Here q) :
    f.MeasureSpec f.vol (R.slot q) (p.C ^ 1000) := by
  apply Classical.epsilon_spec (p := fun μ => f.MeasureSpec μ (R.slot q) (p.C ^ 1000))
  obtain ⟨μ, m⟩ := f.build h (R.slot q) (fun _ hi => hi)
  refine ⟨μ, m.sub, m.mass, fun x a => (m.center x a).trans ?_, m.null⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.valid.price.le ((Finset.card_le_univ _).trans h.valid.angle_cap))
    (μ.l2_nonneg _)

theorem axis_parts (h : p.Here q) {i} (hi : i ∈ R.slot q) (x a b) :
    f.vol.intC (fun θ => star (R.eval x θ (R.d i a)) * R.eval x θ b +
      star (R.eval x θ a) * R.eval x θ (R.d i b)) = 0 := by
  have n c d := ((R.regular_eval x c).ni.star).mul (R.regular_eval x d).ni
  have ng := (n (R.d i a) b).add (n a (R.d i b))
  refine (f.measure h).null _ hi ng fun θ => ?_
  have l : NearlyInternal (fun r : 𝓡 => θ + r • axis i) :=
    (NearlyInternalOn.const _).add (NearlyInternalOn.id.smul (.const _))
  rw [unitInterval.intC_eq (ng.comp (l.mono (subset_univ _)) (mapsTo_univ ..))]
  have d r := ((R.deriv_axis i x θ a r).star).mul (R.deriv_axis i x θ b r)
  rw [intervalIntegral_eq_sub ((n a b).comp (l.mono (subset_univ _)) (mapsTo_univ ..))
      (fun r _ => (d r).hasDerivWithinAt)]
  have per c := R.periodic_axis i x θ c 0
  rw [zero_add] at per
  exact sub_eq_zero.mpr (congrArg₂ _ (congrArg star (per a)) (per b))

private theorem fixed_eval {v : Vec R.A} (hv : Fixed v) (x θ j) :
    R.eval x θ (v j) = R.eval x f.center (v j) :=
  hv.free j _ _ _ fun _ hi => (Nat.not_lt_zero _ hi).elim

private theorem fixed_real {v : Vec R.A} (hv : Fixed v) (x θ j) :
    star (R.eval x θ (v j)) = R.eval x θ (v j) :=
  congrFun (hv.real x θ) j

theorem parts (h : p.Here q) (j x a b) :
    f.vol.intC (fun θ => star (R.eval x θ (p.D q j a)) * R.eval x θ b) =
      -f.vol.intC (fun θ => star (R.eval x θ a) * R.eval x θ (p.D q j b)) := by
  rw [eq_neg_iff_add_eq_zero, ← CMeasure.intC_add]
  let e := R.eval x
  let rhs (i : ι) θ := e f.center (p.k i j) *
    (star (e θ (R.d i a)) * e θ b + star (e θ a) * e θ (R.d i b))
  have zero : f.vol.intC (fun θ => ∑ i ∈ R.slot q, rhs i θ) = 0 := by
    rw [CMeasure.intC_sum]
    exact Finset.sum_eq_zero fun i hi => by
      unfold rhs e
      rw [CMeasure.intC_const_mul, f.axis_parts h hi, mul_zero]
  refine Eq.trans (f.vol.intC_congr fun θ _ => ?_) zero
  simp only [p.D_apply, map_add, map_smul, map_mul, map_sum, smul_eq_mul,
    star_add, star_sum, star_mul', star_cI, fixed_real h.xi]
  have cancel (c d z w : 𝓒) : -c * (d * z) * w + z * (c * (d * w)) = 0 := by ring
  rw [add_mul, mul_add, add_add_add_comm, cancel, zero_add,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold rhs e
  rw [fixed_real (h.k hi), f.fixed_eval (h.k hi)]
  ring

end Fiber

end Circle

/-!
## Coercivity
-/

section Energy

open Packet Realm

/-! ### Vector L² -/

section Vector

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  {S : Set Y} {u v : Y → Vec 𝓒}

private theorem pair_ni (hu : NearlyInternalOn u S) (hv : NearlyInternalOn v S) :
    NearlyInternalOn (fun x => star (u x) ⬝ᵥ v x) S :=
  NearlyInternalOn.sum (s := Finset.univ) fun i _ => (hu.apply i).star.mul (hv.apply i)

variable (μ : CMeasure Y)

def l2Vec (u : Y → Vec 𝓒) :=
  √‖μ.intR (fun x => cre (star (u x) ⬝ᵥ u x))‖

namespace l2Vec

theorem nonneg (u) : 0 ≤ l2Vec μ u := Real.sqrt_nonneg _

theorem sq (u) : l2Vec μ u ^ 2 = ‖μ.intR (fun x => cre (star (u x) ⬝ᵥ u x))‖ :=
  Real.sq_sqrt (norm_nonneg _)

theorem component (hu : NearlyInternalOn u μ.base) (i) :
    μ.l2 (fun x => u x i) ≤ l2Vec μ u := by
  apply le_of_sq_le_sq _ (nonneg ..)
  rw [μ.sq_l2, sq, ← one_mul ‖μ.intR _‖]
  refine μ.norm_intC_le ((hu.apply i).star.mul (hu.apply i)) (pair_ni hu hu).cre
    (fun _ _ => star_dot_nonneg _) zero_le_one fun x _ => ?_
  rw [star_dot_norm]
  trop [norm_le_pi_norm (u x) i]

theorem le_of_bound (mass : μ.mass = 1) (hu : NearlyInternalOn u μ.base)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ x ∈ μ.base, ‖u x‖ ≤ B) :
    l2Vec μ u ≤ B := by
  apply le_of_sq_le_sq _ hb
  have est := μ.norm_intR_le (pair_ni hu hu).cre (.const 1) (fun _ _ => zero_le_one)
    (sq_nonneg B) fun x hx => by rw [star_dot_norm]; trop [hb, h x hx]
  rw [← sq, μ.intR_const, mass, one_mul, norm_one, mul_one] at est
  exact est

theorem le_mul (hu : NearlyInternalOn u μ.base) (hv : NearlyInternalOn v μ.base)
    {K : ℝ} (hk : 0 ≤ K) (h : ∀ x ∈ μ.base, ‖u x‖ ≤ K * ‖v x‖) :
    l2Vec μ u ≤ K * l2Vec μ v := by
  apply le_of_sq_le_sq _ (mul_nonneg hk (nonneg ..))
  rw [sq, mul_pow, sq]
  refine μ.norm_intR_le (pair_ni hu hu).cre (pair_ni hv hv).cre
    (fun _ _ => star_dot_nonneg _) (sq_nonneg _) fun x hx => ?_
  rw [star_dot_norm, star_dot_norm]
  trop [hk, h x hx]

theorem cauchy (hu : NearlyInternalOn u μ.base) (hv : NearlyInternalOn v μ.base) {f}
    (hf : NearlyInternalOn f μ.base) (h : ∀ x ∈ μ.base, ‖f x‖ ≤ ‖u x‖ * ‖v x‖) :
    ‖μ.intC f‖ ≤ l2Vec μ u * l2Vec μ v := by
  apply le_of_sq_le_sq _ (mul_nonneg (nonneg ..) (nonneg ..))
  rw [mul_pow, sq, sq]
  refine μ.norm_intC_sq_le hf (pair_ni hu hu).cre (pair_ni hv hv).cre
    (fun _ _ => star_dot_nonneg _) (fun _ _ => star_dot_nonneg _) fun x hx => ?_
  rw [star_dot_norm, star_dot_norm]
  trop [h x hx]

theorem of_integral (hu : NearlyInternalOn u μ.base) (I : CIvl) (len : ‖I.len‖ ≤ 1)
    {g : 𝓡 → Y → Vec 𝓒} (ng : NearlyInternalOn (uncurry g) (I.set ×ˢ μ.base))
    (eq : ∀ x ∈ μ.base, u x = intervalIntegral I.lo I.hi (fun s => g s x))
    {B} (hb : 0 ≤ B) (bound : ∀ s ∈ I.set, l2Vec μ (g s) ≤ B) :
    l2Vec μ u ≤ B := by
  let h s x := star (u x) ⬝ᵥ g s x
  have nh : NearlyInternalOn (uncurry h) (I.vol.base ×ˢ μ.base) := pair_ni hu.liftRight ng
  have sam x (hx : x ∈ μ.base) :
      I.vol.intC (fun s => h s x) = star (u x) ⬝ᵥ u x := by
    refine (I.intC_eq (nh.holdRight hx)).trans ?_
    have n := ng.holdRight hx
    rw [← I.uIcc_eq] at n
    exact (intervalIntegral_clm n (dotProductBilin 𝓡 𝓡 (star (u x))).toContinuousLinearMap).trans
      (congrArg (star (u x) ⬝ᵥ ·) (eq x hx).symm)
  have bound' s (hs : s ∈ I.set) : ‖μ.intC (h s)‖ ≤ l2Vec μ u * B :=
    (cauchy μ hu (ng.holdLeft hs) (nh.holdLeft hs) (fun x _ => by
      change ‖star (u x) ⬝ᵥ g s x‖ ≤ ‖u x‖ * ‖g s x‖
      trop [])).trans (mul_le_mul_of_nonneg_left (bound s hs) (nonneg ..))
  have n : NearlyInternalOn (fun s => μ.intC (h s)) I.set := μ.intC_niOn nh
  rw [← I.uIcc_eq] at bound'
  have est := norm_intervalIntegral_le_short (I.uIcc_eq ▸ n) len bound'
  rw [← I.intC_eq n, I.vol.intC_swap μ nh, μ.intC_congr sam] at est
  have e := sq μ u
  rw [← CMeasure.cre_intC] at e
  trop [hb, est, e, nonneg μ u]

end l2Vec
end Vector

namespace Fiber

variable {R : Realm X ι} {p : Packet R} {q : ℕ} {T : Tube X}
  (f : Fiber p q T)

/-- L² cost on a fiber at one tube time. -/
def size (t : 𝓡) (x : Vec R.A) : ℝ :=
  l2Vec f.vol (fun θ => f.ve t θ x)

theorem size_nonneg (t x) : 0 ≤ f.size t x := l2Vec.nonneg ..

theorem size_sign (t x) : Trop.Trigger (f.size t x) (0 ≤ f.size t x) :=
  f.size_nonneg ..

private theorem ni (t x) :
    NearlyInternalOn (fun θ => f.ve t θ x) f.vol.base :=
  NearlyInternalOn.pi fun i => (R.regular_eval _ (x i)).ni.mono (subset_univ _)

section

variable (h : p.Here q) {t : 𝓡} {x y : Vec R.A} {B : ℝ}

include h

theorem size_lower (t x) : ‖f.ve t f.center x‖ ≤ p.C ^ 1000 * f.size t x := by
  have pos : 0 ≤ p.C ^ 1000 := pow_nonneg (zero_lt_one.trans h.valid.price).le _
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg pos (f.size_nonneg ..))).mpr fun i =>
    ((f.measure h).center (T.path t) (x i)).trans
      (mul_le_mul_of_nonneg_left (l2Vec.component _ (f.ni t x) i) pos)

theorem size_upper (hx : f.Bound t x B) : f.size t x ≤ B :=
  l2Vec.le_of_bound _ (f.measure h).mass (f.ni t x) hx.nonneg
    (fun _ hθ => hx _ ((f.measure h).sub hθ))

theorem size_le (hb : 0 ≤ B) (he : ∀ θ ∈ f.circle, ‖f.ve t θ x‖ ≤ B * ‖f.ve t θ y‖) :
    f.size t x ≤ B * f.size t y :=
  l2Vec.le_mul _ (f.ni ..) (f.ni ..) hb (fun _ hθ => he _ ((f.measure h).sub hθ))

end
end Fiber

attribute [scoped trop_rule] Fiber.size_sign

namespace Fiber

variable {R : Realm X ι} {p : Packet R} {q : ℕ} {T : Tube X}
  (f : Fiber p q T)

/-- Estimate size after a matrix times a primitive, against size
in the input frame. The kernel bound `K` can be chosen separately per time. -/
theorem kernel (h : p.Here q) (hT : T ∈ R.tubes)
    {n l} (hn : p.Framed l n) {t} (ht : t ∈ T.I)
    (A : Mat R.A) (x : Vec R.A) (B : ℝ)
    (test : ∀ s ∈ Icc T.o t, ∃ K,
      (∀ θ ∈ f.circle, ‖f.me t θ A * (f.me s θ n.C)ᵀ‖ ≤ K) ∧
      K * f.size s (n.F *ᵥ x) ≤ B) :
    f.size t (A *ᵥ vec R.P x) ≤ B := by
  let I : CIvl := ⟨T.o, t, Tube.le ht⟩
  let g s θ := f.me t θ A *ᵥ (T.δ t s * T.speed s) • f.ve s θ x
  have ng : NearlyInternalOn (uncurry g) (I.set ×ˢ f.vol.base) := by
    have a : NearlyInternalOn (fun θ => f.me t θ A) f.vol.base :=
      NearlyInternalOn.of_entry fun i j => (R.regular_eval _ (A i j)).ni.mono (subset_univ _)
    exact a.liftRight.mulVec (.pi fun i => (Tube.kernel_ni ht).liftLeft.mul
      ((R.tests T hT _ (eval_mem (x i))).mono (fun _ hp => ⟨Tube.mem ht hp.1, trivial⟩)))
  have bound (s) (hs : s ∈ I.set) : l2Vec f.vol (g s) ≤ B := by
    obtain ⟨K, k, b⟩ := test s hs
    have pos := (norm_nonneg _).trans (k _ f.mem)
    refine le_trans (l2Vec.le_mul _ (ng.holdLeft hs) (f.ni s (n.F *ᵥ x)) pos ?_) b
    intro θ hθ
    change ‖g s θ‖ ≤ K * ‖f.ve s θ (n.F *ᵥ x)‖
    rw [ve_mulVec]
    unfold g
    conv_lhs => rw [← (hn.point (T.path s) θ).recover (f.ve s θ x)]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    trop [pos, k θ ((f.measure h).sub hθ), Tube.kernel_le ht hs]
  have hb := (l2Vec.nonneg ..).trans (bound t (Tube.now ht))
  refine l2Vec.of_integral _ (f.ni t _) I (T.length t ht) ng ?_ hb bound
  intro θ _
  rw [ve_mulVec, R.ve_prim hT ht]
  exact (intervalIntegral_clm (R.kernel_ve hT ht θ x)
    (((f.me t θ A).mulVecLin.restrictScalars 𝓡).toContinuousLinearMap)).symm

/-! ### Testing and coercivity -/

def testVal (t : 𝓡) (z y : Vec R.A) :=
  f.vol.intC fun θ => star (f.ve t θ z) ⬝ᵥ f.ve t θ y

/-- Bound on a residual by energy testing. This accounts for
being able to drop even _local_ gradients (or curl-free terms). -/
structure Price (n : Frame R) (t : 𝓡) (y : Vec R.A) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  bound (z) (hz : p.Z q z) : ‖f.testVal t z y‖ ≤ f.size t (n.F *ᵥ z) * B

namespace Price

variable {f} {n : Frame R} {t : 𝓡} {x y : Vec R.A} {B K : ℝ}

theorem mono (hy : f.Price n t y B) (h : B ≤ K) : f.Price n t y K :=
  ⟨hy.nonneg.trans h, fun z hz => by trop [hy.bound z hz, hy.nonneg, h]⟩

theorem add (hx : f.Price n t x B) (hy : f.Price n t y B) :
    f.Price n t (x + y) B := by
  refine ⟨hx.nonneg, fun z hz => ?_⟩
  have e : f.testVal t z (x + y) = f.testVal t z x + f.testVal t z y := by
    simp only [testVal, map_add, dotProduct_add, CMeasure.intC_add]
  rw [e]
  trop [hx.bound z hz, hy.bound z hz]

theorem neg (hy : f.Price n t y B) : f.Price n t (-y) B := by
  refine ⟨hy.nonneg, fun z hz => ?_⟩
  simpa only [testVal, map_neg, dotProduct_neg, CMeasure.intC_neg, norm_neg] using hy.bound z hz

theorem sub (hx : f.Price n t x B) (hy : f.Price n t y B) :
    f.Price n t (x - y) B := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Estimate via physical dual units. -/
theorem of_size {l} (hn : p.Framed l n) (hy : f.size t (n.C *ᵥ y) ≤ B) :
    f.Price n t y B := by
  refine ⟨(f.size_nonneg ..).trans hy, fun z _ => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (f.size_nonneg ..))
  exact l2Vec.cauchy _ (f.ni _ _) (f.ni _ _) (pair_ni (f.ni t z) (f.ni t y))
    fun θ _ => by
      rw [← (hn.point (T.path t) θ).pair, ve_mulVec, ve_mulVec, ← hn.conjugate]
      exact dot_norm_le _ _

/-- Coercivity: a price for the Gram term controls physical size directly. -/
theorem energy {l} (hn : p.Framed l n) {z} (hz : p.Z q z)
    (hy : f.Price n t (n.G *ᵥ z) B) :
    f.size t (n.F *ᵥ z) ≤ B := by
  suffices f.size t (n.F *ᵥ z) ^ 2 ≤ ‖cre (f.testVal t z (n.G *ᵥ z))‖ by
    trop [this, hy.bound z hz, hy.nonneg]
  rw [size, l2Vec.sq, testVal, CMeasure.cre_intC]
  refine f.vol.norm_intR_le' (pair_ni (f.ni ..) (f.ni ..)).cre
    (pair_ni (f.ni ..) (f.ni ..)).cre ?_ ?_
  · intro θ _
    rw [ve_mulVec, (hn.point _ _).gram]
    exact (hn.sector _ _).pos _
  · intro θ _
    rw [star_dot_norm, ve_mulVec, ve_mulVec]
    exact hn.energy ..

theorem congr (hy : f.Price n t y B) (h : p.Here q)
    (eq : ∀ θ ∈ f.circle, f.ve t θ x = f.ve t θ y) :
    f.Price n t x B := by
  refine ⟨hy.nonneg, fun z hz => ?_⟩
  have e : f.testVal t z x = f.testVal t z y :=
    f.vol.intC_congr fun _ hθ => by rw [eq _ ((f.measure h).sub hθ)]
  rw [e]
  exact hy.bound z hz

end Price

/-! ### Orthogonality -/

/-- Curl-free at slot detail, locally on a fiber at one time. -/
def Closed (t : 𝓡) (x : Vec R.A) :=
  ∀ θ ∈ f.circle, ∀ i j, f.ev t θ (p.D q i (x j)) = f.ev t θ (p.D q j (x i))

variable {f} {t : 𝓡} {x y : Vec R.A} {n : Frame R} {B : ℝ}

theorem closed_global (hx : ClosedFor (p.D q) x) : f.Closed t x :=
  fun _ _ _ _ => congrArg _ (hx _ _)

/-- Integrate by parts with a skew potential for z.
Only local closedness on this fiber is needed. -/
theorem Closed.orthogonal (hy : f.Closed t y) (h : p.Here q) {z} (hz : p.Z q z) :
    f.testVal t z y = 0 := by
  obtain ⟨H, _, eq⟩ := hz.potential h
  have swap i j a :
      f.vol.intC (fun θ => star (f.ev t θ (p.D q j a)) * f.ev t θ (y i)) =
      f.vol.intC (fun θ => star (f.ev t θ (p.D q i a)) * f.ev t θ (y j)) := by
    rw [f.parts h, f.parts h, neg_inj]
    exact f.vol.intC_congr fun _ hθ => by rw [hy _ ((f.measure h).sub hθ)]
  simp only [testVal, dotProduct, Pi.star_apply, ve_apply, ← eq,
    map_sum, map_sub, star_sum, star_sub, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib,
    CMeasure.intC_sub, CMeasure.intC_sum]
  rw [sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => swap j i _

theorem Closed.free (hy : f.Closed t y) (h : p.Here q) (hb : 0 ≤ B) : f.Price n t y B := by
  refine ⟨hb, fun z hz => ?_⟩
  rw [hy.orthogonal h hz, norm_zero]
  exact mul_nonneg (f.size_nonneg ..) hb

theorem Price.of_closed (hx : f.Price n t x B) (h : p.Here q)
    (hxy : ClosedFor (p.D q) (x - y)) : f.Price n t y B := by
  rw [← sub_sub_cancel x y]
  exact hx.sub ((closed_global hxy).free h hx.nonneg)

end Fiber

/-! ### Dropping a planar axial part -/

namespace Realm

/-- A matrix of constant symbols. -/
def cm (R : Realm X ι) (A : Mat 𝓒) := A.map (algebraMap 𝓒 R.A)

@[simp]
theorem me_cm (R : Realm X ι) (x θ A) : R.me x θ (R.cm A) = A :=
  Matrix.ext fun i j => (R.eval x θ).commutes (A i j)

end Realm

namespace Fiber

open Matrix in
omit [Scale] in
private theorem axial_symmetry {A : Type} [CommRing A] (b : Vec A) (D : Mat A)
    (tr : D.trace = 0) (plane : D *ᵥ b = 0) :
    (crossHat b * D).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_crossHat]
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, neg_mulVec, mulVec_neg,
    crossHat_mulVec, crossHat_mulVec]
  have e v := CrossMatrix.cross_trace D b v
  simp only [plane, tr, map_zero, LinearMap.zero_apply, zero_add, zero_smul, zero_sub] at e
  exact (e _).symm

variable {R : Realm X ι} {p : Packet R} {q : ℕ} {T : Tube X}
  {f : Fiber p q T} {t : 𝓡} {x : Vec R.A} {b : Vec 𝓒}

/-- Curl of cross product with planar axis: vanishes by
vanishing of divergence and of axial derivative. -/
theorem Kills.closed (kill : f.Kills t b) (hx : p.Z q x) :
    f.Closed t (R.cm (crossHat b) *ᵥ x) := by
  intro θ hθ i j
  let D := Matrix.of fun k r => f.ev t θ (p.D q r (x k))
  have tr : D.trace = 0 := by
    simpa [D, Matrix.trace, div_apply] using congrArg (f.ev t θ) hx.sol
  have plane : D *ᵥ b = 0 := funext fun k =>
    (dotProduct_comm _ _).trans (kill _ hθ (x k) (hx.free k))
  have eq (i j) :
      f.ev t θ (p.D q i ((R.cm (crossHat b) *ᵥ x) j)) = (crossHat b * D) j i := by
    simp only [Matrix.mulVec, dotProduct, cm, Matrix.map_apply, ← Algebra.smul_def,
      map_sum, map_smul]
    rfl
  rw [eq, eq]
  exact (axial_symmetry _ _ tr plane).apply ..

theorem price_kernel (h : p.Here q) (hT : T ∈ R.tubes)
    {n l} (hn : p.Framed l n) (ht : t ∈ T.I) (A : Mat R.A) (x) (B)
    (test : ∀ s ∈ Icc T.o t, ∃ K,
      (∀ θ ∈ f.circle,
        ‖f.me t θ n.C * f.me t θ A * (f.me s θ n.C)ᵀ‖ ≤ K) ∧
      K * f.size s (n.F *ᵥ x) ≤ B) :
    f.Price n t (A *ᵥ vec R.P x) B := by
  apply Price.of_size hn
  rw [Matrix.mulVec_mulVec]
  exact f.kernel h hT hn ht _ x B (by simpa only [map_mul] using test)

theorem Kills.price (kill : f.Kills t b)
    (h : p.Here q) (hT : T ∈ R.tubes)
    {n l} (hn : p.Framed l n) (ht : t ∈ T.I) (hx : p.Z q x) (B)
    (test : ∀ s ∈ Icc T.o t, ∃ K,
      (∀ θ ∈ f.circle,
        ‖f.me t θ n.C * (f.me t θ n.B - crossHat b) * (f.me s θ n.C)ᵀ‖ ≤ K) ∧
      K * f.size s (n.F *ᵥ x) ≤ B) :
    f.Price n t (n.B *ᵥ vec R.P x) B := by
  have e := price_kernel (f := f) h hT hn ht (n.B - R.cm (crossHat b)) x B
    (by simpa only [map_sub, me_cm] using test)
  rw [Matrix.sub_mulVec] at e
  simpa using e.add ((kill.closed (hx.prim h)).free h e.nonneg)

end Fiber

end Energy

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
