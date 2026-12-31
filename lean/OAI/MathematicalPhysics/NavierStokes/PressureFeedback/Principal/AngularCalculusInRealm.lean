module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.RealmsOfAngularSymbols
import OAI.Analysis.AsymptoticField.Param
import Mathlib.Analysis.Calculus.Deriv.Mul


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open scoped Matrix FastCol Fast

set_option autoImplicit false

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Realm X ι}

/-! ## Evaluation -/

namespace Realm

variable (R)
variable (x : X) (θ : Θ ι) (A : Mat R.A) (a b : Vec R.A)

@[simp] theorem ve_mulVec : R.ve x θ (A *ᵥ a) = R.me x θ A *ᵥ R.ve x θ a :=
  funext ((R.eval x θ).toRingHom.map_mulVec A a)

@[simp] theorem me_transpose : R.me x θ Aᵀ = (R.me x θ A)ᵀ := rfl

@[simp] theorem eval_det : R.eval x θ A.det = (R.me x θ A).det :=
  (R.eval x θ).toRingHom.map_det A

@[simp] theorem me_adjugate : R.me x θ A.adjugate = (R.me x θ A).adjugate :=
  (R.eval x θ).toRingHom.map_adjugate A

@[simp] theorem eval_dotProduct :
    R.eval x θ (a ⬝ᵥ b) = R.ve x θ a ⬝ᵥ R.ve x θ b :=
  (R.eval x θ).toRingHom.map_dotProduct a b

@[simp] theorem ve_smul (s : R.A) : R.ve x θ (s • a) = R.eval x θ s • R.ve x θ a :=
  funext fun i => map_mul (R.eval x θ) s (a i)

theorem norm_ve_le : ‖R.ve x θ a‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (eval_norm_le ..).trans (norm_le_pi_norm a i)

variable {R}

theorem vec_norm_le {a : Vec R.A} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x θ, ‖R.ve x θ a‖ ≤ r) : ‖a‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).mpr fun i =>
    norm_le hr fun x θ => (norm_le_pi_norm (R.ve x θ a) i).trans (h x θ)

theorem vec_ext {a b : Vec R.A} (h : ∀ x θ, R.ve x θ a = R.ve x θ b) : a = b :=
  funext fun i => A.ext fun x θ => congrFun (h x θ) i

theorem mat_ext {a b : Mat R.A} (h : ∀ x θ, R.me x θ a = R.me x θ b) : a = b :=
  Matrix.ext fun i j => A.ext fun x θ =>
    congrArg (fun m : Mat 𝓒 => m i j) (h x θ)

end Realm

/-! ## Symbols through a given slot -/

namespace Realm
variable {s : ℕ} {a b : R.A} {v w : Vec R.A} {A B : Mat R.A}

theorem free_zero : R.free s 0 := fun _ _ _ _ => by simp

theorem free_one : R.free s 1 := fun _ _ _ _ => by simp

theorem free.add (ha : R.free s a) (hb : R.free s b) : R.free s (a + b) :=
  fun x _ _ h => by simp only [map_add, ha x _ _ h, hb x _ _ h]

theorem free.sub (ha : R.free s a) (hb : R.free s b) : R.free s (a - b) :=
  fun x _ _ h => by simp only [map_sub, ha x _ _ h, hb x _ _ h]

theorem free.mul (ha : R.free s a) (hb : R.free s b) : R.free s (a * b) :=
  fun x _ _ h => by simp only [map_mul, ha x _ _ h, hb x _ _ h]

theorem free.smul (ha : R.free s a) (c : 𝓒) : R.free s (c • a) :=
  fun x _ _ h => by simp only [map_smul, ha x _ _ h]

theorem free_sum {α : Type*} {s₀ : Finset α} {f : α → R.A}
    (hf : ∀ i ∈ s₀, R.free s (f i)) : R.free s (∑ i ∈ s₀, f i) :=
  fun _ _ _ h => by
    simp only [map_sum]
    exact Finset.sum_congr rfl fun i hi => hf i hi _ _ _ h

theorem freeV_zero : R.freeV s 0 := fun _ => free_zero

theorem freeV.add (hv : R.freeV s v) (hw : R.freeV s w) : R.freeV s (v + w) :=
  fun i => (hv i).add (hw i)

theorem freeV.sub (hv : R.freeV s v) (hw : R.freeV s w) : R.freeV s (v - w) :=
  fun i => (hv i).sub (hw i)

theorem free.smulVec (ha : R.free s a) (hv : R.freeV s v) : R.freeV s (a • v) :=
  fun i => ha.mul (hv i)

theorem freeV.dot (hv : R.freeV s v) (hw : R.freeV s w) : R.free s (v ⬝ᵥ w) :=
  free_sum fun i _ => (hv i).mul (hw i)

theorem freeM.sub (hA : R.freeM s A) (hB : R.freeM s B) : R.freeM s (A - B) :=
  fun i j => (hA i j).sub (hB i j)

theorem freeM.transpose (hA : R.freeM s A) : R.freeM s Aᵀ :=
  fun i j => hA j i

theorem freeM.mulVec (hA : R.freeM s A) (hv : R.freeV s v) : R.freeV s (A *ᵥ v) :=
  fun i => freeV.dot (hA i) hv

theorem freeM.mul (hA : R.freeM s A) (hB : R.freeM s B) : R.freeM s (A * B) :=
  fun i j => freeV.dot (hA i) (hB.transpose j)

theorem freeV.eq (hv : R.freeV s v) (x θ η) (h : ∀ i, R.lev i < s → θ i = η i) :
    R.ve x θ v = R.ve x η v :=
  funext fun i => hv i _ _ _ h

theorem freeM_iff : R.freeM s A ↔ ∀ x θ η, (∀ i, R.lev i < s → θ i = η i) →
    R.me x θ A = R.me x η A :=
  ⟨fun h _ _ _ e => Matrix.ext fun i j => h i j _ _ _ e,
    fun h i j _ _ _ e => congrArg (fun M : Mat 𝓒 => M i j) (h _ _ _ e)⟩

theorem freeM_one : R.freeM s 1 :=
  freeM_iff.mpr fun _ _ _ _ => by simp

theorem freeM.adjugate (hA : R.freeM s A) : R.freeM s A.adjugate :=
  freeM_iff.mpr fun _ _ _ e => by rw [me_adjugate, me_adjugate, freeM_iff.mp hA _ _ _ e]

theorem freeV.mono (hv : R.freeV s v) {t} (h : s ≤ t) : R.freeV t v :=
  fun i => (hv i).mono h

theorem freeM.mono (hA : R.freeM s A) {t} (h : s ≤ t) : R.freeM t A :=
  fun i j => (hA i j).mono h

end Realm

theorem sweep (a : R.A) (i x θ) :
    NearlyInternalOn (fun r : 𝓡 => R.eval x (θ + r • axis i) a) (uIcc 0 1) :=
  (R.regular_axis i _ θ a).ni.mono (subset_univ _)

namespace Realm

/-! ## Basic angular operators -/

section

variable {q : ℕ} {a b : R.A} {x : X} {i : ι}

theorem rate_pos (R : Realm X ι) (q) : 0 < R.rate q :=
  zero_lt_one.trans_le (R.one_le_rate q)

variable (R)

theorem d_comm (i j) (a : R.A) : R.d i (R.d j a) = R.d j (R.d i a) := by
  ext x θ
  simp only [R.eval_d]
  exact ((R.regular_eval x a).regAt Filter.univ_mem).dirDerivWithin_comm _ _

/-- Pay just the slot rate for one derivative; only need a bound on the line.
Use sharp interpolation on a segment in the allowed jet directions, of
length (sharp norm) reciprocal to the rate. -/
theorem axis_d {x : X} {a : R.A} {θ : Θ ι} {B : ℝ} (i)
    (h : ∀ r : 𝓡, ‖R.eval x (θ + r • axis i) a‖ ≤ B) :
    ‖R.eval x θ (R.d i a)‖ ≤ R.rate (R.lev i) * B := by
  obtain ⟨_, ha⟩ := R.jet _ (Realm.eval_mem a)
  have hp := rate_pos R (R.lev i)
  obtain ⟨t, ht⟩ := exists_norm_col_eq (inv_pos.mpr hp)
  have mem : t • axis i ∈ dirs R.lev R.rate := by
    intro j
    by_cases h : j = i
    · subst j; simp [axis, ht]
    · simpa [axis, h] using (inv_pos.mpr (rate_pos R (R.lev j))).le
  have imp := (R.regular_eval x a).interp_segment (x := θ) isOpen_univ (by simp)
    (fun _ _ _ => (ha _ _).mono_set (singleton_subset_iff.mpr mem))
    (fun _ _ _ => by rw [smul_smul]; exact h _)
    0 le_rfl (by simp)
  rw [zero_smul, add_zero] at imp
  have bound : ‖dirDerivWithin univ (t • axis i)
    (fun y => R.eval x y a) θ‖ ≤ B := imp.bound [_] (by simp)
  rwa [dirDerivWithin_smul_dir, ← R.eval_d, norm_smul, ht, inv_mul_le_iff₀ hp] at bound

variable {R}

omit [Fintype ι] in
theorem smul_axis (i : ι) (t : 𝓡) : t • axis i = Pi.single i t := by
  simp [axis, ← Pi.single_smul]

theorem intervalIntegral_d (i) (a : R.A) (x θ t) :
    intervalIntegral 0 t (fun s => R.eval x (θ + s • axis i) (R.d i a)) =
      R.eval x (θ + t • axis i) a - R.eval x θ a := by
  rw [intervalIntegral_eq_sub ((R.regular_axis i x θ a).ni.mono (subset_univ _))
      (fun _ _ => (R.deriv_axis ..).hasDerivWithinAt), zero_smul, add_zero]

theorem shift_of_free (ha : R.free q a) (hi : q ≤ R.lev i) (x θ) (s : 𝓡) :
    R.eval x (θ + s • axis i) a = R.eval x θ a := by
  apply ha
  intro j hj
  have : j ≠ i := fun e => (hj.trans_le hi).ne (congrArg R.lev e)
  simp [smul_axis, this]

theorem free_iff (R : Realm X ι) (q) (a : R.A) :
    R.free q a ↔ ∀ i, q ≤ R.lev i → R.d i a = 0 := by
  constructor
  · intro ha i hi
    ext x θ
    have h := R.deriv_axis i x θ a 0
    simp only [shift_of_free ha hi, zero_smul, add_zero] at h
    rw [map_zero]
    exact h.unique (hasDerivAt_const ..)
  intro ha x θ η e
  suffices Function.Periodic (fun z => R.eval x z a) (θ - η) by
    simpa only [add_sub_cancel] using this η
  rw [← Finset.univ_sum_single (θ - η)]
  refine Finset.sum_induction _ _ (fun _ _ => Function.Periodic.add_period)
    (fun z => by simp) fun i _ z => ?_
  rcases lt_or_ge (R.lev i) q with hi | hi
  · simp [e i hi]
  · apply sub_eq_zero.mp
    rw [← smul_axis, ← intervalIntegral_d]
    simp [ha i hi]

/-! ### Differentiating under a weighted, translated integral -/

theorem deriv_param {F G : 𝓡 → 𝓡 → 𝓒} {S T : Set 𝓡} (hS : OrdConnected S)
    {I : (𝓡 → 𝓒) → 𝓒} (hI : IsNIFunctional T I)
    (hf : NearlyInternalOn (fun p => F p.1 p.2) (S ×ˢ T))
    (hg : NearlyInternalOn (fun p => G p.1 p.2) (S ×ˢ T))
    (hd : ∀ t ∈ S, ∀ s ∈ T, HasDerivWithinAt (F · s) (G t s) S t) {t} (ht : t ∈ S) :
    HasDerivWithinAt (fun x => I (F x)) (I (G t)) S t := by
  obtain ⟨L, hL, he⟩ := hI.hasFDerivWithinAt (.of_convex hS.convex) hf
    (fun x hx s hs => (hd x hx s hs).hasFDerivWithinAt)
    (fun v => (NearlyInternalOn.const v).smul hg) ht
  simpa [he] using hL.hasDerivWithinAt

/-- If one symbol is given (at a site) by such an integral of another,
the same relation holds between their angular derivatives. Applies to both the
time primitive and convolution. -/
private theorem eval_d_intervalIntegral {l r : 𝓡} {p : 𝓡 → X} {w : 𝓡 → 𝓒} {z : 𝓡 → Θ ι}
    (hp : Tests R.alg p (uIcc l r)) (hw : NearlyInternalOn w (uIcc l r))
      (hz : NearlyInternalOn z (uIcc l r))
    (he : ∀ θ, R.eval x θ b = intervalIntegral l r (fun s => w s * R.eval (p s) (θ + z s) a))
    (i θ) :
    R.eval x θ (R.d i b) =
      intervalIntegral l r (fun s => w s * R.eval (p s) (θ + z s) (R.d i a)) := by
  let F c (t s : 𝓡) := w s * R.eval (p s) (θ + t • axis i + z s) c
  have ni c : NearlyInternalOn (fun v => F c v.1 v.2) (univ ×ˢ uIcc l r) :=
    (hw.comp NearlyInternalOn.id.snd (fun _ h => h.2)).mul
      ((hp _ (Realm.eval_mem c)).comp (NearlyInternalOn.id.snd.prod
        (((NearlyInternalOn.const θ).add (NearlyInternalOn.id.fst.smul (.const _))).add
          (hz.comp NearlyInternalOn.id.snd (fun _ h => h.2)))) (fun _ h => ⟨h.2, trivial⟩))
  have hd t s : HasDerivAt (F a · s) (F (R.d i a) t s) t := by
    simp only [F, add_right_comm θ _ (z s)]
    exact (R.deriv_axis ..).const_mul _
  have hb := R.deriv_axis i x θ b 0
  simp only [he] at hb
  have h := deriv_param ordConnected_univ (isNIFunctional_intervalIntegral l r) (ni _) (ni _)
    (fun _ _ _ _ => (hd _ _).hasDerivWithinAt) (mem_univ (0 : 𝓡))
  simpa [F] using hb.unique (hasDerivWithinAt_univ.mp h)

theorem P_d (R : Realm X ι) (i) (a : R.A) : R.P (R.d i a) = R.d i (R.P a) := by
  apply R.via
  intro T hT t ht θ
  rw [R.eval_P _ hT ht]
  have hp : Tests R.alg T.path (uIcc T.o t) :=
    fun f hf => (R.tests T hT f hf).mono (prod_mono (Tube.sub ht) subset_rfl)
  have hn : NearlyInternalOn (fun s => T.δ t s * T.speed s) (uIcc T.o t) := by
    rw [uIcc_of_le (Tube.le ht)]
    exact Tube.kernel_ni ht
  symm
  simpa [Tube.prim] using
    (eval_d_intervalIntegral hp hn (.const 0)
      (by simpa [Tube.prim] using R.eval_P a hT ht) i θ)

theorem tests_const (R : Realm X ι) (x : X) (S : Set 𝓡) : Tests R.alg (fun _ => x) S :=
  fun _ h => (R.reg _ h x).ni.after NearlyInternalOn.id.snd

/-! ### One-coordinate convolution

`Sends` is a partial operation. Realms need not be closed under arbitrary
rotations, but a slot angle may be rotated once later slots have been
averaged off. When applied to a symbol through the slot, `Sends` does return
a symbol through the slot.
-/

/-- Weight for a convolution step. Used examples: `1` for averaging,
`s` for a sawtooth primitive, and the Fourier weight. -/
structure Kernel where
  w : 𝓡 → 𝓒
  ni : NearlyInternal w
  cap : ∀ s ∈ uIcc (0 : 𝓡) 1, ‖w s‖ ≤ 1

/-- Convolution of `a` in coordinate `i` using `k` yields `b`. -/
def Sends (k : Kernel) (i : ι) (a b : R.A) : Prop :=
  ∀ x θ, R.eval x θ b = intervalIntegral 0 1 fun s => k.w s * R.eval x (θ + s • axis i) a

private theorem wt_bound (k : Kernel) {θ B}
    (ha : ∀ r : 𝓡, ‖R.eval x (θ + r • axis i) a‖ ≤ B) :
    ∀ s ∈ uIcc (0 : 𝓡) 1, ‖k.w s * R.eval x (θ + s • axis i) a‖ ≤ B :=
  fun s hs => um_mul_left (k.cap s hs) (ha _)

private theorem wt_ni (k : Kernel) (i) (a : R.A) (x θ) :
    NearlyInternalOn (fun s => k.w s * R.eval x (θ + s • axis i) a) (uIcc (0 : 𝓡) 1) :=
  (k.ni.mul (R.regular_axis i x θ a).ni).mono (subset_univ _)

theorem pack_intervalIntegral (F : 𝓡 → X → Θ ι → 𝓒)
    (hm : ∀ t ∈ Icc (0 : 𝓡) 1, F t ∈ R.alg)
    (hb : ∃ B, ∀ t ∈ Icc (0 : 𝓡) 1, ∀ x θ, ‖F t x θ‖ ≤ B)
    (hn : Joint R.alg F (Icc (0 : 𝓡) 1)) :
    ∃ a : R.A, ∀ x θ, R.eval x θ a = intervalIntegral 0 1 (fun s => F s x θ) :=
  ⟨Realm.pack _ (R.closed_intervalIntegral F hm hb hn), Realm.eval_pack _⟩

theorem send_exists (k : Kernel) (ha : R.free (R.lev i + 1) a) :
    ∃ b, Sends k i a b := by
  apply pack_intervalIntegral
  · exact fun t _ =>
      R.alg.smul_mem (R.closed_shift _ (Realm.eval_mem a) i ha t) (k.w t)
  · rw [← uIcc_of_le zero_le_one]
    exact ⟨‖a‖, fun _ ht x θ => wt_bound k (fun _ => Realm.eval_norm_le a x _) _ ht⟩
  · intro _ _ _ _ _ hp
    exact (k.ni.after NearlyInternalOn.id.fst).mul
      ((hp _ (Realm.eval_mem a)).comp
        (NearlyInternalOn.id.snd.fst.prod
          (NearlyInternalOn.id.snd.snd.add (NearlyInternalOn.id.fst.smul (.const _))))
        (fun _ h => ⟨h.2.1, trivial⟩))

namespace Sends

variable {k : Kernel}

theorem unique {c} (h : Sends k i a b) (g : Sends k i a c) : b = c :=
  A.ext fun x θ => (h x θ).trans (g x θ).symm

theorem axis_bound (h : Sends k i a b) {θ B}
    (ha : ∀ r : 𝓡, ‖R.eval x (θ + r • axis i) a‖ ≤ B) : ‖R.eval x θ b‖ ≤ B := by
  rw [h]
  exact norm_intervalIntegral_le_unit (wt_ni ..) (wt_bound k ha)

theorem bound (h : Sends k i a b) {B} (ha : R.At x a B) : R.At x b B :=
  fun _ => h.axis_bound fun _ => ha _

theorem d (h : Sends k i a b) j : Sends k i (R.d j a) (R.d j b) :=
  fun x => eval_d_intervalIntegral (tests_const R x _) (k.ni.mono (subset_univ _))
    (NearlyInternalOn.id.smul (.const _)) (h x) j

theorem zero : Sends k i (0 : R.A) 0 :=
  fun _ _ => by simp

theorem d_zero (h : Sends k i a b) {j} (ha : R.d j a = 0) : R.d j b = 0 :=
  (ha ▸ h.d j : Sends k i 0 (R.d j b)).unique zero

theorem free (h : Sends k i a b) (ha : R.free q a) : R.free q b :=
  (free_iff ..).mpr fun _ hj => h.d_zero ((free_iff ..).mp ha _ hj)

theorem add {a' b'} (h : Sends k i a b) (g : Sends k i a' b') :
    Sends k i (a + a') (b + b') := by
  intro x θ
  simp only [map_add, h x θ, g x θ, mul_add]
  exact (intervalIntegral_add (wt_ni ..) (wt_ni ..)).symm

theorem mul (h : Sends k i a b) {c} (hc : R.free (R.lev i) c) :
    Sends k i (c * a) (c * b) := by
  intro x θ
  simp only [map_mul, h x θ, shift_of_free hc le_rfl, ← mul_left_comm (R.eval x θ c)]
  exact (intervalIntegral_const_mul (wt_ni ..) _).symm

theorem smul (h : Sends k i a b) (z : 𝓒) : Sends k i (z • a) (z • b) := by
  simpa only [smul_mul_assoc, one_mul] using h.mul (Realm.free_one.smul z)

end Sends

/-- Convolution as an operator, after mapping into symbols through the slot. -/
theorem send_op (k : Kernel) {M : R.Op} (hm : ∀ a, R.free (R.lev i + 1) (M a)) :
    ∃ N : R.Op, ∀ a, Sends k i (M a) (N a) := by
  choose N h using fun a => send_exists k (hm a)
  refine ⟨⟨⟨N, ?_⟩, ?_⟩, h⟩
  · intro a b
    apply (h _).unique
    rw [map_add]
    exact (h a).add (h b)
  · intro z a
    apply (h _).unique
    rw [map_smul]
    exact (h a).smul z

/-! ### Average and sawtooth -/

def mean : Kernel := ⟨fun _ => 1, .const _, by simp⟩

theorem avg_iff : R.Average i a b ↔ Sends mean i a b := by
  simp [Realm.Average, Sends, mean]

theorem periodic_one (i x θ) (a : R.A) :
    R.eval x (θ + (1 : 𝓡) • axis i) a = R.eval x θ a := by
  rw [one_smul]
  exact R.periodic _ (Realm.eval_mem a) x i θ

private theorem no_oscillation (h : Sends mean i a b) : R.d i b = 0 := by
  ext x θ
  rw [avg_iff.mpr (h.d i) x θ, intervalIntegral_d, periodic_one, sub_self, map_zero]

def ramp : Kernel :=
  ⟨fun s => s • (1 : 𝓒), NearlyInternalOn.id.smul (.const _), fun s hs => by
    simpa [norm_smul] using dc_norm_step hs⟩

theorem Sends.ramp_eq (h : Sends ramp i a b) (x θ) :
    R.eval x θ b = intervalIntegral 0 1 fun s => s • R.eval x (θ + s • axis i) a := by
  simpa [ramp, smul_mul_assoc] using h x θ

theorem Sends.ramp_average (h : Sends ramp i a b) : R.Average i a (a - R.d i b) := by
  intro x θ
  -- `d b` = integral of `s • d a` = `a` minus the average.
  rw [map_sub, Sends.ramp_eq (h.d i), intervalIntegral_parts NearlyInternalOn.id (.const 1)
    (sweep a i x θ) (sweep (R.d i a) i x θ)
    (fun _ _ => (hasDerivAt_id _).hasDerivWithinAt)
    (fun _ _ => (R.deriv_axis ..).hasDerivWithinAt), periodic_one]
  simp

/-! ### Successive averaging gives the canonical cut

Follow a walk of averages like in `IsCut`, chosen here in decreasing slot
order. At each step the sawtooth argument applies: what we subtract is
the derivative of another symbol. We track this weakly, by testing against
any linear operator annihilating derivatives in slots `≥ q`.
-/

theorem isCut (R : Realm X ι) (q) : R.IsCut q (R.cut q) := by
  apply Classical.epsilon_spec
  -- `s` contains the as-yet unprocessed angles.
  suffices ∀ (s : Finset ι) (M : R.Op), R.Reached q M →
      (∀ j, j ∉ s → ∀ a, R.d j (M a) = 0) → ∃ M, R.IsCut q M from
    this Finset.univ 1 (fun _ h _ => h) (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro M hr hd
    by_cases done : ∀ i ∈ s, R.lev i < q
    · refine ⟨M, fun a => (free_iff ..).mpr fun j hj => ?_, hr⟩
      exact hd j (fun h => (done j h).not_ge hj) a
    push Not at done
    obtain ⟨k, hk, hqk⟩ := done
    obtain ⟨i, hi, max⟩ := s.exists_max_image R.lev ⟨k, hk⟩
    have hqi := hqk.trans (max k hk)
    have hm a : R.free (R.lev i + 1) (M a) :=
      (free_iff ..).mpr fun j hj => hd j (fun h => (max j h).not_gt hj) a
    obtain ⟨N, h⟩ := send_op mean hm
    apply ih _ (Finset.erase_ssubset hi) N
    · exact fun G start step =>
        step i hqi M N (hr G start step) hm (fun a => avg_iff.mpr (h a))
    · intro j hj a
      by_cases e : j = i
      · subst j; exact no_oscillation (h a)
      · exact (h a).d_zero (hd j (fun hj' => hj (Finset.mem_erase.mpr ⟨e, hj'⟩)) a)

variable (R)

theorem at_cut {x : X} {a : R.A} {B} (h : R.At x a B) (q) : R.At x (R.cut q a) B :=
  (isCut R q).walk (fun M => R.At x (M a) B) h fun _ _ _ _ ih _ step =>
    (avg_iff.mp (step a)).bound ih

theorem cut_free (ha : R.free q a) : R.cut q a = a := by
  apply (isCut R q).walk (fun M => M a = a) rfl
  intro i hi M N ih _ step
  ext x θ
  simp [step a x θ, ih, shift_of_free ha hi]

theorem cut_d (q j) (a : R.A) : R.cut q (R.d j a) = R.d j (R.cut q a) := by
  apply (isCut R q).walk (fun M => M (R.d j a) = R.d j (M a)) rfl
  intro _ _ _ _ ih _ step
  apply (avg_iff.mp (step _)).unique
  rw [ih]
  exact (avg_iff.mp (step a)).d _

theorem cut_kill (R : Realm X ι) (q i) (hi : q ≤ R.lev i) (a) :
    R.cut q (R.d i a) = 0 :=
  (cut_d ..).trans ((free_iff ..).mp ((isCut R q).free a) i hi)

theorem cut_preserves (q) (L : R.Op)
    (h : ∀ i, q ≤ R.lev i → ∀ a, L (R.d i a) = 0) (a) : L (R.cut q a) = L a := by
  apply (isCut R q).walk (fun M => L (M a) = L a) rfl
  intro i hi M N ih through step
  obtain ⟨b, send⟩ := send_exists ramp (through a)
  have hb := send.ramp_average
  rw [(avg_iff.mp (step a)).unique (avg_iff.mp hb), map_sub, h i hi, sub_zero, ih]

theorem cut_comm (q) (L : R.Op)
    (h : ∀ i, q ≤ R.lev i → ∀ a, L (R.d i a) = R.d i (L a))
    (a) : R.cut q (L a) = L (R.cut q a) := by
  -- With C = cut: C L = C L C by sawtooth, then C L C = L C since L preserves free.
  have hp := R.cut_preserves q ((R.cut q).comp L)
    (fun i hi a => by rw [LinearMap.comp_apply, h i hi, cut_kill R _ _ hi]) a
  refine hp.symm.trans (R.cut_free ((free_iff ..).mpr fun i hi => ?_))
  rw [← h i hi, ← cut_d, cut_kill R _ _ hi, map_zero]

theorem cut_mul (ha : R.free q a) (b) : R.cut q (a * b) = a * R.cut q b := by
  refine R.cut_comm q (LinearMap.mulLeft 𝓒 a) ?_ b
  intro i hi c
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, R.d_mul,
    (free_iff ..).mp ha i hi, zero_mul, zero_add]

end

variable {s : ℕ} {a : R.A} {v : Vec R.A}

theorem free.d_eq_zero (ha : R.free s a) {i} (hi : s ≤ R.lev i) : R.d i a = 0 :=
  (R.free_iff ..).mp ha i hi

theorem free.d (ha : R.free s a) (i) : R.free s (R.d i a) :=
  (R.free_iff ..).mpr fun _ hi => by rw [R.d_comm, ha.d_eq_zero hi, map_zero]

theorem free.prim (ha : R.free s a) : R.free s (R.P a) :=
  (R.free_iff ..).mpr fun _ hi => by rw [← R.P_d, ha.d_eq_zero hi, map_zero]

theorem freeV.prim (hv : R.freeV s v) : R.freeV s (vec R.P v) :=
  fun i => (hv i).prim

end Realm

/-! Some direct consequences for `part`. -/

namespace Realm

variable (R : Realm X ι)

theorem at_d {x a B} (h : R.At x a B) (i) : R.At x (R.d i a) (R.rate (R.lev i) * B) :=
  fun _ => R.axis_d i (fun _ => h _)

theorem norm_d (a : R.A) (i) : ‖R.d i a‖ ≤ R.rate (R.lev i) * ‖a‖ :=
  Realm.norm_le (mul_nonneg (rate_pos R _).le (norm_nonneg _))
    (fun x => R.at_d (Realm.eval_norm_le a x) i)

theorem free_cut (q a) : R.free q (R.cut q a) := (R.isCut q).free a

theorem cut_cut (p q a) : R.cut p (R.cut q a) = R.cut (min p q) a := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, R.cut_comm p (R.cut q) (fun i _ => R.cut_d q i)]
    exact R.cut_free ((R.free_cut _ _).mono h)
  · rw [min_eq_right h]
    exact R.cut_free ((R.free_cut _ _).mono h)

theorem at_part {x a B} (h : R.At x a B) (b q) : R.At x (R.part b q a) B := by
  unfold part
  split
  · exact R.at_cut h _
  intro θ
  rw [LinearMap.sub_apply, map_sub]
  exact um_sub (R.at_cut h _ _) (R.at_cut h _ _)

theorem free_part (b q a) : R.free (q + 1) (R.part b q a) := by
  suffices R.cut (q + 1) (R.part b q a) = R.part b q a from
    this ▸ R.free_cut _ (R.part b q a)
  unfold part
  split <;> simp [R.cut_cut]

theorem part_comm (b q) (L : R.Op)
    (h : ∀ i, q ≤ R.lev i → ∀ a, L (R.d i a) = R.d i (L a)) (a) :
    R.part b q (L a) = L (R.part b q a) := by
  have h₀ := R.cut_comm q L h
  have h₁ := R.cut_comm (q + 1) L (fun i hi => h i (Nat.le_of_succ_le hi))
  unfold part
  split <;> simp [h₀, h₁]

theorem cut_part {b p q} (hp : b < p) (a) :
    R.cut p (R.part b q a) = if q < p then R.part b q a else 0 := by
  split
  · exact R.cut_free ((R.free_part b q a).mono (by omega : q + 1 ≤ p))
  · rw [part, ite_eq_right (by omega), LinearMap.sub_apply, map_sub, R.cut_cut, R.cut_cut,
        min_eq_left (by omega), min_eq_left (by omega), sub_self]

theorem part_part {b p q} (hp : b ≤ p) (hq : b ≤ q) (a) :
    R.part b p (R.part b q a) = if p = q then R.part b q a else 0 := by
  rw [part]
  split
  · rw [R.cut_part (by omega)]
    simp only [show q < p + 1 ↔ p = q by omega]
  · rw [LinearMap.sub_apply, R.cut_part (by omega), R.cut_part (by omega)]
    split_ifs <;> first | omega | simp

theorem sum_part {b} (h : b < R.n) (a) :
    ∑ q ∈ Finset.Ico b R.n, R.part b q a = a := by
  suffices ∀ k, b < k → ∑ q ∈ Finset.Ico b k, R.part b q a = R.cut k a from
    (this R.n h).trans (R.cut_free (R.free_n a))
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp [part]
  | @succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, part, ite_eq_right (by omega),
        LinearMap.sub_apply]
    abel

end Realm

/-! ## Longitude primitives -/

open Realm

/-- Sawtooth primitive through slot. -/
structure Saw (i : ι) (a φ : R.A) : Prop where
  free : R.free (R.lev i + 1) φ
  slope : R.d i φ = a
  sends : Sends ramp i a φ

variable {a φ : R.A} {i : ι} {θ : Θ ι}

lemma Saw.eval (h : Saw i a φ) (x θ) :
    R.eval x θ φ = intervalIntegral 0 1 fun r => r • R.eval x (θ + r • axis i) a :=
  h.sends.ramp_eq x θ

lemma Saw.bound (saw : Saw i a φ) {x B}
    (ha : ∀ r : 𝓡, ‖R.eval x (θ + r • axis i) a‖ ≤ B) :
    ‖R.eval x θ φ‖ ≤ B :=
  saw.sends.axis_bound ha

lemma still_iff : Still i a ↔ Sends mean i a 0 := by
  simp [Still, ← avg_iff, Average, eq_comm]

lemma Still.saw (h : Still i a) (fr : R.free (R.lev i + 1) a) : ∃ φ, Saw i a φ := by
  obtain ⟨φ, r⟩ := send_exists ramp fr
  have avg := avg_iff.mp r.ramp_average
  exact ⟨φ, r.free fr, (sub_eq_zero.mp (avg.unique (still_iff.mp h))).symm, r⟩

lemma Still.times (h : Still i a) {z} (hz : R.free (R.lev i) z) : Still i (z * a) :=
  still_iff.mpr (by simpa using (still_iff.mp h).mul hz)

lemma Still.zero (h : Still i a) (fr : R.free (R.lev i + 1) a) :
    R.cut (R.lev i) a = 0 := by
  obtain ⟨φ, s⟩ := h.saw fr
  rw [← s.slope, cut_d]
  exact (R.free_cut _ _).d_eq_zero le_rfl

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
