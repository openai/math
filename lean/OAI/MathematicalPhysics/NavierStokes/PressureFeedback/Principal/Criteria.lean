module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Shear


open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set Realm Matrix
open scoped FastCol Matrix Matrix.Norms.Elementwise Fast

set_option autoImplicit false

variable [Scale]

/-! ## Columns and wedge disparity -/

def up : Vec 𝓒 := Pi.single 2 1

@[scoped trop_rule] lemma up_size : ‖up‖ = 1 := by rw [up, Pi.norm_single, norm_one]

@[scoped trop_rule] lemma wedge (x y : Vec 𝓒) : ‖x ⨯₃ y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa only [crossHat_mulVec, norm_crossHat] using norm_mulVec_le (crossHat x) y

/-- Highly anisotropic budget. At most one tall column of `F`
(`Z` possibly very high); transverse columns bounded by γ;
transported vertical (cross product of those columns) not too short. -/
structure Columns (F C : Mat 𝓒) (γ Z : ℝ) : Prop where
  short (i) (hi : i ≠ 2) : ‖Fᵀ i‖ ≤ γ
  height : ‖F‖ ≤ Z
  lower : 1 ≤ γ * ‖C *ᵥ up‖

namespace Columns

variable {F C : Mat 𝓒} {γ Z : ℝ} (h : Columns F C γ Z)
include h

lemma cap (cof : C = F.adjugateᵀ) : ‖C‖ ≤ γ * Z := by
  have : 0 ≤ γ * Z := by trop [h.short 0 (by decide), h.height]
  have all (i) : ‖Fᵀ i‖ ≤ Z :=
    (norm_le_pi_norm (Fᵀ : _ → _ → _) i).trans
      ((norm_transpose F).trans_le h.height)
  rw [cof, norm_transpose]
  refine (pi_norm_le_iff_of_nonneg this).mpr fun i => ?_
  rw [adjugate_eq_cross]
  by_cases e : i + 1 = 2
  · trop [all (i + 1), h.short (i + 2) (by omega)]
  · trop [h.short _ e, all (i + 2)]

lemma horizontal {x : Vec 𝓒} (hx : x 2 = 0) : ‖F *ᵥ x‖ ≤ γ * ‖x‖ := by
  have : 0 ≤ γ := (norm_nonneg _).trans (h.short 0 (by decide))
  rw [← vecMul_transpose, vecMul_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  by_cases e : i = 2
  · rw [e, hx, zero_smul, norm_zero]
    positivity
  · trop [h.short i e, norm_le_pi_norm x i]

lemma compare (cof : C = F.adjugateᵀ) {k}
    (close : γ ^ 2 * Z * ‖k - up‖ < 1) : ‖C *ᵥ k‖ = ‖C *ᵥ up‖ := by
  apply um_eq_of_near
  rw [← mulVec_sub]
  trop [h.cap cof, h.lower, h.height, close]

/-- Suppose a covector is so close to vertical that under cofactor
transport it is still close (paying `Z`). Project out that transported
direction from the transported vertical. Now the error relative to
the latter is controlled by the *original* tilt times γ³, **without**
the `Z` loss: compute wedge by `cross_mulVec`, so paying only for
`F` on horizontals. -/
lemma project (cof : C = F.adjugateᵀ) (det : F.det = 1) {k}
    (close : γ ^ 2 * Z * ‖k - up‖ < 1)
    (ell : let b := C *ᵥ k; ‖b ⬝ᵥ b‖ = ‖b‖ ^ 2) :
    ∃ η : 𝓒, ‖η‖ ≤ 1 ∧
      ‖C *ᵥ (up - η • k)‖ ≤ γ ^ 3 * ‖k - up‖ * ‖C *ᵥ k‖ := by
  let a := C *ᵥ up; let b := C *ᵥ k
  have ha : 1 ≤ γ * ‖a‖ := h.lower
  have eq : ‖b‖ = ‖a‖ := h.compare cof close
  have small : ‖a ⨯₃ b‖ ≤ γ * ‖k - up‖ := by
    have vol : Cᵀ.adjugate = F := by
      rw [cof, transpose_transpose, adjugate_adjugate _ (by decide), det, one_pow, one_smul]
    have sub : up ⨯₃ k = up ⨯₃ (k - up) := by simp
    rw [cross_mulVec, vol, sub]
    have z : (up ⨯₃ (k - up)) 2 = 0 := by
      simpa only [up, single_dotProduct, one_mul] using dot_self_cross up (k - up)
    trop [h.horizontal z, ha]
  change ‖b ⬝ᵥ b‖ = ‖b‖ ^ 2 at ell
  have nz : b ⬝ᵥ b ≠ 0 := norm_pos_iff.mp (by trop [ha, eq, ell])
  let η := (a ⬝ᵥ b) / (b ⬝ᵥ b)
  refine ⟨η, ?_, ?_⟩
  · unfold η
    rw [norm_div]
    trop [eq, ell]
  · rw [mulVec_sub, mulVec_smul]
    change ‖a - η • b‖ ≤ _ * ‖b‖
    have scale : (b ⬝ᵥ b) • (a - η • b) = b ⨯₃ (a ⨯₃ b) := by
      rw [smul_sub, cross_cross_eq_smul_sub_smul', smul_smul, mul_div_cancel₀ _ nz]
    trop [ha, eq, small, ell, congrArg norm scale]

end Columns

/-! ## Shift dominance or tilt control -/

variable {X ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Realm X ι}

variable {p : Packet R} {s : Stack R} {q : ℕ}
variable {T : Tube X} {f : Fiber p p.b T} {γ : ℝ} {L : Set 𝓡}
variable {t : 𝓡} {θ : Θ ι} {i : ι} {k : Vec 𝓒} {ρ : 𝓒}

/-- A line-aperture certificate compatible with the shear. -/
structure Pitch (f : Fiber p p.b T) (s : Stack R) (i : ι) (k : Vec 𝓒) : Prop where
  line : f.Line i k
  real : star k = k
  one : k 2 = 1
  rowH : ∀ t ∈ T.I, ∀ θ ∈ f.circle, Row (f.me t θ (s.H p.b)) k
  rowJ : ∀ t ∈ T.I, ∀ θ ∈ f.circle, Row (f.me t θ (s.J p.b)) k

/-- One pitched shear, with prices on both adjacent nodes. -/
structure Sight (f : Fiber p p.b T) (s : Stack R) (i : ι) (k : Vec 𝓒)
    (L : Set 𝓡) (γ : ℝ) : Prop where
  raw : p.Layer s p.b
  pitch : Pitch f s i k
  one : 1 ≤ γ
  left : Breeze f (s.N p.b) L γ
  right : Breeze f (s.N (p.b + 1)) L γ

lemma Row.eq {A : Mat 𝓒} (h : Row A k) (h1 : k 2 = 1) : A = vecMulVec (Aᵀ 2) k := by
  obtain ⟨_, rfl⟩ := h
  ext
  simp [vecMulVec_apply, h1]

/-- Uniform tilt control: after parent transport, shift differs from
a single multiple (fixed for the fiber) of slope by tiny fraction
of slope. -/
def See (f : Fiber p p.b T) (s : Stack R) (k : Vec 𝓒)
    (L : Set 𝓡) (γ : ℝ) (η : 𝓒) : Prop :=
  ∀ t ∈ T.I ∩ L, ∀ θ ∈ f.circle,
    let C := f.me t θ (s.N p.b).C
    ‖C *ᵥ (f.xi - η • k)‖ ≤ ‖C *ᵥ k‖ / γ ^ 101

namespace Sight
variable (h : Sight f s i k L γ)
include h

theorem same (ht : t ∈ T.I) (hθ : θ ∈ f.circle) :
    f.me t θ (s.N (p.b + 1)).C *ᵥ k = f.me t f.center (s.N p.b).C *ᵥ k := by
  obtain ⟨l, hl⟩ := h.pitch.rowH _ ht _ hθ
  rw [(h.raw.turn _ _).fixed hl, f.matrix h.raw.parent.freeC hθ]

lemma large (plan : Plan f (s.N (p.b + 1)) L)
    (ratio : ∀ t ∈ T.I ∩ L, ∀ θ ∈ f.circle,
      let C := f.me t θ (s.N (p.b + 1)).C
      γ ^ 100 * R.rate p.b * ‖C *ᵥ k‖ ≤ ‖C *ᵥ f.xi‖) :
    f.Large (s.N (p.b + 1)) L γ where
  toBreeze := h.right
  plan := plan
  ratio := by
    refine ⟨i, k, h.pitch.line, fun t ht θ hθ β hb => ?_⟩
    rw [h.same ht.1 hθ, ← h.same ht.1 hb]
    trop [h.one, ratio t ht β hb]

variable {Z : ℝ} (xi : f.xi = ρ • up) (close : γ ^ 2 * Z * ‖k - up‖ < 1)
include xi close

/-- Large-shift dominance from the child anisotropic column condition. -/
lemma large_columns (plan : Plan f (s.N (p.b + 1)) L) (rate : γ ^ 100 * R.rate p.b ≤ ‖ρ‖)
    (col : ∀ t ∈ T.I ∩ L, ∀ θ ∈ f.circle,
      Columns (f.me t θ (s.N (p.b + 1)).F) (f.me t θ (s.N (p.b + 1)).C) γ Z) :
    f.Large (s.N (p.b + 1)) L γ := by
  apply h.large plan
  intro t ht θ hθ C
  rw [xi, mulVec_smul, norm_smul, (col t ht θ hθ).compare _ close]
  · exact mul_le_mul_of_nonneg_right rate (norm_nonneg _)
  · rw [Frame.C, me_transpose, me_adjugate]

/-- Simultaneous control of tilt on a fiber,
from the parent anisotropic column condition. -/
lemma see_columns
    (col : ∀ t ∈ T.I ∩ L,
      Columns (f.me t f.center (s.N p.b).F) (f.me t f.center (s.N p.b).C) γ Z)
    (small : γ ^ 106 * ‖ρ‖ * ‖k - up‖ ≤ 1) :
    ∃ η, ‖η‖ ≤ ‖ρ‖ ∧ See f s k L γ η := by
  by_cases ne : (T.I ∩ L).Nonempty
  swap
  · exact ⟨ρ, le_rfl, fun t ht => (ne ⟨t, ht⟩).elim⟩
  obtain ⟨r, hr⟩ := ne
  -- Pick on one ray at one time; transport.
  obtain ⟨η, bound, proj⟩ := (col _ hr).project
    (by rw [Frame.C, me_transpose, me_adjugate])
    (h.raw.parent.det _ _) close (h.raw.parent.elliptic _ _ _ h.pitch.real)
  refine ⟨ρ * η, by trop [bound], ?_⟩
  intro t ht θ hθ
  dsimp only
  rw [f.matrix h.raw.parent.freeC hθ, xi, ← smul_smul, ← smul_sub, mulVec_smul, norm_smul]
  trop [proj, h.one, small,
    h.left.travels.compare h.raw.parent hr ht f.mem (up - η • k),
    h.left.travels.compare h.raw.parent ht hr f.mem k]

omit close
variable {η : 𝓒} (see : See f s k L γ η)
include see

omit xi in
theorem shear (ht : t ∈ T.I ∩ L) : f.Shear s γ k η t := by
  intro θ hθ
  obtain ⟨r, er⟩ := h.pitch.rowH _ ht.1 _ hθ
  have el := (h.pitch.rowJ _ ht.1 _ hθ).eq h.pitch.one
  have size := (h.raw.turn _ _).size er el h.pitch.real
    (h.left.curl _ ht _ hθ) (h.right.curl _ ht _ hθ)
  exact ⟨el, size, by trop [size, h.one, see t ht θ hθ]⟩

theorem slim (ht : t ∈ T.I ∩ L) (hθ : θ ∈ f.circle) :
    ‖ρ‖ * ‖f.ev t θ (s.J p.b 2 2)‖ ≤ (γ ^ 100)⁻¹ := by
  obtain ⟨el, _, small⟩ := h.shear see ht θ hθ
  have bound := (dot_norm_le ..).trans small
  rw [(h.raw.parent.point _ _).pair, xi, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, tangent (h.raw.turn _ _).traceJ el, smul_zero, sub_zero,
    norm_smul, up, dotProduct_single, mul_one] at bound
  exact bound

end Sight

/-! ## Preparing the gauge -/

variable {a b φ ψ : R.A}

/-- Test paths on the real interval, not including any continuation. -/
structure Base (R : Realm X ι) (E : Type) where
  I : Set 𝓡
  interval : OrdConnected I
  path : E → 𝓡 → X
  ni (e : E) : Tests R.alg (path e) I
  ext {a b : R.A} : (∀ e t, t ∈ I → ∀ θ, R.eval (path e t) θ a = R.eval (path e t) θ b) → a = b

namespace Base

variable {E : Type} (w : Base R E)

abbrev ev (e : E) (t : 𝓡) := R.eval (w.path e t)

def Rate (a b : R.A) : Prop :=
  ∀ e θ, ∀ t ∈ w.I, HasDerivWithinAt (fun r => w.ev e r θ a) (w.ev e t θ b) w.I t

/-- Can certify motion on the base paths. -/
def TestsMoves : Prop := ∀ a b, w.Rate a b → Moves a b

lemma along (a : R.A) (e θ) : NearlyInternalOn (fun r => w.ev e r θ a) w.I :=
  (w.ni e _ (eval_mem a)).comp (NearlyInternalOn.id.prod (.const _)) (fun _ h => ⟨h, trivial⟩)

variable {w}

lemma Rate.ftc (m : w.Rate a b) {s} (hs : s ∈ w.I) (ht : t ∈ w.I) (e θ) :
    w.ev e t θ a - w.ev e s θ a = intervalIntegral s t (fun r => w.ev e r θ b) := by
  have sub := w.interval.uIcc_subset hs ht
  exact (intervalIntegral_eq_sub ((w.along a e θ).mono sub)
    (fun _ h => (m e θ _ (sub h)).mono sub)).symm

lemma Rate.saw (m : w.Rate a b) (A : Saw i a φ) (B : Saw i b ψ) : w.Rate φ ψ := by
  intro e θ t ht
  simp only [A.eval, B.eval]
  let F c (t s : 𝓡) := s • w.ev e t (θ + s • axis i) c
  have n c : NearlyInternalOn (fun p => F c p.1 p.2) (w.I ×ˢ uIcc 0 1) :=
    NearlyInternalOn.id.snd.smul <| (w.ni e _ (eval_mem c)).comp
      (NearlyInternalOn.id.fst.prod
        ((NearlyInternalOn.const θ).add (NearlyInternalOn.id.snd.smul (.const _))))
      (fun _ h => ⟨h.1, trivial⟩)
  exact deriv_param w.interval (isNIFunctional_intervalIntegral 0 1) (n a) (n b)
    (fun _ h s _ => (m e (θ + s • axis i) _ h).const_smul s) ht

lemma Rate.times (m : w.Rate a b) {z : R.A}
    (hz : w.Rate z 0) : w.Rate (z * a) (z * b) := by
  intro e θ t ht
  simp only [map_mul]
  have := (hz e θ t ht).mul (m e θ t ht)
  rwa [map_zero, zero_mul, zero_add] at this

lemma Rate.neg (m : w.Rate a b) : w.Rate (-a) (-b) := by
  intro e θ t ht
  simp_rw [map_neg]
  exact (m e θ t ht).neg

def Real (w : Base R E) (a : R.A) :=
  ∀ e t, t ∈ w.I → ∀ θ, star (w.ev e t θ a) = w.ev e t θ a

lemma Real.mul (ha : w.Real a) (hb : w.Real b) : w.Real (a * b) := by
  intro e t ht θ
  rw [map_mul, star_mul', ha _ _ ht, hb _ _ ht]

lemma Real.neg (ha : w.Real a) : w.Real (-a) := by
  intro _ _ ht _
  rw [map_neg, star_neg, ha _ _ ht]

lemma Real.saw (h : w.Real a) (s : Saw i a φ) : w.Real φ := by
  intro e t ht θ
  rw [star_eq_iff, s.eval, ← intervalIntegral_clm (NearlyInternalOn.id.smul (sweep a i _ θ))]
  simp only [map_smul, star_eq_iff.mp (h e t ht _), smul_zero]
  simp

lemma Real.d (h : w.Real a) (j) : w.Real (R.d j a) := by
  intro e t ht θ
  have d := cim.hasFDerivAt.comp_hasDerivAt (0 : 𝓡)
    (R.deriv_axis j (w.path e t) θ a 0)
  simp only [Function.comp_def, star_eq_iff.mp (h e t ht _), zero_smul, add_zero] at d
  exact star_eq_iff.mpr (d.unique (hasDerivAt_const _ _))

lemma wave_deriv {z : 𝓡 → 𝓒} {v} {S : Set 𝓡} (h : HasDerivWithinAt z v S t)
    (r : star v = v) :
    HasDerivWithinAt (fun s => wave (cre (z s))) (cI * v * wave (cre (z t))) S t := by
  have d := (hasDerivAt_wave _).scomp_hasDerivWithinAt t
    (cre.hasFDerivAt.comp_hasDerivWithinAt t h)
  rwa [Algebra.smul_def, ofReal_cre r, ← _root_.mul_assoc, mul_comm v] at d

/-- Unit-price symbol for the exponential of a real phase. -/
structure Spark (w : Base R E) (φ U : R.A) : Prop where
  bound : ‖U‖ ≤ 1
  eq (e t) (ht : t ∈ w.I) (θ) : w.ev e t θ U = wave (cre (w.ev e t θ φ))

namespace Spark
variable {U : R.A} (u : w.Spark φ U)
include u

lemma inv {V} (v : w.Spark (-φ) V) : U * V = 1 :=
  w.ext fun _ _ ht _ => by
    rw [map_mul, map_one, u.eq _ _ ht, v.eq _ _ ht, map_neg, map_neg, ← wave_add,
      add_neg_cancel, wave_zero]

lemma rate (d : w.Rate φ ψ) (r : w.Real ψ) : w.Rate U (cI • ψ * U) := by
  intro e θ t ht
  rw [map_mul, map_smul, smul_eq_mul, u.eq _ _ ht]
  exact (wave_deriv (d e θ t ht) (r _ _ ht _)).congr_of_mem (fun _ h => u.eq _ _ h θ) ht

lemma d (r : w.Real φ) (j) : R.d j U = cI • R.d j φ * U := by
  refine w.ext fun e t ht θ => ?_
  have der := wave_deriv
    (hasDerivWithinAt_univ.mpr (R.deriv_axis j (w.path e t) θ φ 0)) (r.d j e t ht _)
  have dU := R.deriv_axis j (w.path e t) θ U 0
  simp only [u.eq _ _ ht, zero_smul, add_zero] at der dU
  rw [map_mul, map_smul, smul_eq_mul, u.eq _ _ ht]
  exact dU.unique (hasDerivWithinAt_univ.mp der)

lemma free (r : w.Real φ) (fr : R.free q φ) : R.free q U :=
  (R.free_iff ..).mpr fun j hj => by rw [u.d r, fr.d_eq_zero hj, smul_zero, zero_mul]

end Spark
end Base

variable {E : Type} {w : Base R E}

def factor (p : Packet R) := -p.ξ p.b 2

/-- The moderately shifted slot. Hypotheses for gauging, over the
**whole** workspace. In RR this includes weak fibers. No need for
tilt here -- we can use that separately on the fibers that need it. -/
structure Tunable (w : Base R E) (p : Packet R) (s : Stack R) (i : ι) : Prop where
  raw : p.Layer s p.b
  slot : R.lev i = p.b
  vertical (x θ) : let v := R.ve x θ (p.ξ p.b); v = v 2 • up
  size (x θ) : ‖R.ve x θ (p.ξ p.b)‖ ≤ p.C
  pitch (T : Tube X) (hT : T ∈ R.tubes) (f : Fiber p p.b T) : ∃ k, Pitch f s i k
  stillH (r c) : Still i (s.H p.b r c)
  stillJ (r c) : Still i (s.J p.b r c)
  realH : w.Real (s.H p.b 2 2)
  realJ : w.Real (s.J p.b 2 2)
  flow : w.Rate (s.H p.b 2 2) (s.J p.b 2 2)
  fixed : w.Rate (p.ξ p.b 2) 0
  tests : w.TestsMoves

/-- Gauge phase and its rate without yet forming the exponential.
Given simply by longitude ramp integrals, also along the tubes. -/
structure Tone (w : Base R E) (p : Packet R) (s : Stack R)
    (i : ι) (φ ψ : R.A) : Prop extends Tunable w p s i where
  phase : Saw i (factor p * s.H p.b 2 2) φ
  rate : Saw i (factor p * s.J p.b 2 2) ψ

lemma Tunable.tone (h : Tunable w p s i) : ∃ φ ψ, Tone w p s i φ ψ := by
  have fr : R.free 0 (factor p) := by
    intro x θ β hθ
    rw [factor, map_neg, map_neg, h.raw.here.xi.free 2 x θ β hθ]
  have fr' := fr.mono (Nat.zero_le (p.b + 1))
  replace fr := fr.mono (Nat.zero_le (R.lev i))
  obtain ⟨φ, phase⟩ := ((h.stillH 2 2).times fr).saw
    (by rw [h.slot]; exact fr'.mul (h.raw.rippleH.free 2 2))
  obtain ⟨ψ, rate⟩ := ((h.stillJ 2 2).times fr).saw
    (by rw [h.slot]; exact fr'.mul (h.raw.rippleJ.free 2 2))
  exact ⟨φ, ψ, h, phase, rate⟩

namespace Tone
variable (h : Tone w p s i φ ψ)
include h

lemma real_factor : w.Real (factor p) :=
  Base.Real.neg fun _ _ _ _ => congrFun (h.raw.here.xi.real _ _) 2

lemma real : w.Real φ := (h.real_factor.mul h.realH).saw h.phase

lemma derivative : w.Rate φ ψ := by
  have fixed : w.Rate (factor p) 0 := by simpa [factor] using h.fixed.neg
  exact (h.flow.times fixed).saw h.phase h.rate

lemma bound : ‖ψ‖ ≤ p.C ^ 10 := by
  refine R.norm_le (by trop [h.raw.price]) fun x θ => h.rate.bound fun r => ?_
  rw [map_mul, factor, map_neg, norm_mul, norm_neg]
  generalize θ + r • axis i = η
  have a := (norm_le_pi_norm (R.ve x η (p.ξ p.b)) 2).trans (h.size x η)
  have b : ‖(R.me x η (s.J p.b)) 2 2‖ ≤ p.C ^ 8 :=
    (norm_entry_le_entrywise_sup_norm _).trans (h.raw.sizeJ x η)
  rw [ve_apply] at a
  rw [me_apply] at b
  trop [a, b, h.raw.price]

lemma tiny (hT : T ∈ R.tubes) (g : Sight f s i k L γ)
    {η} (see : See f s k L γ η)
    (ht : t ∈ T.I ∩ L) (hθ : θ ∈ f.circle) :
    ‖f.ev t θ ψ‖ ≤ (γ ^ 100)⁻¹ ∧ ‖f.ev t θ (R.d i ψ)‖ ≤ (γ ^ 100)⁻¹ := by
  have bnd β (hb : β ∈ f.circle) :
      ‖f.ev t β (factor p * s.J p.b 2 2)‖ ≤ (γ ^ 100)⁻¹ := by
    rw [map_mul, factor, map_neg, norm_mul, norm_neg, ← ve_apply,
      f.ve_xi g.raw.here hT ht.1]
    exact g.slim (h.vertical _ _) see ht hb
  rw [h.rate.slope]
  exact ⟨h.rate.bound (fun r => bnd _ (f.shift hθ h.slot r)), bnd _ hθ⟩

private lemma at_line (x θ) {A} (hA : A ∈ ({s.H p.b, s.J p.b} : Set _)) :
    ∃ k, R.me x θ A = vecMulVec ((R.me x θ A)ᵀ 2) k ∧
      (R.me x θ A).trace = 0 ∧
      ∀ a, R.free (p.b + 1) a →
        R.ve x θ (grad (p.D₀ p.b) a) = R.eval x θ (R.d i a) • k := by
  obtain ⟨T, hT, t, ht, rfl⟩ := R.cover x
  let f : Fiber p p.b T := ⟨θ⟩
  obtain ⟨k, g⟩ := h.pitch T hT f
  have ht' := h.raw.turn (T.path t) θ
  have e a ha := g.line.grad₀ (a := a) ha ht f.mem
  rcases hA with rfl | rfl
  · exact ⟨k, (g.rowH _ ht _ f.mem).eq g.one, ht'.traceH, e⟩
  · exact ⟨k, (g.rowJ _ ht _ f.mem).eq g.one, ht'.traceJ, e⟩

private lemma annihilate {A} (hA : A ∈ ({s.H p.b, s.J p.b} : Set _))
    (a : R.A) (ha : R.free (p.b + 1) a) :
    Aᵀ *ᵥ grad (p.D₀ p.b) a = 0 := by
  apply vec_ext
  intro x θ
  obtain ⟨k, el, tr, line⟩ := h.at_line x θ hA
  rw [ve_mulVec, me_transpose, line _ ha, el, transpose_vecMulVec, outer_mulVec,
    dotProduct_smul, tangent tr el, smul_zero, zero_smul, map_zero]

private lemma chain {A} (hA : A ∈ ({s.H p.b, s.J p.b} : Set _))
    {u v : R.A} (hu : R.free (p.b + 1) u)
    (d : R.d i u = cI • (factor p * A 2 2) * v) (j) :
    p.D₀ p.b j u = - cI • (v * (Aᵀ *ᵥ p.ξ p.b) j) := by
  ext x θ
  obtain ⟨k, el, _, line⟩ := h.at_line x θ hA
  refine (congrFun (line u hu) j).trans ?_
  rw [d, map_mul, map_smul, map_mul, map_smul, map_mul]
  conv_rhs => rw [← ve_apply]
  rw [ve_mulVec, me_transpose, h.vertical, el, transpose_vecMulVec, outer_mulVec, dotProduct_smul,
    up, dotProduct_single, mul_one, factor, map_neg]
  simp only [Pi.smul_apply, transpose_apply, me_apply, ve_apply, smul_eq_mul]
  ring

/-- Given symbol exponentials, build an exact gauge. -/
lemma gauge {U V} (u : w.Spark φ U) (v : w.Spark (-φ) V) :
    ∃ g : Gauge p s, g.α = cI • ψ := by
  have f : R.free (p.b + 1) φ := by rw [← h.slot]; exact h.phase.free
  have nf : R.free (p.b + 1) (-φ) := by simpa using free_zero.sub f
  have a : R.free (p.b + 1) (cI • ψ) := by rw [← h.slot]; exact h.rate.free.smul _
  have fu := u.free h.real f
  have r : w.Real ψ := (h.real_factor.mul h.realJ).saw h.rate
  have one := h.raw.price.le
  refine ⟨{
    U := U
    V := V
    α := cI • ψ
    freeU := fu
    freeV := v.free h.real.neg nf
    freeα := a
    UV := u.inv v
    boundU := u.bound.trans one
    boundV := v.bound.trans one
    boundα := by rw [norm_smul, norm_cI, one_mul]; exact h.bound
    movesU := h.tests _ _ (u.rate h.derivative r)
    movesV := h.tests _ _ (by rw [← smul_neg]; exact v.rate h.derivative.neg r.neg)
    gradU j := h.chain (by simp) fu (by rw [u.d h.real, h.phase.slope]) j
    gradα j := by
      rw [← one_mul (((s.J p.b)ᵀ *ᵥ p.ξ p.b) j)]
      exact h.chain (by simp) a (by rw [map_smul, h.rate.slope, mul_one]) j
    tangentH := h.annihilate (by simp)
    tangentJ := h.annihilate (by simp)
  }, rfl⟩

/-- Under the fiberwise tilt and planarity tests, can use this gauge for
Moderate. -/
lemma moderate (hT : T ∈ R.tubes) (hs : Sight f s i k L γ)
    (plan : f.Planar s) {η} (le : ‖η‖ ≤ p.C) (see : See f s k L γ η)
    {g : Gauge p s} (eq : g.α = cI • ψ) : f.Moderate g L γ where
  planar := plan
  travels := hs.left.travels
  tilted := ⟨i, k, η, hs.pitch.line, le, fun t ht => {
    phase θ hθ := by
      simp only [eq, map_smul, norm_smul, norm_cI, one_mul]
      exact h.tiny hT hs see ht hθ
    mean r := h.stillJ r 2
    shear := hs.shear see ht
  }⟩

end Tone

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
