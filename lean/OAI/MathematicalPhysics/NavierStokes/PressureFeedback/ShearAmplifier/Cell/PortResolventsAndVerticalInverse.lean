module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Kernel
public import OAI.Analysis.AsymptoticField.CIWidth
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts
import OAI.Analysis.AsymptoticField.Tropical.DiffRules.Diff
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Port resolvents and the vertical inverse

We verify explicit elliptic inverses over a periodic Y variable.

* `Laplace.Free`: normalized one-sided Laplace integral (no chirp),
  including arbitrarily weak damping, even pure oscillation where nonresonant.
* `Laplace.Duct`: restore chirp. Resolvent on a port.
* `verticalLaw`: vertical seed curl, nonresonance via probe pitch.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

lemma sign.neg {σ : 𝓡} (s : sign σ) : sign (-σ) := by
  rcases s with rfl | rfl <;> simp [sign]

lemma wilt_le {k t : 𝓡} (hk : 0 ≤ k) : ‖wilt k t‖ ≤ 1 := by
  simpa [wilt, norm_smul] using (norm_cexp_le (neg_nonpos.mpr hk))

open scoped DiffRules in
lemma wilt_lip {k k' t t' : 𝓡} (hk : 0 ≤ k) (hk' : 0 ≤ k') :
    ‖wilt k t - wilt k' t'‖ ≤ max ‖k - k'‖ ‖t - t'‖ := by
  have l := neg_nonpos.mpr hk
  have r := neg_nonpos.mpr hk'
  unfold wilt
  trop [DiffRules.cexp_lip (l.trans zero_le_one) (r.trans zero_le_one), norm_cexp_le l,
    norm_wave t']

lemma wilt_zero {k t : 𝓡} (hk : 0 < k) (h : 1 < ‖k‖) : wilt k t = 0 := by
  rw [wilt, cexp_eq_zero (neg_neg_of_pos hk) (by simpa), zero_smul]

namespace Laplace
variable {σ k t : 𝓡}

def den (σ k t) := 1 - wilt k (σ * t)
def seed (σ k t z) := wilt (k * z) (σ * t * z)
def raw (σ k t : 𝓡) (g : Row) (y : 𝓡) :=
  intervalIntegral 0 1 fun z => seed σ k t z * g (y - σ * z)

/-- Constant term for derivative. -/
def rate (σ k t : 𝓡) : 𝓒 := cI * t - σ * k

structure Free (σ k t : 𝓡) : Prop where
  side : sign σ
  damping : 0 ≤ k
  den_ne : den σ k t ≠ 0

/-- Denominator cost via damping alone. -/
lemma den_bound (σ) (hk : 0 ≤ k) (t) :
    ‖k‖ ≤ max 1 ‖k‖ * ‖den σ k t‖ := by
  have h : k ≤ (k + 1) * cre (den σ k t) := by
    have c := cexp_tangent (.of_nonpos (neg_nonpos.mpr hk)) .zero
    rw [cexp_zero, zero_sub, neg_neg] at c
    rw [den, wilt, map_sub, cre_one, map_smul, smul_eq_mul, mul_sub, mul_one,
      le_sub_comm, add_sub_cancel_left, ← mul_assoc, mul_comm (k + 1)]
    exact le_trans (mul_le_of_le_one_right (mul_nonneg (cexp_nonneg _) (by positivity))
      (abs_le.mp (abs_ccos_le_one (σ * t))).2) c
  trop [norm_mono hk h, norm_cre_le (den σ k t)]

lemma free (hs : sign σ) (hk : 0 < k) (t) : Free σ k t :=
  ⟨hs, hk.le, norm_pos_iff.mp (by trop [den_bound σ hk.le t, norm_pos_iff.mpr hk.ne'])⟩

private lemma kz (hk : 0 ≤ k) {z} (hz : z ∈ uIcc (0 : 𝓡) 1) : 0 ≤ k * z := by
  rw [uIcc_of_le zero_le_one] at hz
  exact mul_nonneg hk hz.1

section NI
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X} {k t : X → 𝓡}

lemma ni_wilt (nk : NearlyInternalOn k U) (nt : NearlyInternalOn t U) (hk : ∀ x ∈ U, 0 ≤ k x) :
    NearlyInternalOn (fun x => wilt (k x) (t x)) U :=
  (nk.neg.cexp (fun _ h => .of_nonpos (neg_nonpos.mpr (hk _ h)))).smul nt.wave

lemma ni {g : X → Row} {y : X → 𝓡} (nk : NearlyInternalOn k U) (nt : NearlyInternalOn t U)
    (h : ∀ x ∈ U, Free σ (k x) (t x))
    (ng : NearlyInternalOn (Function.uncurry g) (U ×ˢ univ)) (ny : NearlyInternalOn y U) :
    NearlyInternalOn (fun x => laplace σ (k x) (t x) (g x) (y x)) U := by
  have ns := (NearlyInternalOn.const σ).mul nt
  have hk x hx := (h x hx).damping
  refine (NearlyInternalOn.intervalIntegral_const ?_).div
    ((NearlyInternalOn.const _).sub (ni_wilt nk ns hk))
    (fun x hx => (h x hx).den_ne)
  refine (ni_wilt (nk.liftLeft.mul NearlyInternalOn.id.snd) (ns.liftLeft.mul NearlyInternalOn.id.snd)
    (fun _ p => kz (hk _ p.1) p.2)).mul ?_
  exact ng.comp (NearlyInternalOn.id.fst.prod
    (ny.liftLeft.sub ((NearlyInternalOn.const σ).mul NearlyInternalOn.id.snd)))
    fun _ p => ⟨p.1, trivial⟩
end NI

variable {g f : Row}

lemma periodic (σ k t) (hg : Function.Periodic g 1) :
    Function.Periodic (laplace σ k t g) 1 := by
  intro y
  refine congrArg (· / _) (intervalIntegral_congr fun z _ => ?_)
  rw [add_sub_right_comm, hg]

lemma seed_zero (σ k t) : seed σ k t 0 = 1 := by simp [seed, wilt]
lemma seed_one (σ k t) : seed σ k t 1 = wilt k (σ * t) := by simp [seed]

namespace Free

variable (h : Free σ k t)
include h

lemma loop (hg : Loop g) : Loop (laplace σ k t g) :=
  ⟨ni (g := fun _ => g) (.const _) (.const _) (fun _ _ => h) hg.ni.liftRight .id,
   periodic σ k t hg.periodic⟩

lemma ni_seed : NearlyInternalOn (seed σ k t) (uIcc 0 1) :=
  ni_wilt (.mul (.const _) .id) (.mul (.const _) .id) fun _ => kz h.damping

lemma has (ng : NearlyInternal g) (y) :
    HasCI 0 1 (fun z => seed σ k t z * g (y - σ * z)) (raw σ k t g y) :=
  (h.ni_seed.mul (ng.after (.sub (.const y) (.mul (.const σ) .id)))).hasCI

lemma add (ng : NearlyInternal g) (nf : NearlyInternal f) :
    laplace σ k t (g + f) = laplace σ k t g + laplace σ k t f := by
  funext y
  rw [Pi.add_apply, laplace, laplace, laplace, ← add_div]
  exact congrArg (· / _) (((h.has ng y).add (h.has nf y)).congr
    (fun _ _ => (mul_add ..).symm)).eq

lemma smul (ng : NearlyInternal g) (c : 𝓒) :
    laplace σ k t (c • g) = c • laplace σ k t g := by
  funext y
  rw [Pi.smul_apply, laplace, laplace, smul_eq_mul, ← mul_div_assoc]
  exact congrArg (· / _) (((h.has ng y).const_mul c).congr
    (fun _ _ => mul_left_comm ..)).eq

/-- To gain inverse damping in the integral, we can pay for
`z × seed`: scale-field integrals only cost the width of the region
where `seed` is significant. For damping `k` of large valuation,
`seed` is supported where `z ≲ 1/k`. -/
lemma seed_bound {z} (hz : z ∈ uIcc (0 : 𝓡) 1) :
    ‖z‖ * ‖seed σ k t z‖ ≤ (max 1 ‖k‖)⁻¹ := by
  unfold seed
  have hz' : z ∈ Icc (0 : 𝓡) 1 := uIcc_of_le (zero_le_one' 𝓡) ▸ hz
  have l := kz h.damping hz
  rcases le_or_gt ‖k * z‖ 1 with m | m
  · trop [norm_mono hz'.1 hz'.2, m, wilt_le (t := σ * t * z) l]
  rw [wilt_zero (l.lt_of_ne (norm_pos_iff.mp (by trop [m])).symm) m]
  trop []

lemma bound (ng : NearlyInternal g) {M} (hg : ∀ y, ‖g y‖ ≤ M) (y) :
    ‖laplace σ k t g y‖ ≤ M / max 1 ‖k‖ / ‖den σ k t‖ := by
  rw [laplace, norm_div]
  refine div_le_div_of_nonneg_right ((h.has ng y).bound_center 0 ?_) (norm_nonneg _)
  intro z hz
  rw [sub_zero]
  trop [h.seed_bound hz, hg (y - σ * z)]

lemma d_seed {z} (hz : z ∈ uIcc (0 : 𝓡) 1) :
    HasDerivAt (seed σ k t) (σ • (rate σ k t * seed σ k t z)) z := by
  have o : ExpOK (-(k * z)) := .of_nonpos (neg_nonpos.mpr (kz h.damping hz))
  have c a := (hasDerivAt_id' z).const_mul a
  have d := (hasDerivAt_cexp o).comp z (c k).neg
  refine (d.smul ((hasDerivAt_wave _).scomp z (c (σ * t)))).congr_deriv ?_
  rcases h.side with rfl | rfl <;>
    simp only [Function.comp_apply, Pi.neg_apply, rate, seed, wilt,
      Algebra.smul_def, map_mul, map_one, map_neg] <;> ring

/-- Integration by parts exposing the denominator. -/
lemma boundary (nf : NearlyInternal f) (ng : NearlyInternal g) (d : ∀ y, HasDerivAt f (g y) y) (y) :
    raw σ k t g y = rate σ k t * raw σ k t f y +
      σ • (f y - wilt k (σ * t) * f (y - σ)) := by
  have u := (h.has ng y).sub ((h.has nf y).const_mul (rate σ k t))
  rw [← sub_eq_iff_eq_add', ← u.eq]
  let G := (h.has nf y).const_mul (-(σ : 𝓒))
  rw [intervalIntegral_eq_sub G.ni]
  · rw [seed_one, mul_one, seed_zero, mul_zero, sub_zero, Algebra.smul_def]
    ring
  · intro z hz
    have v := (d _).scomp z (((hasDerivAt_id' z).const_mul σ).const_sub y)
    refine (((h.d_seed hz).mul v).const_mul _).hasDerivWithinAt.congr_deriv ?_
    rcases h.side with rfl | rfl <;>
      simp only [Function.comp_apply, Algebra.smul_def, map_mul, map_one, map_neg] <;> ring

lemma d_raw (nf : NearlyInternal f) (ng : NearlyInternal g) (d : ∀ y, HasDerivAt f (g y) y) (y) :
    HasDerivAt (raw σ k t f) (raw σ k t g y) y := by
  let G (f : Row) (y z : 𝓡) := seed σ k t z * f (y - σ * z)
  have ni {f} (nf : NearlyInternal f) :
    NearlyInternalOn (Function.uncurry (G f)) (univ ×ˢ uIcc 0 1) :=
    h.ni_seed.liftRight.mul (nf.after
      (NearlyInternalOn.id.fst.sub ((NearlyInternalOn.const σ).mul NearlyInternalOn.id.snd)))
  refine hasDerivWithinAt_univ.mp
    (derive_intervalIntegral ordConnected_univ (ni nf) (ni ng) ?_ (mem_univ y))
  intro y _ z _
  have v := (d _).scomp y ((hasDerivAt_id' y).sub_const (σ * z))
  rw [one_smul] at v
  exact (v.const_mul _).hasDerivWithinAt

omit h in
lemma period_sub (hs : sign σ) (hg : Loop g) (y) : g (y - σ) = g y := by
  rcases hs with rfl | rfl
  · exact hg.periodic.sub_eq y
  rw [sub_neg_eq_add, hg.periodic]

-- To differentiate with no input regularity beyond NI,
-- apply the boundary identity with f a primitive.
lemma d_laplace (hg : Loop g) (y) :
    HasDerivAt (laplace σ k t g)
      (rate σ k t * laplace σ k t g y + σ • g y) y := by
  let F x := intervalIntegral 0 x g
  have nf : NearlyInternal F := ni_intervalIntegral_right hg.ni _
  have d x : HasDerivAt F (g x) x := hasDerivAt_intervalIntegral hg.ni _ _

  have v := (d _).scomp y ((hasDerivAt_id' y).sub_const σ)
  rw [one_smul, period_sub h.side hg] at v
  have a := ((h.d_raw nf hg.ni d y).const_mul (rate σ k t)).add
    (((d y).sub (v.const_mul (wilt k (σ * t)))).const_smul σ)
  change HasDerivAt (fun y => raw σ k t g y / den σ k t)
    (rate σ k t * (raw σ k t g y / den σ k t) + σ • g y) y
  rw [← mul_div_assoc, add_comm _ (σ • _), add_div_eq_mul_add_div _ _ h.den_ne]
  nth_rw 1 [funext (h.boundary nf hg.ni d)]
  exact (a.congr_deriv (by rw [den, Algebra.smul_def, Algebra.smul_def]; ring)).div_const _

lemma unique (hg : Loop g) (hf : Loop f)
    (d : ∀ y, HasDerivAt f (rate σ k t * f y + σ • g y) y) :
    f = laplace σ k t g := by
  let u := fun y => rate σ k t * f y + σ • g y
  have nu : NearlyInternal u := ((NearlyInternalOn.const _).mul hf.ni).add
    ((NearlyInternalOn.const _).smul hg.ni)
  funext y
  have l : raw σ k t u y =
      rate σ k t * raw σ k t f y + σ • raw σ k t g y :=
    (h.has nu y).equal (((h.has hf.ni y).const_mul _).add ((h.has hg.ni y).smul σ))
      (fun _ _ => by dsimp only [u]; rw [Algebra.smul_def, Algebra.smul_def]; ring)
  rw [h.boundary hf.ni nu d, period_sub h.side hf, add_right_inj] at l
  change f y = raw σ k t g y / den σ k t
  have hs : σ ≠ 0 := by rcases h.side with rfl | rfl <;> simp
  rw [eq_div_iff h.den_ne, ← smul_right_injective _ hs l, den]
  ring

end Free
end Laplace

/-! ## Restore the chirp -/

namespace Laplace

variable {b : Bed} {s : State} {p : Pitch} {σ : 𝓡}

def send (b : Bed) (s : State) (p : Pitch) (g : Row) (y : 𝓡) :=
  wave (-p.chirp b s y) * g y

lemma send_R (b s p σ g) : send b s p (R b s p σ g) =
    laplace σ (p.k s) (p.carrier s) (send b s p g) := by
  funext y
  rw [send, R, ← mul_assoc, ← wave_add, neg_add_cancel, wave_zero, one_mul]; rfl

structure Duct (b : Bed) (s : State) (p : Pitch) (σ : 𝓡) : Prop where
  bed : b.OK
  side : sign σ
  k : 0 < p.k s

namespace Duct
variable (d : Duct b s p σ) {g f : Row}
include d

lemma free : Free σ (p.k s) (p.carrier s) :=
  Laplace.free d.side d.k _

lemma neg : Duct b s p (-σ) := ⟨d.bed, d.side.neg, d.k⟩

lemma chirp : Loop (p.chirp b s) :=
  (Loop.const _).mul d.bed.loopP

lemma loop_send (hg : Loop g) : Loop (send b s p g) :=
  .mul ⟨d.chirp.ni.neg.wave, fun y => by rw [d.chirp.periodic y]⟩ hg

lemma loop (hg : Loop g) : Loop (R b s p σ g) :=
  .mul ⟨d.chirp.ni.wave, fun y => by rw [d.chirp.periodic y]⟩
    (d.free.loop (d.loop_send hg))

lemma bound (hg : Loop g) {M : ℝ} (n : ∀ y, ‖g y‖ ≤ M) (y) :
    ‖R b s p σ g y‖ ≤ M / ‖p.k s‖ := by
  rw [R, norm_mul, norm_wave, one_mul]
  have l x : ‖send b s p g x‖ ≤ M := by simpa [send] using n x
  refine (d.free.bound (d.loop_send hg).ni l y).trans ?_
  trop [den_bound σ d.k.le (p.carrier s), norm_pos_iff.mpr d.k.ne', n y]

lemma edge (y) : HasDerivAt (p.chirp b s) (p.drift b s y - p.carrier s) y :=
  ((d.bed.dP y).const_mul _).congr_deriv (by rw [Pitch.drift, Pitch.carrier, Bed.slope]; ring)

lemma solves (hg : Loop g) : Resolves b s p σ g (R b s p σ g) := by
  intro y
  have h := d.free.d_laplace (d.loop_send hg) y
  rw [← send_R] at h
  have v := ((hasDerivAt_wave _).scomp y (d.edge y)).mul h
  have r : (wave ∘ p.chirp b s) * send b s p (R b s p σ g) = R b s p σ g := by
    rw [send_R]; rfl
  rw [r] at v
  refine v.congr_deriv ?_
  simp only [Function.comp_apply, send, wave_neg, rate, Algebra.smul_def, map_sub]
  field_simp
  ring

lemma unique (hg : Loop g) (hf : Loop f) (h : Resolves b s p σ g f) :
    f = R b s p σ g := by
  have e := d.free.unique (d.loop_send hg) (d.loop_send hf) (fun y => by
    refine (((hasDerivAt_wave _).scomp y (d.edge y).neg).mul (h y)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.neg_apply, send, rate, Algebra.smul_def, map_neg, map_sub]
    ring)
  rw [← send_R] at e
  exact funext fun y => mul_left_cancel₀ (wave_ne_zero _) (congrFun e y)

lemma add (hg : Loop g) (hf : Loop f) :
    R b s p σ (g + f) = R b s p σ g + R b s p σ f := by
  refine (d.unique (hg.add hf) ((d.loop hg).add (d.loop hf)) ?_).symm
  intro y
  refine ((d.solves hg y).add (d.solves hf y)).congr_deriv ?_
  simp only [Algebra.smul_def]
  ring

lemma smul (hg : Loop g) (a : 𝓒) :
    R b s p σ (a • g) = a • R b s p σ g := by
  refine (d.unique ((Loop.const a).mul hg) ((Loop.const a).mul (d.loop hg)) ?_).symm
  intro y
  refine ((d.solves hg y).const_mul a).congr_deriv ?_
  simp only [Algebra.smul_def]
  ring

/-- Opposite ports are adjoints, by the ODE. -/
lemma adj (hg : Loop g) (hf : Loop f) :
    intervalIntegral 0 1 (fun y => star (R b s p σ g y) * f y) =
      intervalIntegral 0 1 (fun y => star (g y) * R b s p (-σ) f y) := by
  have A := d.loop hg
  have B := d.neg.loop hf
  have e := (hasCI 0 1 (A.ni.star.mul hf.ni)).sub (hasCI 0 1 (hg.ni.star.mul B.ni))
  have ni := hasCI 0 1 ((NearlyInternalOn.const (-σ)).smul (A.ni.star.mul B.ni))
  rw [← sub_eq_zero, ← e.eq, intervalIntegral_eq_sub ni.ni]
  · rw [A.periodic.eq, B.periodic.eq, sub_self]
  intro y _
  have v := ((d.solves hg y).star.mul (d.neg.solves hf y)).const_smul (-σ)
  refine v.hasDerivWithinAt.congr_deriv ?_
  rcases d.side with rfl | rfl <;>
    simp only [Algebra.smul_def, star_add, star_mul', star_sub, star_cI, star_ofReal, map_neg,
      map_one, star_neg, star_one] <;>
      ring

end Duct

lemma duct (hb : b.OK) (hs : s.1.Pos) (hp : 0 < p.ν) (h : sign σ) : Duct b s p σ :=
  ⟨hb, h, mul_pos hp (div_pos hs.1 hs.2)⟩

end Laplace

lemma ni_R {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X}
    {b : X → Bed} {s : X → State} {p : Pitch} {σ} {g : X → Row} {y : X → 𝓡}
    (nb : NearlyInternalOn (fun q => (b q.1).P q.2) (U ×ˢ univ))
    (ns : NearlyInternalOn s U)
    (hs : ∀ x ∈ U, (s x).1.Pos)
    (hp : 0 < p.ν) (hσ : sign σ)
    (ng : NearlyInternalOn (Function.uncurry g) (U ×ˢ univ))
    (ny : NearlyInternalOn y U) :
    NearlyInternalOn (fun x => R (b x) (s x) p σ (g x) (y x)) U := by
  have c : NearlyInternalOn (fun q => p.chirp (b q.1) (s q.1) q.2) (U ×ˢ univ) :=
    ((NearlyInternalOn.const _).mul ns.snd.liftLeft).mul nb
  have k : NearlyInternalOn (fun x => p.k (s x)) U :=
    (NearlyInternalOn.const _).mul (ns.fst.fst.fst.div ns.fst.snd (fun _ hx => (hs _ hx).2.ne'))
  have r : NearlyInternalOn (fun x => p.carrier (s x)) U :=
    ((NearlyInternalOn.const _).mul ns.fst.fst.snd).sub (.const _)
  exact (c.comp (NearlyInternalOn.id.prod ny) (fun _ hx => ⟨hx, trivial⟩)).wave.mul
    (Laplace.ni (g := fun x => Laplace.send (b x) (s x) p (g x)) k r
      (fun x hx => Laplace.free hσ (mul_pos hp (div_pos (hs x hx).1 (hs x hx).2)) _)
      (c.neg.wave.mul ng) ny)

lemma Wrap.pipe {c : Channel} {p : Pitch} {σ I} {g : Cloth 𝓒}
    (ng : Wrap I g) (hc : c.OK I) (hp : 0 < p.ν) (hσ : sign σ) :
    Wrap I (c.pipe p σ g) := by
  refine ⟨ni_R hc.loopP.ni.liftRight hc.ni.liftLeft (fun _ h => hc.pos _ h.1)
    hp hσ (ng.pull NearlyInternalOn.id.fst.fst NearlyInternalOn.id.snd
      (fun _ h => h.1.1)) NearlyInternalOn.id.snd, ?_⟩
  intro t ht
  exact ((Laplace.duct hc.bed (hc.pos t ht) hp hσ).loop (ng.loop ht)).periodic

/-! ## Vertical seed -/

section
variable [p : Params]
open scoped Estimates

/-- Probe pitch divided by vertical tangential component:
integer turns plus a prescribed offset. Also gives the valuation
of the harmonic chord (useful for dawn winding). -/
lemma vertical_gap {m : 𝓡} (hm : m ∈ cInt) (small : ‖m‖ * ‖sp (-5)‖ < 1) :
    ‖1 - wave (m * (mu / α₂))‖ = ‖m‖ * ‖sp (-5)‖ := by
  have c : mu / α₂ = 2 * cpi * theta := by
    have h := probe_pos.ne'
    unfold mu α₂; field_simp
  let k := cfloor (cpowN (p.B 797))
  have t : theta = k + sp (-5) := rfl
  have d : ‖2 * cpi * (m * sp (-5))‖ = ‖m‖ * ‖sp (-5)‖ := by trop []
  have b : |2 * cpi * (m * sp (-5))| ≤ cpi := (col_abs_lt cpi_pos.le (by trop [small])).le
  rw [c, t, show m * (2 * cpi * (k + sp (-5))) =
      2 * cpi * (m * k) + 2 * cpi * (m * sp (-5)) by ring,
    wave_add, wave_two_pi_mul (cInt.mul_mem hm (cfloor_mem _)), one_mul, norm_sub_rev,
    norm_wave_sub_one b, d]

variable [Separated p]

lemma vertical_den : ‖Laplace.den 1 0 (mu / α₂)‖ = ‖sp (-5)‖ := by
  simpa [Laplace.den, wilt] using vertical_gap cInt.one_mem (by trop [])

lemma vertical_free : Laplace.Free 1 0 (mu / α₂) :=
  ⟨.inl rfl, le_rfl, norm_pos_iff.mp (by trop [vertical_den])⟩

namespace verticalLaw

lemma loop {g} (hg : Loop g) : Loop (vertical g) :=
  (Loop.const _).smul (vertical_free.loop hg)

lemma solves {g} (hg : Loop g) (y) :
    HasDerivAt (vertical g) ((cI * mu * vertical g y - g y) / α₂) y := by
  refine ((vertical_free.d_laplace hg y).const_smul (-α₂⁻¹)).congr_deriv ?_
  simp only [vertical, Laplace.rate, Algebra.smul_def, map_div₀, map_one, map_zero,
    map_neg, map_inv₀]
  ring

lemma bound {g} {M : ℝ} (hg : Loop g) (h : ∀ y, ‖g y‖ ≤ M) (y) :
    ‖vertical g y‖ ≤ cap 800.01 * M := by
  rw [vertical]
  trop [vertical_free.bound hg.ni h y, vertical_den, h y]

lemma add {g h} (hg : Loop g) (hf : Loop h) : vertical (g + h) = vertical g + vertical h := by
  funext y
  rw [Pi.add_apply, vertical, vertical, vertical, vertical_free.add hg.ni hf.ni]
  exact smul_add _ _ _

lemma smul {g} (hg : Loop g) (a : 𝓒) : vertical (a • g) = a • vertical g := by
  funext y
  rw [Pi.smul_apply, vertical, vertical, vertical_free.smul hg.ni a]
  rw [Pi.smul_apply, smul_comm _ a]

end verticalLaw
end

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
