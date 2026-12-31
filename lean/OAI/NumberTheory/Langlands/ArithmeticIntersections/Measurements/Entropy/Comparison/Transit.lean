module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Reduction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Stages
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Glide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Game
import OAI.NumberTheory.Langlands.Tensor.WidthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas

/-!
# Games and job supports

Using W pattern prices:

* Calculus of legs, enlargements, cuts (ending with `cut_heat`)
* Job layers as patterns (`outer`, `hood`, `seat`)
* Universal reference subtraction including reading term as excess
  over record frame, supported on the common-shell horizontal band.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

section

open Set MeasureTheory

variable {p : ℕ} [Fact p.Prime] {X : Type}
variable {G : Game p X Unit}

abbrev Support := Plane → ℝ

/-- Bill joined with the top. -/
def joint (G : Game p X Unit) (g j b : Support) :=
  G.bill (g ⊔ b) (j ⊔ b) (g ⊔ b)

lemma joint_smul {t : ℝ} (ht : 0 ≤ t) (g j b : Support) :
    joint G (t • g) (t • j) (t • b) = t * joint G g j b := by
  simp only [joint, Game.bill, Pi.sup_apply, Pi.smul_apply, smul_eq_mul,
    ← mul_max_of_nonneg _ _ ht]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun q => by dsimp; ring)

section
variable [VerticalSystem] [Finite X] [Nonempty X] {N : Type} [Nontrivial N]
variable {c : LocalScene p N} {ap : Apt N}
variable [Pricing]

variable {g j g' j' b : Support} {s s' u : State c.D.data X}

lemma price_joint (hv : G.Valid) (h : G.Play c ap s g j g) (hu : G.Play c ap u b b b) :
    (s.val * u.val).price = joint G g j b :=
  (h.sup hu).price hv

/-- One leg of a dance, from further state `s'` to nearer state `s`,
writing bills without scaling. -/
lemma leg (hv : G.Valid) {t : ℝ} (ht : 0 ≤ t)
    (h : G.Play c ap s (t • g) (t • j) (t • g))
    (h' : G.Play c ap s' (t • g') (t • j') (t • g'))
    (hu : G.Play c ap u (t • b) (t • b) (t • b))
    (hg : ∀ q, g q ∈ uIcc (g' q) (b q))
    (hj : ∀ q, j q ∈ uIcc (j' q) (b q)) :
    s'.val ≤ s.val.shift ↑(t * joint G g' j' b - t * joint G g j b) := by
  rw [← joint_smul ht, ← joint_smul ht]
  have mono : Monotone (t * ·) := fun _ _ hab => mul_le_mul_of_nonneg_left hab ht
  have fg q := mono.mapsTo_uIcc (hg q)
  exact h.between h' hv (hu.integrable hv)
    (.of_forall fg) (.of_forall fun q => mono.mapsTo_uIcc (hj q)) (.of_forall fg)

/-- Comparison with a larger reading support. -/
lemma enlarged (hv : G.Valid)
    (h : G.Play c ap s g j g) (h' : G.Play c ap s' g j' g)
    (le : j ≤ j') :
    s.val ≤ s'.val ∧
      s'.val ≤ s.val.shift ↑(G.r.weight * ∫ q, j' q - j q ∂G.μ) := by
  constructor
  · simpa [sup_eq_left.mpr le] using h'.increment h hv
  · have hc := h.increment h' hv
    obtain ⟨hg,hj,_⟩ := h.integrable hv
    have hj' := (h'.integrable hv).2.1
    rw [sup_eq_right.mpr le, sup_idem, G.bill_eq hg hj' hg, G.bill_eq hg hj hg] at hc
    rw [integral_sub hj' hj]
    convert hc using 3
    ring

/-- Price inequality if the frames and readings are bounded above by one envelope. -/
lemma upper (hv : G.Valid) (h : G.Play c ap s g j g)
    (hb : Integrable b G.μ) (hg : g ≤ b) (hj : j ≤ b) :
    G.bill g j g ≤ G.rate X * ∫ q, b q ∂G.μ := by
  obtain ⟨ig,ij,_⟩ := h.integrable hv
  rw [← G.bill_diag, G.bill_eq ig ij ig, G.bill_eq hb hb hb]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (integral_mono ig hb hg) hv.wt_nonneg)
    (mul_le_mul_of_nonneg_left (integral_mono ij hb hj) hv.weight_nonneg))
    (mul_le_mul_of_nonneg_left (integral_mono ig hb hg) hv.dwt_nonneg)

end

open Tensor
variable [Finite X]

lemma integral_surge (hv : G.Valid) (v : Plane) :
    ∫ q, (⟪v,q⟫)⁺ ∂G.μ = log G.M * ‖v‖ := by
  rw [← meanWidth_zero_pair, ← hv.integral_supp]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [suppFun_pair, inner_zero_right, real_inner_comm, posPart_def, sup_comm]

lemma integral_pos_re (hv : G.Valid) :
    ∫ q : Plane, q.re⁺ ∂G.μ = log G.M := by
  simpa [Complex.inner] using integral_surge hv 1

lemma integral_pos_im (hv : G.Valid) (t : ℝ) :
    ∫ q : Plane, (t*q.im)⁺ ∂G.μ = log G.M * |t| := by
  simpa [Complex.inner, mul_comm] using integral_surge hv (t * Complex.I)

lemma integral_im (hv : G.Valid) (t : ℝ) :
    ∫ q : Plane, t*q.im ∂G.μ = 0 := by
  rw [integral_const_mul]
  have : ∫ q : Plane, q.im ∂G.μ = 0 := by
    simpa [Complex.inner] using hv.integral_inner Complex.I
  rw [this, mul_zero]

lemma rate_cancel (hv : G.Valid) (r : ℝ) :
    G.rate X * (r * log G.M) = r * log (Nat.card X) := by
  rw [Game.rate]
  have := hv.log_pos
  field_simp

def curtain (t K : ℝ) (q : Plane) := K*q.re⁺ + t*q.im

lemma curtain_integrable (hv : G.Valid) (t K : ℝ) :
    Integrable (curtain t K) G.μ :=
  (hv.integrable_re.pos_part.const_mul _).add (hv.integrable_im.const_mul _)

lemma curtain_integral (hv : G.Valid) (t K : ℝ) :
    ∫ q, curtain t K q ∂G.μ = K*log G.M := by
  unfold curtain
  rw [integral_add, integral_im hv, integral_const_mul,
    integral_pos_re hv, add_zero]
  · exact hv.integrable_re.pos_part.const_mul _
  · exact hv.integrable_im.const_mul _

variable [VerticalSystem] [Nonempty X] {N : Type} [Nontrivial N]
variable {c : LocalScene p N} {ap : Apt N} [Pricing]

lemma cut (hv : G.Valid) {s g j} (h : G.Play c ap s g j g)
    {t K} (hK : 0 ≤ K) (hle : c.D.record (0,t) id ≤ s)
    (hg : g ≤ curtain t K) (hj : j ≤ curtain t K) :
    Cuts (c.D.record (0,t) id).val s.val (K * log (Nat.card X)) := by
  constructor
  · exact hle
  · have hw : (fun q : Plane => t*q.im) ≤ curtain t K :=
      fun _ => le_add_of_nonneg_left (by positivity)
    have h₀ := G.center c ap t
    have hb := upper hv (h₀.sup h) (curtain_integrable hv t K) (sup_le hw hg) (sup_le hw hj)
    rw [curtain_integral hv, rate_cancel hv] at hb
    apply (h₀.increment h hv).trans
    rw [G.bill_diag, integral_im hv, mul_zero, sub_zero]
    exact Probe.shift_mono le_rfl (EReal.coe_le_coe hb)

lemma cut_heat (hv : G.Valid) (t : ℝ) {M K : ℝ} (hM : 0 ≤ M) (hle : M ≤ K) :
    Cuts (c.D.record (0,t) id).val (putHeat c ap X t M).val (K * log (Nat.card X)) := by
  have le : curtain t M ≤ curtain t K := by
    intro q
    unfold curtain
    gcongr
  exact cut hv (G.play_putHeat' c ap t hM) (hM.trans hle) le_sup_left le le
end

namespace Job
open MeasureTheory

variable {p : ℕ} [Fact p.Prime] {X : Type} [Finite X]
variable {r : Job}
variable {G : Game p X Unit}

structure Board (r : Job) (G : Game p X Unit) : Prop where
  job : r.Valid
  game : G.Valid
  axis : G.u = 1
  lower : G.a ≤ r.a
  upper : r.b ≤ G.M * G.a

namespace Board
variable (H : r.Board G)
include H

lemma shell : r.band ⊆ G.shell := by
  intro q hq
  simp only [Game.shell, slab, H.axis, Complex.inner, Set.mem_ofPred_eq]
  have h : q.re ∈ Set.Ioo r.a r.b := hq
  simpa [abs_of_pos (H.job.a_pos.trans h.1)] using
    (show q.re ∈ Set.Ioo G.a (G.M*G.a) from
      ⟨H.lower.trans_lt h.1, h.2.trans_le H.upper⟩)

variable (g : Show) (s : ℕ) (u : Rise)

lemma roof_integrable : Integrable (r.roofLine g s) G.μ :=
  (H.game.integrable_re.pos_part.const_mul _).add
    (H.game.integrable_im.const_mul _).pos_part

variable {g s u}

lemma seat_integrable {f} (hf : r.Candidate g s u f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q => (t * f q)⁺) G.μ := by
  let := H.game.isFiniteMeasure
  have hc := (H.roof_integrable g s).add (integrable_const (g.e*r.T*r.b))
  refine (hc.const_mul t).mono' ?_ (.of_forall fun q => ?_)
  · exact (hf.depth t).measurable.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (posPart_nonneg _)]
    have h0 := H.job.roof_nn g s q
    have hcap := sub_le_iff_le_add'.mp (H.job.sharp_bound g s q)
    apply sup_le (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans ((hf.smaller q).trans hcap)) ht)
    exact mul_nonneg ht ((h0.trans (le_max_left ..)).trans hcap)

lemma off {f} (hf : r.Candidate g s u f) {q} (hq : q ∉ G.shell) :
    f q ≤ r.roofLine g s q :=
  (le_max_right _ _).trans ((hf.smaller q).trans
    (max_le le_rfl (H.job.sharp_out g s (fun h => hq (H.shell h)))))

variable [VerticalSystem] {N : Type} [Nontrivial N]
variable (c : LocalScene p N) (ap : Apt N)
variable {t : ℝ}

lemma hood (ht : 0 ≤ t) :
    G.Play c ap (r.hood c ap X t) (t • r.base) (t • r.base) (t • r.base) := by
  simpa only [Pi.smul_def, smul_eq_mul, Job.hood, base, mul_assoc, zero_mul, add_zero]
    using G.play_putHeat' c ap 0 (mul_nonneg ht H.job.M_nn)

variable (g s u)

lemma outer (ht : 0 ≤ t) {v : ℝ} (hv : 0 ≤ v) :
    G.Play c ap (r.outer g s u c ap G.r v t)
      (t • r.frame g s v)
      (t • r.readHead g s u v)
      (t • r.frame g s v) := by
  refine (G.play_putRead c ap H.game H.axis u H.lower H.upper _
    (mul_nonneg ht H.job.M_nn) (mul_nonneg (mul_nonneg ht hv) H.job.T_pos.le)).congr ?_ ?_ ?_
  all_goals
    intro q
    simp only [peak, Pi.smul_apply, smul_eq_mul, frame, readHead, step, base, Show.γ]
    ring

omit H [VerticalSystem] in
lemma mid_curtain (r : Job) (ht : 0 ≤ t) (q) :
    max (curtain (-(t * g.h s)) (t*r.M) q)
      (curtain (-(t * g.H s)) (t*r.M) q) =
    t * r.frameMid g s q := by
  simp only [curtain, frameMid, roofLine, add_max, mul_max_of_nonneg _ _ ht]
  rw [max_comm]
  simp only [Show.h, Show.D]
  ring_nf

lemma boards (ht : 0 ≤ t) :
    G.Play c ap
      (putHeat c ap X (-(t * g.h s)) (t*r.M) ⊔
        putHeat c ap X (-(t * g.H s)) (t*r.M))
      (t • r.frameMid g s) (t • r.frameMid g s) (t • r.frameMid g s) := by
  have h := fun x => G.play_putHeat' c ap x (mul_nonneg ht H.job.M_nn)
  exact ((h _).sup (h _)).congr (mid_curtain g s r ht)
    (mid_curtain g s r ht) (mid_curtain g s r ht)

variable {g s u} [TestAPI]

lemma seat {f} (hf : r.Candidate g s u f) (ht : 0 ≤ t) :
    G.Play c ap (r.seat g s c ap G.r f t)
      (t • r.frameMid g s)
      (t • r.readMid g s f)
      (t • r.frameMid g s) := by
  rw [seat_eq _ _ _ u _ _ _ H.game.valid hf]
  refine ((H.boards g s c ap ht).test _ (le_sup_of_le_left le_sup_left)
    ?_ (hf.depth t) (H.seat_integrable hf ht) ?_).congr (fun _ => rfl) ?_
    (fun _ => rfl)
  · intro q
    simp only [Pi.smul_apply, smul_eq_mul, frameMid]
    linarith [mul_nonneg ht (H.job.roof_nn g s q)]
  · exact .of_forall fun q hq => by
      simp only [Pi.smul_apply, smul_eq_mul, frameMid]
      linarith [mul_le_mul_of_nonneg_left (H.off hf hq) ht]
  · intro q
    simp only [Pi.sup_apply, Pi.smul_apply, smul_eq_mul, frameMid, readMid,
      cap, add_max, mul_max_of_nonneg _ _ ht]
    ring_nf

end Board

section
variable (r : Job) (g : Show) (s : ℕ) (u : Rise)

def frameRef := r.frameMid g s ⊔ r.base
def readRef := r.readMid g s (r.ideal g s u) ⊔ r.base

def ref (X : Type) (weight : ℝ) :=
  (r.M + |-(g.H s)|) * log (Nat.card X) +
    weight * ∫ q, r.readRef g s u q - r.frameRef g s q ∂Λ Plane
end

namespace Board
variable (H : r.Board G)
include H
variable (g : Show) (s : ℕ) (u : Rise)

lemma frame_integral :
    ∫ q, r.frameRef g s q ∂G.μ = (r.M + |-(g.H s)|) * log G.M := by
  simp only [frameRef, Pi.sup_apply, frame_ref]
  simp only [base, Show.γ]
  rw [integral_add,
    integral_pos_im H.game, integral_const_mul, integral_pos_re H.game]
  · ring
  · exact H.game.integrable_re.pos_part.const_mul _
  · exact (H.game.integrable_im.const_mul _).pos_part

lemma excess_integral :
    ∫ q, r.readRef g s u q - r.frameRef g s q ∂G.μ =
      ∫ q, r.readRef g s u q - r.frameRef g s q ∂Λ Plane := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  rw [sub_eq_zero, readRef, frameRef, Pi.sup_apply, Pi.sup_apply,
    H.job.read_off g s u (fun h => hq (H.shell h))]

lemma ref_eq_of_integrable (h₁ : Integrable (r.frameRef g s) G.μ)
    (h₂ : Integrable (r.readRef g s u) G.μ) :
    joint G (r.frameMid g s) (r.readMid g s (r.ideal g s u)) r.base =
      r.ref g s u X G.r.weight := by
  change G.bill (r.frameRef g s) (r.readRef g s u) (r.frameRef g s) = _
  rw [ref, ← H.excess_integral, integral_sub h₂ h₁,
    G.bill_eq h₁ h₂ h₁, H.frame_integral,
    ← rate_cancel H.game, ← G.wt_add]
  ring

variable [VerticalSystem] [TestAPI] [Pricing] [Nonempty X] {N : Type} [Nontrivial N]
lemma ref_eq (c : LocalScene p N) (ap : Apt N) :
    joint G (r.frameMid g s) (r.readMid g s (r.ideal g s u)) r.base =
      r.ref g s u X G.r.weight := by
  have h₁ := H.seat c ap (H.job.candidate_ideal g s u) zero_le_one
  have h₂ := H.hood c ap zero_le_one
  simp only [one_smul] at h₁ h₂
  obtain ⟨hf,hj,_⟩ := (h₁.sup h₂).integrable H.game
  exact H.ref_eq_of_integrable g s u hf hj

end Board
end Job


end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
