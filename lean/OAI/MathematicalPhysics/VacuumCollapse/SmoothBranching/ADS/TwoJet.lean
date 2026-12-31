module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# A two-jet observation

A lower bound on curvature on a spacetime cube gives a lower bound on
first-order metric size, by writing curvature in divergence form. In
particular we do this for Weyl curvature without assuming any equations.
Crude upper bounds on higher derivatives then ensure detection already at
order zero. This variant of ADS, "A common cut for the metric and its
first derivatives", is sufficient for the lower bounds in ref-clocks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TwoJet

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open _root_.Set
open scoped _root_.ContDiff Matrix.Norms.Elementwise

/-! ## Cube divergence estimate -/

section Stokes
open MeasureTheory

lemma cube_volume {n : ℕ} {a b : V n} {w : ℝ} (hw : 0 < w)
    (hd : ∀ i, b i - a i = w) :
    volume.real (Icc a b) = w ^ n := by
  rw [Measure.real, Real.volume_Icc_pi]
  simp only [hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hw.le]

lemma cube_div {a b : V 4} {w M D : ℝ} (hw : 0 < w)
    (hd : ∀ i, b i - a i = w)
    (F : Fin 4 → V 4 → ℝ)
    (hc : ∀ i, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (F i) x)
    (hu : ∀ i, ∀ x ∈ Icc a b, |F i x| ≤ M)
    (hl : ∀ x ∈ Icc a b, D ≤ ∑ i, pd i (F i) x) :
    D * w ≤ 8 * M := by
  have hab : a ≤ b := fun i => sub_nonneg.mp ((hd i).symm ▸ hw.le)
  have hcont (i) : ContinuousOn (F i) (Icc a b) :=
    fun x hx => (hc i x hx).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun x => ∑ i, pd i (F i) x) (Icc a b) :=
    ContinuousOn.integrableOn_Icc (continuousOn_finsetSum _ fun i _ x hx =>
      ((hc i x hx).pd i (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt)
  have k := setIntegral_ge_of_const_le measurableSet_Icc measure_Icc_lt_top.ne hl hi
  rw [cube_volume hw hd, smul_eq_mul] at k
  let face (i : Fin (3 + 1)) := Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  have flux (i : Fin (3 + 1)) (r : ℝ) (hr : r ∈ Icc (a i) (b i)) :
      |∫ x in face i, F i (i.insertNth (α := fun _ => ℝ) r x)| ≤ M * w ^ 3 := by
    have vol : volume.real (face i) = w ^ 3 := cube_volume hw (fun _ => hd _)
    rw [← vol, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
      (fun x hx => hu i _ (Fin.insertNth_mem_Icc.mpr ⟨hr, hx⟩))
  have div := integral_divergence_of_hasFDerivAt_off_countable' (n := 3) a b
    hab F (fun i => fderiv ℝ (F i)) ∅ countable_empty hcont
    (fun x hx i => (hc i x ⟨fun j => (hx.1 j trivial).1.le,
        fun j => (hx.1 j trivial).2.le⟩).differentiableAt_one.hasFDerivAt) hi
  have est : w ^ 4 * D ≤ ∑ _ : Fin 4, (M * w ^ 3 + M * w ^ 3) := by
    refine le_trans (le_trans k div.le) (Finset.sum_le_sum fun i _ => ?_)
    exact add_le_add (le_trans (le_abs_self _) (flux i _ ⟨hab i, le_rfl⟩))
      (le_trans (neg_le_abs _) (flux i _ ⟨le_rfl, hab i⟩))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at est
  apply le_of_mul_le_mul_right _ (pow_pos hw 3)
  linarith only [est]

end Stokes

/-! ## Divergence form -/

abbrev I := Fin 4
abbrev M := Mat 4 4
abbrev J := M × (I → M)
abbrev Law := Rep → V 4 → ℝ

def jet (g : Rep) (x : V 4) : J := (g x, fun i => pd i g x)

def C1 (f : J → ℝ) : Prop :=
  ∀ p : J, p.1.det ≠ 0 → ContDiffAt ℝ 1 f p

def OK (g : Rep) (x : V 4) : Prop :=
  ContDiffAt ℝ 2 g x ∧ (g x).det ≠ 0

/-- Scalar laws expressible in first-order divergence form. -/
def Conservative (φ : Law) : Prop :=
  ∃ (R : J → ℝ) (F : I → J → ℝ), C1 R ∧ (∀ i, C1 (F i)) ∧
    ∀ g x, OK g x →
      φ g x = R (jet g x) + ∑ i, pd i (F i ∘ jet g) x

variable {φ ψ : Law} {g : Rep} {x : V 4}

lemma OK.jet_cd (h : OK g x) : ContDiffAt ℝ 1 (jet g) x :=
  (h.1.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).prodMk
    (contDiffAt_pi.mpr fun i => h.1.pd i (by decide))

lemma C1.compose {F : J → ℝ} (h : C1 F) (hg : OK g x) :
    ContDiffAt ℝ 1 (F ∘ jet g) x :=
  (h _ hg.2).comp x hg.jet_cd

lemma C1.law {F : J → ℝ} (h : C1 F) : Conservative (fun g => F ∘ jet g) := by
  refine ⟨F, fun _ _ => 0, h, fun _ _ _ => contDiffAt_const, fun g x _ => ?_⟩
  simp only [Function.comp_def, pd_const, Finset.sum_const_zero, add_zero]

lemma C1.der {F : J → ℝ} (h : C1 F) (i : I) :
    Conservative fun g => pd i (F ∘ jet g) := by
  refine ⟨fun _ => 0, fun j => if j = i then F else fun _ => 0,
    fun _ _ => contDiffAt_const, ?_, fun g x _ => ?_⟩
  · intro j
    dsimp only
    split
    · exact h
    · exact fun _ _ => contDiffAt_const
  · dsimp only
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [ite_eq_left rfl, zero_add]
    · intro j _ hj
      rw [ite_eq_right hj]
      exact pd_const ..

namespace Conservative

lemma zero : Conservative (fun _ _ => 0) :=
  C1.law (F := fun _ => 0) fun _ _ => contDiffAt_const

lemma congr (h : Conservative φ) (e : ∀ g x, OK g x → ψ g x = φ g x) :
    Conservative ψ := by
  obtain ⟨R, F, hr, hf, eq⟩ := h
  exact ⟨R, F, hr, hf, fun g x k => (e g x k).trans (eq g x k)⟩

lemma add (h : Conservative φ) (k : Conservative ψ) :
    Conservative (fun g x => φ g x + ψ g x) := by
  obtain ⟨R, F, hr, hf, eq⟩ := h
  obtain ⟨S, G, hs, hg, eq'⟩ := k
  refine ⟨fun p => R p + S p, fun i p => F i p + G i p,
    fun p hp => (hr p hp).add (hs p hp),
    fun i p hp => (hf i p hp).add (hg i p hp), ?_⟩
  intro g x hx
  dsimp only
  rw [eq _ _ hx, eq' _ _ hx, add_add_add_comm, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  exact (pd_add ((hf i).compose hx).differentiableAt_one
    ((hg i).compose hx).differentiableAt_one).symm

lemma sum {ι : Type} {P : ι → Law} {s : Finset ι} (h : ∀ i, Conservative (P i)) :
    Conservative (fun g x => ∑ i ∈ s, P i g x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma mul (h : Conservative φ) (s : M → ℝ)
    (hs : ∀ m : M, m.det ≠ 0 → ContDiffAt ℝ 2 s m) :
    Conservative (fun g x => s (g x) * φ g x) := by
  obtain ⟨R, F, hr, hf, eq⟩ := h
  let d (i : I) (p : J) := fderiv ℝ s p.1 (p.2 i)
  have hd (i) : C1 (d i) := fun p hp =>
    (((hs _ hp).fderiv_right (by decide)).comp p contDiffAt_id.fst).clm_apply
      (contDiffAt_pi.mp contDiffAt_id.snd i)
  have hs' : C1 (fun p => s p.1) := fun p hp =>
    ((hs _ hp).of_le (by decide)).comp p contDiffAt_id.fst
  let G (i) (p : J) := s p.1 * F i p
  refine ⟨fun p => s p.1 * R p - ∑ i, d i p * F i p, G,
    fun p hp => ((hs' p hp).mul (hr p hp)).sub (ContDiffAt.sum fun i _ =>
      (hd i p hp).mul (hf i p hp)), fun i p hp => (hs' p hp).mul (hf i p hp), ?_⟩
  intro g x k
  have step (i : I) :
      pd i (G i ∘ jet g) x = d i (jet g x) * F i (jet g x) +
        s (g x) * pd i (F i ∘ jet g) x := by
    change pd i ((s ∘ g) * (F i ∘ jet g)) x = _
    have u := (hs _ k.2).differentiableAt (by decide)
    have v := k.1.differentiableAt (by decide)
    rw [pd_mul (u.comp x v) ((hf i).compose k).differentiableAt_one, pd_comp u v]
    rfl
  dsimp only
  rw [eq g x k]
  simp only [step, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, mul_add, ← add_assoc, sub_add_cancel]
  rfl

lemma scale (h : Conservative φ) (s : ℝ) :
    Conservative (fun g x => s * φ g x) :=
  h.mul (fun _ => s) fun _ _ => contDiffAt_const

lemma div_const (h : Conservative φ) (s : ℝ) :
    Conservative (fun g x => φ g x / s) :=
  (h.scale s⁻¹).congr fun _ _ _ => div_eq_inv_mul _ _

lemma sub (h : Conservative φ) (k : Conservative ψ) :
    Conservative (fun g x => φ g x - ψ g x) :=
  (h.add (k.scale (-1))).congr fun _ _ _ => by simp only [neg_one_mul, sub_eq_add_neg]

lemma mulG (h : Conservative φ) (i j : I) :
    Conservative (fun g x => g x i j * φ g x) :=
  h.mul (fun m => m i j) fun _ _ => contDiffAt_id.matrix_elem i j

lemma mulG' (h : Conservative φ) (i j : I) :
    Conservative (fun g x => φ g x * g x i j) :=
  (h.mulG i j).congr fun _ _ _ => mul_comm ..

lemma mulGi (h : Conservative φ) (i j : I) :
    Conservative (fun g x => (g x)⁻¹ i j * φ g x) :=
  h.mul (fun m => m⁻¹ i j) fun _ hd => (contDiffAt_id.matrix_inv hd).matrix_elem i j

end Conservative

/-! ## Weyl is conservative -/

open Coord

lemma gamma_c1 (a b c : I) : C1 (fun p => christAlg p a b c) := fun _ h =>
  contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_pi.mp (contDiffAt_christAlg h) a) b) c

lemma proj {F : V 4 → T3 4} (h₁ : ContDiffAt ℝ 1 F x) (a b c k : I) :
    pd k F x a b c = pd k (fun y => F y a b c) x := by
  have h₂ := contDiffAt_pi.mp h₁ a
  have h₃ := contDiffAt_pi.mp h₂ b
  rw [pd_apply h₃.differentiableAt_one c, pd_apply h₂.differentiableAt_one b,
    pd_apply h₁.differentiableAt_one a]

lemma gamma_pd (k a b c : I) :
    Conservative (fun g x => pd k (christ g) x a b c) := by
  refine ((gamma_c1 a b c).der k).congr fun g x h => ?_
  have eq : christ g = christAlg ∘ jet g := rfl
  rw [eq]
  exact proj ((contDiffAt_christAlg h.2).comp x h.jet_cd) a b c k

lemma gamma_mul (a b c i j k : I) :
    Conservative (fun g x => christ g x a b c * christ g x i j k) :=
  C1.law (F := fun p => christAlg p a b c * christAlg p i j k) fun p h =>
    (gamma_c1 a b c p h).mul (gamma_c1 i j k p h)

lemma riem_up (i j k l : I) :
    Conservative (fun g x => riemannUp g x i j k l) :=
  ((gamma_pd k i l j).sub (gamma_pd l i k j)).add
    (.sum fun a => (gamma_mul i k a a l j).sub (gamma_mul i l a a k j))

lemma ric (j l : I) : Conservative (fun g x => ricci g x j l) :=
  .sum (s := Finset.univ) fun i => riem_up i j i l

lemma scal : Conservative scalar :=
  .sum fun i => .sum fun j => (ric i j).mulGi i j

lemma sch (j l : I) : Conservative (fun g x => schouten g x j l) :=
  ((ric j l).sub ((scal.div_const 6).mulG' j l)).scale (1/2)

lemma weyl_conservative (i j k l : I) :
    Conservative (fun g x => weyl g x i j k l) :=
  let h := ((sch j l).mulG i k).add ((sch i k).mulG' j l)
  let h' := (h.sub ((sch j k).mulG i l)).sub ((sch i l).mulG' j k)
  .sub (.sum fun a => (riem_up a j k l).mulG i a) h'

/-! ## Finding a high point -/

def rangeBox (B : ℝ) : Set J :=
  Metric.closedBall 0 B ∩ {p | 1 ≤ B * |p.1.det|}

lemma det_rangeBox {B : ℝ} {p : J} (h : p ∈ rangeBox B) : p.1.det ≠ 0 := by
  intro h0
  have hp : 1 ≤ B * |p.1.det| := h.2
  rw [h0, abs_zero, mul_zero] at hp
  exact not_le.mpr zero_lt_one hp

lemma jet_le (g : Rep) (x : V 4) :
    ‖jet g x‖ ≤ jnorm 1 g x := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨norm_le_jnorm 1 g x, (pi_norm_le_iff_of_nonneg (jnorm_nonneg 1 g x)).mpr fun i => ?_⟩
  have h := ContinuousLinearMap.le_opNorm (fderiv ℝ g x) (Pi.single i 1)
  rw [Pi.norm_single, norm_one, mul_one] at h
  exact h.trans (fderiv_le_jnorm le_rfl)

lemma jet_sub_le {g h : Rep} {x : V 4} (hg : OK g x) (hh : OK h x) :
    ‖jet g x - jet h x‖ ≤ jnorm 1 (g - h) x := by
  have e : jet (g - h) x = jet g x - jet h x :=
    Prod.ext rfl (funext fun _ => pd_sub (hg.1.differentiableAt (by decide))
      (hh.1.differentiableAt (by decide)))
  exact e ▸ jet_le (g - h) x

lemma lipschitz {R : J → ℝ} {F : I → J → ℝ} (B : ℝ)
    (hr : C1 R) (hf : ∀ i, C1 (F i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ rangeBox B, ∀ q ∈ rangeBox B, ∀ s, ‖p - q‖ ≤ s →
      |R p - R q| ≤ K * s ∧ ∀ i, |F i p - F i q| ≤ K * s := by
  have hc : IsCompact (rangeBox B) :=
    (isCompact_closedBall ..).inter_right
      (isClosed_le continuous_const (continuous_const.mul continuous_fst.matrix_det.abs))
  let w (p : J) := (R p, fun i => F i p)
  have hl : LocallyLipschitzOn (rangeBox B) w := by
    intro p hp
    have h := det_rangeBox hp
    have hw : ContDiffAt ℝ 1 w p :=
      (hr p h).prodMk (contDiffAt_pi.mpr fun i => hf i p h)
    obtain ⟨K, t, ht, hK⟩ := hw.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact hc
  refine ⟨K, K.coe_nonneg, fun p hp q hq s hs => ?_⟩
  have h := (hK.norm_sub_le hp hq).trans (mul_le_mul_of_nonneg_left hs K.coe_nonneg)
  rw [Prod.norm_def, max_le_iff] at h
  exact ⟨h.1, fun i => (norm_le_pi_norm (w p - w q).2 i).trans h.2⟩

@[expose] public def Stable (B : ℝ) (g : Rep) (x : V 4) :=
  ContDiffAt ℝ 2 g x ∧ jnorm 1 g x ≤ B ∧ 1 ≤ B * |(g x).det|

lemma Stable.mem {B : ℝ} (h : Stable B g x) : jet g x ∈ rangeBox B :=
  ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (jet_le g x).trans h.2.1), h.2.2⟩

lemma Stable.ok {B : ℝ} (h : Stable B g x) : OK g x :=
  ⟨h.1, det_rangeBox h.mem⟩

open Metric

lemma Conservative.high (h : Conservative φ) (B : ℝ) :
    ∃ C : ℝ, ∀ (g h : Rep) (c : V 4) (D w s : ℝ),
      0 ≤ s → w ∈ Ioc 0 1 → C * s < D * w →
      (∀ x ∈ closedBall c w, Stable B g x ∧ Stable B h x ∧ D ≤ φ g x - φ h x) →
      ∃ x ∈ closedBall c w, s ≤ jnorm 1 (g - h) x := by
  obtain ⟨R, F, hr, hf, eq⟩ := h
  obtain ⟨K, hK, lip⟩ := lipschitz B hr hf
  refine ⟨9 * K, fun g h c D w s hs hw hlo hg => ?_⟩
  by_contra! bad
  let b (i : I) := c i + w
  have sub : Icc c b ⊆ closedBall c w := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm_sub]
    refine (pi_norm_le_iff_of_nonneg hw.1.le).mpr fun i => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (hx.1 i))]
    exact sub_le_iff_le_add'.mpr (hx.2 i)
  have g₁ {x} (hx : x ∈ Icc c b) := (hg x (sub hx)).1
  have h₁ {x} (hx : x ∈ Icc c b) := (hg x (sub hx)).2.1
  have bound {x} (hx : x ∈ Icc c b) := lip _ (g₁ hx).mem _ (h₁ hx).mem s
    ((jet_sub_le (g₁ hx).ok (h₁ hx).ok).trans (bad x (sub hx)).le)
  have div : (D - K * s) * w ≤ 8 * (K * s) := by
    refine cube_div (a := c) (b := b) hw.1
      (fun _ => add_sub_cancel_left _ _)
      (fun i => F i ∘ jet g - F i ∘ jet h)
      (fun i _ hx => ((hf i).compose (g₁ hx).ok).sub ((hf i).compose (h₁ hx).ok))
      (fun i _ hx => (bound hx).2 i) (fun x hx => ?_)
    have he (i : I) := pd_sub (i := i)
      ((hf i).compose (g₁ hx).ok).differentiableAt_one
      ((hf i).compose (h₁ hx).ok).differentiableAt_one
    simp only [he, Finset.sum_sub_distrib]
    linarith only [(hg x (sub hx)).2.2, (abs_le.mp (bound hx).1).2,
      eq g x (g₁ hx).ok, eq h x (h₁ hx).ok]
  linarith only [div, hlo, mul_le_mul_of_nonneg_left hw.2 (mul_nonneg hK hs)]

lemma simultaneous {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {x : E} {s r : ℝ}
    (hs : 0 < s) (hr : r ∈ Ioc 0 1)
    (hb : ∀ y ∈ closedBall x r, ContDiffAt ℝ 2 f y ∧ r * jnorm 2 f y ≤ s)
    (hx : 4 * s ≤ jnorm 1 f x) :
    ∃ y ∈ closedBall x r, s ≤ jnorm 1 f y ∧ r * s ≤ jnorm 0 f y := by
  have rp := hr.1
  have xc : x ∈ closedBall x r := mem_closedBall_self rp.le
  simp only [jnorm_zero]
  by_contra! h
  let D := fderiv ℝ f x
  have hd : 4 * s ≤ ‖D‖ := by
    have hv := h x xc ((by linarith only [hs] : s ≤ 4*s).trans hx)
    rw [jnorm_succ' (k := 0), jnorm_zero] at hx
    exact (le_max_iff.mp hx).resolve_left (by
      linarith only [hv, mul_le_mul_of_nonneg_right hr.2 hs.le, hs])
  have slip (y) (hy : y ∈ closedBall x r) : ‖fderiv ℝ f y - D‖ ≤ s := by
    calc
      _ ≤ s / r * ‖y - x‖ := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ)
        (fun z hz => ((hb z hz).1.fderiv_right (by decide)).differentiableAt_one)
        (fun z hz => (fderiv_le_jnorm le_rfl).trans (jnorm_fderiv_le.trans
          ((le_div_iff₀' rp).mpr (hb z hz).2))) xc hy
      _ ≤ s := by
        rw [div_mul_eq_mul_div, div_le_iff₀ rp]
        exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hy) hs.le
  have small (y) (hy : y ∈ closedBall x r) : ‖f y‖ < r * s :=
    h y hy (le_trans (by
      linarith only [hd, hs, slip y hy,
        norm_sub_norm_le D (fderiv ℝ f y), norm_sub_rev D (fderiv ℝ f y)]) (fderiv_le_jnorm le_rfl))
  suffices ‖D‖ ≤ 3 * s by linarith only [this, hd, hs]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + r • v
  have e : y - x = r • v := add_sub_cancel_left _ _
  have len : ‖y - x‖ = r := by rw [e, norm_smul, hv, Real.norm_eq_abs, abs_of_pos rp, mul_one]
  have hy : y ∈ closedBall x r := mem_closedBall_iff_norm.mpr len.le
  have est := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hb z hz).1.differentiableAt (by decide)) slip xc hy
  have bound : ‖D (y - x)‖ ≤ (3 * s) * r := by
    rw [len, norm_sub_rev] at est
    linarith only [small y hy, small x xc, norm_sub_le (f y) (f x), est,
      norm_sub_norm_le (D (y - x)) (f y - f x)]
  rw [e, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos rp, mul_comm r] at bound
  exact le_of_mul_le_mul_right bound rp

/-- Detect at orders zero and one simultaneously. The signal is one
coordinate component with a sign throughout a cube (max norm ball).
`B` is a crude first-jet and nondegeneracy bound for both metrics,
not a bound required on any higher derivatives. The second-jet estimate
on *differences* can be very crude if we accept a weak order-zero bound
(small `r`). -/
public theorem detect (B : ℝ) :
    ∃ C : ℝ, ∀ (g h : Rep) (c : V 4) (D w s r : ℝ),
      0 < s → w ∈ Ioc 0 1 → r ∈ Ioc 0 (w/2) → C * s < D * w →
      (∀ x ∈ closedBall c w,
        Stable B g x ∧ Stable B h x ∧ r * jnorm 2 (g - h) x ≤ s) →
      (∃ i j k l : Fin 4, ∀ x ∈ closedBall c w,
        D ≤ weyl g x i j k l - weyl h x i j k l) →
      ∃ x ∈ closedBall c w,
        s ≤ jnorm 1 (g - h) x ∧ r * s ≤ jnorm 0 (g - h) x := by
  choose Cs hCs using fun p : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
    (weyl_conservative p.1 p.2.1 p.2.2.1 p.2.2.2).high B
  obtain ⟨C, hC⟩ := (finite_range Cs).bddAbove
  refine ⟨8 * C, fun g h c D w s r hs hw hr hgap hb signal => ?_⟩
  obtain ⟨i,j,k,l,hf⟩ := signal
  let p := (i,j,k,l)
  have room : w/2 ≤ w := half_le_self hw.1.le
  have gap : Cs p * (4*s) < D * (w/2) := by
    have hc : Cs p ≤ C := hC (mem_range_self p)
    linarith only [hgap, mul_le_mul_of_nonneg_right hc hs.le]
  obtain ⟨x,hx,hv⟩ := hCs p g h c D (w/2) (4*s) (by positivity)
    ⟨half_pos hw.1, room.trans hw.2⟩ gap fun y hy =>
      let hy' := closedBall_subset_closedBall room hy
      ⟨(hb y hy').1, (hb y hy').2.1, hf y hy'⟩
  have sub : closedBall x r ⊆ closedBall c w :=
    closedBall_subset_closedBall' (by linarith only [mem_closedBall.mp hx, hr.2])
  obtain ⟨y,hy,hp⟩ := simultaneous hs
    ⟨hr.1, hr.2.trans (room.trans hw.2)⟩ (fun y hy =>
      let ha := hb y (sub hy)
      ⟨ha.1.1.sub ha.2.1.1, ha.2.2⟩) hv
  exact ⟨y, sub hy, hp⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TwoJet
