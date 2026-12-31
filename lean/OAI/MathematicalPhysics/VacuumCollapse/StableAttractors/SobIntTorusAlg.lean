module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleSpace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import Mathlib.Analysis.Normed.Operator.Banach

-- internal

/-!
# Linear operations on continuous vector torus spaces

Works for arbitrary real normed targets. Key: uniformity in the family
of dual projections by the closed graph theorem.

Indeed, for `Has s f`, sending a functional `L` to `L∘f` in Fourier
Sobolev space (`read`) has closed graph: the individual coordinates of
the output depend continuously on `L`, controlled using just the L¹
norm of `f`. The operator norm of this map bounds the defining family
for `hnorm`, justifying `Bd.proj_unit`. This gives linearity estimates;
for scalar fields, we recover exactly the Fourier Sobolev norm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open MeasureTheory Filter
open scoped Real Topology

public section
noncomputable section
set_option autoImplicit false

namespace Torus

variable {d : ℕ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t r q : ℝ} {f g : X d → E}

lemma fcr_add_cont {u v : X d → ℝ} (hu : Continuous u) (hv : Continuous v) :
    fcr (u + v) = fcr u + fcr v := /-impl-/ by
  simp only [fcr, Pi.add_apply, Complex.ofReal_add]
  exact fc_add (integrable_μ (Complex.continuous_ofReal.comp hu))
    (integrable_μ (Complex.continuous_ofReal.comp hv))

lemma fcr_smul_real (r : ℝ) (u : X d → ℝ) : fcr (r • u) = r • fcr u := /-impl-/ by
  simp only [fcr, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  exact fc_const_mul _ _

-- begin internal

private def read (h : Has s f) : (E →L[ℝ] ℝ) →ₗ[ℝ] (tor d).Space s where
  toFun L := ⟨_, h.proj L⟩
  map_add' L M :=
    HScale.Space.ext (fcr_add_cont (L.continuous.comp h.cont) (M.continuous.comp h.cont))
  map_smul' a L := HScale.Space.ext (fcr_smul_real a (fun x => L (f x)))

private lemma read_coord_cont (h : Has s f) (k : Z d) :
    Continuous fun L => (tor d).coord s k (read h L) := by
  let T := (((tor d).coord s k).restrictScalars ℝ).toLinearMap.comp (read h)
  suffices hb : ∀ L, ‖T L‖ ≤ (∫ x, ‖f x‖ ∂μ d) * ‖L‖ by
    exact (T.mkContinuous _ hb).continuous
  intro L
  rw [mul_comm, ← integral_const_mul]
  apply (norm_fc_le (fun x => (L (f x) : ℂ)) k).trans
  simp only [Complex.norm_real]
  exact integral_mono (integrable_μ (L.continuous.comp h.cont).norm)
    (integrable_μ (continuous_const.mul h.cont.norm)) (fun _ => L.le_opNorm _)

private def readC (h : Has s f) : (E →L[ℝ] ℝ) →L[ℝ] (tor d).Space s :=
  ⟨read h, (read h).continuous_of_seq_closed_graph fun _ L y hL hy =>
    HScale.Space.ext (funext fun k => tendsto_nhds_unique
      ((((tor d).coord s k).continuous.tendsto y).comp hy)
      (((read_coord_cont h k).tendsto L).comp hL))⟩

-- end internal

lemma Bd.has (h : Bd s f r) : Has s f := /-impl-/ h.1

lemma Bd.le (h : Bd s f r) : hnorm s f ≤ r := /-impl-/ h.2

lemma Has.bd (h : Has s f) : Bd s f (hnorm s f) := /-impl-/ ⟨h, le_rfl⟩

lemma Bd.mono (h : Bd s f r) (hle : r ≤ q) : Bd s f q := /-impl-/ ⟨h.has, h.le.trans hle⟩

lemma Bd.proj_unit (h : Bd s f r) {L : E →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) :
    (tor d).Bd s (fcr fun x => L (f x)) r := /-impl-/ by
  apply (h.has.proj L).bd.mono
  refine le_trans ?_ h.le
  rw [hnorm]
  refine le_ciSup_of_le ?_ (⟨L, hL⟩ : {L : E →L[ℝ] ℝ // ‖L‖ ≤ 1}) le_rfl
  refine ⟨‖readC h.has‖ * 1, ?_⟩
  rintro _ ⟨M, rfl⟩
  exact (readC h.has).le_opNorm_of_le M.2

lemma hnorm_nonneg (s : ℝ) (f : X d → E) : 0 ≤ hnorm s f := /-impl-/
  Real.iSup_nonneg fun _ => (tor d).norm_nonneg _ _

lemma Bd.nonneg (h : Bd s f r) : 0 ≤ r := /-impl-/ (hnorm_nonneg _ _).trans h.le

-- begin internal

open scoped Pointwise in
private lemma proj_of_unit
    (h : ∀ L : E →L[ℝ] ℝ, ‖L‖ ≤ 1 → (tor d).Bd s (fcr fun x => L (f x)) r)
    (L : E →L[ℝ] ℝ) : (tor d).Bd s (fcr fun x => L (f x)) (‖L‖ * r) := by
  obtain ⟨M, hM, he⟩ : L ∈ ‖L‖ • Metric.closedBall 0 1 := by
    rw [smul_closedBall _ _ zero_le_one, norm_norm, mul_one, smul_zero]
    exact mem_closedBall_zero_iff.mpr le_rfl
  rw [mem_closedBall_zero_iff] at hM
  rw [show (fun x => L (f x)) = ‖L‖ • fun x => M (f x) from
        congrArg (fun L : E →L[ℝ] ℝ => fun x => L (f x)) he.symm,
      fcr_smul_real, ← Complex.coe_smul]
  simpa only [Complex.norm_real, norm_norm] using (h M hM).smul (‖L‖ : ℂ)

-- end internal

lemma Bd.proj (h : Bd s f r) (L : E →L[ℝ] ℝ) :
    (tor d).Bd s (fcr fun x => L (f x)) (‖L‖ * r) := /-impl-/
  proj_of_unit (fun _ => h.proj_unit) L

lemma bd_of_proj (hp : Per f) (hc : Continuous f)
    (h : ∀ L : E →L[ℝ] ℝ, ‖L‖ ≤ 1 → (tor d).Bd s (fcr fun x => L (f x)) r) :
    Bd s f r := /-impl-/ by
  refine ⟨⟨hp, hc, fun L => (proj_of_unit h L).has⟩, ?_⟩
  have : Nonempty {L : E →L[ℝ] ℝ // ‖L‖ ≤ 1} := ⟨0, norm_zero.trans_le zero_le_one⟩
  exact ciSup_le fun L => (h L.val L.property).norm_le

lemma Bd.lower (h : Bd s f r) (hle : t ≤ s) : Bd t f r := /-impl-/
  bd_of_proj h.has.per h.has.cont fun _ hL => (h.proj_unit hL).lower hle

lemma Has.lower (h : Has s f) (hle : t ≤ s) : Has t f := /-impl-/ (h.bd.lower hle).has

lemma Bd.clm (h : Bd s f r) (A : E →L[ℝ] F) :
    Bd s (fun x => A (f x)) (‖A‖ * r) := /-impl-/
  bd_of_proj (fun x k => congrArg A (h.has.per x k)) (A.continuous.comp h.has.cont)
    fun L hL => (h.proj (L.comp A)).mono (mul_le_mul_of_nonneg_right
      ((L.opNorm_comp_le A).trans (mul_le_of_le_one_left (norm_nonneg _) hL)) h.nonneg)

lemma Has.clm (h : Has s f) (A : E →L[ℝ] F) : Has s (fun x => A (f x)) := /-impl-/ (h.bd.clm A).has

lemma bd_zero (s : ℝ) : Bd s (0 : X d → E) 0 := /-impl-/ by
  refine bd_of_proj (fun _ _ => rfl) continuous_const ?_
  intro L _
  simpa only [Pi.zero_apply, map_zero, fcr, Complex.ofReal_zero, fc_zero] using (tor d).bd_zero s

lemma has_zero (s : ℝ) : Has s (0 : X d → E) := /-impl-/ (bd_zero s).has

lemma Bd.add (h : Bd s f r) (k : Bd s g q) : Bd s (f + g) (r + q) := /-impl-/ by
  refine bd_of_proj (fun x i => congrArg₂ (· + ·) (h.has.per x i) (k.has.per x i))
    (h.has.cont.add k.has.cont) ?_
  intro L hL
  rw [show (fun x => L ((f + g) x)) = L ∘ f + L ∘ g from funext fun _ => map_add L _ _,
      fcr_add_cont (L.continuous.comp h.has.cont) (L.continuous.comp k.has.cont)]
  exact (h.proj_unit hL).add (k.proj_unit hL)

lemma Bd.smul (h : Bd s f r) (a : ℝ) : Bd s (a • f) (‖a‖ * r) := /-impl-/
  (h.clm (ContinuousLinearMap.lsmul ℝ ℝ a)).mono
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_lsmul_apply_le _) h.nonneg)

lemma Bd.neg (h : Bd s f r) : Bd s (-f) r := /-impl-/ by
  simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using h.smul (-1)

lemma Bd.sub (h : Bd s f r) (k : Bd s g q) : Bd s (f - g) (r + q) := /-impl-/ by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma Has.add (h : Has s f) (k : Has s g) : Has s (f + g) := /-impl-/ (h.bd.add k.bd).has

lemma Has.smul (h : Has s f) (a : ℝ) : Has s (a • f) := /-impl-/ (h.bd.smul a).has

lemma Has.neg (h : Has s f) : Has s (-f) := /-impl-/ h.bd.neg.has

lemma Has.sub (h : Has s f) (k : Has s g) : Has s (f - g) := /-impl-/ (h.bd.sub k.bd).has

@[simp] lemma hnorm_zero (s : ℝ) : hnorm s (0 : X d → E) = 0 :=
  le_antisymm (bd_zero s).le (hnorm_nonneg _ _)

lemma Has.hnorm_add_le (h : Has s f) (k : Has s g) :
    hnorm s (f + g) ≤ hnorm s f + hnorm s g := /-impl-/ (h.bd.add k.bd).le

lemma Has.hnorm_neg (h : Has s f) : hnorm s (-f) = hnorm s f := /-impl-/ by
  refine le_antisymm h.bd.neg.le ?_
  simpa only [neg_neg] using h.neg.bd.neg.le

lemma Has.hnorm_smul (h : Has s f) (a : ℝ) : hnorm s (a • f) = ‖a‖ * hnorm s f := /-impl-/ by
  by_cases ha : a = 0
  · rw [ha, zero_smul, hnorm_zero, norm_zero, zero_mul]
  refine le_antisymm (h.bd.smul a).le ?_
  have h' := ((h.smul a).bd.smul a⁻¹).le
  rwa [inv_smul_smul₀ ha, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr ha)] at h'

variable {ι : Type*} {S : Finset ι} {u : ι → X d → E}

lemma bd_sum {b : ι → ℝ} (h : ∀ i ∈ S, Bd s (u i) (b i)) :
    Bd s (∑ i ∈ S, u i) (∑ i ∈ S, b i) := /-impl-/ by
  rw [← Finset.sum_attach, ← Finset.sum_attach S b]
  exact Finset.sum_hom_rel (bd_zero _) fun i _ _ hk => (h i.val i.2).add hk

lemma has_sum (h : ∀ i ∈ S, Has s (u i)) : Has s (∑ i ∈ S, u i) := /-impl-/
  (bd_sum fun i hi => (h i hi).bd).has

variable {v : X d → ℝ}

lemma Bd.fcr (h : Bd s v r) : (tor d).Bd s (fcr v) r := /-impl-/
  h.proj_unit ContinuousLinearMap.norm_id_le

lemma Has.fcr (h : Has s v) : (tor d).Has s (fcr v) := /-impl-/ h.bd.fcr.has

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Bd.torus_real (h : (tor d).Bd s (fcr v) r)
    (hp : Per v) (hc : Continuous v) : Bd s v r := /-impl-/ by
  refine bd_of_proj hp hc ?_
  intro L hL
  have e : (fun x => L (v x)) = L 1 • v := funext fun x => by
    change _ = L 1 * v x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [e, fcr_smul_real, ← Complex.coe_smul]
  apply (h.smul _).mono
  rw [Complex.norm_real]
  apply mul_le_of_le_one_left h.nonneg
  simpa only [norm_one, mul_one] using L.le_of_opNorm_le hL 1

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.Has.torus_real (h : (tor d).Has s (fcr v))
    (hp : Per v) (hc : Continuous v) : Has s v := /-impl-/ (h.bd.torus_real hp hc).has

lemma Has.hnorm_real (h : Has s v) : hnorm s v = (tor d).norm s (Torus.fcr v) := /-impl-/
  le_antisymm (h.fcr.bd.torus_real h.per h.cont).le h.bd.fcr.norm_le

end Torus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
