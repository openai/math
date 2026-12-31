module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Palette
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge -- internal
import Mathlib.MeasureTheory.Group.Integral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import Mathlib.MeasureTheory.Integral.DominatedConvergence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Synthesis lemma

Internal palette construction for `Master`: the manuscript's rank-one synthesis
(Master.2–3), at density level. See the contract `Palette`.
We want a sum of atoms that produces

    w(z) * ∏ i, αᵢ(probe t fᵢ)

up to infinitesimal. Here `w` and the test `t` are given; this must work for *any*
Schwartz inputs `f`, at limited spacetime points `z`. The probe integrates
`t(y) * fᵢ(y,+)`; `αᵢ` is identity or conjugation as prescribed by the leg.

* Each atom samples at labels `yᵢ = Lᵢ z + Dᵢ` (fixed maps, adjustable shifts).
  First work with ideal atoms that can use complex weights and directly select
  positive components. To get the product of probes, integrate in D and include
  the factor `w` times the product of the `αᵢ(t(yᵢ))`.
* So Fourier analyze this factor in z, giving the desired linear mismatch
  `ξ ⬝ᵥ z` in the atom. Use internal finite quadratures for both D and ξ.
  The resulting sum is `ideal`; note `kernel` includes the D weights, so the
  coefficient is simply the transform times the ξ weight and normalization.
* `kernelRapid` gives decay in D and z; hence, after Fourier transform, in D
  and ξ. Thus the sum of coefficients is absolutely limited even with
  arbitrary polynomial weights. And the ξ sum recovers the kernel up to
  infinitesimal with decay, so even summing the errors over D is harmless.
  Now `ideal_cv` follows by quadrature in each `Dᵢ`.
* To implement the sum, project by screen rotations and realize each complex
  coefficient exactly by duplication and bounded phase constants. Every
  copy carries common gain g. Besides an O(1) factor we're charged O(g)
  per quadrature node in the duplication step; this is affordable even with
  polynomial weights since we make g small **after** choosing the quadrature
  (two successive slow scales). Thus the cost estimate survives here even
  without combining phases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

noncomputable section

-- begin internal

namespace Rank
open scoped Dominance
open MeasureTheory Filter Topology Gauge Torus
open scoped Real ComplexConjugate
variable {n d : ℕ}

/-! ## Quadrature

Integrate against a finite measure (inverse polynomial decay). Take
finite-valued approximations to the identity converging in this
measure. This gives accurate finite sums for rapid tests; uniform
versions are automatic in the Cur language. We keep track of masses
before unweighting.
-/

def undo (x : X d) : ℝ := br x ^ (d+1)
lemma undo_pos (x : X d) : 0 < undo x := pow_pos (br_pos x) _

def volumeQ (d : ℕ) : Measure (X d) :=
  volume.withDensity (fun x => ENNReal.ofReal (undo x)⁻¹)

lemma inv_integrable : Integrable (fun x : X d => (undo x)⁻¹) :=
  (integrable_br (d := d) (s := -((d+1 : ℕ) : ℝ)) (by push_cast; linarith)).congr
    (.of_forall fun x => by
      beta_reduce
      rw [Real.rpow_neg (br_pos x).le, Real.rpow_natCast]
      rfl)

instance : IsFiniteMeasure (volumeQ d) :=
  isFiniteMeasure_withDensity inv_integrable.lintegral_lt_top.ne

lemma unweight (f : X d → ℂ) :
    (∫ x, undo x • f x ∂(volumeQ d)) = ∫ x, f x := by
  have m : Measurable (fun x : X d => (undo x)⁻¹) := (continuous_br.pow _).measurable.inv
  rw [volumeQ, integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x => by
    beta_reduce
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (undo_pos x).le), inv_smul_smul₀ (undo_pos x).ne'])

def sample (d k : ℕ) : SimpleFunc (X d) (X d) :=
  SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ _) k

def pts (d k : ℕ) := (sample d k).range

def mass (k : ℕ) (x : X d) := (volumeQ d).real (sample d k ⁻¹' {x})

def weight (k : ℕ) (x : X d) := mass k x * undo x

lemma grid {α β E : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : SimpleFunc α β) (f : β → E) :
    ∑ x ∈ q.range, μ.real (q ⁻¹' {x}) • f x = ∫ y, f (q y) ∂μ := by
  classical
  have eq (y : α) : f (q y) =
      ∑ x ∈ q.range, (q ⁻¹' {x}).indicator (fun _ => f x) y := by simp [Set.indicator]
  simp_rw [eq]
  rw [integral_finsetSum]
  · simp only [integral_indicator (q.measurableSet_preimage _), setIntegral_const]
  · exact fun _ _ => (integrable_const _).indicator (q.measurableSet_preimage _)

lemma sum_mass (d k : ℕ) : ∑ x ∈ pts d k, |mass k x| = (volumeQ d).real Set.univ := by
  simpa [pts, mass, abs_of_nonneg measureReal_nonneg]
    using grid (volumeQ d) (sample d k) (fun _ => (1 : ℝ))

def gap (k : ℕ) (x : X d) : ℝ := min 1 ‖sample d k x - x‖

lemma gap_meas (d k : ℕ) : Measurable (gap k : X d → ℝ) :=
  measurable_const.min ((sample d k).measurable.sub measurable_id).norm

lemma gap_le (k : ℕ) (x : X d) : ‖gap k x‖ ≤ 1 := by
  rw [gap, Real.norm_of_nonneg (by positivity)]
  exact min_le_left _ _

def err (d k : ℕ) := ∫ x, ‖gap k x‖ ∂(volumeQ d)

lemma gap_small (d : ℕ) : Tendsto (err d) atTop (𝓝 0) := by
  rw [← integral_zero (μ := volumeQ d) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (gap_meas d k).norm.aestronglyMeasurable) (integrable_const _)
    (fun k => .of_forall fun x => by simpa only [norm_norm] using gap_le k x)
    (.of_forall fun x => ?_)
  have h : Tendsto (fun k => sample d k x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id _ (by simp)
  simpa [gap] using (tendsto_const_nhds (x := (1 : ℝ))).min (h.sub_const x).norm |>.norm

lemma gap_mass (d : ℕ) (k : ℋ ℕ) :
    ordinary.MassDom (volumeQ d) (gap k) (err d k) :=
  ⟨.all ((integrable_const (1 : ℝ)).mono'
    (gap_meas _ _).aestronglyMeasurable (.of_forall (gap_le _))), .refl⟩

local notation "B" => ordinary.Dom
local notation "S" f:arg x:arg a:arg => (ordinary.Sym ⊤ f x (fun _ => 1) a)

/-- Internal quadrature error, by integrating the Lipschitz estimate for the unweighted test
`F` in the finite measure. (`gap` is the truncated distance.) -/
lemma quadrature {f : ℋ (X d → ℂ)} {a : ℋ ℝ} (hf : ordinary.Rapid f a) (k : ℋ ℕ) :
    B ((∑ x ∈ pts d k, weight k x • f x) - ∫ x, f x) (err d k * a) := by
  let F : ℋ (X d → ℂ) := fun x => undo x • f x
  have sym (x) : S F x a := by
    have br' : S br x (br x) :=
      (ordinary.sym_br _).cost (fun _ => by dominance only [Ev.all (one_le_br x)])
    exact ((br'.pow (d+1)).smul (hf x (d+1))).mono
      (by dominance only [Ev.all (one_le_br x)])
  let q : ℋ _ := sample d k
  have diff : ordinary.MassDom (volumeQ d) (fun x => F (q x) - F x) (err d k * a) := by
    refine (gap_mass d k).scale a ?_ ?_
    · have cont : Ev (∀ x, ContinuousAt F x) :=
        Ev.forall_iff.mpr fun x => (sym x).uc.diff le_top |>.mono fun h => h.continuousAt
      evt [cont]
      have m := (continuous_iff_continuousAt.mpr cont).measurable
      exact ((m.comp q.measurable).sub m).aestronglyMeasurable
    intro x
    have s : B (F (q x) - F x) a := (sym _).val.sub (sym _).val
    have l : B (F (q x) - F x) (a * ‖q x - x‖) :=
      dom_segment (fun z _ => ⟨(sym z).uc.diff le_top, fun i => by
        simpa only [mul_one] using ((sym z).pd (l := ⊤) i le_top).val⟩)
    change B (F (q x) - F x) (‖min 1 ‖q x - x‖‖ * a)
    dominance only [s, l]
  apply diff.dom.congr
  evt [diff.int] with i
  have i' : Integrable (fun x => F (q x)) (volumeQ d) :=
    (q.map F).integrable_of_isFiniteMeasure
  have hF : Integrable F (volumeQ d) :=
    (i'.sub i).congr (.of_forall fun _ => sub_sub_cancel _ _)
  simp only [weight, mul_smul, pts, mass]
  rw [grid _ _ F, ← unweight, integral_sub i' hF]

lemma sum_dom {ι E : Type} [SeminormedAddCommGroup E] {s : ℕ → Finset ι}
    {f : ℋ (ι → E)} {m : ℕ → ι → ℝ} {a : ℋ ℝ} {b : ℝ} {k : ℋ ℕ}
    (hm : ∀ j, ∑ x ∈ s j, |m j x| = b)
    (hf : ∀ x : ℋ ι, B (f x) (a * m k x)) : B (∑ x ∈ s k, f x) a := by
  refine (Dom.hsum (w := fun x => a * m k x) (fun x _ => hf x)).trans ?_
  simp only [abs_mul, ← Finset.mul_sum, hm]
  dominance only

/-! ## Kernel synthesis (before atom overhead) -/

abbrev Labels (n : ℕ) := Fin n → Mat 3 4
abbrev Shifts (n : ℕ) := Fin n → X 3

-- sign as a hom

def α (i : Fin n) : ℂ →+* ℂ :=
  if Far.sign i < 0 then starRingEnd ℂ else RingHom.id ℂ

lemma signAct (i : Fin n) (z : ℂ) : Far.signAct i z = α i z := by
  unfold Far.signAct α; split <;> rfl

lemma α_cont (i : Fin n) : Continuous (α i) := by
  unfold α; split
  · exact Complex.continuous_conj
  · exact continuous_id

def points (n k : ℕ) : Finset (Shifts n) := Fintype.piFinset fun _ => pts 3 k

section
variable (k : ℕ) (L : Labels n) (w : X 4 → ℂ) (t : X 3 → ℂ)

def y (D : Shifts n) (z : X 4) (i : Fin n) := (L i).mv z + D i

def leg (D : Shifts n) (i : Fin n) (z : X 4) :=
  α i (weight k (D i) • t (y L D z i))

def kernel (D : Shifts n) (z : X 4) := w z * ∏ i, leg k L t D i z

def readout (f : Fin n → Signal) (z : X 4) (D : Shifts n) :=
  ∏ i, α i (f i (y L D z i) .pos)

def massD (D : Shifts n) := ∏ i, mass k (D i)

lemma sum_massD : ∑ D ∈ points n k, |massD k D| = ∏ _ : Fin n, (volumeQ 3).real Set.univ := by
  simp only [points, massD, Finset.abs_prod, ← sum_mass 3 k, Finset.prod_univ_sum]

def coeff (D : Shifts n) (ξ : X 4) : ℂ :=
  cvol 4 • weight k ξ • ft (kernel k L w t D) ξ

def ideal (f : Fin n → Signal) (z : X 4) : ℂ :=
  ∑ D ∈ points n k, ∑ ξ ∈ pts 4 k,
    coeff k L w t D ξ * wave ξ z * readout L f z D
end

variable {f : ℋ (Fin n → Signal)} {w : ℋ (X 4 → ℂ)} {t : ℋ (X 3 → ℂ)}
  {z : ℋ (X 4)} {k : ℋ ℕ}

lemma base (x : ℋ (X d)) : B (1 : ℋ ℝ) (br x) ∧ B x (br x) :=
  dom_br_iff.mp .refl

lemma fee_bound (m : ℕ) (x : ℋ (X d)) (T : X d →L[ℝ] X d) :
    B (undo x * wgt m (T x)) (br x ^ (d+1+m)) := by
  have h : B (1 + ‖T x‖) (br x) := (base x).1.add ((base x).2.clm T).norm
  simp only [pow_add _ _ m]
  exact Dom.mul_real .refl (h.pow m)

lemma leg_price (m : ℕ) (D : ℋ (X 3)) (z : ℋ (X 4))
    (A : Mat 3 4) (T : X 3 →L[ℝ] X 3) :
    B (weight k D * (1 * (br (A.mv z + D) ^ (4 + m))⁻¹))
      ((mass k D / wgt m (T D)) * br z ^ (4 + m)) := by
  have az : B (A.mv z) (br z) := (base z).2.clm A.clm
  obtain ⟨y1, y⟩ := base (A.mv z + D)
  have dg : B (br D) (br (A.mv z + D) * br z) := by
    rw [dom_br_iff]
    constructor <;> dominance only [y1, y, az, (base z).1]
  have h : B (undo D * wgt m (T D))
      (br (A.mv z + D) ^ (4 + m) * br z ^ (4 + m)) := by
    simp only [← mul_pow]
    exact (fee_bound m D T).trans (dg.pow _)
  unfold weight
  have e : Ev (0 < wgt m (T D)) := .all (wgt_pos ..)
  dominance only [h, e]

/-- For any internal D, Schwartz bounds at the mass scale with arbitrary decay.
`leg_price` uses decay of `t` to trade between growth in z and D. -/
lemma kernelRapid (L : Labels n) (hw : ordinary.Rapid w 1) (ht : ordinary.Rapid t 1)
    (D : ℋ (Shifts n)) (m : ℕ) (T : X 3 →L[ℝ] X 3) :
    ordinary.Rapid (kernel k L w t D) (massD k D / ∏ i, wgt m (T (D i))) := by
  let rates : ℋ (Fin n → ℝ) := fun i => mass k (D i) / wgt m (T (D i))
  suffices ordinary.Rapid (kernel k L w t D) (1 * ∏ i, rates i) by
    simpa only [one_mul, rates, massD, Finset.prod_div_distrib] using this
  refine hw.mul_poly ((4+m)*n) ?_
  intro z
  have h (i : Fin n) : S (leg k L t D i) z (rates i * br z ^ (4+m)) := by
    have hp : S (fun z => t (y L D z i)) z (1 * (br (y L D z i) ^ (4+m))⁻¹) :=
      (ht _ (4+m)).translate.comp
        ((Drift.id.clm (L i).clm).fits (fun _ => by simp only [mul_one]; exact .refl))
    have hs : S (fun z => weight k (D i) • t (y L D z i)) z (rates i * br z ^ (4+m)) :=
      ((Sym.const .refl).smul hp).mono (leg_price m _ z (L i) T)
    unfold leg α
    split
    · exact hs.clm Complex.conjCLE.toContinuousLinearMap
    · exact hs
  simpa only [pow_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using Sym.prod Finset.univ (fun i _ => h i)

/-- Approximate inversion at limited z: the wave does not disturb rapid bounds in ξ. -/
lemma inversion {g : ℋ (X d → ℂ)} {a : ℋ ℝ} {z : ℋ (X d)}
    (hg : ordinary.Rapid g a) (hz : B z 1) (k : ℋ ℕ) :
    B ((∑ ξ ∈ pts d k, (cvol d • weight k ξ • ft g ξ) * wave ξ z) - g z)
      (err d k * a) := by
  have r : ordinary.Rapid (fun ξ => wave ξ z * ft g ξ) a := by
    intro ξ m
    have s : S (fun ξ => wave ξ z) ξ 1 := by
      have eq : (fun [Cur] ξ => wave ξ z) = fun [Cur] => wave z := by
        funext _ ξ; unfold wave; rw [dotProduct_comm]
      rw [eq]
      exact (ordinary.sym_wave z ξ).cost (fun i => hz.clm (ContinuousLinearMap.proj i))
    simpa only [one_mul] using s.mul (hg.ft ξ m)
  refine (((Dom.const (cvol d)).smul (quadrature r k)).congr ?_).trans ?_
  · evt [hg.ift_ft] with h
    rw [smul_sub, ← ift, h, Finset.smul_sum]
    simp only [smul_mul_assoc, mul_comm (ft g _)]
  · simp only [one_mul]
    exact .refl

lemma readout_bd (hf : ∀ i, Schwartz (f i)) (L : Labels n) (D : ℋ (Shifts n))
    (z : ℋ (X 4)) : B (readout L f z D) 1 := by
  choose b hb using fun i =>
    ((Rapid.sym (hf i) (y L D z i)).clm (ContinuousLinearMap.proj Hel.pos)).val.exists_cv
  exact Cv.dom (tendsto_finsetProd _ (fun i _ => (hb i).post (α_cont i).continuousAt))

def High (k : ℋ ℕ) : Prop := Tendsto (@k) curU atTop

lemma perturb {x y : ℋ ℂ} {a : ℂ} (hk : High k) (hx : Cv x a)
    (h : B (y - x) (err d k)) : Cv y a := by
  have hy := h.cv_zero ((gap_small d).comp hk)
  simpa only [zero_add, sub_add_cancel] using hy.add hx

def tone (t : X 3 → ℂ) (g : Signal) (x : X 3) := t x * g x .pos
def note (k : ℕ) (t : X 3 → ℂ) (g : Signal) (a : X 3) :=
  ∑ x ∈ pts 3 k, weight k x • tone t g (a+x)

/-- Quadrature for a probe, translated by a limited offset. -/
lemma note_cv (hk : High k) (ht : ordinary.Rapid t 1)
    {g : ℋ Signal} (hg : Schwartz g) {a : ℋ (X 3)} (ha : B a 1) :
    ∃ b, Cv (probe t g) b ∧ Cv (note k t g a) b := by
  have h : ordinary.Rapid (fun x => tone t g (a+x)) 1 := by
    intro x m
    have s := ((ht (x+a) m).mul
      ((Rapid.sym hg (x+a)).clm (ContinuousLinearMap.proj Hel.pos))).translate
    have dx : B (br x) (br (x+a)) := by
      obtain ⟨y1, y⟩ := base (x+a)
      exact dom_br_iff.mpr ⟨y1, by dominance only [y, y1, ha]⟩
    refine (s.congr ?_).mono ?_
    · evt []
      exact .of_forall fun x => congrArg (tone t g) (add_comm a x)
    · dominance only [dx.pow m, Ev.all (pow_pos (br_pos x) m)]
  obtain ⟨b, hb⟩ := h.mass.dom.exists_cv
  refine ⟨b, ?_, perturb (d := 3) hk hb ?_⟩
  · simpa only [integral_add_left_eq_self] using! hb
  · simpa only [mul_one] using! quadrature h k

def listen (k : ℕ) (L : Labels n) (t : X 3 → ℂ) (f : Fin n → Signal)
    (z : X 4) (i : Fin n) :=
  α i (note k t (f i) ((L i).mv z))

lemma chorus (k : ℕ) (L : Labels n) (w : X 4 → ℂ) (t : X 3 → ℂ)
    (f : Fin n → Signal) (z : X 4) :
    w z * ∏ i, listen k L t f z i =
      ∑ D ∈ points n k, kernel k L w t D z * readout L f z D := by
  simp only [listen, note, tone, map_sum, ← smul_mul_assoc, map_mul]
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  simp only [points, kernel, leg, y, readout, Finset.prod_mul_distrib, ← mul_assoc]

/-- Ideal synthesis: convergence at any limited z, at any unlimited quadrature level. -/
lemma ideal_cv (L : Labels n) (hw : ordinary.Rapid w 1) (ht : ordinary.Rapid t 1)
    (hf : ∀ i, Schwartz (f i)) (hz : B z 1) (hk : High k) :
    Cv (ideal k L w t f z - w z * probes t f) 0 := by
  choose b hb hn using fun i => note_cv hk ht (hf i) (hz.clm (L i).clm)
  obtain ⟨a, ha⟩ := (hw.sym z).val.exists_cv
  have hp : Cv (probes t f) (∏ i, α i (b i)) := by
    simp only [probes, signAct]
    exact tendsto_finsetProd _ fun i _ => (hb i).post (α_cont i).continuousAt
  have hl : Cv (∏ i, listen k L t f z i) (∏ i, α i (b i)) :=
    tendsto_finsetProd _ fun i _ => (hn i).post (α_cont i).continuousAt
  have hi : Cv (ideal k L w t f z) (a * ∏ i, α i (b i)) := by
    refine perturb (d := 4) hk (ha.mul hl) ?_
    simp only [chorus, ideal, ← Finset.sum_sub_distrib, ← Finset.sum_mul, ← sub_mul]
    apply sum_dom sum_massD
    intro D
    have r : ordinary.Rapid (kernel k L w t D) (massD k D) := by
      simpa [wgt] using kernelRapid (k := k) L hw ht D 0 0
    simpa only [mul_one, coeff] using (inversion r hz k).mul (readout_bd hf L D z)
  simpa only [sub_self] using hi.sub (ha.mul hp)

def cost (m : ℕ) (T : X 3 →L[ℝ] X 3) (D : Shifts n) (ξ : X 4) :=
  wgt m ξ * ∏ i, wgt m (T (D i))

/-- Cost before duplication. T accounts for paying for the affine shift
in transported rather than sample coordinates. -/
lemma coeff_light (L : Labels n) (hw : ordinary.Rapid w 1) (ht : ordinary.Rapid t 1)
    (k : ℋ ℕ) (m : ℕ) (T : X 3 →L[ℝ] X 3) :
    B (∑ D ∈ points n k, ∑ ξ ∈ pts 4 k, ‖coeff k L w t D ξ‖ * cost m T D ξ) 1 := by
  refine sum_dom sum_massD fun D => sum_dom (sum_mass 4) fun ξ => ?_
  have h := ((kernelRapid (k := k) L hw ht D m T).ft ξ (4+1+m)).val
  have b := fee_bound m ξ (.id ℝ _)
  simp only [ContinuousLinearMap.id_apply] at b
  unfold coeff cost weight
  dominance only [h, b]

/-! ## Palette realization

For an ideal coefficient and frequency, split into a bit per leg
(selection of positive helicity), then into copies with bounded
constant phases implementing a complex scalar exactly. Costs add.
This is a standard, non-asymptotic fact.
-/

abbrev Response (n : ℕ) := (Fin n → Signal) → X 4 → (Fin n → Hel) → ℂ

def Plays (P : Collision n) (A : Mat 3) (g : ℝ) (r : Response n)
    (price : ℕ → ℝ) (p : Palette n) :=
  p.Ok A ∧
    (∀ f z hv, g • (∑ i ∈ p.keys, (p.row i).response P f z hv) = r f z hv) ∧
    (∀ m, g * ∑ i ∈ p.keys, (p.row i).cost m ≤ price m)

/-- Can play response `r` at the given price (all polynomial weight orders at once). -/
def Performs (P : Collision n) (A : Mat 3) (g : ℝ) (r : Response n) (price : ℕ → ℝ) :=
  ∃ p, Plays P A g r price p

variable {P : Collision n} {A : Mat 3} {g : ℝ} {r : Response n} {price : ℕ → ℝ}

lemma Performs.pack {ι : Type} {s : Finset ι} (hs : s.Nonempty)
    (a : ι → Atom n) (ok : ∀ i ∈ s, (a i).Ok A)
    (resp : ∀ f z hv, g • (∑ i ∈ s, (a i).response P f z hv) = r f z hv)
    (cost : ∀ m, g * ∑ i ∈ s, (a i).cost m ≤ price m) :
    Performs P A g r price := by
  classical
  let : Encodable ↥s := Encodable.ofCountable _
  let e : {i // i ∈ s} ↪ Addr := (Encodable.encode' _).trans (Infinite.natEmbedding _)
  let row := Function.extend e (fun i => a i) default
  refine ⟨⟨s.attach.map e, row⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (Finset.attach_nonempty_iff.mpr hs).map
  · intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    simpa [row, e.injective.extend_apply] using ok i i.property
  · intro f z hv
    simp only [Finset.sum_map, row, e.injective.extend_apply]
    rw [s.sum_attach (fun i => (a i).response P f z hv)]
    exact resp f z hv
  · intro m
    simp only [Finset.sum_map, row, e.injective.extend_apply]
    rw [s.sum_attach (fun i => (a i).cost m)]
    exact cost m

lemma Performs.many {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (r' : ι → Response n) (price' : ι → ℕ → ℝ)
    (h : ∀ i, Performs P A g (r' i) (price' i))
    (hr : ∀ f z hv, (∑ i ∈ s, r' i f z hv) = r f z hv)
    (hp : ∀ m, (∑ i ∈ s, price' i m) = price m) :
    Performs P A g r price := by
  choose p ok resp cost using h
  refine pack (s := s.sigma (fun i => (p i).keys)) ?_ (fun i => (p i.1).row i.2) ?_ ?_ ?_
  · obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := (ok i).1
    exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, hj⟩⟩
  · exact fun i h => (ok _).2 _ (Finset.mem_sigma.mp h).2
  · intro f z hv
    rw [Finset.sum_sigma, Finset.smul_sum]
    simp only [resp, hr]
  · intro m
    rw [Finset.sum_sigma, Finset.mul_sum, ← hp]
    exact Finset.sum_le_sum fun i _ => cost i m

open Complex (I exp)

/-- Write C as g times N copies of a pair of unit phases. -/
lemma tones (C : ℂ) (hg : 0 < g) :
    ∃ (N : ℕ) (p : Bool → ℝ),
      0 < N ∧ g * N ≤ ‖C‖ + g ∧ (∀ b, |p b| ≤ 2*π) ∧
      (g*N : ℝ) • (∑ b, exp (I * p b)) = C := by
  let N := ⌊‖C‖/g⌋₊ + 1
  have lo : ‖C‖ < g*N := by
    rw [mul_comm, ← div_lt_iff₀ hg]
    simpa [N] using Nat.lt_floor_add_one (‖C‖/g)
  have h : 0 < g*N := (norm_nonneg _).trans_lt lo
  let θ := Real.arccos (‖C‖ / (2*(g*N)))
  refine ⟨N, fun b => C.arg + if b then θ else -θ, Nat.succ_pos _, ?_, ?_, ?_⟩
  · simp only [N, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    gcongr
    rw [mul_comm, ← le_div_iff₀ hg]
    exact Nat.floor_le (by positivity)
  · intro b
    rw [two_mul]
    exact (abs_add_le ..).trans (add_le_add (Complex.abs_arg_le_pi _) (by
      split <;> simp [θ, abs_of_nonneg (Real.arccos_nonneg _), Real.arccos_le_pi]))
  · have cos : g*N*(2 * Real.cos θ) = ‖C‖ := by
      unfold θ
      rw [Real.cos_arccos]
      · rw [← mul_assoc, mul_comm (g*N), mul_div_cancel₀]
        positivity
      · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity)
      · rw [div_le_iff₀ (by positivity)]
        linarith only [lo, h]
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_add, Complex.ofReal_neg,
      add_mul, Complex.exp_add, mul_comm I]
    rw [← mul_add, ← Complex.two_cos, Complex.real_smul,
      mul_left_comm, ← Complex.ofReal_cos]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, cos,
      mul_comm, Complex.norm_mul_exp_arg_mul_I]

def labels (P : Collision n) (A : Mat 3) : Labels n :=
  fun i => A.inv.mm (P.leaf i).proj

def action (A : Mat 3) (D : X 3) (R : Mat 2) : Tx :=
  ⟨A, -A.mv D, R⟩

def stroke (A : Mat 3) (D : Shifts n) (R : Fin n → Mat 2) (ξ : X 4) (p : ℝ) : Atom n :=
  ⟨fun i => action A (D i) (R i), p, ξ⟩

def ink (P : Collision n) (A : Mat 3) (D : Shifts n)
    (R : Fin n → Mat 2) (ξ : X 4) : Response n :=
  fun f z hv => wave ξ z * ∏ i, α i
    ((action A (D i) (R i)).coeff (hv i) * f i (y (labels P A) D z i) (hv i))

lemma cost_pos (m : ℕ) (T : X 3 →L[ℝ] X 3) (D : Shifts n) (ξ : X 4) : 0 < cost m T D ξ :=
  mul_pos (wgt_pos ..) (Finset.prod_pos fun _ _ => wgt_pos ..)

def overhead (m : ℕ) := (1 + 2*π)^m
lemma overhead_pos (m : ℕ) : 0 < overhead m := by unfold overhead; positivity

lemma stroke_response (h : UnitMatrix A) (D : Shifts n) (ξ : X 4) (R : Fin n → Mat 2)
    (f : Fin n → Signal) (z : X 4) (hv : Fin n → Hel) (p : ℝ) :
    (stroke A D R ξ p).response P f z hv = exp (I*p) * ink P A D R ξ f z hv := by
  have back (i : Fin n) : (action A (D i) (R i)).back ((P.leaf i).proj.mv z) =
      y (labels P A) D z i := by
    simp [action, Tx.back, y, labels, Mat.mv_add, Mat.mm_mv,
      Mat.inv_mv_mv (show A.det ≠ 0 from h.2.symm ▸ one_ne_zero)]
  simp [stroke, Atom.response, Atom.phase, ink, wave, mul_add, Complex.exp_add, mul_assoc,
    Collision.factor, signAct, Atom.send, Tx.send, back]

lemma stroke_cost (A : Mat 3) (D : Shifts n) (R : Fin n → Mat 2) (ξ : X 4) (m : ℕ)
    {p : ℝ} (hp : |p| ≤ 2*π) :
    (stroke A D R ξ p).cost m ≤ overhead m * cost m (-A.clm) D ξ := by
  have hw : wgt m p ≤ overhead m :=
    pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hp) m
  rw [Atom.cost, mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (cost_pos m (-A.clm) D ξ).le

/-- A single modulated sample with rotations, implementing its coefficient. -/
lemma play (P : Collision n) (h : UnitMatrix A) (hg : 0 < g)
    (D : Shifts n) (ξ : X 4) {C : ℂ} {r : ℝ} (hC : ‖C‖ ≤ r)
    (R : Fin n → Mat 2) (hR : ∀ i, (R i).IsRot) :
    Performs P A g (fun f z hv => C * ink P A D R ξ f z hv)
      (fun m => (r + g) * (2 * (overhead m * cost m (-A.clm) D ξ))) := by
  obtain ⟨N, p, hN, e, hp, eq⟩ := tones C hg
  let : NeZero N := ⟨hN.ne'⟩
  refine Performs.pack Finset.univ_nonempty
    (fun i : Fin N × Bool => stroke A D R ξ (p i.2)) ?_ ?_ ?_
  · exact fun _ _ i => ⟨⟨h.1, h.2.symm ▸ zero_lt_one, hR i⟩, rfl⟩
  · intro f z hv
    simp only [stroke_response h, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.sum_mul]
    rw [← eq, mul_smul, Nat.cast_smul_eq_nsmul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  · intro m
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _
      (fun i _ => stroke_cost _ _ _ _ m (hp i.2))) hg.le).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat, mul_assoc (N : ℝ), ← mul_assoc g]
    exact mul_le_mul_of_nonneg_right (e.trans (add_le_add hC le_rfl))
      (mul_nonneg (by norm_num) (mul_pos (overhead_pos m) (cost_pos ..)).le)

-- Project by averaging identity with a screen rotation of π/4, acting as
-- i on positive helicity and -i on negative, with compensating phase -i.

def u := Real.sqrt (1/2)
def rot (b : Bool) : Mat 2 := if b then ![![u, -u], ![u, u]] else Mat.one 2
lemma u_sq : u*u = 1/2 := Real.mul_self_sqrt (by norm_num)

lemma rot_ok (b : Bool) : (rot b).IsRot := by
  cases b
  · simp [rot, Mat.IsRot]
  constructor
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rot, Mat.one, Mat.mm, Mat.tp, Fin.sum_univ_two, u_sq]
  · norm_num [rot, Mat.det, Mat.toMatrix, Matrix.det_fin_two, u_sq]

def tint (b : Bool) : ℂ := (if b then -I else 1)/2

lemma choosePos (h : UnitMatrix A) (D : X 3) (e : Hel) :
    ∑ b, tint b * (action A D (rot b)).coeff e =
      if e = .pos then 1 else 0 := by
  have uI : (⟨u, u⟩ : ℂ)^2 = I := by
    apply Complex.ext <;> norm_num [sq, u_sq]
  have ii : -I/2 * I = 1/2 := by rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]
  cases e <;> norm_num [tint, action, rot, Tx.coeff, h.2, Mat.one, uI,
    ← map_pow, show (⟨1, 0⟩ : ℂ) = 1 from rfl, ii]

abbrev Bits (n : ℕ) := Fin n → Bool
def tintD (b : Bits n) : ℂ := ∏ i, α i (tint (b i))

lemma tintD_le (b : Bits n) : ‖tintD b‖ ≤ 1 := by
  have h (b : Bool) : ‖tint b‖ ≤ 1 := by cases b <;> norm_num [tint]
  rw [tintD, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  unfold α
  split <;> simpa using h (b i)

lemma select (h : UnitMatrix A) (D : Shifts n) (ξ : X 4)
    (f : Fin n → Signal) (z : X 4) (hv : Fin n → Hel) :
    ∑ b : Bits n, tintD b * ink P A D (rot ∘ b) ξ f z hv =
      if hv = (fun _ => .pos) then wave ξ z * readout (labels P A) f z D else 0 := by
  simp only [ink, Function.comp_apply, tintD,
    mul_left_comm _ (wave ξ z), ← Finset.mul_sum, ← Finset.prod_mul_distrib,
    ← map_mul, ← mul_assoc]
  rw [← Fintype.prod_sum (fun i b => α i
    (tint b * (action A (D i) (rot b)).coeff (hv i) *
      f i (y (labels P A) D z i) (hv i)))]
  simp only [← map_sum, ← Finset.sum_mul, choosePos h]
  split
  · rename_i he; simp [he, readout]
  · rename_i he
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext he)
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [hi]

def fee (n m : ℕ) : ℝ := Fintype.card (Bits n) * (2 * overhead m)

/-- Implement an ideal atom (positive leg selection) with coefficient C.
All other helicity assignments get zero response. -/
lemma single (P : Collision n) (h : UnitMatrix A) (hg : 0 < g) (C : ℂ)
    (D : Shifts n) (ξ : X 4) :
    Performs P A g
      (fun f z hv => if hv = (fun _ => .pos) then
        C * wave ξ z * readout (labels P A) f z D else 0)
      (fun m => fee n m * ((‖C‖ + g) * cost m (-A.clm) D ξ)) := by
  have bd (b : Bits n) : ‖C * tintD b‖ ≤ ‖C‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (tintD_le b)
  refine Performs.many _ Finset.univ_nonempty _ _
    (fun b : Bits n => play P h hg D ξ (bd b) (rot ∘ b) (fun _ => rot_ok _)) ?_ ?_
  · intro f z hv
    simp only [mul_assoc, ← Finset.mul_sum, select h]
    split <;> simp
  · intro m
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, fee]
    ac_rfl

def priceOf (k : ℕ) (P : Collision n) (A : Mat 3) (g : ℝ)
    (w : X 4 → ℂ) (t : X 3 → ℂ) (m : ℕ) :=
  ∑ D ∈ points n k, ∑ ξ ∈ pts 4 k,
    fee n m * ((‖coeff k (labels P A) w t D ξ‖ + g) * cost m (-A.clm) D ξ)

def concert (k : ℕ) (P : Collision n) (A : Mat 3) (w : X 4 → ℂ) (t : X 3 → ℂ) : Response n :=
  fun f z hv => if hv = (fun _ => .pos) then ideal k (labels P A) w t f z else 0

/-- Implement the exact ideal response of a given quadrature. -/
lemma render (P : Collision n) (h : UnitMatrix A) (hg : 0 < g)
    (k : ℕ) (w : X 4 → ℂ) (t : X 3 → ℂ) :
    Performs P A g (concert k P A w t) (priceOf k P A g w t) := by
  refine Performs.many ((points n k) ×ˢ pts 4 k) ?_ _ _ (fun p =>
    single P h hg (coeff k (labels P A) w t p.1 p.2) p.1 p.2) ?_ ?_
  · have hp (d : ℕ) : (pts d k).Nonempty := ⟨sample d k 0, by simp [pts]⟩
    exact Finset.Nonempty.product (by simp [points, hp]) (hp _)
  · intro f z hv
    simp [Finset.sum_product, concert, ideal]
  · intro m; simp only [Finset.sum_product, priceOf]

/-! ## Cost and final synthesis -/

lemma overhead_clear (F : ℕ → ℝ) {g : ℋ ℝ} (hg : FineGain g) :
    B (g * F (Ep.slow 0)) 1 := by
  have le : Ev (‖F (Ep.slow 0)‖ ≤ Ep.slow 1) := by
    evt [Ep.le_slow 1 (fun v => ⌈‖F (v 0)‖⌉₊)] with h
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  dominance only [hg.upper, le]

lemma cheap (P : Collision n) (A : Mat 3) {g : ℋ ℝ} (hg : FineGain g)
    (hw : ordinary.Rapid w 1) (ht : ordinary.Rapid t 1) (m : ℕ) :
    B (priceOf (Ep.slow 0) P A g w t m) 1 := by
  simp only [priceOf, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  have e : B (fee n m) 1 := Dom.const _
  simpa only [mul_one] using e.mul_real
    ((coeff_light (labels P A) hw ht (Ep.slow 0) m (-A.clm)).add
      (overhead_clear (fun k => ∑ D ∈ points n k, ∑ ξ ∈ pts 4 k, cost m (-A.clm) D ξ) hg))

def score (n k : ℕ) : Composer n :=
  fun P A g w t => Classical.epsilon (Plays P A g (concert k P A w t) (priceOf k P A g w t))

lemma success (n : ℕ) : Composer.Good (score n (Ep.slow 0)) := by
  intro P _ A hA g hg w hw t ht
  let k : ℋ ℕ := Ep.slow 0
  have hk : High k := tendsto_atTop.2 fun a => Ep.le_slow 0 (fun _ => a)
  have hh : Ev (Plays P A g (concert k P A w t) (priceOf k P A g w t)
      (score n k P A g w t)) :=
    hg.pos.mono fun pos => Classical.epsilon_spec (render P hA pos k w t)
  refine ⟨hh.mono (fun h => h.1), fun m => ?_, ?_⟩
  · apply (cheap P A hg hw ht m).mono_left
    evt [hh, hg.pos] with h pos
    rw [Real.norm_of_nonneg]
    · exact (h.2.2 m).trans (le_abs_self _)
    · exact mul_nonneg pos.le (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (wgt_pos ..).le (wgt_pos ..).le)
          (Finset.prod_nonneg (fun _ _ => (wgt_pos ..).le)))
  · intro f hf z hz hv
    have sy : Cv (concert k P A w t f z hv -
        if hv = (fun _ => .pos) then w z * probes t f else 0) 0 := by
      by_cases h : hv = (fun _ => .pos)
      · simpa [concert, h] using ideal_cv (labels P A) hw ht hf hz hk
      · simp only [concert, h, ite_false, sub_self]
        exact cv_const
    exact sy.congr' (hh.mono fun h => congrArg (fun x => x - _) (h.2.1 f z hv).symm)

end Rank

-- end internal

/-- Synthesis lemma of `Palette`. -/
public theorem rankOne : RankOne := /-impl-/
  fun n => ⟨_, Rank.success n⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
