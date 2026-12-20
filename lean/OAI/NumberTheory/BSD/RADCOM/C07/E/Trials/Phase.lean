module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Moments

/-!
# Decode the quaternionic phase and average successes

* Construct phase as a.e. limit of block averages along one pilot
  sequence (`exists_model`).
* On any model satisfying the moment laws, block-averaged residuals
  of trial vectors and trial bipolar signals go to zero. Thus for
  trials along any sequence with distinct indices, fixed widths
  and convergent threshold, averaged successes converge a.e. to
  the predicted function of clock and phase (`ae_limit`).
-/

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace Quaternion

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials
open Decode

variable {C : Sheet}

/-! ### Uniform bounds -/

lemma RV.pre {α β X : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace X] [TopologicalSpace X] {f : α → X} (hf : RV f)
    {g : β → α} (hg : Measurable g) :
    RV (fun p => f (g p)) := by
  obtain ⟨K,h,k⟩ := hf.compact
  exact ⟨hf.meas.comp hg, K, h, fun _ => k _⟩

lemma RV.seq {e : ℕ → ℝ} {x} (h : Tendsto e atTop (𝓝 x)) : RV e :=
  ⟨measurable_of_countable _, _, h.isCompact_insert_range, fun n => .inr ⟨n,rfl⟩⟩

lemma rvSeqSuccess (t : ℕ → Trial) (i s) :
    RV (fun p : ℕ × Ω => successInd (t p.1) i s p.2) := by
  refine ⟨measurable_from_prod_countable_right (fun k => (rv_success (t k) i s).meas),
    {0,1}, isCompact_singleton.insert _, fun p => ?_⟩
  unfold successInd
  by_cases h : p.2 ∈ event (success (t p.1) i s) <;> simp [h]

lemma rvSeqJ (t : ℕ → Trial) (i) :
    RV (fun p : ℕ × Ω => J (t p.1) i p.2) := by
  unfold J bipolar
  exact ((rvSeqSuccess t i true).pair (rvSeqSuccess t i false)).comp
    (g := fun p => (p.1+p.2)/2) (by fun_prop)

lemma rvSeqV {c : Cell C} {t : ℕ → Trial} {w}
    (hw : ∀ k, c.w (t k).n = w) :
    RV (fun p : ℕ × Ω => c.V (t p.1) p.2) := by
  unfold Cell.V
  simp_rw [hw, Width.signal]
  refine RV.sum _ (fun i => ?_)
  exact ((rvSeqSuccess t i true).pair (rvSeqSuccess t i false)).comp
    (g := fun p => ((p.1-p.2)/(4*w.b)) • axis i) (by fun_prop)

namespace Cell
variable [C.Length] {c : Cell C}

/-! ### Pilot sequence -/

lemma from_pilot {m : Stage} (h : c.StageLaws m) (hc : c.Good)
    {t : ℕ → Trial} (ht : ∀ i, c.Legal (t i)) (inj : StrictMono (fun i => (t i).n))
    {w} (hw : ∀ i, c.w (t i).n = w)
    {p : ℝ × ℝ → ℝ} (hp : Continuous p)
    (normal : ∀ i ω, p (m.coord ω) * d (t i).e (t i).l (m.coord ω) = 1) :
    ∃ v, c.Laws v := by
  have := h.finite
  have vx := h.coord_rv
  let f i ω := p (m.coord ω) • c.V (t i) ω
  have vf : RV (fun x : ℕ × Ω => f x.1 x.2) :=
    (((vx.comp hp).pre measurable_snd).pair (rvSeqV hw)).comp
      (g := fun x => x.1 • x.2) (by fun_prop)
  have test (i) {u} (hu : c.Legal u) (ne : (t i).n ≠ u.n)
      {r} (hr : Continuous r) :
      ∫ ω, ⟪f i ω, r (m.coord ω) • c.V u ω⟫ ∂m.μ =
        ∫ ω, r (m.coord ω) * d u.e u.l (m.coord ω) ∂m.μ := by
    simp_rw [real_inner_smul_right, f, real_inner_smul_left, ← mul_assoc]
    rw [h.dot' hc (ht i) hu ne (r := fun x => r x * p x) (hr.mul hp)]
    congr 1
    funext ω
    rw [← mul_assoc, mul_assoc _ (p _), normal, mul_one]
  have ar : ArrayLaw m.μ f (∫ _, (1 : ℝ) ∂m.μ) := by
    refine ⟨fun i => vf.pre (measurable_const.prodMk measurable_id'), ?_, fun i j hij => ?_⟩
    · obtain ⟨C,b⟩ := vf.bound
      exact ⟨C, fun i ω => b (i,ω)⟩
    · exact (test i (ht j) (inj.injective.ne hij) hp).trans
        (integral_congr_ae (Eventually.of_forall (normal j)))
  obtain ⟨g,vg,l⟩ := ar.ae_limit
  have mix {u} (hu : c.Legal u) {r} (hr : Continuous r) :
      ∫ ω, r (m.coord ω) * ⟪g ω, c.V u ω⟫ ∂m.μ =
        ∫ ω, r (m.coord ω) * d u.e u.l (m.coord ω) ∂m.μ := by
    simp_rw [← real_inner_smul_right]
    refine av_inner_limit ar.rv (by fun_prop) ar.bounded l ?_
    filter_upwards [inj.tendsto_atTop.eventually (eventually_gt_atTop u.n)]
      with i hi using test i hu hi.ne' hr
  have sec {r : ℝ × ℝ → ℝ} (hr : Continuous r) :
      ∫ ω, r (m.coord ω) * ‖g ω‖^2 ∂m.μ = ∫ ω, r (m.coord ω) ∂m.μ := by
    simp_rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_right]
    refine av_inner_limit ar.rv (by fun_prop) ar.bounded l ?_
    refine Eventually.of_forall fun i => ?_
    simp_rw [real_inner_smul_right, f, real_inner_smul_left, ← mul_assoc,
      real_inner_comm (g _) (c.V (t i) _)]
    rw [mix (ht i) (r := fun x => r x * p x) (hr.mul hp)]
    congr 1
    funext ω
    rw [mul_assoc, normal, mul_one]
  obtain ⟨K,k,b⟩ := vg.compact
  exact ⟨⟨m,g⟩, h, vg.meas, k.isBounded.subset (range_subset_iff.mpr b),
    fun hr => sec hr, fun hu _ hr => mix hu hr⟩

lemma exists_model (hc : c.Good) : ∃ v, c.Laws v := by
  obtain ⟨m,h⟩ := hc.exists_stage
  obtain ⟨u,hu,hi⟩ := hc.exists_legal
  have l : 0 < u.l := c.box.nuHi_pos.trans_le hu.slope
  obtain ⟨a,ha,k⟩ := extraction_of_frequently_atTop (hc.repeat_width (c.w u.n))
  let p (x : ℝ × ℝ) := d u.e u.l (x.1, min x.2 c.box.h)
  have pp x : 0 < p x :=
    d_pos ((mul_le_mul_of_nonneg_left (min_le_right ..) l.le).trans_lt hi)
  refine from_pilot h hc (t := fun i => ⟨a i,u.e,u.l⟩) (fun i => ?_) ha k
    (p := fun x => (p x)⁻¹) (Continuous.inv₀ (by unfold p; fun_prop) (fun x => (pp x).ne'))
    (fun i ω => ?_)
  · change (c.w (a i)).Legal _ _ _
    rw [k]; exact hu
  · have z : d u.e u.l (m.coord ω) = p (m.coord ω) := by
      unfold p
      rw [min_eq_left (h.coord_mem ω).2.2]
    exact (congrArg (_ * ·) z).trans (inv_mul_cancel₀ (pp _).ne')

public lemma Good.laws (hc : c.Good) : c.Laws c.model :=
  Classical.epsilon_spec (exists_model hc)

public lemma Laws.rv_g {m} (h : c.Laws m) : RV m.g :=
  ⟨h.measurable_g, _, h.bounded_g.isCompact_closure, fun _ => subset_closure (mem_range_self _)⟩

namespace Laws

variable {m} (h : c.Laws m) (hc : c.Good)
include h hc

lemma orthoV {t u} (ht : c.Legal t) (hu : c.Legal u) (ne : t.n ≠ u.n) :
    ∫ ω, ⟪c.V t ω - d t.e t.l (m.coord ω) • m.g ω,
          c.V u ω - d u.e u.l (m.coord ω) • m.g ω⟫ ∂m.μ = 0 := by
  have := h.finite
  have gv := h.rv_g
  have xv := h.coord_rv
  simp_rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (m.g _) (c.V t _), real_inner_self_eq_norm_sq, ← mul_assoc]
  rw [integral_sub, integral_sub, integral_sub,
    h.toStageLaws.dot hc ht hu ne, h.mixed ht (by fun_prop), h.mixed hu (by fun_prop),
    h.second (r := fun x => d t.e t.l x * d u.e u.l x) (by fun_prop)]
  · simp [mul_comm]
  all_goals exact RV.int (by fun_prop)

lemma orthoJ {t u} (ht : c.Legal t) (hu : c.Legal u) (ne : t.n ≠ u.n) (i) :
    ∫ ω, ⟪J t i ω - (c.w t.n).A t.e t.l (m.coord ω),
          J u i ω - (c.w u.n).A u.e u.l (m.coord ω)⟫ ∂m.μ = 0 := by
  have := h.finite
  have xv := h.coord_rv
  have eq (x y : ℝ) : ⟪x,y⟫ = x*y := by simp [mul_comm]
  simp_rw [eq, sub_mul, mul_sub]
  rw [integral_sub, integral_sub, integral_sub, h.toStageLaws.pair hc ht hu ne]
  · simp_rw [mul_comm (J t i _)]
    rw [h.toStageLaws.one hc ht i (by fun_prop), h.toStageLaws.one hc hu i (by fun_prop)]
    simp [mul_comm]
  all_goals exact RV.int (by fun_prop)

end Laws
end Cell

@[expose] public section
namespace Decode

def sign (s : Bool) : ℝ := if s then 1 else -1

def ray (i : Fin 4) (s : Bool) : ℍ := sign s • axis i

/-- Predicted success from clock and phase. -/
def prediction (w : Width) (e l : ℝ) (i : Fin 4) (s : Bool) (x : ℝ × ℝ) (g : ℍ) :=
  w.A e l x + 2 * w.b * d e l x * ⟪ray i s,g⟫

lemma norm_ray (i s) : ‖ray i s‖ = 1 := by
  rw [ray, norm_smul, axes.norm_eq_one]
  cases s <;> simp [sign]

lemma success_eq (c : Cell C) (t i s ω) :
    successInd t i s ω = J t i ω + 2 * (c.w t.n).b * ⟪ray i s, c.V t ω⟫ := by
  rw [ray, real_inner_smul_left, V_coord, J, bipolar, Width.signal]
  have := (c.w t.n).b_pos
  cases s <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring

private lemma ae_av {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : ℕ → Ω → E} {x : Ω → E}
    (hf : RV (fun p : ℕ × Ω => f p.1 p.2))
    (hg : RV (fun p : ℕ × Ω => g p.1 p.2))
    (o : ∀ i j, i ≠ j → ∫ ω, ⟪f i ω - g i ω, f j ω - g j ω⟫ ∂μ = 0)
    (l : ∀ ω, Tendsto (fun k => g k ω) atTop (𝓝 (x ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => av n (fun k => f k ω)) atTop (𝓝 (x ω)) := by
  have v := (hf.pair hg).comp (g := fun p => p.1 - p.2) (by fun_prop)
  obtain ⟨C,b⟩ := v.bound
  have a : ArrayLaw μ (fun k ω => f k ω - g k ω) 0 :=
    ⟨fun i => v.pre (measurable_const.prodMk measurable_id'), ⟨C,fun i ω => b (i,ω)⟩, o⟩
  filter_upwards [a.ae_zero rfl] with ω h
  simpa [av_sub] using h.add (tendsto_av (l ω))

-- Avoid expensive definitional-equality search underneath explicit formulas.
attribute [local irreducible] Width.A d
/-- Convergence theorem. -/
lemma ae_limit [C.Length] {c : Cell C} (hc : c.Good) {m} (h : c.Laws m)
    (t : ℕ → Trial) (ht : ∀ k, c.Legal (t k)) (inj : Function.Injective (fun k => (t k).n))
    {w : Width} (hw : ∀ k, c.w (t k).n = w)
    {e l} (le : Tendsto (fun k => (t k).e) atTop (𝓝 e))
    (ll : Tendsto (fun k => (t k).l) atTop (𝓝 l)) (i s) :
    ∀ᵐ ω ∂m.μ, Tendsto (fun n => av n (fun k => successInd (t k) i s ω))
      atTop (𝓝 (prediction w e l i s (m.coord ω) (m.g ω))) := by
  have := h.finite
  let x (p : ℕ × Ω) := (((t p.1).e, (t p.1).l), m.coord p.2)
  have vx : RV x := (((RV.seq le).pair (RV.seq ll)).pre measurable_fst).pair
    (h.coord_rv.pre measurable_snd)
  have ca : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => w.A p.1.1 p.1.2 p.2) := by fun_prop
  have cd : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => d p.1.1 p.1.2 p.2) := by fun_prop
  have lx ω : Tendsto (fun k => x (k,ω)) atTop (𝓝 ((e,l),m.coord ω)) :=
    (le.prodMk_nhds ll).prodMk_nhds tendsto_const_nhds
  have uj : ∀ᵐ ω ∂m.μ, Tendsto (fun n => av n (fun k => J (t k) i ω)) atTop
      (𝓝 (w.A e l (m.coord ω))) :=
    ae_av (f := fun k => J (t k) i) (g := fun k ω => w.A (t k).e (t k).l (m.coord ω))
      (rvSeqJ ..) (vx.comp ca)
      (fun k j ne => by simpa only [hw] using h.orthoJ hc (ht k) (ht j) (inj.ne ne) i)
      (fun ω => ca.continuousAt.tendsto.comp (lx ω))
  have uv : ∀ᵐ ω ∂m.μ, Tendsto (fun n => av n (fun k => c.V (t k) ω)) atTop
      (𝓝 (d e l (m.coord ω) • m.g ω)) :=
    ae_av (f := fun k => c.V (t k))
      (g := fun k ω => d (t k).e (t k).l (m.coord ω) • m.g ω) (rvSeqV hw)
      (((vx.comp cd).pair (h.rv_g.pre measurable_snd)).comp
        (g := fun p => p.1 • p.2) (by fun_prop))
      (fun k j ne => h.orthoV hc (ht k) (ht j) (inj.ne ne))
      (fun ω => (cd.continuousAt.tendsto.comp (lx ω)).smul tendsto_const_nhds)
  filter_upwards [uj, uv] with ω j v
  simp_rw [success_eq c, hw, av_add, av_mul, ← inner_av]
  rw [prediction, mul_assoc (2*w.b), ← real_inner_smul_right]
  exact j.add ((tendsto_const_nhds.inner v).const_mul _)

end Decode
end
end OAI.NumberTheory.BSD.RADCOM.Trials
