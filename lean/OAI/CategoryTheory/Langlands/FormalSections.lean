module

public import OAI.NumberTheory.Langlands.LocalSample
public import OAI.NumberTheory.Langlands.STFun.LocalTensor.SampleEmbedding
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
import OAI.NumberTheory.Langlands.CoreBasic

/-!
# Disintegration on formal-bundle rows

A sample array (a scalar realization of each evaluation) gives sections by
bounded lattices. Compare a.e. to the sections of arithmetic rows.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open MeasureTheory Filter

universe u

abbrev SampleArray (C : Ac) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] := (e : Eval C) → e.Sample

namespace SampleArray

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] (s : SampleArray C)

abbrev rows (e) := (s e).good.sampleRows e (s e).len_eq

variable [LMS.CompletionTheory.{u}]

/-- Evaluated LMS, on rows of the source. -/
abbrev system (e) := (FB.system (s e).D).pull (s.rows e)

abbrev hom (e) : (FB.raw C).Hom (s.system e) :=
  (s e).good.sampleHom e (s e).len_eq

def RawGraph (A) (x : FB.system C A) (f : ∀ e, s.system e A) : Prop :=
  ∃ y : FB.raw C A, FB.rawEmb C y = x ∧ (fun e => s.hom e y) = f

theorem rk_hom (e) {A} (y : FB.raw C A) :
    rk (s.hom e y) = A.dim⁻¹ * (evlen e).bRank y.val := by
  have k := (s e).good.gap_sampleHom e (s e).len_eq (A := A)
  change ∀ _ _, gap (s.hom e _) (s.hom e _) = _ at k
  unfold Length.bRank
  let z : FB.raw C A := 0
  rw [mul_sub, show BL.base _ = z.val from rfl, ← k, ← k, (s.hom e).map_zero,
    gap, gap, inf_comm, (s.system e).rk_zero]
  ring

theorem inputs :
    (FB.system C).SectionsInputs (evalLaw C) s.system s.RawGraph where
  zero := by
    rintro A
    exact ⟨_, (FB.rawEmb C).map_zero A, funext fun e => (s.hom e).map_zero A⟩
  shift := by
    rintro _ _ _ ⟨a, rfl, rfl⟩ r
    exact ⟨_, (FB.rawEmb C).map_shift a r, funext fun e => (s.hom e).map_shift a r⟩
  act := by
    rintro _ _ i _ _ ⟨a, rfl, rfl⟩
    exact ⟨_, (FB.rawEmb C).map_act i a, funext fun e => (s.hom e).map_act i a⟩
  sum := by
    rintro _ _ h _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨_, (FB.rawEmb C).map_sum h a b, funext fun e => (s.hom e).map_sum h a b⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨_, (FB.rawEmb C).map_mul a b, funext fun e => (s.hom e).map_mul a b⟩
  sup := by
    rintro _ _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨_, (FB.rawEmb C).map_sup a b, funext fun e => (s.hom e).map_sup a b⟩
  inf := by
    rintro _ _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨_, (FB.rawEmb C).map_inf a b, funext fun e => (s.hom e).map_inf a b⟩
  bounded := by
    rintro A _ _ ⟨y, rfl, rfl⟩
    exact A.bound_point y.val
  dense A := by
    apply Dense.mono _ ((FB.completion C).dense A)
    rintro _ ⟨y, rfl⟩
    exact ⟨_, y, rfl, rfl⟩
  continuous_rk := by
    rintro _ _ _ ⟨y, rfl, rfl⟩
    simp_rw [s.rk_hom]
    exact continuous_const.mul ((continuous_evlen _).sub (continuous_evlen _))
  integral_rk := by
    rintro A _ _ ⟨y, rfl, rfl⟩
    simp_rw [s.rk_hom]
    unfold Length.bRank Length.bGap
    rw [integral_const_mul, integral_sub (integrable_evlen _) (integrable_evlen _),
      integral_evlen, integral_evlen]
    exact (A.rk_point y.val).symm

variable [LMS.HaveSections.{u,u}]

def sections : (FB.system C).Sections (evalLaw C) s.system :=
  (LMS.exists_sections s.inputs).choose

theorem sections_generated : s.sections.GeneratedBy s.RawGraph :=
  (LMS.exists_sections s.inputs).choose_spec

variable (A : Row (FB C))

theorem good_point (x : BL A.obj) : s.sections.Good (A.point x) :=
  (s.sections_generated.exact_on ⟨⟨x⟩, rfl, rfl⟩).1

theorem rep_point (x : BL A.obj) (e) :
    s.sections.rep (A.point x) e = ((s.rows e).row A).point ((s e).good.bl x) :=
  congrFun (s.sections_generated.exact_on ⟨⟨x⟩, rfl, rfl⟩).2 e

end SampleArray

private lemma section_equation {Ω X D : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [MetricSpace X]
    {Y : Ω → Type} [∀ w, MetricSpace (Y w)] (a b : X → ∀ w, Y w)
    (ha : ∀ x y, Integrable (fun w => dist (a x w) (a y w)^2) μ ∧
      (∫ w, dist (a x w) (a y w)^2 ∂μ) = dist x y ^ 2)
    (hb : ∀ x y, Integrable (fun w => dist (b x w) (b y w)^2) μ ∧
      (∫ w, dist (b x w) (b y w)^2 ∂μ) = dist x y ^ 2)
    {i : D → X} (dense : DenseRange i) (hi : ∀ d w, a (i d) w = b (i d) w) (x : X) :
    ∀ᵐ w ∂μ, a x w = b x w := by
  let f w := dist (a x w) (b x w)^2 / 2
  have small (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ w ∂μ, f w ≤ δ := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    have bound (z) : δ * μ.real {w | ¬f w ≤ δ} ≤ dist x z ^ 2 + dist x z ^ 2 := by
      refine dense.induction_on z (isClosed_le continuous_const (by fun_prop)) (fun d => ?_)
      have I := (ha x (i d)).1
      have J := (hb x (i d)).1
      calc
        _ ≤ δ * μ.real {w | δ ≤ dist (a x w) (a (i d) w)^2 + dist (b x w) (b (i d) w)^2} := by
          refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hδ.le
          intro w hw
          refine (not_le.mp hw).le.trans ?_
          rw [hi]
          have t := pow_le_pow_left₀ dist_nonneg
            (dist_triangle_right (a x w) (b x w) (b (i d) w)) 2
          unfold f
          linarith [sq_nonneg (dist (a x w) (b (i d) w) - dist (b x w) (b (i d) w))]
        _ ≤ ∫ w, dist (a x w) (a (i d) w)^2 + dist (b x w) (b (i d) w)^2 ∂μ :=
          mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ =>
            add_nonneg (sq_nonneg _) (sq_nonneg _))) (I.add J) δ
        _ = _ := by rw [integral_add I J, (ha ..).2, (hb ..).2]
    apply (mul_le_mul_iff_right₀ hδ).mp
    simpa using bound x
  obtain ⟨δ, _, hδ, l⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  filter_upwards [ae_all_iff.mpr (fun n => small _ (hδ n))] with w hw
  have t := ge_of_tendsto' l hw
  unfold f at t
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

namespace SampleArray

open ArithmeticIntersections.Arith

variable {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} {v : R.Place} [v.Central] [SlopeTensor R]
  [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}] [LMS.RevalueAPI.{0}]
  (s : SampleArray v.Tors)

set_option backward.isDefEq.respectTransparency.types false in
abbrev emb (e : v.Eval) := (s e).good.emb e (s e).len_eq

variable {A : Row R.B}

set_option backward.isDefEq.respectTransparency.types false in
theorem rep_formal_pt (x : v.Lat A.bdl) (e : v.Eval) :
    s.sections.rep (v.formalEmbedding x.pt) e = s.emb e (v.sections.rep x.pt e) := by
  rw [x.rep_pt, v.formalEmbedding_pt, s.rep_point, emb, (s e).good.emb_pt]
  rfl

theorem rel_formal (x : v.system A) :
    s.sections.Rel (v.formalEmbedding x) (fun e => s.emb e (v.sections.rep x e)) := by
  apply section_equation (fun x => s.sections.rep (v.formalEmbedding x))
    (fun x e => s.emb e (v.sections.rep x e)) _ _ (v.denseRange_pt A) s.rep_formal_pt x
  · exact fun a b => ⟨s.sections.integrable_dist_sq .., by
      rw [s.sections.integral_dist_sq, v.formalEmbedding.dist_map]⟩
  · intro a b
    have eq (e : v.Eval) := congrArg (· ^ 2)
      ((s.emb e).dist_map (v.sections.rep a e) (v.sections.rep b e))
    exact ⟨(v.sections.integrable_dist_sq a b).congr (ae_of_all _ (fun e => (eq e).symm)),
      (integral_congr_ae (ae_of_all v.law eq)).trans (v.sections.integral_dist_sq a b)⟩

end SampleArray
end OAI.CategoryTheory.Langlands
