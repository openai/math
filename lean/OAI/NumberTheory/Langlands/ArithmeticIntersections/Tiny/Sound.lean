module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Grade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Thinner
public import OAI.NumberTheory.Langlands.LMS.Generation
public import OAI.NumberTheory.Langlands.LMS.Sequence

/-! # Compatibility of disintegrations from compatibility of generators -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS
open scoped Topology
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {forget : Ω' → Ω}
variable {L : Ω → LMS C} {L' : Ω' → LMS C} {S S' : LMS C}
variable (thin : Thinner μ ν forget)
variable (inc : ∀ j, (L (forget j)).Embedding (L' j))
variable (d : Disintegration S μ L) (d' : Disintegration S' ν L')
variable (emb : S.Embedding S')

namespace Sound

def ok {A} (x : S A) : Prop :=
  ∃ f, d.Rel x f ∧ d'.Rel (emb x) (fun j => inc j (f (forget j)))

include thin in
theorem ok_rel {A} {x : S A} (hx : ok inc d d' emb x)
    {f} (hf : d.Rel x f) : d'.Rel (emb x) (fun j => inc j (f (forget j))) := by
  obtain ⟨g,hg,hg'⟩ := hx
  apply hg'.congr
  filter_upwards [thin.tendsto.eventually ((hg.eq_iff hf).mp rfl)] with j hj
  rw [hj]


def sub (thin : Thinner μ ν forget) : S.Subsys where
  has := ok inc d d' emb
  zero := by
    rintro A
    refine ⟨_, d.rel_zero A, ?_⟩
    simp only [Embedding.map_zero]
    exact d'.rel_zero A
  act := by
    rintro _ _ _ ⟨_, hx, hx'⟩ e
    refine ⟨_, hx.act e, ?_⟩
    simp only [Embedding.map_act]
    exact hx'.act e
  shift := by
    rintro _ _ ⟨_, hx, hx'⟩ t
    refine ⟨_, hx.shift t, ?_⟩
    simp only [Embedding.map_shift]
    exact hx'.shift t
  sum := by
    rintro _ _ _ _ ⟨_, hx, hx'⟩ ⟨_, hy, hy'⟩ h
    refine ⟨_, hx.sum hy h, ?_⟩
    simp only [Embedding.map_sum]
    exact hx'.sum hy' h
  mul := by
    rintro _ _ _ _ ⟨_, hx, hx'⟩ ⟨_, hy, hy'⟩
    refine ⟨_, hx.mul hy, ?_⟩
    simp only [Embedding.map_mul]
    exact hx'.mul hy'
  sup := by
    rintro _ _ _ ⟨_, hx, hx'⟩ ⟨_, hy, hy'⟩
    refine ⟨_, hx.sup hy, ?_⟩
    simp only [Embedding.map_sup]
    exact hx'.sup hy'
  inf := by
    rintro _ _ _ ⟨_, hx, hx'⟩ ⟨_, hy, hy'⟩
    refine ⟨_, hx.inf hy, ?_⟩
    simp only [Embedding.map_inf]
    exact hx'.inf hy'
  proj := by
    rintro _ _ h _ ⟨_, hx, hx'⟩
    refine ⟨_, (rel_grading d h hx).1, ?_⟩
    simp only [Embedding.map_proj]
    exact (rel_grading d' h hx').1
  rest := by
    rintro _ _ h _ ⟨_, hx, hx'⟩
    refine ⟨_, (rel_grading d h hx).2, ?_⟩
    simp only [Embedding.map_rest]
    exact (rel_grading d' h hx').2

  closed A := by
    rw [← isSeqClosed_iff_isClosed]
    intro x y h hy
    refine ⟨_, d.rel_rep y, ?_⟩
    obtain ⟨m, hm, hl⟩ := d.subseq_tendsto hy
    refine d'.rel_of_tendsto
      (fun n => ok_rel thin inc d d' emb (h (m n)) (d.rel_rep _))
      (((emb.continuous A).tendsto y).comp (hy.comp hm.tendsto_atTop)) ?_
    filter_upwards [thin.tendsto.eventually hl] with j hj
    exact (((inc j).continuous A).tendsto _).comp hj

include thin in
theorem extend {gen : ∀ {A}, S A → Prop}
    (hg : S.Generates gen)
    (match_gen : ∀ ⦃A⦄ ⦃x : S A⦄, gen x → ok inc d d' emb x)
    {A} {x : S A} {f} (hf : d.Rel x f) :
    d'.Rel (emb x) (fun j => inc j (f (forget j))) :=
  ok_rel thin inc d d' emb (hg (sub inc d d' emb thin) match_gen x) hf

end Sound
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
