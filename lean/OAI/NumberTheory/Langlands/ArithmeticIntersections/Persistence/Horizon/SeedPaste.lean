module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.LMS.Sequence
import OAI.MeasureTheory.Langlands.Dense

/-! # Patchability from patching on dense seed -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon

open MeasureTheory.Langlands
open _root_.MeasureTheory _root_.Topology Filter Arith EN

variable {K : LabelKit} {R : Arith} [HaveSys] {v : R.Place} {F : Regs K.groupoid R}
    (D : Horizon v F) {A : Lab K} {J : Type} (f : v.Eval → J)

def Quilt (x : J → State D.loc A) (y : State D.loc A) : Prop :=
  ∀ᵐ ω ∂v.law, v.sections.rep (D.rep y) ω = v.sections.rep (D.rep (x (f ω))) ω

/-- Can patch integrated states by these events. -/
def Weave : Prop :=
  ∀ {A} (x : J → State D.loc A), ∃ y, D.Quilt f x y

/-- Can patch regular states; evaluations match literally. -/
def Patch : Prop :=
  ∀ {A} (x : J → State D.loc A), (∀ j, D.reg (x j)) →
    ∃ y, D.reg y ∧ ∀ ω, D.eval ω y = D.eval ω (x (f ω))

variable {D f} [Finite J]

omit [Finite J] in
lemma quilt (h : D.Valid) {x : J → State D.loc A} {y}
    (hx : ∀ j, D.reg (x j)) (hy : D.reg y) (he : ∀ ω, D.eval ω y = D.eval ω (x (f ω))) :
    D.Quilt f x y :=
  .of_forall fun ω => by rw [h.eval ω _ hy, h.eval ω _ (hx _), he]

omit [Finite J] in
lemma Quilt.dist_le [Fintype J] {x x' : J → State D.loc A} {y y'}
    (h : D.Quilt f x y) (h' : D.Quilt f x' y') :
    dist y y' ≤ √(∑ j, dist (x j) (x' j) ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have eq (a b : State D.loc A) :=
    v.sections.integral_dist_sq (D.rep a) (D.rep b)
  simp [D.rep.dist_eq] at eq
  simp_rw [← eq]
  rw [← integral_finsetSum _ (fun _ _ => v.sections.integrable_dist_sq ..)]
  refine integral_mono_ae (v.sections.integrable_dist_sq ..)
    (integrable_finsetSum _ (fun _ _ => v.sections.integrable_dist_sq ..)) ?_
  filter_upwards [h,h'] with ω h k
  rw [h,k]
  exact Finset.single_le_sum
    (f := fun j => dist (v.sections.rep (D.rep (x j)) ω) (v.sections.rep (D.rep (x' j)) ω) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (f ω))

lemma weave {s : ∀ A, Set (State D.loc A)} (hs : ∀ A, Dense (s A))
    (hp : ∀ {A} x, (∀ j, x j ∈ s A) → ∃ y, D.Quilt f x y) :
    D.Weave f := by
  intro A x
  let : Fintype J := Fintype.ofFinite J
  choose u hu lim using fun j => mem_closure_iff_seq_limit.mp (hs _ (x j))
  choose w hw using fun n => hp (fun j => u j n) (fun j => hu j n)
  have hc : CauchySeq w := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun _ => (hw _).dist_le (hw _)) ?_)
    simpa using (tendsto_finsetSum Finset.univ (fun j _ =>
      (cauchySeq_iff_tendsto_dist_atTop_0.mp (lim j).cauchySeq).pow 2)).sqrt
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y,?_⟩
  obtain ⟨n,hn,ey⟩ := v.sections.subseq_tendsto
    ((D.rep.continuous _).continuousAt.tendsto.comp hy)
  choose g hg ex using fun j => v.sections.subseq_tendsto
    ((D.rep.continuous _).continuousAt.tendsto.comp ((lim j).comp hn.tendsto_atTop))
  filter_upwards [ey, ae_all_iff.mpr ex, ae_all_iff.mpr hw] with ω ey ex hw
  exact tendsto_nhds_unique (ey.comp (hg (f ω)).tendsto_atTop)
    ((ex (f ω)).congr fun _ => (hw _).symm)

lemma Patch.weave (hp : D.Patch f) (h : D.Valid) : D.Weave f := by
  apply Horizon.weave h.good.dense_reg
  intro A x hx
  obtain ⟨y, hy, e⟩ := hp x hx
  exact ⟨_, quilt h hx hy e⟩

lemma Quilt.reg {x : J → State D.loc A} {y}
    (q : D.Quilt f x y) (h : D.Valid) (hx : ∀ j, D.reg (x j)) : D.reg y := by
  choose C hC using fun j => (h.regular _).mp (hx j)
  obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
  refine (h.regular y).mpr ⟨M,?_⟩
  filter_upwards [q, ae_all_iff.mpr hC] with ω eq k
  rw [eq]
  exact (k _).trans (hM (Set.mem_range_self _))

lemma Weave.patch (hw : D.Weave f) (h : D.Valid) (hf : ∀ j, IsOpen {ω | f ω = j}) :
    D.Patch f := by
  intro A x hx
  obtain ⟨y,q⟩ := hw x
  have hy := q.reg h hx
  refine ⟨y,hy,fun ω => (D.image ω).inj .. |>.mp ?_⟩
  have e (j) : ∀ ω, f ω = j → dist (v.sections.rep (D.rep y) ω)
      (v.sections.rep (D.rep (x j)) ω) = 0 := by
    simp_rw [imp_iff_not_or]
    intro ω
    refine by_ae v.law ((hf j).isClosed_compl.union
      (isClosed_eq (v.sections.continuous_dist (h.sections _ hy)
        (h.sections _ (hx j))) continuous_const)) ?_ ω
    filter_upwards [q] with ω eq
    by_cases hj : f ω = j
    · exact Or.inr (hj ▸ dist_eq_zero.mpr eq)
    · exact Or.inl hj
  rw [← h.eval ω _ hy, ← h.eval ω _ (hx _)]
  exact dist_eq_zero.mp (e _ _ rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
