module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof.Carve
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Countable carving

Close the finite relation under convergence (length convergence
on the lattice side, a.e. eventual equality on the space side).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof

open SharedCat
open Set Function MeasureTheory Filter
open scoped Classical
open Topology

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {D : Type} [Fintype D]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

inductive Finish (M : Mosaic D X) (L : Laws D μ) : X → Set Ω → Prop
| basic {x u} (h : Carve M L x u) : Finish M L x u
| lim {ι : Type} {l : Filter ι} [NeBot l] [l.IsCountablyGenerated]
    {x u} {y : ι → X} {v : ι → Set Ω}
    (h : ∀ i, Finish M L (y i) (v i))
    (hy : Tendsto y l (𝓝 x))
    (hu : NullMeasurableSet u μ)
    (hv : ∀ᵐ ω ∂μ, ∀ᶠ i in l, ω ∈ v i ↔ ω ∈ u) :
    Finish M L x u

namespace Finish

variable {M : Mosaic D X} {L : Laws D μ} {x y : X} {u v : Set Ω}

lemma meas (h : Finish M L x u) : NullMeasurableSet u μ := by
  cases h with
  | basic h => exact h.meas.nullMeasurableSet
  | lim => assumption

lemma congr (h : Finish M L x u) (e : u =ᵐ[μ] v) : Finish M L x v :=
  .lim (l := atTop) (fun _ : ℕ => h) tendsto_const_nhds (h.meas.congr e)
    (e.mono fun _ he => .of_forall fun _ => iff_of_eq he)

lemma closure_mem (h : Finish M L x u) : x ∈ closure {z | ∃ w, Carve M L z w} := by
  induction h with
  | basic h => exact subset_closure ⟨_,h⟩
  | lim _ hy _ _ ih => exact isClosed_closure.mem_of_tendsto hy (.of_forall ih)

lemma comp [CompleteSpace X] (h : Finish M L x u) : IsComplemented x := by
  refine closure_comp ?_ ?_ h.closure_mem
  · rintro _ ⟨_,a⟩ _ ⟨_,b⟩
    exact ⟨_,a.inf b⟩
  · rintro _ ⟨_,a⟩
    exact a.comp


lemma prob_limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → Set Ω}
    (h : ∀ᵐ ω ∂μ, ∀ᶠ i in l, ω ∈ w i ↔ ω ∈ u)
    (hu : NullMeasurableSet u μ) (hw : ∀ i, NullMeasurableSet (w i) μ) :
    Tendsto (fun i => μ.real (w i)) l (𝓝 (μ.real u)) := by
  have e {s : Set Ω} (hs : NullMeasurableSet s μ) :
      μ.real s = ∫ ω, s.indicator (fun _ => (1:ℝ)) ω ∂μ := by
    rw [integral_indicator₀ hs, setIntegral_const,smul_eq_mul,mul_one]
  rw [e hu,funext (fun i => e (hw i))]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun i => aestronglyMeasurable_const.indicator₀ (hw i))
    ?_ (integrable_const _) ?_
  · exact .of_forall fun _ => .of_forall fun _ => by rw [indicator]; split <;> simp
  · filter_upwards [h] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with i hi
    simp [indicator,hi]

theorem size_eq (h : Finish M L x u) :
    size x = size M.root * μ.real u := by
  induction h with
  | basic h => exact h.size_eq
  | lim h hy hu hv ih =>
    exact tendsto_nhds_unique (((continuous_size.tendsto _).comp hy).congr ih)
      ((prob_limit hv hu (fun i => (h i).meas)).const_mul _)


lemma sup (h : Finish M L x u) (k : Finish M L y v) :
    Finish M L (x ⊔ y) (u ∪ v) := by
  induction h with
  | basic h =>
    induction k with
    | basic k => exact .basic (h.sup k)
    | lim _ hy hu hv ih =>
      exact .lim ih (tendsto_const_nhds.sup_nhds hy)
        (h.meas.nullMeasurableSet.union hu)
        (hv.mono fun _ hi => hi.mono fun _ h => or_congr Iff.rfl h)
  | lim _ hy hu hv ih =>
    exact .lim ih (hy.sup_nhds tendsto_const_nhds)
      (hu.union k.meas) (hv.mono fun _ hi => hi.mono fun _ h => or_congr h Iff.rfl)

lemma inf (h : Finish M L x u) (k : Finish M L y v) :
    Finish M L (x ⊓ y) (u ∩ v) := by
  induction h with
  | basic h =>
    induction k with
    | basic k => exact .basic (h.inf k)
    | lim _ hy hu hv ih =>
      exact .lim ih (tendsto_const_nhds.inf_nhds hy)
        (h.meas.nullMeasurableSet.inter hu)
        (hv.mono fun _ hi => hi.mono fun _ h => and_congr Iff.rfl h)
  | lim _ hy hu hv ih =>
    exact .lim ih (hy.inf_nhds tendsto_const_nhds)
      (hu.inter k.meas) (hv.mono fun _ hi => hi.mono fun _ h => and_congr h Iff.rfl)

lemma age (a) : Finish M L (M.age a) (L.age a) := .basic (.leaf _)

lemma bot : Finish M L ⊥ ∅ := M.age_bot ▸ ((age _).congr L.ageZero)


section complete
variable [CompleteSpace X] {ι : Type} [Countable ι]
  {x : ι → X} {u : ι → Set Ω} (h : ∀ i, Finish M L (x i) (u i))

include h

lemma iSup : Finish M L (⨆ i, x i) (⋃ i, u i) := by
  have f (s : Finset ι) : Finish M L (s.sup x) (⋃ i ∈ s, u i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (bot (M := M) (L := L))
    | @insert i s _ ih =>
      rw [Finset.sup_insert, Finset.set_biUnion_insert]
      exact (h i).sup ih
  refine .lim f (tendsto_finset_sup x) (.iUnion fun i => (h i).meas)
    (.of_forall fun ω => ?_)
  simp only [mem_iUnion, exists_prop]
  by_cases h : ∃ i, ω ∈ u i
  · obtain ⟨i,hi⟩ := h
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    exact iff_of_true ⟨i,hs,hi⟩ ⟨i,hi⟩
  · push Not at h
    exact .of_forall fun _ => by simp [h]

lemma iInf [Nonempty ι] : Finish M L (⨅ i, x i) (⋂ i, u i) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have f (s : Finset ι) : Finish M L (s.inf x ⊓ x j) ((⋂ i ∈ s, u i) ∩ u j) := by
    induction s using Finset.induction_on with
    | empty => simpa using h j
    | @insert i s _ ih =>
      rw [Finset.inf_insert, Finset.set_biInter_insert,inf_assoc,inter_assoc]
      exact (h i).inf ih
  rw [← inf_eq_left.mpr (iInf_le x j)]
  refine .lim f ((tendsto_finset_inf x).inf_nhds tendsto_const_nhds)
    (.iInter fun i => (h i).meas) (.of_forall fun ω => ?_)
  simp only [mem_iInter,mem_inter_iff]
  by_cases h : ∀ i, ω ∈ u i
  · exact .of_forall fun _ => by simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    exact iff_of_false (fun e => hi (e.1 i hs)) h

end complete

variable (M L)

lemma left (i t) : Finish M L (M.fork i t).l (L.slab i t) := by
  have h := basic (.branch (M := M) (L := L) i t (.leaf 1) (.leaf 0))
  have e : (M.fork i t).l ≤ M.root := M.block_root ..
  rw [Fork.mix,M.age_top,M.age_bot,inf_eq_right.mpr e,bot_inf_eq,sup_bot_eq] at h
  apply h.congr
  filter_upwards [L.ageTop,L.ageZero] with ω h k
  apply propext
  simp [bandMix,show ω ∈ L.age 1 from h.mpr trivial,show ω ∉ L.age 0 from k.mp]

lemma right (i t) : Finish M L (M.fork i t).r (L.slab i t)ᶜ := by
  have h := basic (.branch (M := M) (L := L) i t (.leaf 0) (.leaf 1))
  have e : (M.fork i t).r ≤ M.root := M.block_root ..
  rw [Fork.mix,M.age_top,M.age_bot,inf_eq_right.mpr e,bot_inf_eq,bot_sup_eq] at h
  apply h.congr
  filter_upwards [L.ageTop,L.ageZero] with ω h k
  apply propext
  simp [bandMix,show ω ∈ L.age 1 from h.mpr trivial,show ω ∉ L.age 0 from k.mp]

def oriented (i : D) (t : J) (b : Bool) : Set Ω :=
  bif b then (L.slab i (rev t))ᶜ else L.slab i t

lemma orientedStep (a) {p : D → J} {i} (hp : p i = 1) (d : D → Bool)
    (h : Finish M L (M.block a p d) u) (t) :
    Finish M L (M.block a (update p i t) d) (oriented L i t (d i) ∩ u) := by
  rw [inter_comm]
  cases e : d i
  · have hh := h.inf (left M L i t)
    rw [(M.divided a hp t d).2.1, ← e, update_eq_self] at hh
    exact hh
  · have hh := h.inf (right M L i (rev t))
    rw [(M.divided a hp (rev t) d).2.2, ← e, update_eq_self,
      show rev (rev t) = t from unitInterval.symm_symm _] at hh
    exact hh


lemma block (a p d) : Finish M L (M.block a p d)
    ((⋂ i, oriented L i (p i) (d i)) ∩ L.age a) := by
  let p' (s : Finset D) (i) := if i ∈ s then p i else 1
  have f (s) : Finish M L (M.block a (p' s) d)
      ((⋂ i ∈ s, oriented L i (p i) (d i)) ∩ L.age a) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show p' ∅ = 1 from funext fun _ => _root_.ite_eq_right (Finset.notMem_empty _), M.block_full]
      simpa [Mosaic.age] using (age (M := M) (L := L) a)
    | @insert i s hi ih =>
      have e : p' (insert i s) = update (p' s) i (p i) := by
        funext j
        by_cases hj : j = i <;> simp [p',hj]
      rw [e, Finset.set_biInter_insert, inter_assoc]
      exact orientedStep M L a (_root_.ite_eq_right hi) d ih _
  have h := f Finset.univ
  rw [show p' Finset.univ = p from funext fun _ => _root_.ite_eq_left (Finset.mem_univ _)] at h
  simpa using h

end Finish
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof
