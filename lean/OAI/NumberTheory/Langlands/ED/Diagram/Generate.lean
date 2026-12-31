module

public import OAI.NumberTheory.Langlands.ED.Diagram.Proj
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SplitLimit

/-!
# Painting from a generating system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open Arith
open Filter MeasurableSpace Topology

variable {A : Diagram d R.B}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {E F : Set S}

/-- For an increasing sequence of events which already have projections, form a projection
for the union. The projections grow at every width: port the absorption identities from
zero by determination. Then take limits of idempotents. -/
private theorem increasing [Coherent R] (dA : A.Determined)
    {u : ℕ → Set S} (hu : ∀ n, MeasurableSet (u n)) (mono : Monotone u)
    (h : ∀ n, ∃ f, A.Projects m (u n) f) : ∃ f, A.Projects m (⋃ n, u n) f := by
  choose g hg using h
  have step i j (hij : i ≤ j) W :
      g i W ≫ₐ g j W = g i W ∧ g j W ≫ₐ g i W = g i W := by
    have nat n := (hg n).nat
    have eq n := (hg n).gen (hu n)
    refine ⟨congrFun (dA.ext_gen ((nat i).seq (nat j)) (nat i) ?_) W,
      congrFun (dA.ext_gen ((nat j).seq (nat i)) (nat i) ?_) W⟩
    · rw [AF.map_seq, eq, eq, ← m.proj_inter (hu _) (hu _),
        Set.inter_eq_self_of_subset_left (mono hij)]
    · rw [AF.map_seq, eq, eq, ← m.proj_inter (hu _) (hu _),
        Set.inter_eq_self_of_subset_right (mono hij)]
  choose f hf using fun W =>
    exists_splitLimit (fun i => g i W) (fun i j hij => step i j hij W)
  refine ⟨f, ?_, fun W => (hf W).isIdem, ?_, ?_⟩
  · intro W V _ _ a
    exact ((hf W).comm (hf V) (fun n => ((hg n).nat.univ a).symm)).symm
  · exact tendsto_nhds_unique (hf 0).range ((m.tendsto_cell_iUnion hu mono).congr
      (fun n => (hg n).range.symm))
  · exact tendsto_nhds_unique (hf 0).ker ((m.tendsto_cell_compl hu (.iUnion hu)
      (m.tendsto_cell_iUnion hu mono)).congr (fun n => (hg n).ker.symm))

namespace Paints
variable [Coherent R] (dA : A.Determined)
include dA

/-- Lift a meter to all widths just by checking generating events. -/
theorem of_generate {C : Set (Set S)} (gen : generateFrom C = ‹MeasurableSpace S›)
    (base : ∀ E ∈ C, ∃ f, A.Projects m E f) : A.Paints m := by
  refine Meter.event_induction gen _ base ?_ ?_ ?_ (fun _ => increasing dA)
  · exact ⟨_, Projects.of_gen dA .empty .zero (by simp [Meter.proj_empty])⟩
  · rintro E hE ⟨f,hf⟩
    exact ⟨_, Projects.of_gen dA hE.compl (.sub .aid hf.nat)
      (by rw [AF.map_sub, AF.map_aid, hf.gen hE, m.proj_compl hE])⟩
  · rintro E F hE hF ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨_, Projects.of_gen dA (hE.union hF) ((hf.nat.add hg.nat).sub (hf.nat.seq hg.nat))
      (by rw [AF.map_sub, AF.map_add, AF.map_seq, hf.gen hE, hg.gen hF,
        m.proj_union hE hF, m.proj_inter hE hF])⟩

omit [Coherent R] in
theorem preimage {g : S → T} {hg : Measurable g}
    (h : A.Paints (m.map g hg)) {E} (hE : MeasurableSet E) :
    ∃ f, A.Projects m (g ⁻¹' E) f :=
  ⟨_, Projects.of_gen dA (hg hE) (nat_proj _ _) ((h.gen_proj hE).trans (m.proj_map hg hE))⟩

theorem of_fst_snd {p : A.EMeter (S × T)} (h : A.Paints p.fst) (k : A.Paints p.snd) :
    A.Paints p := by
  refine of_generate dA Meter.generateFrom_prod_cylinders ?_
  rintro _ (⟨_,hE,rfl⟩ | ⟨_,hE,rfl⟩)
  · exact preimage dA h hE
  · exact preimage dA k hE

theorem prod {n : A.EMeter T} (h : A.Paints m) (k : A.Paints n) (hj : m.Joint n) :
    A.Paints (m.prod n) :=
  of_fst_snd dA (by rw [hj.fst_prod]; exact h) (by rw [hj.snd_prod]; exact k)

end Paints

end OAI.NumberTheory.Langlands.ED.Diagram
