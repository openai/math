module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge.ChamberDefs
public import OAI.NumberTheory.Langlands.BLine.Box.Test
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge.ChamberBasic
import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.BLine.Access
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.MeanLimit
import OAI.NumberTheory.Langlands.Words

/-!
# Jensen test for the edge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge

open Rack Jensen BLine Filter Set Topology

variable {K V : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype V] [IsAlgClosed K] {E : Edge K V}
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}
  {g : Gens S (Parts K V)} {A : Row C} {i : Side}

/-- Sampling a box at each vertex. -/
structure Batch (E : Edge K V) where
  box : V → Box K
  mem (v) : E.x v ∈ (box v).set
  sub (v) : (box v).set ⊆ E.U v

abbrev Points (b : Batch E) := Option ((v : V) × (b.box v).Sample)

def spot (b : Batch E) : Points b → Parts K V
  | none => none
  | some ⟨v, z⟩ => read v z

/-- Test computes the edge mean on all WPSH families. -/
structure Test (b : Batch E) extends JensenTest (Points b) where
  center_eq : center = none
  shift (f) : f ∈ h ↔ ∃ h, E.Prescribe h ∧ f = h ∘ spot b
  edge (f : Parts K V → ℝ) (hf : ∀ v, WPSHOn (E.U v) (f ∘ read v)) :
    source (f ∘ spot b) = E.mean f

variable (b : Batch E)

omit [IsAlgClosed K] in
private lemma bound {X : Type*} [MetricSpace X] [Zero X]
    {x : Parts K V → X} (h : ∀ v, RegOn (E.U v) (x ∘ read v)) :
    HasBound (x ∘ spot b) := by
  choose M hM using fun v => ((h v).hasBound_sample (b.sub v)).dist_le (x none)
  obtain ⟨R, hR⟩ := Finite.exists_le M
  refine HasBound.of_dist_le (C := max 0 R) (b := x none) ?_
  rintro (_ | ⟨v, z⟩)
  · simp [spot]
  · exact (hM v z).trans ((hR v).trans (le_max_right ..))

omit [IsUltrametricDist K] in
theorem batch (E : Edge K V) : Nonempty (Batch E) := by
  choose bx h k using fun v => exists_box ((E.isOpen v).mem_nhds (E.mem v))
  exact ⟨bx, fun v => interior_subset (h v), k⟩

variable [CompleteSpace K]

private lemma probe (v : V) :
    ∃ μ : Mean (Points b), ∀ f : Parts K V → ℝ, WPSHOn (E.U v) (f ∘ read v) →
      μ (f ∘ spot b) = extend (f ∘ read v) (E.x v) := by
  -- As in BLine.Box.exists_test.
  let l := (E.x v).access
  have : (comap (Subtype.val : (b.box v).Sample → K) l).NeBot := by
    rw [comap_neBot_iff_frequently]
    exact ((b.box v).frequently_access (b.mem v)).mono fun y hy => ⟨⟨y, hy⟩, rfl⟩
  let u : Ultrafilter (b.box v).Sample := Ultrafilter.of (comap Subtype.val l)
  have hu : Tendsto Subtype.val (u : Filter (b.box v).Sample) l :=
    tendsto_iff_comap.mpr (Ultrafilter.of_le _)
  refine ⟨(Mean.ultra u).map (fun z => some ⟨v, z⟩), fun f hf => ?_⟩
  rw [Mean.map_apply]
  exact tendsto_nhds_unique (Mean.tendsto_ultra u (Box.wpsh_hasBound (hf.mono (b.sub v))))
    ((hf _ (E.mem v)).tendsto_access.comp hu)

theorem test : Nonempty (Test b) := by
  choose μ h using probe b
  let M := (Mean.finset Finset.univ E.weight (fun v _ => E.nonneg v) E.sum).bind μ
  have edge f (hf : ∀ v, WPSHOn (E.U v) (f ∘ read v)) :
      M (f ∘ spot b) = E.mean f := by
    unfold M
    rw [Mean.bind_apply, Mean.finset_apply, mean]
    exact Finset.sum_congr rfl fun v _ => congrArg _ (h v f (hf v))
  refine ⟨{
    center := none
    source := M
    h := {
      carrier := {g | ∃ f, E.Prescribe f ∧ g = f ∘ spot b}
      zero_mem' := ⟨_, prescribe_const E 0, rfl⟩
      add_mem' := by
        rintro _ _ ⟨_, hf, rfl⟩ ⟨_, hg, rfl⟩
        exact ⟨_, hf.add hg, rfl⟩
      smul_mem' := by
        rintro c _ ⟨_, hf, rfl⟩
        exact ⟨_, hf.mul c, rfl⟩
    }
    const_mem c := ⟨_, prescribe_const E c, rfl⟩
    bounded := ?_
    harmonic := ?_
    center_eq := rfl
    shift := fun _ => .rfl
    edge := edge
  }⟩
  · rintro _ ⟨_, hf, rfl⟩
    exact bound b (fun v => (hf.harm v).regOn)
  · rintro _ ⟨_, hf, rfl⟩
    exact (edge _ (fun v => (hf.harm v).wpshOn)).trans hf.center.symm

variable {b}

theorem Strong.joint (h : E.Strong g i) (T : Test b) :
    Joint T.toJensenTest S (pull g (spot b)) := by
  have rank {A x} (hx : x ∈ pull g (spot b) A) :
      T.source (fun z => rk (x z)) = rk (x T.center) := by
    obtain ⟨x, hx, rfl⟩ := hx
    exact T.harmonic ((T.shift _).mpr ⟨_, h.rank hx, rfl⟩)
  refine ⟨?_, rank, ?_⟩
  · rintro _ _ ⟨x, hx, rfl⟩
    exact bound b (fun v => (h.collar v).reg ⟨_, hx, rfl⟩)
  intro A x hx y
  have hi : i.gap (x T.center) y ≤ T.source (fun z => i.gap (x z) y) := by
    obtain ⟨x', hx', hx⟩ := hx.lift_eventually (H' := E.Prescribe) (g' := g)
      (spot b) ⊤ (fun hf => by
        obtain ⟨_, k, rfl⟩ := (T.shift _).mp hf
        exact ⟨_, k, .refl ..⟩)
      (by rintro _ _ ⟨_, hw, rfl⟩; exact ⟨_, .var hw, .refl ..⟩)
    rw [← funext (eventually_top.mp hx), T.center_eq]
    exact (h.test hx' y).trans_eq (T.edge (fun z => i.gap (x' z) y)
      (fun v => collar_wpsh (h.collar v) (expr_read hx' v) i y)).symm
  cases i
  · exact hi
  · have eq z : gap z y = Side.neg.gap z y + (rk z - rk y) := by
      simp only [Side.neg_gap, gap, inf_comm]; ring
    simp_rw [eq]
    rw [Mean.add, Mean.sub, Mean.const, In.rank hx rank]
    exact add_le_add_left hi _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge
