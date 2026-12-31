module

public import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Lindelof

/-!
# Gluing compatible germs

In a regular second-countable space, compatible function germs along a subset have
a common representative. No closedness assumption on the subset. The idea is
to take a countable cover by closed sets (also covering by their interiors),
and at each point use the first patch covering that point. Then around each
point of the subset only finitely many patches contribute.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [RegularSpace X] [Nonempty Y] {S : Set X}

/-- Suppose `P x f` expresses that `f` solves a problem at `x`.
If there are local solutions along `S` and any two solutions at `x ∈ S` agree
as germs there, all those solution germs have a common representative. -/
theorem glue_germs (P : X → (X → Y) → Prop)
    (hex : ∀ x ∈ S, ∃ f, ∀ᶠ y in 𝓝 x, y ∈ S → P y f)
    (hun : ∀ x ∈ S, ∀ f g, P x f → P x g → f =ᶠ[𝓝 x] g) :
    ∃ f, ∀ x ∈ S, ∃ g, P x g ∧ f =ᶠ[𝓝 x] g := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨Classical.ofNonempty, fun _ h => h.elim⟩
  have : Nonempty S := hS.to_subtype
  choose f hf using fun x : S => hex x x.2
  choose T hT hc hsub using fun x => exists_mem_nhds_isClosed_subset (hf x)
  have hcov : S ⊆ ⋃ x, interior (T x) :=
    fun x hx => mem_iUnion.mpr ⟨_, mem_interior_iff_mem_nhds.mpr (hT ⟨x, hx⟩)⟩
  have hl : IsLindelof S := .of_coe
  obtain ⟨e, he⟩ := hl.indexed_countable_subcover _ (fun _ => isOpen_interior) hcov
  refine ⟨fun y => if h : ∃ n, y ∈ T (e n) then f (e (Nat.find h)) y else Classical.ofNonempty, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp (he hx)
  have hP := hsub _ (interior_subset hn) hx
  have h : ∀ᶠ y in 𝓝 x, ∀ m ∈ Iic n, y ∈ T (e m) → f (e m) y = f (e n) y := by
    refine (eventually_all_finite (finite_Iic n)).mpr fun m _ => ?_
    by_cases hm : x ∈ T (e m)
    · exact (hun x hx _ _ (hsub _ hm hx) hP).mono fun _ heq _ => heq
    · exact ((hc _).isOpen_compl.eventually_mem hm).mono fun _ hy hy' => (hy hy').elim
  refine ⟨_, hP, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hn, h] with y hy hy'
  have hr : ∃ n, y ∈ T (e n) := ⟨n, hy⟩
  rw [dite_eq_left hr]
  exact hy' _ (Nat.find_min' hr hy) (Nat.find_spec hr)

/-- Cover version of `glue_germs`: the index set can be arbitrary, and
compatibility of germs is required on pairwise overlaps, at points of `S`. -/
theorem glue_germs_cover {ι : Type*} {U : ι → Set X} {f : ι → X → Y}
    (hU : ∀ i, IsOpen (U i)) (hcov : S ⊆ ⋃ i, U i)
    (heq : ∀ x ∈ S, ∀ i j, x ∈ U i → x ∈ U j → f i =ᶠ[𝓝 x] f j) :
    ∃ g, ∀ x ∈ S, ∀ i, x ∈ U i → g =ᶠ[𝓝 x] f i := by
  let P (x : X) (g : X → Y) := ∃ i, x ∈ U i ∧ g = f i
  have hex : ∀ x ∈ S, ∃ g, ∀ᶠ y in 𝓝 x, y ∈ S → P y g := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    exact ⟨f i, ((hU i).eventually_mem hi).mono fun _ hy _ => ⟨i, hy, rfl⟩⟩
  obtain ⟨g, hg⟩ := glue_germs P hex (by
    rintro x hx a b ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    exact heq x hx i j hi hj)
  refine ⟨g, fun x hx i hi => ?_⟩
  obtain ⟨_, ⟨j, hj, rfl⟩, he⟩ := hg x hx
  exact he.trans (heq x hx j i hj hi)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
