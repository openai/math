module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Walk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Touch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Filter Topology

variable {A : Arith} {X : A.C} {S B Z : Subobject X}

namespace Shift

variable (v : Shift A) {T : Subobject X}

/-- A kernel representing the place quotient of S mod T. -/
def Represents (S T K : Subobject X) : Prop :=
  K ≤ S ∧ liftCut S ≤ liftCut K ∧ ∀ Z ≤ S, dgap Z K = v.localGap Z T

private lemma dir_comp {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
    {f : ℝ → Y} {y : Y} (h : Tendsto f atTop (𝓝 y)) (x : Y) :
    Tendsto (fun t ↦ dirDist x (f t)) atTop (𝓝 (dirDist x y)) :=
  (continuous_dirDist.tendsto (x,y)).comp ((tendsto_const_nhds (x := x)).prodMk_nhds h)

private lemma represents_torsion [ChainComplete A] (J : A.C) [Torsion J] :
    ∃ K : Subobject J, v.Represents ⊤ ⊥ K := by
  have := torsion_complete J
  let N s := (v s).down J
  obtain ⟨K, glb, tends⟩ : ∃ K, IsGLB (Set.range N) K ∧ Tendsto N atTop (𝓝 K) :=
    LengthLattice.exists_limit_of_monotone (X := OrderDual (Subobject J)) (f := N)
      (fun _ _ h ↦ Depth.down_mono (v.monotone h) _)
  refine ⟨K, le_top, liftCut_torsion .., fun Z _ ↦ ?_⟩
  have tend : Tendsto (fun s ↦ dgap Z (N s)) atTop (𝓝 (dgap Z K)) := by
    simp_rw [dgap_eq_dirDist]
    exact dir_comp tends Z

  -- The local length left in the GLB is zero.
  have tiny : v.localGap K ⊥ ≤ 0 := by
    let g := v.localGap (⊤ : Subobject J) ⊥
    rw [← sub_self g]
    apply ge_of_tendsto' (tendsto_const_nhds.sub (v.tendsto_localGap
      (liftCut_torsion (⊤ : Subobject J) ⊥)))
    intro s
    change v.localGap K ⊥ ≤ v.localGap ⊤ ⊥ - (v s).redGap (⊤ : Subobject J) ⊥
    rw [v.localGap_balance (liftCut_torsion ⊤ ⊥) s, add_sub_cancel_left,
      Depth.onSub_top]
    exact v.localGap_left (liftCut_torsion ..) (glb.1 ⟨s,rfl⟩)
  apply le_antisymm
  · refine le_of_tendsto' tend (fun s ↦ ?_)
    rw [← v.localGap_full ((v s).onSub_le_down _)]
    exact v.localGap_right (liftCut_torsion ..) bot_le
  · exact (v.localGap_triangle (liftCut_torsion Z K) (liftCut_torsion ..)).trans
      ((add_le_add (v.localGap_le (liftCut_torsion ..)) tiny).trans_eq (add_zero _))

private lemma represents_exists [ChainComplete A] (h : liftCut S ≤ liftCut T) :
    ∃ K, v.Represents S T K := by
  let π := (T.pull S.arrow).proj
  have := subquot_torsion h
  obtain ⟨K, -, l, gap⟩ := v.represents_torsion (T.pull S.arrow).quot
  refine ⟨(K.pull π).push S.arrow, ?_, ?_, fun Z hz ↦ ?_⟩
  · exact (Subobject.push_mono _ le_top).trans_eq (Subobject.push_arrow_top _)
  · rw [liftCut_top] at l
    rw [liftCut_push, liftCut_pull, top_le_iff.mp l, pullCut_top,
      ← liftCut_top, ← liftCut_push, Subobject.push_arrow_top]
  · have e : (Z.pull S.arrow).push S.arrow = Z := by
      rw [Subobject.push_pull, ← Subobject.push_top, Subobject.push_arrow_top,
        inf_eq_right.mpr hz]
    rw [← e, dgap_push_mono, ← dgap_push, gap _ le_top, localGap_push, localGap_push,
      Subobject.pull_proj_bot]

/-- Kernel for the place quotient of S mod T. -/
def pick (S T : Subobject X) : Subobject X :=
  Classical.epsilon (v.Represents S T)

lemma pick_spec [ChainComplete A] (h : liftCut S ≤ liftCut T) :
    v.Represents S T (v.pick S T) :=
  Classical.epsilon_spec (v.represents_exists h)

end Shift

namespace Splitting

variable [Shifts A] {F : Level} {ι : Type*} {s : Finset ι} {w : ι → Place F}
  {T : ι → Subobject X}

/-- Kernel of the joint quotient to individual place pieces, one per index. -/
def joint (s : Finset ι) (w : ι → Place F) (S : Subobject X) (T : ι → Subobject X) :
    Subobject X :=
  S ⊓ s.inf (fun i ↦ (A.shiftAt F (w i)).pick S (T i))

lemma joint_le : joint s w S T ≤ S := inf_le_left

structure Admits (s : Finset ι) (w : ι → Place F) (S : Subobject X)
    (T : ι → Subobject X) : Prop where
  inj : Set.InjOn w s
  full : ∀ i ∈ s, liftCut S ≤ liftCut (T i)

namespace Admits

variable [ChainComplete A] (h : Admits s w S T)
include h

private lemma upper (hz : Z ≤ S) :
    GapLE Z (joint s w S T) (∑ i ∈ s, (A.shiftAt F (w i)).localGap Z (T i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa [joint] using hz
  | @insert i s hi ih =>
    have sub := Finset.subset_insert i s
    have l := ih ⟨h.inj.mono sub, fun i hi ↦ h.full i (sub hi)⟩
    obtain ⟨-, e, g⟩ := (A.shiftAt F (w i)).pick_spec (h.full i (Finset.mem_insert_self ..))
    have both := (dgap_le ((liftCut_mono hz).trans e)).inf l
    rw [inf_idem, g Z hz] at both
    rw [joint, Finset.inf_insert, inf_left_comm, Finset.sum_insert hi]
    exact both

lemma lift : liftCut S ≤ liftCut (joint s w S T) := (h.upper le_rfl).lift

/-- **Length of the joint quotient.** More generally computes
the length of the image of any Z in the joint quotient; among
other things this implies strictness. -/
lemma gap (hz : Z ≤ S) :
    dgap Z (joint s w S T) = ∑ i ∈ s, (A.shiftAt F (w i)).localGap Z (T i) := by
  classical
  apply le_antisymm (h.upper hz).le

  have lm := (liftCut_mono hz).trans h.lift
  refine le_trans ?_ (Arith.sum_localGap_le F lm (s.image w))
  rw [Finset.sum_image h.inj]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have li := h.full i hi
  have lr : liftCut (joint s w S T) ≤ liftCut (T i) := (liftCut_mono joint_le).trans li
  have zero := ((A.shiftAt F (w i)).pick_spec li).2.2 (joint s w S T) joint_le
  have le : joint s w S T ≤ (A.shiftAt F (w i)).pick S (T i) :=
    inf_le_right.trans (Finset.inf_le hi)
  rw [dgap_zero le] at zero
  exact ((A.shiftAt F (w i)).localGap_triangle lm lr).trans (by rw [← zero, add_zero])

lemma inside (hz : Z ≤ S)
    (g : ∀ i ∈ s, (A.shiftAt F (w i)).localGap Z (T i) = 0) :
    Z ≤ joint s w S T :=
  (dgap_nonpos_iff ((liftCut_mono hz).trans h.lift)).mp
    ((h.gap hz).trans (Finset.sum_eq_zero g)).le

lemma eq_joint {K : Subobject X} (le : K ≤ S) (l : liftCut S ≤ liftCut K)
    (g : ∀ Z ≤ S, dgap Z K = ∑ i ∈ s, (A.shiftAt F (w i)).localGap Z (T i)) :
    K = joint s w S T := by
  apply le_antisymm
  · rw [← dgap_nonpos_iff ((liftCut_mono le).trans h.lift), h.gap le, ← g _ le, dgap_self]
  · rw [← dgap_nonpos_iff ((liftCut_mono joint_le).trans l), g _ joint_le,
      ← h.gap joint_le, dgap_self]

lemma joint_inf (b : B ≤ S) :
    B ⊓ joint s w S T = joint s w B (fun i ↦ B ⊓ T i) := by
  have k : Admits s w B (fun i ↦ B ⊓ T i) :=
    ⟨h.inj, fun i hi ↦ by rw [liftCut_inf]; exact le_inf le_rfl ((liftCut_mono b).trans (h.full i hi))⟩
  apply k.eq_joint inf_le_left
  · rw [liftCut_inf]
    exact le_inf le_rfl ((liftCut_mono b).trans h.lift)
  intro Z hz
  rw [← dgap_inf, ← inf_assoc, inf_eq_left.mpr hz, dgap_inf, h.gap (hz.trans b)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  rw [← Shift.localGap_inf, ← inf_assoc, inf_eq_left.mpr hz, Shift.localGap_inf]

lemma joint_sup (b : B ≤ S) :
    B ⊔ joint s w S T = joint s w S (fun i ↦ B ⊔ T i) := by
  have k : Admits s w S (fun i ↦ B ⊔ T i) :=
    ⟨h.inj, fun i hi ↦ (h.full i hi).trans (liftCut_mono le_sup_right)⟩
  apply k.eq_joint (sup_le b joint_le) (h.lift.trans (liftCut_mono le_sup_right))
  intro Z hz
  have x : Z ⊔ B ≤ S := sup_le hz b
  have g : dgap Z (B ⊔ joint s w S T) =
      dgap (Z ⊔ B) (joint s w S T) - dgap B (joint s w S T) := by
    unfold dgap; rw [sup_assoc]; ring
  rw [g, h.gap x, h.gap b, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have l := (liftCut_mono x).trans (h.full i hi)
  rw [Shift.localGap_filtration _ le_sup_right l, add_sub_cancel_right,
    ← Shift.localGap_sup, sup_assoc, ← sup_assoc B, sup_idem, Shift.localGap_sup]

end Admits

lemma joint_congr {U : ι → Subobject X} (e : ∀ i ∈ s, T i = U i) :
    joint s w S T = joint s w S U := by
  unfold joint
  rw [Finset.inf_congr (f := fun i ↦ (A.shiftAt F (w i)).pick S (T i))
    (g := fun i ↦ (A.shiftAt F (w i)).pick S (U i)) rfl (fun i hi ↦ by rw [e i hi])]

lemma joint_exhausted [ChainComplete A] {K : Subobject X} (inj : Set.InjOn w s)
    (l : liftCut S ≤ liftCut K) (b : K ≤ S)
    (e : ∑ i ∈ s, (A.shiftAt F (w i)).localGap S K = dgap S K) :
    joint s w S (fun _ ↦ K) = K := by
  have h : Admits s w S (fun _ ↦ K) := ⟨inj, fun _ _ ↦ l⟩
  have le := h.inside b (fun _ _ ↦ Shift.localGap_zero _ le_rfl)
  have m := (h.gap le_rfl).trans e
  rw [dgap_of_le joint_le, dgap_of_le b] at m
  refine (eq_of_subdeg_le le ?_ (by linarith)).symm
  exact le_antisymm (liftCut_mono le) ((liftCut_mono joint_le).trans l)

end Splitting

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
