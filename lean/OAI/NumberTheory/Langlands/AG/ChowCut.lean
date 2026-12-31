module

public import OAI.NumberTheory.Langlands.AG.Rep

/-!
# Bivariant operations on cycles

We give operations an action on cycles by choosing representatives
on generators, **on the actual supports**. There are choices involved!
In expected dimension the action is canonical and behaves well.

This file has the action and the compatibility with representatives.
It works even for operations of mixed degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space CycleAPI locus

variable {k : Type} [Field k] [ChowBM k] {X Y : Space k}

namespace Cy

/-- Choose a cycle representative on a support, homogeneous for homogeneous
classes. -/
def syc (s : Set X.Pt) (w : CH (locus s)) : Cy X :=
  Classical.epsilon fun z =>
    z ∈ supported s ∧ rep s z = w ∧ ∀ i, w ∈ grade _ i → z ∈ graded X i

variable [BMLaws (Space k)] [CycleAPI k] [Good X] {s : Set X.Pt}

lemma syc_spec (hs : IsClosed s) (w : CH (locus s)) :
    syc s w ∈ supported s ∧ rep s (syc s w) = w ∧
    ∀ i, w ∈ grade _ i → syc s w ∈ graded X i := by
  refine Classical.epsilon_spec (p := fun z =>
    z ∈ supported s ∧ rep s z = w ∧ ∀ i, w ∈ grade _ i → z ∈ graded X i) ?_
  have := good hs
  by_cases h : w = 0
  · subst w; exact ⟨0, Submodule.zero_mem _, map_zero _, fun _ _ => Submodule.zero_mem _⟩
  by_cases e : ∃ i, w ∈ grade _ i
  · obtain ⟨i,hi⟩ := e
    obtain ⟨z,hz,hzi,r⟩ := rep_surj hs hi
    refine ⟨z,hz,r,fun j hj => ?_⟩
    by_cases hij : i = j
    · rwa [← hij]
    · exact (h (((split _).proj_self hi).symm.trans ((split _).proj_zero hij hj))).elim
  · suffices ∃ z ∈ supported s, rep s z = w by
      obtain ⟨z,hz,r⟩ := this
      exact ⟨z,hz,r, fun i hi => (e ⟨i,hi⟩).elim⟩
    clear h e
    induction w using (split (locus s)).inductionOn with
    | homog i w hi =>
      obtain ⟨z,hz,-,r⟩ := rep_surj hs hi
      exact ⟨z,hz,r⟩
    | add a b ha hb =>
      obtain ⟨za,hza,rfl⟩ := ha
      obtain ⟨zb,hzb,rfl⟩ := hb
      exact ⟨_, (supported _).add_mem hza hzb, map_add _ _ _⟩

end Cy

variable [Biv (Space k)] {f : Y ⟶ X}

namespace Op

open Classical in
/-- Action on a support and its preimage (specified when `locus s` good). -/
def locAct (α : Op f) (s : Set X.Pt) :
    CH (locus s) →ₗ[ℚ] CH (locus (ptMap f ⁻¹' s)) :=
  if _h : Good (locus s) then α.act (pb f s) else 0

lemma locAct_eq (α : Op f) (s : Set X.Pt) [h : Good (locus s)] :
    α.locAct s = α.act (pb f s) := by
  rw [locAct, dite_eq_left h]

variable [CycleAPI k] [Good X] {s t : Set X.Pt}

lemma locAct_sub (α : Op f) (hs : IsClosed s) (ht : IsClosed t)
    (h : s ⊆ t) (w : CH (locus s)) :
    α.locAct t (push (sub h) w) =
      push (sub (Set.preimage_mono (f := ptMap f) h)) (α.locAct s w) := by
  have := good hs
  have := good ht
  rw [locAct_eq, locAct_eq]
  refine α.natural _ _ (proper_sub hs h) ?_ ?_ ?_ w <;> rfl

lemma locAct_eval (α : Op f) (hs : IsClosed s) (w : CH (locus s)) :
    α.eval (push (incl s) w) =
      push (incl (ptMap f ⁻¹' s)) (α.locAct s w) := by
  have := good hs
  rw [locAct_eq]
  refine α.natural _ _ (proper hs) ?_ ?_ ?_ w <;> rfl

end Op

namespace Cy

/-- A lift of a bivariant operation to cycles, by linear extension of a
choice on generators (preimage support of a point closure). Can be used
unambiguously e.g. in expected dimension. -/
def cut (α : Op f) : Cy X →ₗ[ℚ] Cy Y :=
  lift fun x => syc _ (α.locAct (closure {x}) (ChowBM.germ x))

variable [CycleAPI k] [Good Y]
variable {s : Set X.Pt} {z : Cy X}

lemma cut_gen (α : Op f) (x : X.Pt) :
    let w := α.locAct (closure {x}) (ChowBM.germ x)
    cut α (gen x) ∈ supported (ptMap f ⁻¹' closure {x}) ∧
    rep _ (cut α (gen x)) = w ∧ ∀ i, w ∈ grade _ i → cut α (gen x) ∈ graded Y i := by
  simp only [cut, lift_gen]
  exact syc_spec (isClosed_closure.preimage (continuous_ptMap _)) _

lemma cut_supported (α : Op f) (hs : IsClosed s) (hz : z ∈ supported s) :
    cut α z ∈ supported (ptMap f ⁻¹' s) := by
  refine maps_supported _ ?_ hz
  intro x hx
  apply supported_mono _ (cut_gen α x).1
  exact Set.preimage_mono (closure_minimal (Set.singleton_subset_iff.mpr hx) hs)

lemma carrier_cut (α : Op f) (z : Cy X) :
    carrier (cut α z) ⊆ ptMap f ⁻¹' carrier z :=
  (carrier_subset ((closed_carrier z).preimage (continuous_ptMap _))).mpr
    (cut_supported α (closed_carrier z) (supported_carrier z))

variable [Good X]

lemma cut_graded {α : Op f} {i d : ℤ} (ha : α.HasDegree d)
    (hz : z ∈ graded X i) : cut α z ∈ graded Y (i-d) := by
  refine maps_supported _ ?_ hz
  intro x (hx : iDim x = i)
  subst i
  apply (cut_gen α x).2.2
  rw [Op.locAct_eq]
  exact ha _ (germ_grade _)

lemma rep_cut (α : Op f) (hs : IsClosed s) (hz : z ∈ supported s) :
    rep (ptMap f ⁻¹' s) (cut α z) = α.locAct s (rep s z) := by
  refine supported_induction hz ?_ ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp only [map_add, ha, hb]
  · intro r a ha; simp only [map_smul, ha]
  · intro x hx
    rw [rep_of_mem hs hx, α.locAct_sub isClosed_closure hs, ← (cut_gen α x).2.1]
    exact (push_rep_sub (isClosed_closure.preimage (continuous_ptMap _))
      (hs.preimage (continuous_ptMap _)) _ (cut_gen α x).1).symm

lemma classMap_cut (α : Op f) (z : Cy X) :
    classMap Y (cut α z) = α.eval (classMap X z) := by
  symm
  rw [← push_rep isClosed_univ supported_univ, α.locAct_eval isClosed_univ,
    ← rep_cut α isClosed_univ supported_univ]
  exact push_rep isClosed_univ supported_univ

end Cy
end OAI.NumberTheory.Langlands.AG
