module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Illustrated
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps

/-!
# Stars in the short-road forest
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct


open Studio
open scoped Classical
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {i j : ℕ} {s : Finset ℕ}

def arc (X : Test) (i : ℕ) : Paint K := seam i X.root (X.edge K i)

theorem arc_in {X : Test} (h : i ∈ X.leaves) : arc X i ∈ X.cut K :=
  ⟨i,h,rfl⟩

section
omit [MeasurableSpace K] [BorelSpace K]

theorem edge_nn (X : Test) (i) : 0 ≤ X.edge K i :=
  Seam.tint_nonneg _ (Win.run_nonneg _ _)

theorem edge_cs (X : Test) (i) : HasCompactSupport (X.edge K i) := by
  refine ((X.win i).run_compact K).mono (fun z h e => h ?_)
  simp [Test.edge, Seam.tint_apply,e]

end

theorem leaf_iff (X : Fan) : i ∈ X.leaves ↔ i ≠ X.root ∧ i ∈ X.face :=
  Finset.mem_erase

theorem seam_axes (n : i ≠ j) (hi : i ∈ s) (hj : j ∈ s) (e : Seam K) :
    (seam i j e : Paint K).axes ⊆ s := by
  by_cases h : e = 0
  · simp [h]
  rw [Twist.axes_seam n h]; exact Finset.insert_subset hi (by simpa)

theorem cut_axes {X : Test} {d} (hd : d ∈ X.cut K) : d.axes ⊆ X.face := by
  obtain ⟨i,h,rfl⟩ := hd
  obtain ⟨n,b⟩ := (leaf_iff _).mp h
  exact seam_axes n b X.rooted _

private theorem path (X : Test) (s : Finset ℕ) (h : s ⊆ X.leaves) :
    ∃ r : Route (Pole K) (Seam K), r.Legal (shortRoad K) ∧
      r.used ⊆ insert X.root s ∧ r.cuts = arc X '' s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.nil, by simp⟩
  | insert i s n ih =>
    obtain ⟨r,l,t,e⟩ := ih ((Finset.subset_insert ..).trans h)
    have hij := ((leaf_iff _).mp (h (Finset.mem_insert_self i _))).1
    refine ⟨r.cons (.edge i X.root (X.edge K i)), ?_, ?_, ?_⟩
    · refine ⟨⟨hij,edge_nn _ _,edge_cs _ _⟩, fun bad => ?_, l⟩
      have bad' : i ∈ insert X.root s := t bad
      simp [hij,n] at bad'
    · apply Finset.union_subset
      · exact Finset.insert_subset (by simp) (by simp)
      · exact t.trans (Finset.insert_subset_insert _ (Finset.subset_insert ..))
    · simp [e,arc,Set.image_insert_eq]

theorem forest_cut (X : Test) : Forest (shortRoad K) (X.cut K) := by
  obtain ⟨r,l,_,e⟩ := path (K:=K) X _ le_rfl
  exact ⟨r,l,e⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
