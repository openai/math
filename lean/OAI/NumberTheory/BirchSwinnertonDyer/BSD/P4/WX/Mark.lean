module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal

/-!
# Mark an axis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX


variable {C : Context} {W : WX C}

lemma local_axis (x : W.α → ℝ) (hx : ∀ i, x i ∈ W.range i) :
    Locally (fun r => ∃ a, ∀ j, W.k (r j) a = x (r j)) := by
  choose f h using hx
  exact (Locally.cases f).mono (by
    rintro J _ r ⟨a,e⟩
    exact ⟨a,fun j => by rw [← e j,h]⟩)

/-- Check leaf membership on any nonempty index. -/
lemma Pose.Fits.leaf {p : W.Pose} {X : W.α → Ribbon} (h : p.Fits X)
    [Nonempty W.α] {a : W.I} (ha : ∀ i, W.k i a ∈ (X i).leaves) :
    a ∈ p.leaves :=
  (h.mem_leaves Classical.ofNonempty a).mp (ha _)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
