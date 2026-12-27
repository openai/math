module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Forest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable {W U : WX C} {ps : List (Cut W.T)} {x : W.I} {a c : ℝ}

theorem Step.bandCut (s : W.Step U) (l : W.b.Light) (m : U.b.Light) (ac : a ≤ c) :
    s.tm.cut (W.bandCut l x ac) = U.bandCut m (s.e x) ac := by
  unfold WX.bandCut
  rw [Step.tm_legCut]
  congr 1

theorem Step.vis_becomes {n : ℕ} {ac : a ≤ c}
    {l : W.b.Light} (s : W.Step U) {qs : List (Cut U.T)} (k : ps.map s.tm.cut ⊆ qs)
    (m : U.b.Light) (h : ∃ q ∈ ps, q ≤ n • W.bandCut l x ac) :
    ∃ q ∈ qs, q ≤ n • U.bandCut m (s.e x) ac := by
  obtain ⟨q,mem,le⟩ := h
  rw [← s.bandCut l m, ← map_nsmul]
  exact ⟨_,k (List.mem_map.mpr ⟨q,mem,rfl⟩),s.tm.cut.monotone' le⟩

theorem Tagged.step (h : W.Tagged ps x c) (s : W.Step U) {qs : List (Cut U.T)}
    (k : ps.map s.tm.cut ⊆ qs) (l : U.b.Light) (f : U.Forest true qs) :
    U.Tagged qs (s.e x) c := by
  obtain ⟨a,ac,n,r⟩ := h.marked
  exact ⟨l,f,a,ac,n,s.vis_becomes k l r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
