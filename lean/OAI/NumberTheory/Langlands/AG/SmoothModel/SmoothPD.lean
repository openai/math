module

public import OAI.NumberTheory.Langlands.AG.SmoothModel
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.Op.RightFactor
public import OAI.NumberTheory.Langlands.AG.ChowPoint

/-!
# Duality of spaces with smooth models
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatAPI k] [ChowModelAPI k] [CycleAPI k] [QPFlatAPI k]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {X : Space k} {d : ℕ}

lemma SmoothModel.strong (h : SmoothModel p X d) :
    ∃ α : Op (toPt X), α.Strong (-d) := by
  have := h.good
  obtain ⟨_,Y,_,hs,hd,m,e⟩ := h
  have h₁ := (hs.bsmooth_pt hd).strong
  have h₂ := (PerfectEquiv.proj p Y).homotopy
  have h₃ := h₁.thenAs h₂.toStrong (show _ = toPt _ from Subsingleton.elim ..)
  rw [add_zero] at h₃
  exact ⟨_,h₃.post (.of_good (toPt X)) e.bequiv (Subsingleton.elim ..)⟩

lemma SmoothModel.duality [Good X] [ChowPointAPI k] (h : SmoothModel p X d) :
    ∃ x : CH X, Duality x d := by
  obtain ⟨α,ha⟩ := h.strong
  have := (pt_duality k).strong ha
  rw [zero_sub, neg_neg] at this
  exact ⟨_, this⟩

end OAI.NumberTheory.Langlands.AG
