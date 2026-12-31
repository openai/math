module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Post

/-!
# Generic free extensions (clean worlds)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Post

open Assembly World Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {u v w : D.post.W}
variable {a : Apt N} {t b : ℝ}

abbrev Reach (u v : D.post.W) := u.val.Free v.val

lemma visit_self : Reach w w := Cost.refl

lemma visit_trans (h : Reach u v) (k : Reach v w) : Reach u w := Free.trans h k

lemma visit_le (h : Reach u v) : u ≤ v := Cost.le h

/-- Filter for simultaneous construction of witnesses by free extension. -/
def ahead (u : D.post.W) : Filter D.post.W where
  sets := {s | ∀ v, Reach u v → ∃ w, Reach v w ∧ ∀ z, Reach w z → z ∈ s}
  univ_sets v _ := ⟨v,visit_self,fun _ _ => trivial⟩
  sets_of_superset h hs v hv := by
    obtain ⟨w,hw,k⟩ := h v hv
    exact ⟨w,hw,fun z hz => hs (k z hz)⟩
  inter_sets h h' v hv := by
    obtain ⟨w,hw,k⟩ := h v hv
    obtain ⟨y,hy,k'⟩ := h' w (visit_trans hv hw)
    exact ⟨y,visit_trans hw hy,fun z hz => ⟨k z (visit_trans hy hz),k' z hz⟩⟩

lemma ahead_iff {P : D.post.W → Prop} : (∀ᶠ z in ahead u, P z) ↔
    ∀ v, Reach u v → ∃ w, Reach v w ∧ ∀ z, Reach w z → P z := Iff.rfl

lemma exists_ahead {P : D.post.W → Prop} (h : ∀ᶠ z in ahead u, P z) :
    ∃ z, Reach u z ∧ P z := by
  obtain ⟨z,hz,k⟩ := ahead_iff.mp h u visit_self
  exact ⟨z,hz,k z visit_self⟩

lemma ahead_le (u : D.post.W) : ∀ᶠ z in ahead u, u ≤ z :=
  ahead_iff.mpr fun v hv => ⟨v,visit_self,fun _ hz => visit_le (visit_trans hv hz)⟩

end Post

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
