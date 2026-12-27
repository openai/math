module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Forms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.SmoothPage.Refrain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.SmoothPage.Blur

/-!
## Low-degree concentration on the signed part

At level D ≥ 4, a smooth closed signed form of degree less than t+1
(fresh if t=0, to rule out componentwise constants) is exact.
The statement holds both with and without compact supports.

Also records noncompactness of connected components.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis

namespace Book

variable {D t : ℕ} {X : Type} [TopologicalSpace X] {B : Scene X}
variable (b : Book D t B)

include b in
lemma not_compact_component (q : X) : ¬ IsCompact (connectedComponent q) := by
  obtain ⟨M,x,hx,rfl⟩ := b.onto q
  let f (z : ℂ) := b.ch M (z,x.2)
  let U := {z : ℂ | 0 < z.im}
  have cv : Convex ℝ U := convex_halfSpace_gt Complex.imLm.isLinear 0
  have cf : ContinuousOn f U := fun z hz =>
    ((b.smoothAt (x := (z,x.2)) M hz).continuousAt.comp (f := fun z => (z,x.2))
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  have sub : f '' U ⊆ connectedComponent (b.ch M x) :=
    (cv.isPreconnected.image _ cf).subset_connectedComponent ⟨_,hx,rfl⟩
  intro h
  obtain ⟨H,hH⟩ := b.height h
  let z : ℂ := ⟨0,max 0 H + 1⟩
  have hz : 0 < z.im := lt_of_le_of_lt (le_max_left 0 H) (lt_add_one _)
  exact (hH M (z,x.2) hz (sub ⟨z,hz,rfl⟩)).not_gt
    (lt_of_le_of_lt (le_max_right 0 H) (lt_add_one _))

lemma concentrate [NeZero D] (hD : 4 ≤ D) {n : ℤ} (α : B.Form)
    (ha : ∀ q, B.Good α q) (da : B.d α = 0)
    (hd : B.Deg n α) (hn : n < t+1)
    (hs : b.Accent α) (ht : t=0 → b.Fresh α) :
    ∃ β, (∀ q, B.Good β q) ∧ B.d β = α ∧ B.Deg (n-1) β ∧ b.Accent β ∧
      (IsCompact (B.supp α) → IsCompact (B.supp β)) := by
  exact SmoothPage.concentrate b hD (SmoothPage.localFreeze t) α ha da hd hn hs ht

end Book

end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
