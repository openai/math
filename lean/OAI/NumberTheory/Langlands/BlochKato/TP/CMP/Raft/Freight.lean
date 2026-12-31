module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.RaftMap

/-!
# Boundedness implies place-locality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Raft

open scoped DC

variable {R : Type} [Ring R]
variable {Z Z' : DC R} {U U' : Holes → DC R}
  {r : Raft Z U} {r' : Raft Z' U'} {α : Z ⟶d Z'}
  {d d' : Holes} {u : U d ⟶d U' d'}

/-- Boundedness means the arrow sends deep lines into deep lines. To test a
specific depth bound one can then work on any *single* box. -/
theorem Bound.test (b : r.Bound r' α) (o : r.OK) (d : Holes) (v : VPlace) {t}
    (h : ∀ x, α.f ((r.inc d).f x) ∈ r'.line v t) :
    r.Moves r' α v (d v) t := by
  intro x hx
  obtain ⟨s,m⟩ := b v t
  obtain ⟨y,a,k⟩ := o.full_crt x v (alter d v (max s (d v)))
  rw [alter_at] at a
  have xy := m (r.line_anti v (le_max_left ..) a)
  have hy : y ∈ r.line v (d v) := by
    simpa using Submodule.sub_mem _ hx (r.line_anti v (le_max_right ..) a)
  have box : y ∈ r.box d := o.all_box (cases_at v hy (fun w ne => by simpa [ne] using k w ne))
  obtain ⟨z,rfl⟩ := box
  simpa using Submodule.add_mem (r'.line v t)
    (show α.f (x-_) ∈ r'.line v t from xy) (h z)


theorem Over.moves (h : r.Over r' α u) (b : r.Bound r' α) (o : r.OK) (v) :
    r.Moves r' α v (d v) (d' v) := by
  refine b.test o d v (fun x => ?_)
  rw [h.comm x]
  exact r'.box_line ⟨_,rfl⟩ v

lemma Bound.of_comp {Z'' : DC R} {U'' : Holes → DC R} {r'' : Raft Z'' U''} {β : Z' ⟶d Z''}
    (h : r.Bound r' α) (k : r'.Bound r'' β) :
    r.Bound r'' (β.comp α) := by
  intro v t
  obtain ⟨s,m⟩ := k v t
  obtain ⟨p,n⟩ := h v s
  exact ⟨p, fun _ x => m (n x)⟩

lemma Moves.raise {v s t} (m : r.Moves r' α v s t) {s'} (h : s ≤ s') :
    r.Moves r' α v s' t :=
  fun _ x => m (r.line_anti _ h x)

lemma Moves.lower {v s t} (m : r.Moves r' α v s t) {t'} (h : t' ≤ t) :
    r.Moves r' α v s t' :=
  fun _ x => r'.line_anti _ h (m x)

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Raft
