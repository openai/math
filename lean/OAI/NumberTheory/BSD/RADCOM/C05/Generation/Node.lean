module
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Domain
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Universal
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.MarkSteps

/-!
# Face nodes

A marked system with the laws, covers and expected capacity at a given face.
When a member is added, its wall defines a growing ray with slope given by
capacity after adding unit wall cost. Thus we can freeze,
obtaining a system at the larger face.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Generation

open Sheet
open scoped Classical

structure Node (T : Tower) (C : Sheet) where
  wall : WallRep C ℤ
  mark : MarkMap T C

variable {T : Tower} {C : Sheet} {k : Kinds} {s : Finset ℕ} [C.Linear KB] [C.Length]

namespace Node

structure Good (k : Kinds) (s : Finset ℕ) (F : Face) (n : Node T C) : Prop where
  face : (wd k s).IsFace F
  laws : n.wall.Laws (wd k s)
  mark : n.wall.MarkLaws (wd k s) (k.Allows s) n.mark
  linear : n.wall.MarkLinear (wd k s) n.mark
  cover : n.wall.Cover (wd k s)
  markCover : n.wall.MarkCover (wd k s) (k.Allows s) n.mark
  rk {A} : k.Valid s true A → (n.wall.X A).rk = (HMat.diagId s).capacity F.cost A

namespace Good

variable {F : Face} {n : Node T C} (h : n.Good k s F) [HMat.RegionTheory]
  {v : QRow ℕ} {p : Wall ℤ}

open HMat

local notation "ℓ" => Length.loc C

omit [RegionTheory] in
private theorem row (b : k.RayOn s v) :
    v.RowLE (diagId s).mat :=
  QMat.rowLE_diagId.mpr b.cols

include h

theorem profile {A} (a : k.Valid s true A) (b : k.RayOn s v) (c : ¬v.RowLE F.cost.mat) :
    ∃ x, n.wall.Profile (wd k s) ℓ A v x ((diagId s).capacity (F.cost + v.sq) A) := by
  obtain ⟨x, hx⟩ := h.face.kcost.capacity_ray A (row b) c
  exact ⟨x, fun t ht => (h.rk (wd_closed.step' a b ht)).trans (hx t)⟩

theorem grows (b : k.RayOn s v) (c : ¬v.RowLE F.cost.mat) :
    n.wall.Grows (wd k s) ℓ v := by
  intro A a
  obtain ⟨_, e⟩ := h.profile a b c
  exact e.growsAt wd_closed (n.wall.isLocal _) a b

theorem regular : n.wall.Regular (wd k s) ℓ where
  isLocal := n.wall.isLocal _
  shape {A v} a b := by
    by_cases c : v.RowLE F.cost.mat
    · right
      intro t ht
      exact (h.rk (wd_closed.step' a b ht)).trans
        ((h.face.kcost.capacity_ray_const A c t).trans (h.rk a).symm)
    · exact Or.inl (h.grows b c a)

variable [WallFreezeTheory] [C.Ranked]

theorem lex : n.wall.Lex (wd k s) :=
  h.regular.lex wd_closed h.laws h.cover

theorem markLex [T.BasicLaws] : n.mark.Lex (wd k s) (k.Allows s) :=
  h.regular.markLex wd_closed h.laws h.cover marked (k.markSteps ..) h.mark h.markCover

theorem mono (b : (wd k s).IsFace (insert p F)) (c : p ∉ F) {A} (a : k.Valid s true A) :
    (n.wall.d p A).Mono :=
  let q := b.step (Finset.mem_insert_self ..)
  (h.grows q.ray (b.not_rowLE_of_insert c)).mono wd_closed
    (n.wall.isLocal _) h.laws h.cover a q

theorem extend [T.BasicLaws] [C.Coker] (b : (wd k s).IsFace (insert p F)) (c : p ∉ F) :
    ∃ n' : Node T C, ∃ f,
      n'.Good k s (insert p F) ∧
      n.wall.Freeze (wd k s) p n'.wall f ∧
      n.mark.Intertwine (wd k s) (k.Allows s) n'.mark f := by
  have pm := Finset.mem_insert_self p F
  have step := b.step pm
  have ext := b.not_rowLE_of_insert c
  obtain ⟨V, f, z, l⟩ := (h.grows step.ray ext).exists_freeze wd_closed
    (n.wall.isLocal _) h.laws h.cover step
  obtain ⟨m, lm, i, cm, lin⟩ := z.mark wd_closed step h.laws l marked h.mark
  refine ⟨⟨V, m⟩, f, ⟨b, l, lm, lin h.linear, z.cover wd_closed step h.laws l h.cover,
    cm h.markCover, ?_⟩, z, i⟩
  intro A a
  obtain ⟨_, prof⟩ := h.profile a step.ray ext
  refine (z.len wd_closed step (n.wall.isLocal _) h.laws h.cover l.typed a prof).trans ?_
  rw [Face.cost_insert c, add_comm p.wt, Wall.wt,
    h.face.kcost.capacity_add_ray_cost A (row step.ray) ext (b.pos pm), mul_comm]

end Good
end Node
end OAI.NumberTheory.BSD.RADCOM.C05.Generation
