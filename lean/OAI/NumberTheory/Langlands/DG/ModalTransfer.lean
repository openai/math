module

public import OAI.NumberTheory.Langlands.DG.Modal
import OAI.NumberTheory.Langlands.DG.AnchorSpot

/-! Lifting associativity at test vertices suffices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG

-- Favor reducing bundle projections over unfolding expansion categories.
set_option backward.isDefEq.lazyProjDelta false
open Anchor
open Shape hiding one

variable {A B D : DGCat.{0}} {I J K : Shape}

/-- Splits to actual tensor shapes. -/
theorem Shape.coassoc_taut (I J K : Shape) :
    Coassoc (𝟙ₖ _) (𝟙ₖ _) (𝟙ₖ _) (assoc I J K) := by
  rw [Coassoc, t_id, t_id]
  rfl

namespace Anchor

theorem Binary.std_obj {m : Bia A B D} {n : Bia (I ⤇ A) (J ⤇ B) (K ⤇ D)}
    {σ : Spl I J K} (p : Binary (std I A) (std J B) (std K D) σ m n)
    (x : Diag I A) (y : Diag J B) :
    n.obj x y = σ.act (m.box x y) :=
  p.vert ..

theorem Binary.std_eta {m : Bia A B D}
    {n : Bia (A.bar ⤇ A) (B.bar ⤇ B) (A.bar ⋄ₖ B.bar ⤇ D)}
    (p : Binary (std ..) (std ..) (std ..) (𝟙ₖ _) m n) :
    n.obj A.eta B.eta = m := by
  rw [p.std_obj, Hom.id_act, Bia.box, DGCat.eta_barMap_id, DGCat.eta_barMap_id,
    t_id]
  exact Hom.id_act m

theorem res_eta {X : DGCat.{0}} (a : Anchor X I A) (x : X.Obj) :
    (a.res (std A.bar A) (a.atObj x).barMap).obj A.eta = x := by
  apply a.injective
  rw [← atObj, res_atObj]
  exact DGCat.Obj.pull_eta _

theorem res_vertex_obj (x : A.Obj) :
    ((one A).res (std A.bar A) (Shape.one.atVertex (K := A.bar) x)).obj A.eta = x := by
  rw [res_vertex]
  rfl

end Anchor

namespace Modal

variable {C E F : Beam} (S : Stage A B C D E F)

@[instance_reducible]
def Beam.stdAt (C : Beam) (K : Shape) : Beam :=
  ⟨K ⤇ C.up, K ⤇ C.dn, unary (std K C.up) (std K C.dn) C.proj⟩

@[instance_reducible]
def LiftBeam.stdAt (K : Shape) (C : Beam) : LiftBeam (C.stdAt K) K C :=
  ⟨std K C.up, std K C.dn, is_unary (std K C.up) (std K C.dn) C.proj⟩

namespace Stage

/-- Criterion at a touch on the universal triple. -/
structure Passes (t : Touch ((A.bar ⋄ₖ B.bar) ⋄ₖ C.up.bar)) : Prop where
  valid : S.Valid
  control : LiftPair.ControlAt t F.proj (S.p.lhs S.q.up) (S.r.up.rhs S.s.up)
  solved (i) : S.Solved (t.v i).1.1 (t.v i).1.2 (t.v i).2

end Stage

section Universal

abbrev Expanded (A B : DGCat.{0}) (C : Beam) (D : DGCat.{0}) (E F : Beam) :=
  Stage (A.bar ⤇ A) (B.bar ⤇ B) (C.stdAt C.up.bar)
    (A.bar ⋄ₖ B.bar ⤇ D) (E.stdAt (B.bar ⋄ₖ C.up.bar))
    (F.stdAt ((A.bar ⋄ₖ B.bar) ⋄ₖ C.up.bar))

abbrev Expands (T : Expanded A B C D E F) :=
  LiftStage (std ..) (std ..) (.stdAt ..) (std ..) (.stdAt ..) (.stdAt ..)
    (𝟙ₖ _) (𝟙ₖ _) (𝟙ₖ _) (assoc ..) S T

variable {S} {T : Expanded A B C D E F} (p : Expands S T)

include p

theorem expand_lhs :
    (T.problem A.eta B.eta C.up.eta).x = S.p.lhs S.q.up := by
  dsimp only [Stage.problem, Projection.problemAt]
  rw [p.q.up.std_obj, p.p.std_eta, Hom.id_act]
  rfl

theorem expand_rhs :
    (T.problem A.eta B.eta C.up.eta).y = S.r.up.rhs S.s.up := by
  dsimp only [Stage.problem, Projection.problemAt]
  rw [p.s.up.std_obj, p.r.up.std_eta]
  rfl

theorem expand_tip (v : T.Valid) (i : ((A.bar ⋄ₖ B.bar) ⋄ₖ C.up.bar).Obj) :
    (T.problem A.eta B.eta C.up.eta).send (vert F.up i) (vert F.dn i) =
    S.problem i.1.1 i.1.2 i.2 := by
  rw [← res_vertex, ← res_vertex, ← res_vertex_obj i.1.1, ← res_vertex_obj i.1.2,
    ← res_vertex_obj i.2]
  exact (liftStage_one S).res_problem p
    (splines_vertex (k := i.1) rfl)
    (splines_vertex (k := i) rfl)
    (splines_vertex (k := (i.1.2,i.2)) rfl)
    (splines_vertex rfl) v A.eta B.eta C.up.eta

theorem expand_solved {t} (h : S.Passes t) :
    T.Solved A.eta B.eta C.up.eta := by
  have v := p.valid h.valid (coassoc_taut ..)
  refine LiftPair.of_touch (LiftBeam.stdAt _ F).extendsProj (T.ready v ..) (t := t) ?_ ?_
  · rw [expand_lhs p, expand_rhs p]
    exact h.control
  intro i
  rw [expand_tip p v]
  exact h.solved i

end Universal

theorem exists_expands : ∃ T, Expands S T := liftStage_exists ..

variable {L M N : Shape} {X Y U : DGCat.{0}} {Z V W : Beam}
    {a : Anchor X I A} {b : Anchor Y J B} {c : LiftBeam Z K C}
    {d : Anchor U L D} {e : LiftBeam V M E} {f : LiftBeam W N F}
    {σ : Spl I J L} {τ : Spl L K N} {υ : Spl J K M} {ϕ : Spl I M N}

theorem LiftStage.solved {S : Stage A B C D E F} {T : Stage X Y Z U V W}
    (g : LiftStage a b c d e f σ τ υ ϕ S T)
    {t} (h : S.Passes t) (co : Coassoc σ τ υ ϕ) (x y z) :
    T.Solved x y z := by
  obtain ⟨T₀,p⟩ := exists_expands S
  rw [← a.res_eta x, ← b.res_eta y, ← c.up.res_eta z]
  exact g.res p
    (.to_id _ (a.atObj x).barMap (b.atObj y).barMap)
    (.to_id _ _ (c.up.atObj z).barMap)
    (.to_id ..)
    (co.kite.branch ..)
    (p.valid h.valid (coassoc_taut ..))
    (expand_solved p h)

end Modal
end OAI.NumberTheory.Langlands.DG
