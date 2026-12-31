module

public import OAI.Geometry.PlaneColoring.Band.Link

/-!
# The three rays of a star

At an angle in an active edge are read two pipes. Keep two such readings
and restrict to just one endpoint. The two pipes there, together with the
pivot pipe and three directed gaps, form a triple. We can project, change
the pivot if a pipe is active, or lift to the full readings again.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Star
open Book Pipes SIMD

structure Arm where
  q : Q
  gap : GapI
deriving DecidableEq, Repr, Inhabited, Codec

def arm (x : Ray) (r : Bool) : Arm := ⟨x.q r, x.gap r⟩

def root (d : Tree) (sp : Spine) : Link :=
  ⟨sp, .root d (sp.ty false), .root d (sp.ty true), .any⟩

variable {H : Cover}

def Triple (s : Score H) (sp : Spine) (r : Bool) (a : Arm) (δ : GapI) (b : Arm) : Prop :=
  sp.valid ∧ ∃ (v : View s) (o u z : Ang), v.pipe o = sp.pivot r ∧
    a = ⟨v.pipe u, v.gap o u⟩ ∧ δ = v.gap u z ∧ b = ⟨v.pipe z, v.gap o z⟩

variable {s : Score H} [Sound] [Census s]
variable {d : Tree} (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants)

theorem reroot (s : Score H) [Census s]
    (sp r a δ b) (other : Spine) (side : Bool) (g : GI) :
    Triple s sp r a δ b →
    other.valid → g.stab (sp.ty r) → g.q a.q = other.pivot side →
      Triple s other side ⟨g.q (sp.pivot r), g.gap a.gap.flip⟩
        (g.gap b.gap) ⟨g.q b.q, g.gap δ⟩ := by
  rintro ⟨_, v, o, u, z, hp, rfl, rfl, rfl⟩ hv hs heq
  have h : g.stab v.ty := by rwa [← v.pipe_ty o, hp]
  refine ⟨hv, v.turn g h, u, o, z, ?_, ?_, ?_, ?_⟩
  · rw [View.pipe_turn]; exact heq
  · rw [View.pipe_turn, hp, View.gap_turn, v.gap_swap u o]
  · rw [View.gap_turn]
  · rw [View.pipe_turn, View.gap_turn]

variable [A.Correct] [A.Good s]

omit [Census s] in
private lemma gap (e : Edge s) (r : Bool) :
    (e.v false).gap = (e.v r).gap :=
  funext fun o => funext fun u => View.gap_of_rev_eq _ _ (e.rev r).symm o u

private lemma arm_rid (e : Edge s) (u : Ang) (r : Bool) :
    arm (A.ray (A.rid e u)) r = ⟨(e.v r).pipe u, (e.v r).gap (e.angle r) u⟩ := by
  rw [Atlas.ray_rid, arm, Edge.q_ray, Edge.gap_ray]

theorem project (k x δ y) (r swap : Bool) :
    (edgeSetup A p w).Pair k x δ y →
    Triple s k.sp r (arm (A.ray (if swap then y else x)) r) (if swap then δ.flip else δ)
      (arm (A.ray (if swap then x else y)) r) := by
  intro h
  obtain ⟨e, u, z, hk, rfl, rfl, rfl⟩ := edge_pair_iff.mp h
  rw [← hk.sp, gap e r]
  cases swap
  · exact ⟨e.valid, _, _, u, z, e.pipe r, arm_rid .., rfl, arm_rid ..⟩
  · exact ⟨e.valid, _, _, z, u, e.pipe r, arm_rid .., (View.gap_swap ..).symm, arm_rid ..⟩

variable [d.Good]

theorem lift (sp r a δ b) :
    Triple s sp r a δ b →
    ∃ (x y : RayId),
      (edgeSetup A p w).Pair (root d sp) x δ y ∧
      x.ult A.nr ∧ (A.ray x).sp = sp ∧ arm (A.ray x) r = a ∧
      y.ult A.nr ∧ (A.ray y).sp = sp ∧ arm (A.ray y) r = b := by
  rintro ⟨hv, v, o, u, z, hp, rfl, rfl, rfl⟩
  obtain ⟨e, rfl, rfl, rfl⟩ := Edge.through hv r v o hp
  have lk : Linked A p w e (root d e.sp) := by
    refine ⟨rfl, ?_, meets_any ..⟩
    intro i
    have := p.docks_root (e.v i)
    rw [Edge.ty] at this
    cases i <;> exact this
  have pair := lk.pair u z
  rw [gap e r] at pair
  exact ⟨_, _, pair,
    A.rid_ult .., by rw [Atlas.ray_rid]; rfl, arm_rid ..,
    A.rid_ult .., by rw [Atlas.ray_rid]; rfl, arm_rid ..⟩

end OAI.Geometry.PlaneColoring.Band.Star
