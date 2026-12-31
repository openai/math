module

public import OAI.NumberTheory.Langlands.Port.Vent
import OAI.NumberTheory.Langlands.EN.Solar
public import OAI.NumberTheory.Langlands.BlochKato.World.Lit.Stack
public import OAI.NumberTheory.Langlands.BlochKato.World.Install
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
import OAI.NumberTheory.Langlands.LMS.PullMore

/-!
# A beacon for the exterior atmosphere
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticIntersections Packet EN Lab MarkerBridge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {ℓ : Nat.Primes} {k : ℕ}
variable {B E : Base} {r : Arith.Reversal B.R E.R}
variable [Arith.HaveSun] [E.R.Full] {s : Mixed.Spindle E.R} {N : Sky finiteKit E.R}
variable (g : GLift N) (W : World C k B E r ⟨s,g.regs 1⟩) [HaveMarker]
variable {Y Z : ALab finiteKit}

attribute [local instance] World.good

variable (p : Nat.Primes)

/-- Local image of a sensor. -/
abbrev beam {A : Lab finiteKit} (x : State (N.loc (E.prime p)) A) :
    (W.mega.m.place (E.prime p)).system (W.marker.panel A) :=
  W.mega.m.loc rfl (g.loc 1 _ x)

def decal : W.marker.Decal (W.mega.m.place (E.prime p)) (N.loc (E.prime p)) where
  app := beam g W p
  dist_app x y := by
    refine (LMS.Embedding.dist_map (W.mega.m.loc rfl) ..).trans ?_
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [Print.dist_sq]
    exact one_mul _
  zero _ := by rw [beam, Print.map_zero, LMS.Embedding.map_zero]; rfl
  push f x := by
    unfold beam
    rw [Print.map_push,LMS.Embedding.map_act]
    rfl
  tens x y := by
    unfold beam
    rw [Print.map_tens,LMS.Embedding.map_act,LMS.Embedding.map_mul,
      LMS.pull_act,LMS.pull_mul,← LMS.act_trans]
    rfl
  centered {A} x := by
    let f := W.mega.m.loc (v := E.prime p) rfl
    let X := g.loc 1 _ x
    refine (LMS.pull_centered _ _ (f X)).mp ?_
    rw [LMS.Centered, ← f.map_mul, ← f.map_zero, f.dist_map, ← f.map_zero, f.dist_map]
    exact (g.loc 1 _).centered x


variable {g W} [g.Good] {H : Heat W.Ext}

theorem decal_OK (hl : W.Lit g H) : W.DecalOK H p (decal g W p) := by
  intro A a t
  let x := anchor N.gen A t
  let v := E.prime p
  obtain ⟨y, hy, he⟩ := Port.vent_ext (W.spec p) W.mega.m rfl
    v.canSpec (B := W.mega.hubRow) (W.marker.land a) (g.gen 1 x)
  refine ⟨W.mega.hubRow.toScore y, fun u => ?_, ?_⟩
  · erw [hy,hl A a t u,W.marker.repCut_putCut]
    rfl
  · rw [Decal.ref_seat,pt_mark,Row.ofScore_toScore,he]
    suffices v.canSpec.app (g.gen 1 x) = g.loc 1 v (anchor _ A t) by
      rw [this]; rfl
    refine (g.solar 1 v x).trans ?_
    simp only [x,Solar.map_anchor]

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
