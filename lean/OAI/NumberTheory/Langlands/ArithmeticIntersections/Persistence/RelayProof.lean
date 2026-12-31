module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.RelayRuns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Theory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Trunk.RelayHorizon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Breeze.BreezeGenerated
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Ferry.BreezePaste
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Transfer.TransferLifts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Rays
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SunClear
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Persistence through a relay -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Carry Arith Selection Meters PhysSG

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSun] [∀ i, Full (A i).R] [Full B.R]
    {T : I → PlaceTower}

namespace Trunk
variable {r : Base.Relay U A B} {T' : PlaceTower} {P : ∀ i, Portable (A i) (T i)}
    [Season] [B.Regular] (d : Trunk r P T')

omit [Season] [B.Regular] in
private lemma akin {a b w : PosReal} (h : a + b = w) (L) :
    ((d.j.row (slot a L)).prod (d.j.row (slot b L))).Akin (d.j.row (slot w L))
      (fun i => pair (P i).regs h L) (pair d.G h L) :=
  (d.j.mul ..).trans (d.j.iso (PhysSG.join h L))

private lemma coherent : d.portable.Coherent := by
  let p := (⟨2,Nat.prime_two⟩ : Nat.Primes)
  have ln (a L t) := (r.prime p).rays ((d.link a).line L t)
  have sh (a k) := (r.prime p).rays ((d.link a).shot k)
  refine ⟨?_,?_,?_⟩
  · intro a b X Y e t
    exact ((ln a X t).act (d.j.iso e)).agree (ln b Y t)
      (.of_forall fun i => (d.ok i).line_gate _ _)
  · intro q a b X Y e y hy
    exact (d.breeze b q).regular_act (d.breeze a q) (d.j.iso e)
      (fun i _ => (d.ok i).regular _ _) hy
  · intro a b w h
    refine ⟨fun L t => ?_,fun k => ?_,?_⟩
    · exact (((ln a L t).mul (ln b L t)).act (d.akin h L)).agree (ln w L t)
        (.of_forall fun i => (d.ok i).line_pair h L t)
    · exact (((sh a k).mul (sh b k)).act (d.akin h _)).agree (sh w k)
        (d.twin h k)
    · intro q k
      have sm (w) := ((d.link w).sample trivial k).loc
      exact (((sm a).mul (sm b)).act (d.akin h _)).agree (sm w)
        (.of_forall fun i => (d.ok i).sample_pair h k)

private lemma transfer : Nonempty (Portable.Transfer r P d.portable) :=
  ⟨⟨d.j,fun w L t => ((d.link w).line L t).levels,fun w k => ((d.link w).shot k).levels,
    fun w _ => (d.link w).sample trivial, fun w p => (d.breeze w p).generated⟩⟩

@[expose, implicit_reducible] noncomputable def ferry (w : PosReal) (p) : Ferry r p :=
  let b := d.breeze w p
  { F := b.F
    G := b.G
    j := b.j
    D := b.D
    E := b.horizon
    ok := b.ok
    out := b.valid
    gen := b.generated
    loc := fun L t => by rw [b.line]; exact b.loc L t
    bound := b.bound }

private lemma valid (h : ∀ w p, (d.ferry w p).Partitions) : d.portable.Correct := by
  refine ⟨d.fired,d.correct,d.level,d.coherent,fun w p => (d.breeze w p).valid,
    fun w p => (d.ferry w p).paste (h w p),
    fun w p L t => ((d.breeze w p).line L t).symm,?_,?_⟩
  · intro w p k
    exact (d.breeze w p).regular ((d.link w).sample trivial k).loc
      (fun i => (d.ok i).sample w p k)
      ⟨√(w.val * Physical.samples.sq k), fun i e =>
        Real.le_sqrt_of_sq_le ((d.ok i).sample_sq w e k).le⟩
  · intro w p k t
    refine (d.breeze w p).regular ((r.prime p).sun_dilate ((d.link w).shot k) t.prop).loc
      (fun i => (d.ok i).shot w p k t) ⟨t * √(w.val * Physical.shots.mass k), fun i e => ?_⟩
    rw [Arith.Place.rep_canSun,e.canSun.dist_zero,dist_dilate_zero _ t.prop]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ((d.ok i).shot_sq w k).le) t.prop

theorem release [Digit.ShellAPI] (h : ∀ w p, (d.ferry w p).Partitions) :
    ∃ Q : Portable B T', Q.Correct ∧ Nonempty (Portable.Transfer r P Q) ∧
      Marking.Lifts r (fun i => (P i).marking) Q.marking := by
  obtain ⟨t⟩ := d.transfer
  exact ⟨_,d.valid h,⟨t⟩,t.lifts_core d.ok (d.valid h)⟩

end Trunk

theorem relay [Season] [Digit.ShellAPI] [∀ i, (A i).Regular] [B.Regular]
    {T'} (r : Base.Relay U A B) (hr : r.Paths T T')
    (P : ∀ i, Portable (A i) (T i)) (hp : ∀ i, (P i).Correct) :
    ∃ Q : Portable B T', Q.Correct ∧ Nonempty (Portable.Transfer r P Q) ∧
      Marking.Lifts r (fun i => (P i).marking) Q.marking := by
  obtain ⟨d⟩ := pack hr hp
  exact d.release fun w p => (d.ferry w p).partitions fun i => (hp i).paste w p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
