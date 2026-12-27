module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Performance

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Companion.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Actor.Duet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Complete

/-!
# Descend the secondary actor to the primary window

The fixed desks (ordinary marker operations at constant centers) are
already enough to recover the secondary action, so it is constant.
The sharp jump and depth properties reflect along amplification.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {u : Pitch}

namespace Window

variable [Length.Complete C] {W : Window p C} {n : ℕ}

lemma fixed_rewrite (W : Window p C) (u : Ori) (b I) :
    amp.const W.V ((W.key u).rewrite b I) = (W.fixed u).rewrite b I :=
  (W.pad_rewrite_orig ..).symm

namespace Companion

variable (c : W.Companion n)

lemma constant (a) : c.actor.eval a ∈ Set.range (amp.const W.V) := by
  have h : c.actor.Solo (amp.const W.V).range W.D := by
    intro b
    obtain ⟨v,hv⟩ := (eventually_wide b).exists
    refine ⟨_, W.fixed v, hv, (c.sharp v).resonates c.vanishes W.D_nonneg,
      ((W.fixed v).ring_le _).mpr fun b I => ⟨_, W.fixed_rewrite v b I⟩⟩
  exact h.recover c.room_killed (amp.isometry_const _).isClosedEmbedding.isClosed_range a

lemma descends :
    ∃ A : Actor p W.V,
      (∀ B, amp.const W.V (A.time B) = c.actor.time B) ∧
      ∀ a, amp.const W.V (A.scalar a) = c.actor.scalar a := by
  let f := amp.const W.V
  have hf : Isometry f := amp.isometry_const _
  obtain ⟨t,ht⟩ := Events.exists_map_eq f hf.injective c.actor.time (fun B => c.constant (.inl B))
  have ht' (B) : f (t B) = c.actor.time B := congrArg (fun e => e B) ht
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf.injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let r := c.actor.scalar.codRestrict f.range fun a => c.constant (.inr a)
  let s := e.symm.toRingHom.comp r
  have hs (a) : f (s a) = c.actor.scalar a :=
    congrArg Subtype.val (e.apply_symm_apply (r a))
  refine ⟨⟨t,s,hf.injective ?_,?_,fun B a => ?_⟩,ht',hs⟩
  · rw [map_one,ht',c.actor.range]
  · rw [← Events.map_isCountablyAdditive_iff t f hf.isEmbedding.toIsInducing,ht]
    exact c.actor.countable
  · apply hf.injective
    rw [map_mul,map_mul,ht',hs]
    exact c.actor.comm ..

def primary := c.descends.choose

lemma amplify_time (B) : amp.const W.V (c.primary.time B) = c.actor.time B :=
  c.descends.choose_spec.1 B

lemma amplify_scalar (a) : amp.const W.V (c.primary.scalar a) = c.actor.scalar a :=
  c.descends.choose_spec.2 a

lemma amplify_twist (j a) : amp.const W.V (c.primary.twist j a) = c.actor.twist j a :=
  c.amplify_scalar _

lemma reflect_central {v} {a} (h : (W.fixed v).Central (amp.const W.V a)) :
    (W.key v).Central a := by
  refine (W.key v).central_of fun b I => ?_
  apply (amp.isometry_const _).injective
  rw [map_mul,map_mul,W.fixed_rewrite]
  exact h _ ((W.fixed _).rewrite_mem _ _)

lemma primary_sharp (v) : c.primary.Sharp (W.key v) where
  time B := reflect_central (by rw [c.amplify_time]; exact (c.sharp v).time B)
  scalar a := reflect_central (by rw [c.amplify_scalar]; exact (c.sharp v).scalar a)
  leap hi hj _ _ _ H a := by
    have band (I) : amp.sub ((W.key v).band I) = (W.fixed v).band I :=
      (W.desk_band_eq v I).symm
    have flip (b r) : amp.const W.V ((W.key v).flip.tay b r) = (W.fixed v).flip.tay b r :=
      W.fixed_rewrite v.flip _ _
    have tay (b r) : amp.const W.V ((W.key v).tay b r) = (W.fixed v).tay b r :=
      W.fixed_rewrite v _ _
    have shift (J) : amp.const W.V ((W.key v).shift J) = (W.fixed v).shift J :=
      W.fixed_rewrite v _ _
    have join (S T : Subobject W.V) : amp.sub (S ⊔ T) = amp.sub S ⊔ amp.sub T :=
      amp.cut_sup _ _
    rw [sends_push,sends_push]
    constructor
    · apply amp.sub_le.mp
      rw [amp.sub_push,amp.sub_inf,Actor.space,amp.sub_reach,c.amplify_time,band,
        map_sub,shift,c.amplify_twist,join,Console.van,amp.sub_dead,tay,Actor.ash,amp.sub_reach,c.amplify_twist]
      exact sends_push.mp ((c.sharp v).leap hi hj H a).1
    · apply amp.sub_le.mp
      rw [amp.sub_push,amp.sub_inf,Actor.space,amp.sub_reach,c.amplify_time,band,
        map_sub,map_one,map_mul,shift,c.amplify_twist,join,Console.van,amp.sub_dead,flip,
        Actor.ash,amp.sub_reach,c.amplify_twist]
      exact sends_push.mp ((c.sharp v).leap hi hj H a).2

lemma performs : W.Performs n c.primary where
  sharp := c.primary_sharp
  vanishes a B hd := by
    apply (amp.isometry_const _).injective
    rw [map_zero,map_mul,c.amplify_scalar,c.amplify_time]
    exact c.vanishes a B hd
  depth a B _ hg hd d := by
    rw [sends_push, ← amp.sub_le,amp.sub_push,map_mul,c.amplify_scalar,c.amplify_time]
    exact sends_push.mp (c.depth a B hg hd d)
  return_depth hn a B d _ ht hd := by
    rw [← amp.sub_le, amp.sub_inf, amp.sub_pull, Actor.space, amp.sub_reach,
      c.amplify_time,c.amplify_scalar]
    exact c.return_depth hn a B d ht hd

end Companion
end Window
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
