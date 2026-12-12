module

import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsCompat
public import OAI.AlgebraicGeometry.ZilberPink.Pink.SubgroupLie
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsTwist
import OAI.AlgebraicGeometry.ZilberPink.AG.QSch

/-!
# Countability of rational subgroups via AG bridge
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG

attribute [local instance 100] LieRing.ofAssociativeRing

lemma QGrp.countable_sub (G : QGrp) : Countable G.QSub := by
  let f (S : G.QSub) : Set G.Mat := Units.val '' S.sub
  have i : Function.Injective f := by
    intro S T e
    exact QGrp.QSub.ext <| SetLike.coe_injective (Set.image_injective.mpr Units.val_injective e)
  have k : (range f).Countable := by
    apply countable_defined_zk.mono
    rintro _ ⟨S,rfl⟩
    refine ⟨zk_iff_zConstructible.mpr (S.closed.zConstructible.image regular_units_val),
      defined_iff_definedOver.mpr ?_⟩
    rintro σ _ _ ⟨m,hm,rfl⟩
    exact ⟨_, S.rational σ (.rat _) hm, rfl⟩
  have := k.to_subtype
  exact (show Function.Injective (Set.rangeFactorization f) from
    fun _ _ h => i (congrArg Subtype.val h)).countable
