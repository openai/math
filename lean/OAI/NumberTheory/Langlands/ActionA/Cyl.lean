module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Cylinder on predicates of an action-preserving functor

This module gives the laws. The module `ModFun.CylinderPP` bundles a tensor PP system
when the source action is regular.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac

variable {A C D : Ac} [Tensor A]

private def assocAI' (T : ActionA D A) (a b : A) :
    AI ((T.right a).seq (T.right b)) (T.right (a ⊗ₒ b)) where
  app X := T.assoc X a b
  natural f := by
    have h := T.assoc_nat f (aid a) (aid b)
    rw [tMap_aid] at h
    exact h

private def unitAI' (T : ActionA D A) :
    AI (T.right (tUnit A)) (AF.id D) where
  app := T.unit
  natural := T.unit_nat

variable [Abel D]

namespace ModFun

variable {S : ActionA C A} {T : ActionA D A} (F : ModFun S T)
variable {X Y : C} {a b : A}

/-- Cylinder by a spectator. -/
noncomputable def cyl (a : A) (P : Sb (F X)) : Sb (F (S X a)) :=
  (F.move X a).hom.push ((T.right a).sub P)

theorem cyl_top (a : A) : F.cyl a (⊤ : Sb (F X)) = ⊤ := by
  rw [cyl, AF.sub_top, Mor.push_top, (F.move X a).hom_epic.range]

theorem cyl_bot (a : A) : F.cyl a (⊥ : Sb (F X)) = ⊥ := by
  rw [cyl, AF.sub_bot, Mor.push_bot]

theorem cyl_sup (ha : (T.right a).Exact) (P Q : Sb (F X)) :
    F.cyl a (P ⊔ Q) = F.cyl a P ⊔ F.cyl a Q := by
  unfold cyl
  rw [ha.sub_sup, Mor.push_sup]

theorem cyl_inf (ha : (T.right a).Exact) (P Q : Sb (F X)) :
    F.cyl a (P ⊓ Q) = F.cyl a P ⊓ F.cyl a Q := by
  unfold cyl
  rw [ha.sub_inf, (F.move X a).hom_monic.push_inf]

omit [Abel D] in
private theorem natural' (f : Mor X Y) (a : A) :
    (T.right a).map (F.map f) ≫ₐ (F.move Y a).hom =
    (F.move X a).hom ≫ₐ F.map (S.map f (aid a)) :=
  F.natural f (aid a)

theorem cyl_push (ha : (T.right a).Exact) (f : Mor X Y) (P : Sb (F X)) :
    F.cyl a ((F.map f).push P) = (F.map (S.map f (aid a))).push (F.cyl a P) := by
  unfold cyl
  rw [ha.sub_push, ← Mor.seq_push, F.natural', Mor.seq_push]

theorem cyl_pull (ha : (T.right a).Exact) (f : Mor X Y) (Q : Sb (F Y)) :
    F.cyl a ((F.map f).pull Q) = (F.map (S.map f (aid a))).pull (F.cyl a Q) := by
  apply (F.move X a).hom_epic.pull_injective
  unfold cyl
  rw [(F.move X a).hom_monic.pull_push, ha.sub_pull, ← Mor.seq_pull, ← F.natural',
      Mor.seq_pull, (F.move Y a).hom_monic.pull_push]

theorem cyl_nat (g : Mor a b) (P : Sb (F X)) :
    (F.map (S.map (aid X) g)).push (F.cyl a P) ≤ F.cyl b P := by
  unfold cyl
  rw [← Mor.seq_push, ← F.natural, Mor.seq_push, F.map_aid]
  exact (F.move X b).hom.push_mono
    (Mor.sends_iff_push.mp ((T.rightAT g).sends_sub P))

theorem cyl_assoc (ha : (T.right a).Exact) (hb : (T.right b).Exact) (P : Sb (F X)) :
    (F.map (S.assoc X a b).hom).push (F.cyl b (F.cyl a P)) =
    F.cyl (a ⊗ₒ b) P := by
  have e : (T.right b).map (F.move X a).hom ≫ₐ (F.move (S X a) b).hom ≫ₐ
      F.map (S.assoc X a b).hom =
      (T.assoc (F X) a b).hom ≫ₐ (F.move X (a ⊗ₒ b)).hom :=
    F.assoc X a b
  unfold cyl
  rw [hb.sub_push, ← Mor.seq_push, ← Mor.seq_push, e, Mor.seq_push, ← ha.seq_sub]
  exact congrArg _ ((assocAI' T a b).push_sub P)

theorem cyl_unit (P : Sb (F X)) :
    (F.map (S.unit X).hom).push (F.cyl (tUnit A) P) = P := by
  rw [cyl, ← Mor.seq_push, F.unit]
  exact ((unitAI' T).push_sub P).trans (AF.id_sub P)

end ModFun
end OAI.NumberTheory.Langlands.ActionA
