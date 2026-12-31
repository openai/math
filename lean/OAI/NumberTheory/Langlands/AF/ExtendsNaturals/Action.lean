module

public import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Naturals
public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.NaturalBi
import OAI.NumberTheory.Langlands.AF.Link
import OAI.NumberTheory.Langlands.ActionA.CoherentOn
import Mathlib.Tactic.Choose

/-!
# Extending actions

If translation by every scalar extends along `i`, and restriction along
`i` is fully faithful on the class of functors in question, then the action
extends.
-/

namespace OAI.NumberTheory.Langlands.AF.ExtendsNaturals

open scoped Ac

variable {A C D : Ac} [Tensor A]

omit [Tensor A] in
private def par (T : BiAF C A C) {a a' b b'} (g : Mor a a') (h : Mor b b') :
    AT ((T.right a).seq (T.right b)) ((T.right a').seq (T.right b')) :=
  ((T.rightAT g).post _).seq ((T.rightAT h).pre _)

omit [Tensor A] in
private theorem par_app (T : BiAF C A C) {a a' b b'} (g : Mor a a') (h : Mor b b') (X) :
    (par T g h).app X = T.map (T.map (aid X) g) h := by
  change T.map (T.map (aid X) g) (aid b) ≫ₐ T.map (aid _) h = _
  rw [← T.map_seq, Mor.seq_aid, Mor.aid_seq]

private theorem full_nat (T : BiAF C A C)
    (α : ∀ a b, AI ((T.right a).seq (T.right b)) (T.right (a ⊗ₒ b)))
    {X Y a a' b b'} (f : Mor X Y) (g : Mor a a') (h : Mor b b')
    (e : ((par T g h).seq (α a' b').hom).app Y =
      ((α a b).hom.seq (T.rightAT (g ⊗ₐ h))).app Y) :
    T.map (T.map f g) h ≫ₐ ((α a' b').app Y).hom =
      ((α a b).app X).hom ≫ₐ T.map f (g ⊗ₐ h) := by
  have d : T.map (T.map f g) h =
      ((T.right a).seq (T.right b)).map f ≫ₐ (par T g h).app Y := by
    rw [par_app]
    change _ = T.map (T.map f (aid a)) (aid b) ≫ₐ _
    rw [← T.map_seq, ← T.map_seq, Mor.seq_aid, Mor.aid_seq, Mor.aid_seq]
  rw [AT.seq_app, AT.seq_app, AI.hom_app, AI.hom_app] at e
  rw [d, Mor.seq_assoc, e, (α _ _).natural_seq]
  congr 1
  exact (T.map_seq f (aid Y) (aid _) (g ⊗ₐ h)).symm.trans (by rw [Mor.seq_aid, Mor.aid_seq])


variable {i : AF C D} {P : AF D D → Prop}

private theorem build (S : ActionA C A) (T : BiAF D A D)
    (hi : i.ExtendsNaturals P) (pi : P (id D))
    (ps : ∀ ⦃f g⦄, P f → P g → P (f.seq g)) (pt : ∀ a, P (T.right a))
    (move : BiAI (T.pre i (id A)) (S.post i)) :
    ∃ (U : ActionA D A) (k : S.ModFun U),
      U.toBiAF = T ∧ k.toAF = i ∧ (S.Coherent → U.Coherent) := by
  let w a : Link i i (S.right a) (T.right a) :=
    ⟨⟨fun X => move.app X a, fun f => move.natural f (aid a)⟩⟩
  have rt {a b} (g : Mor a b) :
      (w a).Rel (w b) (S.rightAT g) (T.rightAT g) := by
    intro X
    have e : T.map (i.map (aid X)) g ≫ₐ (move.app X b).hom =
        (move.app X a).hom ≫ₐ i.map (S.map (aid X) g) :=
      move.natural _ _
    rw [map_aid] at e
    exact e
  -- Lift associator and unitor.
  choose α ra using fun a b => ((w a).seq (w b)).lift_iso (w (a ⊗ₒ b))
    hi (ps (pt a) (pt b)) (pt _) (S.assocAI a b)
  obtain ⟨ε, re⟩ := (w (tUnit A)).lift_iso (Link.id _) hi (pt _) pi S.unitAI
  -- Naturality lifts.
  let U : ActionA D A := {
    toBiAF := T
    assoc Y a b := (α a b).app Y
    assoc_nat := by
      intro X Y a a' b b' f g h
      refine full_nat T α f g h ?_
      have rp : ((w a).seq (w b)).Rel ((w a').seq (w b')) (par S.toBiAF g h) (par T g h) :=
        ((rt g).post (w b)).seq ((rt h).pre (w a'))
      refine (rp.seq (ra _ _)).transfer ((ra _ _).seq (rt (g ⊗ₐ h)))
        hi (ps (pt _) (pt _)) (pt _) (fun Z => ?_) Y
      rw [AT.seq_app, par_app]
      exact S.assoc_nat (aid Z) g h
    unit := ε.app
    unit_nat f := ε.natural f
  }
  let k : S.ModFun U := {
    toAF := i
    move := move.app
    natural := move.natural
    assoc X a b := by
      rw [← Mor.seq_assoc]
      exact (ra a b X).symm
    unit X := (re X).symm.trans (Mor.seq_aid _)
  }
  refine ⟨U, k, rfl, rfl, fun hs => ActionA.coherent_of_ext_class P pt ps ?_⟩
  intro f g hf hg a b e
  exact hi.eq hf hg a b (fun X => e (i X) ((hs.on X).map k))

/-- Extend an action along `i`, by extending scalar functors in the class
`P` (subject to finer constraints `Q`). -/
public theorem lift_action (hi : i.ExtendsNaturals P)
    (S : ActionA C A) (Q : A → AF D D → Prop) (pi : P (id D))
    (ps : ∀ ⦃f g⦄, P f → P g → P (f.seq g)) (hq : ∀ a L, Q a L → P L)
    (ex : ∀ a, ∃ L, Q a L ∧ Nonempty (AI (i.seq L) ((S.right a).seq i))) :
    ∃ (T : ActionA D A) (k : S.ModFun T),
      k.toAF = i ∧ (∀ a, Q a (T.right a)) ∧ (S.Coherent → T.Coherent) := by
  obtain ⟨T, ht, ⟨move⟩⟩ := hi.lift_bi (S.post i) Q hq ex
  obtain ⟨U, k, rfl, h, hc⟩ := build S T hi pi ps (fun a => hq _ _ (ht a)) move
  exact ⟨U, k, h, ht, hc⟩

end OAI.NumberTheory.Langlands.AF.ExtendsNaturals
