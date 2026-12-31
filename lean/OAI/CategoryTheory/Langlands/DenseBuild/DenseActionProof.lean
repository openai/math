module

public import OAI.CategoryTheory.Langlands.ActionRealization.DenseAction
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.AF.SubquotDense.DenseParam
import OAI.NumberTheory.Langlands.ActionA.CoherentOn
import OAI.NumberTheory.Langlands.AFExact

/-!
# Realizing right cylinder action

Lift the cylinders to exact functors. The predicate compatibility identities
for associativity and unit ensure that their natural isomorphisms extend.
-/

namespace OAI.CategoryTheory.Langlands.DenseBuild

open NumberTheory.Langlands

open scoped Ac
noncomputable section
universe u

variable {C D : Ac.{u}} [Tensor C] [Abel D] {F : AF C D}
  {T : TensorPP F.pp.toRawPP}

/-- First step: the biadditive functor. -/
private structure Start (T : TensorPP F.pp.toRawPP) where
  m : BiAF D C D
  ex : ∀ Y, (m.right Y).Exact
  r : ∀ X Y, IsoA (m (F X) Y) (F (X ⊗ₒ Y))
  nat : ∀ {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
    m.map (F.map f) g ≫ₐ (r _ _).hom = (r _ _).hom ≫ₐ F.map (f ⊗ₐ g)
  sub : ∀ Y {X} (p : Sb (F X)), (r X Y).hom.push ((m.right Y).sub p) = T.cyl Y p

private theorem begin_action [HasDenseExtensions.{u}] (d : F.SubquotDense) :
    Nonempty (Start T) := by
  obtain ⟨m, e, i, hi⟩ := d.exists_bi_extension ((tensorBi C).post F) (fun Y => T.cylHom Y)
    (fun {_ _} g {_} p => T.cyl_nat g p)
  exact ⟨m, e, i.app, i.natural, hi⟩

namespace Start

variable (s : Start T)

private theorem unit (d : F.SubquotDense) :
    ∃ b : AI (s.m.right (tUnit C)) (AF.id D),
      ∀ X, (s.r X (tUnit C)).hom ≫ₐ F.map (tRUnit X).hom = (b.app (F X)).hom := by
  let a : AI (F.seq (s.m.right (tUnit C))) (F.seq (.id D)) :=
    ⟨fun X => (s.r X _).trans (F.iso (tRUnit X)), by
      intro X X' f
      change s.m.map (F.map f) (aid _) ≫ₐ (s.r _ _).hom ≫ₐ F.map (tRUnit X').hom =
        ((s.r _ _).hom ≫ₐ F.map (tRUnit X).hom) ≫ₐ F.map f
      rw [← Mor.seq_assoc, s.nat, Mor.seq_assoc, ← F.map_seq,
        tRUnit_nat, F.map_seq, Mor.seq_assoc]⟩
  obtain ⟨b, hb⟩ := d.exists_ai (s.ex _) (AF.Exact.id D) a (by
    intro X p
    change ((s.r X _).hom ≫ₐ F.map (tRUnit X).hom).push _ = _
    rw [Mor.seq_push, s.sub, AF.id_sub]
    exact T.cyl_unit p)
  exact ⟨b, fun X => by rw [hb]; rfl⟩

private def seed (X Y Z : C) :
    IsoA (s.m (s.m (F X) Y) Z) (s.m (F X) (Y ⊗ₒ Z)) :=
  (s.m.iso (s.r X Y) (.refl _)).trans ((s.r _ _).trans
    ((F.iso (tAssoc X Y Z)).trans (s.r _ _).symm))

private theorem seed_spec (X Y Z : C) :
    (s.seed X Y Z).hom ≫ₐ (s.r X _).hom =
      s.m.map (s.r X Y).hom (aid Z) ≫ₐ (s.r _ _).hom ≫ₐ F.map (tAssoc X Y Z).hom := by
  simp [seed, IsoA.trans, IsoA.symm, BiAF.iso, IsoA.refl, AF.iso]

private theorem seed_nat {X X' Y Y' Z Z'} (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    s.m.map (s.m.map (F.map f) g) h ≫ₐ (s.seed X' Y' Z').hom =
      (s.seed X Y Z).hom ≫ₐ s.m.map (F.map f) (g ⊗ₐ h) := by
  apply (s.r X' (Y' ⊗ₒ Z')).hom_monic.cancel.mp
  rw [Mor.seq_assoc, s.seed_spec, Mor.seq_assoc (s.seed ..).hom, s.nat f,
    ← Mor.seq_assoc (s.seed ..).hom, s.seed_spec]
  have e : s.m.map (s.m.map (F.map f) g) h ≫ₐ s.m.map (s.r _ _).hom (aid _) =
      s.m.map (s.r X Y).hom (aid Z) ≫ₐ s.m.map (F.map (f ⊗ₐ g)) h := by
    rw [← s.m.map_seq, ← s.m.map_seq, s.nat, Mor.seq_aid, Mor.aid_seq]
  rw [← Mor.seq_assoc, e, Mor.seq_assoc, ← Mor.seq_assoc (s.m.map (F.map _) _), s.nat,
    Mor.seq_assoc (s.r ..).hom, ← F.map_seq, tAssoc_nat, F.map_seq]
  simp only [Mor.seq_assoc]

private theorem seed_sub (Y Z : C) {X} (p : Sb (F X)) :
    (s.seed X Y Z).hom.push (((s.m.right Y).seq (s.m.right Z)).sub p) =
      (s.m.right (Y ⊗ₒ Z)).sub p := by
  apply (s.r X (Y ⊗ₒ Z)).hom_monic.push_injective
  rw [s.sub, ← Mor.seq_push, s.seed_spec, Mor.seq_push, Mor.seq_push,
    (s.ex Y).seq_sub]
  change (F.map _).push ((s.r _ _).hom.push
    (((s.m.right Z).map (s.r X Y).hom).push _)) = _
  rw [← (s.ex Z).sub_push, s.sub, s.sub]
  exact T.cyl_assoc p Y Z

private abbrev As (Y Z : C) :=
  AI ((s.m.right Y).seq (s.m.right Z)) (s.m.right (Y ⊗ₒ Z))

private theorem lift_seed (d : F.SubquotDense) (Y Z : C) :
    ∃ a : s.As Y Z, ∀ X, a.app (F X) = s.seed X Y Z := by
  refine d.exists_ai ((s.ex Y).seq (s.ex Z)) (s.ex _) ⟨fun X => s.seed X Y Z, ?_⟩ (s.seed_sub Y Z)
  intro X X' f
  simpa only [tMap_aid] using! s.seed_nat f (aid Y) (aid Z)

private def param {Y Y' Z Z' : C} (g : Mor Y Y') (h : Mor Z Z') :
    AT ((s.m.right Y).seq (s.m.right Z)) ((s.m.right Y').seq (s.m.right Z')) :=
  ⟨fun U => s.m.map (s.m.map (aid U) g) h, by
    intro U V f
    simp [AF.seq, BiAF.right, ← s.m.map_seq]⟩

private theorem lift_nat (d : F.SubquotDense)
    (a : ∀ Y Z, s.As Y Z) (ha : ∀ Y Z X, (a Y Z).app (F X) = s.seed X Y Z)
    {U U' : D} {Y Y' Z Z' : C} (f : Mor U U') (g : Mor Y Y') (h : Mor Z Z') :
    s.m.map (s.m.map f g) h ≫ₐ ((a Y' Z').app U').hom =
      ((a Y Z).app U).hom ≫ₐ s.m.map f (g ⊗ₐ h) := by
  have k : (s.param g h).seq (a Y' Z').hom =
      (a Y Z).hom.seq (s.m.rightAT (g ⊗ₐ h)) := by
    refine d.at_ext ((s.ex Y).seq (s.ex Z)) (s.ex _) (fun X => ?_)
    rw [AT.seq_app, AT.seq_app, AI.hom_app, AI.hom_app, ha, ha]
    simpa only [AF.map_aid] using! s.seed_nat (aid X) g h
  have e : s.m.map (s.m.map f g) h =
      ((s.m.right Y).seq (s.m.right Z)).map f ≫ₐ (s.param g h).app U' := by
    simp [AF.seq, BiAF.right, param, ← s.m.map_seq]
  have e' : s.m.map f (g ⊗ₐ h) =
      (s.m.right _).map f ≫ₐ (s.m.rightAT (g ⊗ₐ h)).app U' := by
    change _ = s.m.map f (aid _) ≫ₐ s.m.map (aid _) _
    simp [← s.m.map_seq]
  have k' := congrArg (fun b => AT.app b U') k
  simp only [AT.seq_app, AI.hom_app] at k'
  rw [e, Mor.seq_assoc, k', ← Mor.seq_assoc, (a Y Z).natural, Mor.seq_assoc, ← e']

end Start

private theorem coherent (d : F.SubquotDense) (S : ActionA D C)
    (m : (ActionA.regular C).ModData S F) (ex : ∀ Y, (S.right Y).Exact) :
    S.Coherent := by
  refine ActionA.coherent_of_ext_class AF.Exact ex (fun _ _ h k => h.seq k) ?_
  intro _ _ h k a b e U
  have : a = b := d.at_ext h k (fun X =>
    e _ (((ActionA.regular_coherent C).on X).map m.promote))
  rw [this]

public theorem action [HasDenseExtensions.{u}] : ActionRealization.{u} := by
  constructor
  intro C D _ _ F d T
  obtain ⟨s⟩ := begin_action (T := T) d
  choose a ha using s.lift_seed d
  obtain ⟨b, hb⟩ := s.unit d
  let S : ActionA D C := {
    toBiAF := s.m
    assoc U Y Z := (a Y Z).app U
    assoc_nat := s.lift_nat d a ha
    unit := b.app
    unit_nat := b.natural }
  let m : (ActionA.regular C).ModData S F := {
    move := s.r
    natural := s.nat
    unit := hb
    assoc := fun X Y Z => by
      change _ = ((a Y Z).app (F X)).hom ≫ₐ (s.r X _).hom
      rw [ha]
      exact (s.seed_spec X Y Z).symm }
  exact ⟨S, m, coherent d S m s.ex, s.ex, fun Y {_} p => (s.sub Y p).symm⟩

end
end OAI.CategoryTheory.Langlands.DenseBuild
