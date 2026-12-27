module
import Mathlib.RingTheory.Unramified.LocalStructure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PB
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
A little calculus of morphism properties for lands. Abbreviations to
facilitate composing proofs, retaining use of Mathlib instances.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

open Land

variable {P X Y Z : Land}

abbrev Ft (f : X ⟶ Y) := LocallyOfFiniteType f.scm
abbrev Op (f : X ⟶ Y) := IsOpenImmersion f.scm
abbrev Cl (f : X ⟶ Y) := IsClosedImmersion f.scm
abbrev Imm (f : X ⟶ Y) := IsImmersion f.scm
abbrev SM (f : X ⟶ Y) := Smooth f.scm
abbrev FinMap (f : X ⟶ Y) := IsFinite f.scm
abbrev Proper (f : X ⟶ Y) := IsProper f.scm
abbrev SepMap (f : X ⟶ Y) := IsSeparated f.scm
abbrev LQF (f : X ⟶ Y) := LocallyQuasiFinite f.scm
abbrev IntMap (f : X ⟶ Y) := IsIntegralHom f.scm

variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} {c : Z ⟶ Y}

private lemma compose (Q : MorphismProperty Scheme) [Q.IsStableUnderComposition]
    (hf : Q f.scm) (hc : Q c.scm) : Q (f ≫ c).scm := by
  rw [comp_scm]
  exact Q.comp_mem _ _ hf hc

private lemma baseChange (Q : MorphismProperty Scheme) [Q.IsStableUnderBaseChange]
    (hf : Q f.scm) (hp : PB a b f g) : Q b.scm :=
  MorphismProperty.of_isPullback hp.scm hf

theorem Ft.of_iso (f : X ⟶ Y) [IsIso f] : Ft f := by unfold Ft; infer_instance
theorem Ft.id (X : Land) : Ft (𝟙 X) := of_iso _
theorem Ft.comp (h : Ft f) (k : Ft c) : Ft (f ≫ c) :=
  compose @LocallyOfFiniteType h k
theorem Ft.bc (h : Ft f) (hp : PB a b f g) : Ft b :=
  baseChange @LocallyOfFiniteType h hp

theorem Et.of_iso (f : X ⟶ Y) [IsIso f] : Et f := by unfold Et; infer_instance
theorem Et.bc (h : Et f) (hp : PB a b f g) : Et b :=
  baseChange @Etale h hp
theorem Et.ft (h : Et f) : Ft f := by unfold Ft; infer_instance
theorem Et.sm (h : Et f) : SM f := by unfold SM; infer_instance
theorem Et.lqf (h : Et f) : LQF f := by
  constructor
  intro U hU V hV e
  let := (f.scm.appLE U V e).hom.toAlgebra
  have : Algebra.Etale Γ(_,U) Γ(_,V) := Etale.etale_appLE f.scm hU hV e
  exact inferInstanceAs (Algebra.QuasiFinite Γ(_,U) Γ(_,V))

theorem Op.of_iso (f : X ⟶ Y) [IsIso f] : Op f := by unfold Op; infer_instance
theorem Op.id (X : Land) : Op (𝟙 X) := of_iso _
theorem Op.comp (h : Op f) (k : Op c) : Op (f ≫ c) :=
  compose @IsOpenImmersion h k
theorem Op.bc (h : Op f) (hp : PB a b f g) : Op b :=
  baseChange @IsOpenImmersion h hp
theorem Op.et (h : Op f) : Et f := by unfold Et; infer_instance
theorem Op.sepMap (h : Op f) : SepMap f := by unfold SepMap; infer_instance
theorem Op.imm (h : Op f) : Imm f := by unfold Imm; infer_instance
theorem Op.ft (h : Op f) : Ft f := by unfold Ft; infer_instance
theorem Op.lqf (h : Op f) : LQF f := by unfold LQF; infer_instance

theorem Cl.of_iso (f : X ⟶ Y) [IsIso f] : Cl f := by unfold Cl; infer_instance
theorem Cl.id (X : Land) : Cl (𝟙 X) := of_iso _
theorem Cl.comp (h : Cl f) (k : Cl c) : Cl (f ≫ c) :=
  compose @IsClosedImmersion h k
theorem Cl.bc (h : Cl f) (hp : PB a b f g) : Cl b :=
  baseChange @IsClosedImmersion h hp
theorem Cl.finMap (h : Cl f) : FinMap f := by unfold FinMap; infer_instance
theorem Cl.proper (h : Cl f) : Proper f := by unfold Proper; infer_instance
theorem Cl.ft (h : Cl f) : Ft f := by unfold Ft; infer_instance
theorem Cl.sepMap (h : Cl f) : SepMap f := by unfold SepMap; infer_instance
theorem Cl.imm (h : Cl f) : Imm f := by unfold Imm; infer_instance
theorem Cl.lqf (h : Cl f) : LQF f := by unfold LQF; infer_instance

theorem Imm.of_iso (f : X ⟶ Y) [IsIso f] : Imm f := by unfold Imm; infer_instance
theorem Imm.id (X : Land) : Imm (𝟙 X) := of_iso _
theorem Imm.comp (h : Imm f) (k : Imm c) : Imm (f ≫ c) :=
  compose @IsImmersion h k
theorem Imm.bc (h : Imm f) (hp : PB a b f g) : Imm b :=
  baseChange @IsImmersion h hp
theorem Imm.ft (h : Imm f) : Ft f := by unfold Ft; infer_instance
theorem Imm.sepMap (h : Imm f) : SepMap f := by unfold SepMap; infer_instance
theorem Imm.lqf (h : Imm f) : LQF f := by unfold LQF; infer_instance

theorem SM.of_iso (f : X ⟶ Y) [IsIso f] : SM f := by unfold SM; infer_instance
theorem SM.id (X : Land) : SM (𝟙 X) := of_iso _
theorem SM.comp (h : SM f) (k : SM c) : SM (f ≫ c) :=
  compose @Smooth h k
theorem SM.bc (h : SM f) (hp : PB a b f g) : SM b :=
  baseChange @Smooth h hp
theorem SM.ft (h : SM f) : Ft f := by unfold Ft; infer_instance

theorem FinMap.of_iso (f : X ⟶ Y) [IsIso f] : FinMap f := by unfold FinMap; infer_instance
theorem FinMap.id (X : Land) : FinMap (𝟙 X) := of_iso _
theorem FinMap.comp (h : FinMap f) (k : FinMap c) : FinMap (f ≫ c) :=
  compose @IsFinite h k
theorem FinMap.bc (h : FinMap f) (hp : PB a b f g) : FinMap b :=
  baseChange @IsFinite h hp
theorem FinMap.proper (h : FinMap f) : Proper f := by unfold Proper; infer_instance
theorem FinMap.intMap (h : FinMap f) : IntMap f := by unfold IntMap; infer_instance
theorem FinMap.ft (h : FinMap f) : Ft f := by unfold Ft; infer_instance
theorem FinMap.sepMap (h : FinMap f) : SepMap f := by unfold SepMap; infer_instance
theorem FinMap.lqf (h : FinMap f) : LQF f := by unfold LQF; infer_instance

theorem Proper.of_iso (f : X ⟶ Y) [IsIso f] : Proper f := by unfold Proper; infer_instance
theorem Proper.id (X : Land) : Proper (𝟙 X) := of_iso _
theorem Proper.comp (h : Proper f) (k : Proper c) : Proper (f ≫ c) :=
  compose @IsProper h k
theorem Proper.bc (h : Proper f) (hp : PB a b f g) : Proper b :=
  baseChange @IsProper h hp
theorem Proper.ft (h : Proper f) : Ft f := by unfold Ft; infer_instance
theorem Proper.sepMap (h : Proper f) : SepMap f := by unfold SepMap; infer_instance

theorem SepMap.of_iso (f : X ⟶ Y) [IsIso f] : SepMap f := by unfold SepMap; infer_instance
theorem SepMap.id (X : Land) : SepMap (𝟙 X) := of_iso _
theorem SepMap.comp (h : SepMap f) (k : SepMap c) : SepMap (f ≫ c) :=
  compose @IsSeparated h k
theorem SepMap.bc (h : SepMap f) (hp : PB a b f g) : SepMap b :=
  baseChange @IsSeparated h hp

theorem LQF.of_iso (f : X ⟶ Y) [IsIso f] : LQF f := by unfold LQF; infer_instance
theorem LQF.id (X : Land) : LQF (𝟙 X) := of_iso _
theorem LQF.comp (h : LQF f) (k : LQF c) : LQF (f ≫ c) :=
  compose @LocallyQuasiFinite h k
theorem LQF.bc (h : LQF f) (hp : PB a b f g) : LQF b :=
  baseChange @LocallyQuasiFinite h hp

theorem IntMap.of_iso (f : X ⟶ Y) [IsIso f] : IntMap f := by unfold IntMap; infer_instance
theorem IntMap.id (X : Land) : IntMap (𝟙 X) := of_iso _
theorem IntMap.comp (h : IntMap f) (k : IntMap c) : IntMap (f ≫ c) :=
  compose @IsIntegralHom h k
theorem IntMap.bc (h : IntMap f) (hp : PB a b f g) : IntMap b :=
  baseChange @IsIntegralHom h hp
theorem IntMap.sepMap (h : IntMap f) : SepMap f := by unfold SepMap; infer_instance

theorem Ft.of_comp (h : Ft (f ≫ c)) : Ft f := by
  unfold Ft at h
  rw [comp_scm] at h
  exact locallyOfFiniteType_of_comp _ c.scm

theorem Et.of_comp (h : Et (f ≫ c)) (hc : Et c) : Et f := by
  unfold Et at h
  rw [comp_scm] at h
  exact Etale.of_comp _ c.scm

theorem Op.of_comp (h : Op (f ≫ c)) (hc : Et c) : Op f := by
  have : MorphismProperty.HasOfPostcompProperty (C := Scheme.{0}) @IsOpenImmersion @Etale := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro X Y g hg
    change IsOpenImmersion (Limits.pullback.diagonal g)
    infer_instance
  exact MorphismProperty.of_postcomp (@IsOpenImmersion) (W' := @Etale) _ _ hc
    (by rw [← comp_scm]; exact h)

theorem SM.of_comp (h : SM (f ≫ c)) (hc : Et c) : SM f := by
  have : MorphismProperty.IsMultiplicative (C := Scheme.{0}) @Smooth :=
    { id_mem := fun _ => by infer_instance, comp_mem := by intros; infer_instance }
  have : MorphismProperty.HasOfPostcompProperty (C := Scheme.{0}) @Smooth @Etale := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro X Y g hg
    change Smooth (Limits.pullback.diagonal g)
    infer_instance
  exact MorphismProperty.of_postcomp (@Smooth) (W' := @Etale) _ _ hc
    (by rw [← comp_scm]; exact h)

theorem Cl.of_comp (h : Cl (f ≫ c)) (hc : SepMap c) : Cl f := by
  unfold Cl at h
  rw [comp_scm] at h
  exact IsClosedImmersion.of_comp _ c.scm

theorem FinMap.of_comp (h : FinMap (f ≫ c)) (hc : SepMap c) : FinMap f := by
  unfold FinMap at h
  rw [comp_scm] at h
  exact IsFinite.of_comp _ c.scm

theorem IntMap.of_comp (h : IntMap (f ≫ c)) (hc : SepMap c) : IntMap f := by
  unfold IntMap at h
  rw [comp_scm] at h
  exact IsIntegralHom.of_comp _ c.scm

theorem Proper.of_comp (h : Proper (f ≫ c)) (hc : SepMap c) : Proper f := by
  unfold Proper at h
  rw [comp_scm] at h
  exact IsProper.of_comp _ c.scm

theorem Imm.of_comp (h : Imm (f ≫ c)) : Imm f := by
  unfold Imm at h
  rw [comp_scm] at h
  exact IsImmersion.of_comp _ c.scm

theorem SepMap.of_comp (h : SepMap (f ≫ c)) : SepMap f := by
  unfold SepMap at h
  rw [comp_scm] at h
  exact IsSeparated.of_comp _ c.scm

theorem LQF.of_comp (h : LQF (f ≫ c)) : LQF f := by
  unfold LQF at h
  rw [comp_scm] at h
  exact LocallyQuasiFinite.of_comp _ c.scm

theorem Op.mono (h : Op f) : Mono f := mono_of_scm f

theorem Op.injective (h : Op f) : Function.Injective f :=
  have := h.mono
  injective_of_mono f

theorem Cl.mono (h : Cl f) : Mono f := mono_of_scm f

theorem Cl.injective (h : Cl f) : Function.Injective f :=
  have := h.mono
  injective_of_mono f

theorem Imm.mono (h : Imm f) : Mono f := mono_of_scm f

theorem Imm.injective (h : Imm f) : Function.Injective f :=
  have := h.mono
  injective_of_mono f

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
