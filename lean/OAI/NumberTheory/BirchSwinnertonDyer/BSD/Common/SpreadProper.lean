module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UltraPoints
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Spreading out properness by ultraproducts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open Filter

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
variable {D : RingNet I S} {a : R →+* S} {X Y : Sch R}
variable {P Q : MorphismProperty Scheme.{0}}

/-- A morphism property that can be spread out along directed limits of rings. -/
structure Spreadable (P : MorphismProperty Scheme.{0}) : Prop where
  holds : ∀ {R S I : Type} [CommRing R] [CommRing S] [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {D : RingNet I S} {a : R →+* S} (b : D.Base a)
    {X Y : Sch R}, X.FP → Y.FP → ∀ (u : X ⟶ Y), P (u.bc a).scheme.left →
      ∀ᶠ i in atTop, P (u.bc (b.of i)).scheme.left

namespace Spreadable

lemma inf (h : Spreadable P) (k : Spreadable Q) : Spreadable (P ⊓ Q) :=
  ⟨fun b _ _ hX hY u hu => (h.holds b hX hY u hu.1).and (k.holds b hX hY u hu.2)⟩

end Spreadable

lemma Sch.FP.map_fp (hX : X.FP) (hY : Y.FP) (u : X ⟶ Y) :
    LocallyOfFinitePresentation u.scheme.left ∧ QuasiCompact u.scheme.left ∧
      QuasiSeparated u.scheme.left := by
  have hl := hX.lfp
  have hq := hX.qc
  have hs := hX.qs
  rw [← Over.w u.scheme] at hl hq hs
  rcases hY with ⟨⟩
  refine ⟨⟨?_⟩, QuasiCompact.of_comp _ Y.scheme.hom, QuasiSeparated.of_comp _ Y.scheme.hom⟩
  intro V hV W hW e
  apply RingHom.FinitePresentation.of_comp_finiteType
    (Y.scheme.hom.appLE ⊤ V (by simp)).hom
  · rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.finitePresentation_appLE _ (isAffineOpen_top _) hW _
  · exact Y.scheme.hom.finiteType_appLE (isAffineOpen_top _) hV _

namespace Spreadable


lemma congr (h : Spreadable P)
    (e : ∀ {V W : Scheme} (f : V ⟶ W), [LocallyOfFinitePresentation f] →
      [QuasiCompact f] → [QuasiSeparated f] → (P f ↔ Q f)) :
    Spreadable Q where
  holds := by
    intro _ _ _ _ _ _ _ _ _ a b _ _ hX hY u hu
    have hp := h.holds b hX hY u (by
      obtain ⟨_,_,_⟩ := (hX.bc _).map_fp (hY.bc _) (u.bc a)
      exact (e _).mpr hu)
    exact hp.mono (fun i hi => by
      obtain ⟨_,_,_⟩ := (hX.bc _).map_fp (hY.bc _) (u.bc (b.of i))
      exact (e _).mp hi)

open Sch

lemma trivial_iff [P.RespectsIso] (u : X ⟶ trivial R) :
    P X.scheme.hom ↔ P u.scheme.left := by
  have : IsIso (trivial R).scheme.hom :=
    (prop_model_iff (X := trivial R) (MorphismProperty.isomorphisms _) (trivialModel R) _).mp
      (inferInstanceAs (IsIso (𝟙 (Spec (.of R)))))
  rw [← Over.w u.scheme, P.cancel_right_of_respectsIso]

lemma obj (h : Spreadable P) [P.RespectsIso]
    (b : D.Base a) (hX : X.FP) (hp : P (X.bc a).scheme.hom) :
    ∀ᶠ i in atTop, P (X.bc (b.of i)).scheme.hom := by
  let u : X ⟶ trivial R := ⟨fun _ _ => PUnit.unit, by intros; rfl⟩
  exact (h.holds b hX (fp_trivial R) u ((trivial_iff (u.bc a)).mp hp)).mono
    (fun i => (trivial_iff (u.bc (b.of i))).mpr)

end Spreadable


namespace LiftTest

open Sch

variable (L : LiftTest)

def existence : MorphismProperty Scheme.{0} :=
  fun _ _ f => ∀ (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (g : A →+* B), L.good g → ∀ {x y} (sq : CommSq x (spMap g) f y), sq.HasLift

def uniqueness : MorphismProperty Scheme.{0} :=
  fun _ _ f => ∀ (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (g : A →+* B), L.good g → ∀ {x y} (sq : CommSq x (spMap g) f y), Subsingleton sq.LiftStruct

lemma existence_iff (u : X ⟶ Y) :
    L.existence u.scheme.left ↔ L.Lift u := by
  constructor
  · intro h A B _ _ _ _ f hf a y x w
    have sq : CommSq (X.probe x) (spMap f) u.scheme.left (Y.probe y) :=
      ⟨by rw [← probe_app, w, probe_map]⟩
    obtain ⟨l,hl₁,hl₂⟩ := (h _ _ f hf sq).exists_lift
    obtain ⟨z,rfl⟩ := exists_probe_of_over (f := a) l
      (by rw [← Over.w u.scheme, ← Category.assoc, hl₂, probe_over])
    exact ⟨z, Y.probe_injective (by rw [probe_app, hl₂]),
      X.probe_injective (by rw [probe_map, hl₁])⟩

  · intro h A B _ _ _ _ f hf x y sq
    obtain ⟨a,y,rfl⟩ := exists_probe y
    obtain ⟨x,rfl⟩ := exists_probe_of_over (f := f.comp a) x (by
      rw [← Over.w u.scheme, ← Category.assoc, sq.w, Category.assoc, probe_over, spMap_comp])
    obtain ⟨z,rfl,rfl⟩ := h _ _ f hf a y x
      (Y.probe_injective (by rw [probe_app, probe_map, sq.w]))
    exact ⟨⟨⟨X.probe z, (probe_map _ _ _).symm, (probe_app _ _).symm⟩⟩⟩

lemma uniqueness_iff (u : X ⟶ Y) :
    L.uniqueness u.scheme.left ↔ L.Unique u := by
  constructor
  · intro h A B _ _ _ _ f hf a x y h₁ h₂
    have sq : CommSq (X.probe (X.map f rfl x)) (spMap f) u.scheme.left (Y.probe (u.app a x)) :=
      ⟨by rw [probe_map, probe_app, Category.assoc]⟩
    apply X.probe_injective
    exact congrArg CommSq.LiftStruct.l ((h _ _ f hf sq).allEq
      ⟨X.probe x, (probe_map _ _ _).symm, (probe_app _ _).symm⟩
      ⟨X.probe y, by rw [h₂, probe_map], by rw [h₁, probe_app]⟩)
  · intro h A B _ _ _ _ f hf x y sq
    obtain ⟨a,y,rfl⟩ := exists_probe y
    constructor
    rintro ⟨l,h₁,h₂⟩ ⟨l',h₁',h₂'⟩

    obtain ⟨l,rfl⟩ := exists_probe_of_over (f := a) l
      (by rw [← Over.w u.scheme, ← Category.assoc, h₂, probe_over])
    obtain ⟨l',rfl⟩ := exists_probe_of_over (f := a) l'
      (by rw [← Over.w u.scheme, ← Category.assoc, h₂', probe_over])
    obtain rfl := h _ _ f hf a l l'
      (Y.probe_injective (by rw [probe_app, probe_app, h₂, h₂']))
      (X.probe_injective (by rw [probe_map, probe_map, h₁, h₁']))
    rfl

variable {L}

lemma Stable.existence (h : L.Stable) : Spreadable L.existence where
  holds b _ _ hX hY u hu :=
    (b.eventually_lift hX hY u h ((L.existence_iff _).mp hu)).mono
      (fun _ => (L.existence_iff _).mpr)

lemma Stable.uniqueness (h : L.Stable) : Spreadable L.uniqueness where
  holds b _ _ hX hY u hu :=
    (b.eventually_unique hX hY u h ((L.uniqueness_iff _).mp hu)).mono
      (fun _ => (L.uniqueness_iff _).mpr)


structure ValPair (f : R →+* S) : Prop where
  isField : IsField S
  inj : Function.Injective f
  or_inv : ∀ x : S, ∃ y, f y = x ∨ x * f y = 1

def valuative : LiftTest := ⟨ValPair⟩

lemma valuative_stable : valuative.Stable := by
  intro I l A B _ _ _ _ f hf
  change ∀ i, ValPair (f i) at hf
  refine ⟨Ultra.field l (fun i => (hf i).isField), Ultra.map_injective _ _ (fun i => (hf i).inj),
    ?_⟩
  intro x
  obtain ⟨x,rfl⟩ := Ultra.mk_surj x
  choose y hy using fun i => (hf i).or_inv (x i)
  refine ⟨Ultra.mk l A y, ?_⟩
  rw [Ultra.map_mk, Ultra.mk_eq, ← map_mul, ← map_one (Ultra.mk l B), Ultra.mk_eq,
    ← Ultrafilter.eventually_or]
  exact Eventually.of_forall hy

lemma valPair_algebraMap [IsDomain R] [ValuationRing R] (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K] : ValPair (algebraMap R K) where
  isField := Field.toIsField _
  inj := IsFractionRing.injective _ _
  or_inv x := by
    by_cases hx : x = 0
    · exact ⟨0,.inl (by simp [hx])⟩
    rcases ValuationRing.isInteger_or_isInteger R x with ⟨y,h⟩|⟨y,h⟩
    · exact ⟨y,.inl h⟩
    · exact ⟨y,.inr (by rw [h, mul_inv_cancel₀ hx])⟩


lemma ValPair.reduce {f : R →+* S} (h : ValPair f)
    (M : ∀ {K : Type} [CommRing K], (R →+* K) → Prop)
    (H : ∀ [IsDomain R] [ValuationRing R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K],
      M (algebraMap R K)) :
    M f := by
  let := h.isField.toField
  let := f.toAlgebra
  have o (x : S) : ∃ y, x = algebraMap R S y ∨ x⁻¹ = algebraMap R S y := by
    obtain ⟨y,hy⟩ := h.or_inv x
    exact ⟨y,hy.imp Eq.symm inv_eq_of_mul_eq_one_right⟩
  have : IsDomain R := Function.Injective.isDomain f h.inj
  have := isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective o h.inj
  have : ValuationRing R := (ValuationRing.iff_isInteger_or_isInteger R S).mpr (fun x => by
    obtain ⟨y,hy⟩ := o x
    exact hy.imp (fun e => ⟨_,e.symm⟩) (fun e => ⟨_,e.symm⟩))
  exact H S

lemma valuative_existence :
    valuative.existence = ValuativeCriterion.Existence := by
  ext V W f
  constructor
  · exact fun h s => h s.R s.K _ (valPair_algebraMap _) s.commSq
  intro h A B _ _ _ _ g hg
  apply ValPair.reduce hg (M := fun g => ∀ {x y} (sq : CommSq x (spMap g) f y), sq.HasLift)
  intro _ _ K _ _ _ x y sq
  exact h ⟨A,K,x,y,sq⟩

lemma valuative_uniqueness :
    valuative.uniqueness = ValuativeCriterion.Uniqueness := by
  ext V W f
  constructor
  · exact fun h s => h s.R s.K _ (valPair_algebraMap _) s.commSq
  intro h A B _ _ _ _ g hg
  apply ValPair.reduce hg
    (M := fun g => ∀ {x y} (sq : CommSq x (spMap g) f y), Subsingleton sq.LiftStruct)
  intro _ _ K _ _ _ x y sq
  exact h ⟨A,K,x,y,sq⟩

end LiftTest

open LiftTest

lemma spreadable_isSeparated : Spreadable @IsSeparated := by
  apply valuative_stable.uniqueness.congr
  rw [valuative_uniqueness, IsSeparated.eq_valuativeCriterion]
  intros
  exact ⟨fun h => ⟨h,inferInstance⟩, fun h => h.1⟩

lemma spreadable_universallyClosed : Spreadable @UniversallyClosed := by
  apply valuative_stable.existence.congr
  rw [valuative_existence, UniversallyClosed.eq_valuativeCriterion]
  intros
  exact ⟨fun h => ⟨h,inferInstance⟩, fun h => h.1⟩

lemma spreadable_isProper : Spreadable @IsProper := by
  apply (spreadable_isSeparated.inf spreadable_universallyClosed).congr
  intro _ _ _ _ _ _
  constructor
  · rintro ⟨_,_⟩; constructor
  · intro _; exact ⟨inferInstance,inferInstance⟩

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
