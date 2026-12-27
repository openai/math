module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Spring.Grove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Refine.Refine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import Mathlib.RingTheory.Etale.Locus
import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.Localization.Cardinality


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Moon.Spring

open Land BSD.Common
open Filter hiding comap

/-- Generic separability input; stable under passing to étale subalgebras of K. -/
def ClearField (R K : Type) [CommRing R] [Field K] [Algebra R K] : Prop :=
  ∀ {B : Type} [Field B] [Algebra R B], (B →ₐ[R] K) → Algebra.FormallyEtale R B

section

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

lemma of_separable (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
    [Algebra F K] [IsScalarTower R F K] [Algebra.IsSeparable F K] : ClearField R K := by
  intro B _ _ i
  have inj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective R F)
  have hb : Function.Injective (algebraMap R B) := fun _ _ e =>
    inj (by rw [← i.commutes, ← i.commutes, e])
  let := (IsFractionRing.lift hb (K := F)).toAlgebra
  have : IsScalarTower R F B := .of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hb x).symm
  have he : i.toRingHom.comp (algebraMap F B) = algebraMap F K :=
    IsFractionRing.ringHom_ext (A := R) fun x => by
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact i.commutes x
  have := Algebra.IsSeparable.of_algHom F K (E := B) ⟨i.toRingHom, RingHom.congr_fun he⟩
  have := Algebra.FormallyEtale.of_isSeparable F B
  have : Algebra.FormallyEtale R F := .of_isLocalization (nonZeroDivisors R)
  exact .comp R F B

lemma ClearField.of_etale (h : ClearField R K) (A : Subalgebra R K) [Algebra.Etale R A] :
    ClearField A K := by
  intro B _ _ i
  let := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  have := h (i.restrictScalars R)
  exact Algebra.FormallyEtale.of_restrictScalars (R := R)

open RingNet

lemma ClearField.frequent [IsNoetherianRing R] (h : ClearField R K) :
    ∃ᶠ i : FinStage R K in atTop, Algebra.Etale R i.subalg := by
  rw [frequently_atTop]
  rintro ⟨A, hA⟩
  let p : Ideal A := ⊥
  have : Algebra.IsEtaleAt R p := by
    let B := Localization.AtPrime p
    have : IsFractionRing A B := by
      rw [IsFractionRing, ← Ideal.primeCompl_bot]; infer_instance
    let : Field B := IsFractionRing.toField A
    exact h (IsFractionRing.liftAlgHom (g := A.val) Subtype.val_injective)
  have : Algebra.FinitePresentation R A :=
    Algebra.FinitePresentation.of_finiteType.mp (A.fg_iff_finiteType.mp hA)
  obtain ⟨f, hf, he⟩ := Algebra.exists_etale_of_isEtaleAt (R := R) p
  let i : Localization.Away f →ₐ[R] K := IsLocalization.liftAlgHom (M := Submonoid.powers f)
    (f := A.val) (by
      rintro ⟨_, n, rfl⟩
      simpa using (isUnit_iff_ne_zero.mpr (show A.val f ≠ 0 from fun e => hf (Subtype.ext e))).pow n)
  have hi (x : A) : i (algebraMap _ _ x) = x := by
    dsimp only [i]
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rfl
  have inj : Function.Injective i :=
    (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers f) i.toRingHom).mpr
      fun x y => ⟨fun e => congrArg i e, fun e =>
        congrArg _ (Subtype.ext ((hi x).symm.trans (e.trans (hi y))))⟩
  have := Algebra.Etale.of_equiv (AlgEquiv.ofInjective i inj)
  refine ⟨⟨i.range, i.range.fg_iff_finiteType.mpr inferInstance⟩, ?_, this⟩
  exact fun _ hx => ⟨_, hi ⟨_, hx⟩⟩

open PrimeSpectrum Topology in
/-- Clearing: membership in D stabilizes, uniformly on the spectra. -/
lemma eventually_clump {D : Set (PrimeSpectrum R)} (h : IsConstructible D) :
    ∀ᶠ i : FinStage R K in atTop, ∀ x,
      comap (algebraMap R i.subalg) x ∈ D ↔ comap (algebraMap R K) ⟨⊥, inferInstance⟩ ∈ D := by
  induction h using IsConstructible.empty_union_induction with
  | union _ _ _ _ a b =>
      filter_upwards [a, b] with i a b x
      exact or_congr (a x) (b x)
  | compl _ _ a =>
      filter_upwards [a] with i a x
      exact not_congr (a x)
  | open_retrocompact D hopen _ =>
      by_cases hin : comap (algebraMap R K) ⟨⊥, inferInstance⟩ ∈ D
      · obtain ⟨_, ⟨f, rfl⟩, hf, sub⟩ :=
          isTopologicalBasis_basic_opens.exists_subset_of_mem_open hin hopen
        have hf : algebraMap R K f ≠ 0 := hf
        filter_upwards [(finStageNet R K).eventually_subset_range
          (Set.finite_singleton ((algebraMap R K f)⁻¹))] with i hi x
        obtain ⟨y, hy⟩ := hi (Set.mem_singleton _)
        have : IsUnit (algebraMap R i.subalg f) :=
          IsUnit.of_mul_eq_one y (Subtype.ext ((congrArg (algebraMap R K f * ·) hy).trans
            (mul_inv_cancel₀ hf)))
        exact iff_of_true (sub (fun e => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ e this))) hin
      · filter_upwards with i x
        refine iff_of_false (fun hx => ?_) hin
        obtain ⟨_, ⟨f, rfl⟩, hf, sub⟩ :=
          isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hopen
        have hf : algebraMap R i.subalg f ∉ x.asIdeal := hf
        have : algebraMap R K f ≠ 0 := fun e =>
          hf (by rw [show algebraMap R i.subalg f = 0 from Subtype.ext e]; exact Ideal.zero_mem _)
        exact hin (sub this)

end

variable (K : Type) [Field K] [Countable K]

inductive Frame : {S : Land} → (spec K ⟶ S) → Prop where
  | basic {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R] [Algebra R K]
      (h : ClearField R K) : Frame (specMap (algebraMap R K))

open RingNet

variable {K}

/-- Get a refinement of a stage, étale and satisfying a desired condition, given that
the condition holds for late terms in the net of finite type subalgebras. -/
lemma Frame.exists_step {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R] [Algebra R K]
    (h : ClearField R K)
    (P : ∀ (A : Scheme.{0}), ((spec K).scm ⟶ A) → (A ⟶ (spec R).scm) → Prop)
    (hp : ∀ᶠ i : FinStage R K in atTop,
      P (Spec (.of i.subalg)) (spMap (algebraMap i.subalg K)) (spMap (algebraMap R i.subalg))) :
    ∃ (S : Land) (q : spec K ⟶ S) (e : S ⟶ spec R),
      Frame K q ∧ Et e ∧ q ≫ e = specMap (algebraMap R K) ∧ P S.scm q.scm e.scm := by
  obtain ⟨i, _, hi⟩ := (h.frequent.and_eventually hp).exists
  have := Algebra.FiniteType.isNoetherianRing R i.subalg
  refine ⟨_, _, specMap (algebraMap R i.subalg),
    .basic (h.of_etale i.subalg), ?_, (specMap_comp ..).symm, ?_⟩
  · unfold Et
    rw [specMap_scm]
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  · rw [specMap_scm, specMap_scm]
    exact hi

open BSDSpec.Moon.Refine

lemma of_success {P S S' X Y W : Land}
    {f : X ⟶ S} {i : Y ⟶ X} {g : Y ⟶ P} {w : W ⟶ Y} {q : P ⟶ S'} {e : S' ⟶ S}
    (hf : Ft f)
    (h : Success @Etale ⊤ f.scm i.scm g.scm w.scm e.scm q.scm) :
    ∃ (X' W' : Land) (j : Y ⟶ X') (a : X' ⟶ X) (k : X' ⟶ S')
      (u : W ⟶ W') (w' : W' ⟶ X'),
      PB j g k q ∧ PB a k f e ∧ j ≫ a = i ∧ PB u w w' j ∧ Et w' := by
  obtain ⟨X', W', j, a, k, u, w', h₁, h₂, he, h₃, hw, -, _, _, _⟩ := h
  have : LocallyOfFiniteType k := MorphismProperty.of_isPullback h₂ hf
  have : QuasiCompact k := MorphismProperty.of_isPullback h₂ inferInstance
  refine ⟨S'.over k, S'.over (w' ≫ k), arrow j, arrow a, arrow k, arrow u, arrow w',
    .of_scm ?_, .of_scm ?_, arrow_ext ?_, .of_scm ?_, ?_⟩
  · rw [arrow_scm, arrow_scm]; exact h₁
  · rw [arrow_scm, arrow_scm]; exact h₂
  · rw [comp_scm, arrow_scm, arrow_scm]; exact he
  · rw [arrow_scm, arrow_scm, arrow_scm]; exact h₃
  · unfold Et; rw [arrow_scm]; exact hw

lemma spreadable_top : Spreadable ⊤ :=
  ⟨fun _ _ _ _ _ _ _ => Eventually.of_forall fun _ => trivial⟩

variable (K)

/-- The generic-point grove. -/
def generic : Grove (spec K) where
  State _ := PUnit
  Stage _ := Frame K
  Step _ _ := Et
  étale h := h
  step_id _ := Et.id _
  step_comp h h' := h'.comp h
  clearing := by
    intro S _ p hp
    obtain @⟨R, _, _, _, _, h⟩ := hp
    intro D hd avoid
    obtain ⟨_, _, _, done⟩ := Frame.exists_step h (fun _ _ e => ∀ x, e x ∉ D)
      ((eventually_clump (K := K) hd).mono (by
        intro i h x hx
        rw [specMap_scm] at avoid
        exact avoid _ ((h x).mp hx)))
    exact ⟨_, .unit, _, _, done⟩
  charts := by
    intro S _ p hp
    obtain @⟨R, _, _, _, _, h⟩ := hp
    intro X Y W i g f w hf pb hw
    have hpb := pb.scm
    rw [specMap_scm] at hpb
    have := hf.bc pb
    obtain ⟨_, q, e, h₁, h₂, h₃, hs⟩ := Frame.exists_step h
      (fun _ q e => Success @Etale ⊤ f.scm i.scm g.scm w.scm e q)
      (eventually_success spreadable_etale spreadable_top (finStageBase R K) hpb
        (fp _) (fp _) hw trivial)
    exact ⟨_, .unit, q, e, h₁, h₂, h₃, of_success hf hs⟩

lemma pure_leg (L : Type) [Field L] [Countable L] [Algebra K L]
    [IsPurelyInseparable K L] :
    IntMap (specMap (algebraMap K L)) ∧ Function.Bijective (specMap (algebraMap K L)) := by
  constructor
  · unfold IntMap
    rw [specMap_scm]
    exact IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  constructor
  · rintro ⟨c, x⟩ ⟨d, y⟩ he
    obtain rfl : c = d := congrArg Pt.color he
    let v := specMap (algebraMap K L)
    change Pt.mk c (x ≫ v) = Pt.mk c (y ≫ v) at he
    have h := congrArg Arrow.ring (show x ≫ v = y ≫ v by injection he)
    rw [comp_ring, comp_ring, specMap_ring] at h
    let := (x.ring.comp (algebraMap K L)).toAlgebra
    exact congrArg (Pt.mk c) (ext_ring (congrArg AlgHom.toRingHom
      (Subsingleton.elim (⟨x.ring, fun _ => rfl⟩ : L →ₐ[K] Ω c)
        ⟨y.ring, RingHom.congr_fun h.symm⟩)))
  · rintro ⟨c, x⟩
    let := x.ring.toAlgebra
    let i : L →ₐ[K] Ω c := IsAlgClosed.lift
    refine ⟨⟨c, specMap i.toRingHom⟩, congrArg (Pt.mk c) (ext_ring ?_)⟩
    rw [comp_ring, specMap_ring, specMap_ring]
    exact RingHom.ext i.commutes

lemma affine_chart (S : Land) [AlgebraicGeometry.IsIntegral S.scm] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (_ : Countable R) (_ : IsDomain R)
      (e : spec R ⟶ S), Op e ∧ IsDominant e.scm := by
  obtain ⟨x⟩ : Nonempty S.scm := inferInstance
  obtain ⟨U, hx, hu, _⟩ := S.modest x
  have : IsNoetherianRing Γ(S.scm, U) :=
    IsLocallyNoetherian.component_noetherian (X := S.scm) ⟨U, hu⟩
  have : Nonempty U := ⟨x, hx⟩
  have : IsDomain Γ(S.scm, U) := by infer_instance
  refine ⟨Γ(S.scm, U), _, inferInstance, inferInstance, this, arrow hu.fromSpec, ?_⟩
  rw [Op, arrow_scm]
  refine ⟨inferInstance, ⟨?_⟩⟩
  erw [DenseRange, hu.range_fromSpec]
  exact U.isOpen.dense ⟨x, hx⟩

/-- Factor a geometric generic point via purely inseparable, stage, open immersion. -/
public lemma generic_factor (S : Land) [AlgebraicGeometry.IsIntegral S.scm] :
    ∃ (L : Type) (_ : Field L) (_ : Countable L) (_ : IsAlgClosed L)
      (P T : Land) (v : spec L ⟶ P) (q : P ⟶ T) (e : T ⟶ S)
      (G : Grove P) (t : G.State T), IntMap v ∧ Function.Bijective v ∧ G.Stage t q ∧ Et e ∧
        IsDominant (v ≫ q ≫ e).scm := by
  obtain ⟨R, _, _, _, _, e, he, _⟩ := affine_chart S
  let F := FractionRing R
  let L := AlgebraicClosure F
  let E := separableClosure F L
  have : Countable F := by
    rw [← Cardinal.mk_le_aleph0_iff, FractionRing.cardinalMk]
    exact Cardinal.mk_le_aleph0
  have : Countable L := Set.countable_univ_iff.mp
    ((Algebraic.countable F L).mono fun _ _ => Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨hv, bij⟩ := pure_leg E L
  refine ⟨L, _, inferInstance, inferInstance, _, _, _, specMap (algebraMap R E), e,
    generic E, PUnit.unit, hv, bij, Frame.basic (of_separable F), he.et, ?_⟩
  rw [← Category.assoc, ← specMap_comp, comp_scm, specMap_scm]
  have : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective R F)
  have : IsDominant (Spec.map (CommRingCat.ofHom
      ((algebraMap E L).comp (algebraMap R E)))) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr ?_⟩
    exact ((RingHom.injective_iff_ker_eq_bot ((algebraMap E L).comp (algebraMap R E))).mp
      ((algebraMap E L).injective.comp this)).trans_le bot_le
  infer_instance

end BSD.Moon.Spring

end OAI.NumberTheory.BirchSwinnertonDyer
