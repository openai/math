module
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.SmoothStrict
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakPurity
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurveGeometry
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.FFPower
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Spread
import OAI.NumberTheory.Transcendence.Geo.Spread.Models
import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
import Mathlib.RingTheory.Jacobson.Ring

/-!
# H² of a curve is cyclic (prime constant coefficients)

Over an algebraic closure of a finite field, remove one point and use
purity and affine vanishing. Then spread.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


open Et OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization

variable {k : Type} [Field k] [IsAlgClosed k]
  {X : Scheme.{0}} {ℓ : ℕ} [Fact ℓ.Prime]

def CyclicSecond (X : Scheme.{0}) (ℓ : ℕ) : Prop :=
  ∃ f : ZMod ℓ →+ cohom (ZMod ℓ) X 2, Function.Surjective f


lemma cyclic_ff [AffineVanishing] [Purity]
    (hk : FF k) (s : X ⟶ Sp k)
    [SmoothOfRelativeDimension 1 s] [IsProper s] [ConnectedSpace X]
    (hℓ : (ℓ : k) ≠ 0) : CyclicSecond X ℓ := by
  have := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 s)).1
  have := s.isIntegral_of_smooth
  have : Nontrivial X := by
    by_contra! h
    exact zero_ne_one (Order.krullDim_eq_zero.symm.trans (CurveGeom.dim_one s))
  have := QuasiCompact.compactSpace_of_compactSpace s
  obtain ⟨x,hx⟩ := exists_ne (genericPoint X)
  have c := CurveGeom.closed (CurveGeom.dim_one s).le x hx
  let z := pointOfClosedPoint s x c
  have e : z ≫ s = 𝟙 _ := pointOfClosedPoint_comp ..
  have := isClosedImmersion_of_comp_eq_id s z e
  have : SmoothOfRelativeDimension 0 (z ≫ s) := by rw [e]; infer_instance
  let U : X.Opens := ⟨{x}ᶜ,c.isOpen_compl⟩
  obtain ⟨f⟩ := Purity.pure s 0 1 one_pos z U.ι (by
    rw [Set.range_eq_singleton (pointOfClosedPoint_apply s x c), U.range_ι]; rfl) hℓ 2
  have : IsAffine U := CurveGeom.affine s U ⟨_,Ne.symm hx⟩ ⟨x,fun h => h rfl⟩
  have : SmoothOfRelativeDimension 1 (U.ι ≫ s) :=
    inferInstanceAs (SmoothOfRelativeDimension (0+1) _)
  have v := AffineVanishing.van hk (U.ι ≫ s) 1 hℓ 1 (show (_ : ℤ) < 2 by decide)
  rw [pow_one] at v
  exact ⟨((Cx.fiber.π (pull (ZMod ℓ) U.ι)).H 2).comp
      (f.symm.toAddMonoidHom.comp (constClass _)),
    (Cx.surj_of_exact_zero ((Cx.fiber.les (pull (ZMod ℓ) U.ι)).mid 2) v).comp
      (f.symm.surjective.comp (bijective_constClass (Sp k) (ZMod ℓ)).2)⟩


lemma connected_iff (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] :
    ConnectedSpace X ↔ Bijective (constClass X (A := ZMod ℓ)) := by
  refine ⟨fun _ => bijective_constClass X (ZMod ℓ), fun h => ?_⟩
  refine @ConnectedSpace.mk _ _ ?_ ?_
  swap
  · by_contra! hn
    apply zero_ne_one' (ZMod ℓ)
    apply h.injective
    rw [← lcEquiv_const, ← lcEquiv_const]
    exact congrArg _ (LocallyConstant.ext fun x => isEmptyElim x)
  · rw [preconnectedSpace_iff_clopen]
    intro s hs
    obtain ⟨a,ha⟩ := h.surjective (lcEquiv X _ (.charFn _ hs))
    rw [← lcEquiv_const] at ha
    have iff (x) : a = 1 ↔ x ∈ s := by
      rw [← LocallyConstant.charFn_eq_one (ZMod ℓ) x hs, ← (lcEquiv X _).injective ha]
      rfl
    by_cases he : a = 1
    · exact .inr (Set.eq_univ_of_forall fun x => (iff x).mp he)
    · exact .inl (Set.eq_empty_of_forall_notMem fun x => mt (iff x).mpr he)

def GoalCurve (X : Scheme.{0}) (ℓ : ℕ) : Prop :=
  ConnectedSpace X → CyclicSecond X ℓ


lemma goal_iff {Y : Scheme.{0}} {f : X ⟶ Y} (hf : (pull (ZMod ℓ) f).Qiso) :
    GoalCurve X ℓ ↔ GoalCurve Y ℓ := by
  unfold GoalCurve
  rw [connected_iff X ℓ, connected_iff Y ℓ, ← (hf 0).of_comp_iff' (constClass Y),
    show (pull (ZMod ℓ) f).H 0 ∘ constClass Y = constClass X from funext (pull_constClass f)]
  refine imp_congr_right fun _ => ?_
  let e := AddEquiv.ofBijective _ (hf 2)
  constructor <;> rintro ⟨g,h⟩
  · exact ⟨e.symm.toAddMonoidHom.comp g, e.symm.surjective.comp h⟩
  · exact ⟨e.toAddMonoidHom.comp g, e.surjective.comp h⟩

open Limits

variable [EtProperBaseChange.{0}] [SmoothGeneric]


variable {R : Type} [CommRing R] {Y : Scheme.{0}}

lemma goal_loc {g : Y ⟶ Sp R} [Smooth g] [IsProper g]
    {i : Sp k ⟶ Sp R} {f : X ⟶ Y} {s : X ⟶ Sp k}
    (sq : IsPullback f s g i)
    (hℓ : IsUnit (ℓ : R))
    (x : (Sp R).GeomPt) (u : Sp k ⟶ x.loc)
    (e : u ≫ x.locMap = i) :
    GoalCurve X ℓ ↔ GoalCurve (pullback g x.locMap) ℓ := by
  have q := IsPullback.of_hasPullback g x.locMap
  obtain ⟨a,h,b⟩ := q.exists_lift f (s ≫ u) (by rw [Category.assoc, e, sq.w])
  have p : IsPullback a s (pullback.snd g x.locMap) u :=
    .of_right (by rwa [h,e]) b q
  exact goal_iff (smoothStrict p (by simpa using hℓ.map (Sp.pre x.locMap)))


attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma goal_special [AffineVanishing] [Purity]
    {g : Y ⟶ Sp R} [SmoothOfRelativeDimension 1 g] [IsProper g]
    {i : R →+* k} (hi : Injective i)
    {f : X ⟶ Y} {s : X ⟶ Sp k} (sq : IsPullback f s g (Sp.map i))
    (hℓ : IsUnit (ℓ : R))
    {F : Type} [Field F] [IsAlgClosed F] (hF : FF F) (j : R →+* F) :
    GoalCurve X ℓ := by
  have := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 g)).1
  let x := Scheme.GeomPt.of (Sp.map j)
  let y := Scheme.GeomPt.of (Sp.map i)
  obtain ⟨u⟩ := (Site.Gen.nonempty_et x y).mpr (by
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    intro a ha
    change a ∈ (Sp.map i (default : Sp k)).asIdeal at ha
    rw [Subsingleton.elim (default : Sp k) (IsLocalRing.closedPoint k)] at ha
    change i a ∈ IsLocalRing.maximalIdeal k at ha
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at ha
    rw [(map_eq_zero_iff i hi).mp ha]
    exact Ideal.zero_mem _)
  have p := IsPullback.of_hasPullback g (Sp.map j)
  have d : SmoothOfRelativeDimension 1 (pullback.snd g (Sp.map j)) :=
    MorphismProperty.of_isPullback p inferInstance
  rw [goal_loc sq hℓ x u.liftLoc.hom u.liftLoc.fac, ← goal_loc p hℓ x _ x.locPt_locMap]
  exact fun _ => cyclic_ff hF (pullback.snd ..) (by simpa using (hℓ.map j).ne_zero)


omit [EtProperBaseChange.{0}] [SmoothGeneric] in
lemma finite_field (E : Type) [Field E] [Algebra.FiniteType ℤ E] : Finite E := by
  have : IsJacobsonRing ℤ := by
    rw [isJacobsonRing_iff_prime_eq]
    intro P hP
    by_cases h : P = ⊥
    · rw [h, ← le_bot_iff]
      intro x hx
      have := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
      change x = 0
      omega
    · have := hP.isMaximal h
      exact Ideal.jacobson_eq_self_of_isMaximal
  have := finite_of_finite_type_of_isJacobsonRing ℤ E
  rcases CharP.exists' E with _ | ⟨p,_,_⟩
  · exact (Int.not_isField ((Algebra.IsIntegral.isField_iff_isField
      (show Injective (algebraMap ℤ E) from Int.cast_injective)).mpr (Field.toIsField E))).elim
  let _ := (ZMod.castHom (m := p) dvd_rfl E).toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) E
  exact Module.finite_of_finite (ZMod p)

omit [EtProperBaseChange.{0}] [SmoothGeneric] in
lemma finite_point [a : Algebra ℤ R] [Algebra.FiniteType ℤ R] [Nontrivial R] :
    ∃ (F : Type) (_ : Field F), IsAlgClosed F ∧ FF F ∧ Nonempty (R →+* F) := by
  obtain rfl : a = Ring.toIntAlgebra R := Subsingleton.elim ..
  obtain ⟨m,_⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field m
  have := @finite_field (R ⧸ m) _ (.of_surjective (Ideal.Quotient.mk m).toIntAlgHom
    (Ideal.Quotient.mk_surjective))
  let F := AlgebraicClosure (R ⧸ m)
  have : OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg F := ⟨R ⧸ m, inferInstance, inferInstance, inferInstance, inferInstance⟩
  exact ⟨F, inferInstance, inferInstance, ff_power F,
    ⟨(algebraMap (R ⧸ m) F).comp (Ideal.Quotient.mk m)⟩⟩


open SFT Spread

variable [BasicFacts.{0}]

local instance (n : ℕ) : Spreads (@SmoothOfRelativeDimension.{0} n) := by
  constructor
  intro J _ _ _ X S _ _ f cart fp hp
  obtain ⟨sm,dim⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hp
  filter_upwards [cart.spread @Smooth fp sm, cart.spread_rdim fp (· = n) sm dim]
    with i sm dim
  exact Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨sm,dim⟩


private lemma spreadGoal [AffineVanishing] [Purity]
    (Z : SchFT k) [pr : IsProper Z.π] [dim : SmoothOfRelativeDimension 1 Z.π]
    (hℓ : (ℓ : k) ≠ 0) : GoalCurve Z.X ℓ := by
  classical
  let P : MorphismProperty Scheme.{0} := @IsProper ⊓ @SmoothOfRelativeDimension 1
  have : Spreads P :=
    ⟨fun hf fp hp => (hf.spread @IsProper fp hp.1).and
      (hf.spread (@SmoothOfRelativeDimension 1) fp hp.2)⟩
  obtain ⟨t,⟨Y,h,⟨e⟩⟩,ht⟩ := ((sft_descends (RingTower.fg ℤ k).spec Z (sft_fp Z) P
      ⟨pr,dim⟩).and (Filter.eventually_ge_atTop {(ℓ : k)⁻¹})).exists
  let A := Algebra.adjoin ℤ (t : Set k)
  change SchFT A at Y
  let u := Sp.map A.val.toRingHom
  change Z ≅ Y.baseChange u at e
  let c := ((Cart.ofIso e).comp (Y.cart u)).cast (Category.id_comp u)
  have : IsProper Y.π := h.1
  have : SmoothOfRelativeDimension 1 Y.π := h.2
  obtain ⟨F,_,_,hF,⟨j⟩⟩ := @finite_point A _ _ ((A.fg_iff_finiteType).mp ⟨t,rfl⟩) _
  refine goal_special (i := A.val.toRingHom) Subtype.val_injective c.pb ?_ hF j
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, Algebra.subset_adjoin (ht (Finset.mem_singleton_self _))⟩,
    Subtype.ext ?_⟩
  simpa using mul_inv_cancel₀ hℓ


public lemma curve_cyclic [AffineVanishing] [Purity]
    (s : X ⟶ Sp k) [Smooth s] [IsProper s] [ConnectedSpace X]
    (hd : Order.krullDim X = 1) (hℓ : (ℓ : k) ≠ 0) :
    ∃ f : ZMod ℓ →+ cohom (ZMod ℓ) X 2, Function.Surjective f := by
  have := s.isIntegral_of_smooth
  have : IsSFT s := {}
  let Z : SchFT k := ⟨X,s⟩
  have : IsProper Z.π := ‹IsProper s›
  have : SmoothOfRelativeDimension 1 Z.π := (CurveGeom.smdim s 1).mpr (by simpa)
  exact spreadGoal Z hℓ ‹ConnectedSpace X›

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
