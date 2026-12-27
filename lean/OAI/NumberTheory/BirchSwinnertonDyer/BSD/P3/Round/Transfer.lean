module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalMackey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MackeyH
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree

/-!
# Degree-one transfer

Wrappers for Mackey formulas from
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalMackey` and
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MackeyH`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
open _root_.CategoryTheory CategoryTheory Common CRep

section

variable {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E] [Algebra F E]
    [FiniteDimensional F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)

/-- Corestriction setup. -/
abbrev over (M : CRep ℤ (GalAbs F)) := M.res (GalAbs.restrict i)
abbrev pull (M : CRep ℤ (GalAbs F)) : M.H1 →ₗ[ℤ] (over i M).H1 :=
  M.restH1 (GalAbs.restrict i)

@[no_expose]
def tr (M : CRep ℤ (GalAbs F)) : (over i M).H1 →ₗ[ℤ] M.H1 :=
  M.h1Equiv.toLinearMap ∘ₗ
    (M.cores _ (GalAbs.restrict_isOpenEmbedding i) 1).hom ∘ₗ
    (over i M).h1Equiv.symm.toLinearMap

variable {M N : CRep ℤ (GalAbs F)}

private lemma tr_h1 (x : (M.res (GalAbs.restrict i)).H 1) :
    tr i M ((M.res (GalAbs.restrict i)).h1Equiv x) =
      M.h1Equiv (M.cores _ (GalAbs.restrict_isOpenEmbedding i) 1 x) := by
  unfold tr over
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

lemma tr_pull (x : M.H1) :
    tr i M (pull i M x) = Module.finrank F E • x := by
  obtain ⟨x,rfl⟩ := M.h1Equiv.surjective x
  rw [pull, ← h1Equiv_rest, tr_h1, cores_restH, GalAbs.index_range_restrict, map_nsmul]

lemma tr_nat (f : M ⟶ N) (x : (over i M).H1) :
    f.H1 (tr i M x) = tr i N ((f.res (GalAbs.restrict i)).H1 x) := by
  obtain ⟨x, rfl⟩ := (M.res (GalAbs.restrict i)).h1Equiv.surjective x
  rw [tr_h1, ← h1Equiv_natural, ← h1Equiv_natural, tr_h1]
  exact congrArg N.h1Equiv (ConcreteCategory.congr_hom (cores_naturality _ _ _ _) x).symm

end

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    {v : Place K} {w : Place L}

abbrev here (v : Place K) (M : CRep ℤ (GalAbs K)) := M.res v.loc
abbrev loc (v : Place K) (M : CRep ℤ (GalAbs K)) : M.H1 →ₗ[ℤ] (here v M).H1 :=
  M.restH1 v.loc

abbrev trLoc (h : w.below K = v) (M : CRep ℤ (GalAbs v.Completion)) :
    (M.res (localRestrict h)).H1 →ₗ[ℤ] M.H1 :=
  letI := w.completionAlg h
  have := (w.isCompletionTower h).finiteDimensional
  tr (localLift h) M

abbrev angle (h : w.below K = v) (M : CRep ℤ (GalAbs K)) :
    here w (over i M) ≅ (here v M).res (localRestrict h) :=
  (M.conjResIso (v.loc.comp (localRestrict h)) ((GalAbs.restrict i).comp w.loc)
    _ (fun σ => (Ref.translator_comm i (.canon K) (.canon L) h σ).symm)).symm

/-- Localization and coefficient adjustment. -/
def bend (h : w.below K = v) (M : CRep ℤ (GalAbs K)) :
    (over i M).H1 →ₗ[ℤ] ((here v M).res (localRestrict h)).H1 :=
  (angle i h M).hom.H1 ∘ₗ loc w (over i M)

variable {M N : CRep ℤ (GalAbs K)}

lemma bend_nat (h : w.below K = v) (f : M ⟶ N) (x : (over i M).H1) :
    bend i h N ((f.res (GalAbs.restrict i)).H1 x) =
      ((f.res v.loc).res (localRestrict h)).H1 (bend i h M x) := by
  unfold bend loc
  rw [← mapH1_eq, ← mapH1_eq]
  refine LinearMap.congr_fun (mapH1_square _ _ _ _ _ ?_) x
  exact hom_ext fun y => (f.comm _ y).symm

lemma bend_pull (h : w.below K = v) (x : M.H1) :
    bend i h M (pull i M x) =
      (here v M).restH1 (localRestrict h) (loc v M x) := by
  change (h1Congr (angle i h M).symm).symm _ = _
  rw [LinearEquiv.symm_apply_eq]
  have e := (M.conjResIso_restH1 (v.loc.comp (localRestrict h))
    ((GalAbs.restrict i).comp w.loc) _ (fun σ =>
      (Ref.translator_comm i (.canon K) (.canon L) h σ).symm) x).symm
  rw [restH1_comp, restH1_comp] at e
  exact e

private lemma sum_hom {I : Type} [Fintype I] {A B : ModuleCat.{0} ℤ}
    (f : I → (A ⟶ B)) (x : A) :
    (∑ i, f i) x = ∑ i, f i x := by
  change (∑ i, f i).hom x = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]

lemma loc_tr {I : Type} [Fintype I] {w : I → Place L} (H : Above v w) (x : (over i M).H1) :
    loc v M (tr i M x) =
      ∑ a, trLoc (H.below a) (here v M) (bend i (H.below a) M x) := by
  have h : M.cores _ (GalAbs.restrict_isOpenEmbedding i) 1 ≫ M.restH v.loc 1 =
      ∑ a, (over i M).restH (w a).loc 1 ≫ (angle i (H.below a) M).hom.H 1 ≫
        (here v M).cores _ (localRestrict_isOpenEmbedding (H.below a)) 1 :=
    cores_mackey _ (H.mackey i (.canon K) (.canon L))
      (fun _ => localRestrict_isOpenEmbedding _) M 1
  obtain ⟨x, rfl⟩ := (M.res (GalAbs.restrict i)).h1Equiv.surjective x
  rw [tr_h1, loc, ← h1Equiv_rest, ← ConcreteCategory.comp_apply, h, sum_hom, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold bend loc
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, LinearMap.comp_apply,
      ← h1Equiv_rest, ← h1Equiv_natural]
  let := (w a).completionAlg (H.below a)
  have := ((w a).isCompletionTower (H.below a)).finiteDimensional
  exact (tr_h1 (localLift (H.below a)) _).symm

/-- One-place globalization, avoiding other finitely many places. -/
def Focus (v : Place K) (M : CRep ℤ (GalAbs K)) : Prop :=
  ∀ (y : (here v M).H1) (S : Set (Place K)), S.Finite →
    ∃ x, loc v M x = y ∧ ∀ u ∈ S, u ≠ v → loc u M x = 0

lemma focus_of_sum {ι : Type} [Fintype ι]
    (hN : Focus v N) (f : ι → (M ⟶ N)) (g : ι → (N ⟶ M))
    (h : ∀ x : M, ∑ j, g j (f j x) = x) : Focus v M := by
  intro y S hS
  choose x hx hx0 using fun j => hN (((f j).res v.loc).H1 y) S hS
  refine ⟨∑ j, (g j).H1 (x j), ?_, ?_⟩
  · rw [map_sum]
    trans ∑ j, ((g j).res v.loc).H1 (((f j).res v.loc).H1 y)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hx]
      exact LinearMap.congr_fun (restH1_naturality _ _) _
    cases y with
    | mk y =>
      simp only [Hom.H1_mk, ← map_sum]
      apply congrArg H1.mk
      ext σ
      rw [Z1.sum_apply]
      exact h _
  intro u hu hne
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact (LinearMap.congr_fun (restH1_naturality _ _) _).trans
    ((congrArg ((g j).res u.loc).H1 (hx0 j _ hu hne)).trans (map_zero _))

lemma trLoc_rest (h : w.below K = v) {P : CRep ℤ (GalAbs v.Completion)}
    (x : P.H1) :
    trLoc h P (P.restH1 (localRestrict h) x) = w.relDegree K • x := by
  let := w.completionAlg h
  have := (w.isCompletionTower h).finiteDimensional
  rw [← (w.isCompletionTower h).finrank]
  exact tr_pull (localLift h) x

lemma Focus.descend (h : w.below K = v) (h1 : w.relDegree K = 1)
    (hfoc : Focus w (over i M)) : Focus v M := by
  classical
  intro y S hS
  let e := h1Congr (angle i h M)
  obtain ⟨x,hx,hx0⟩ := hfoc (e.symm ((here v M).restH1 (localRestrict h) y))
    (Place.below K ⁻¹' insert v S) ((hS.insert _).preimage' fun u _ => (Above.fiber L u).finite)
  have z {u : Place K} (hu : u ∈ insert v S) {a : Place L} (ha : a.below K = u)
      (hne : a ≠ w) :
      trLoc ha (here u M) (bend i ha M x) = 0 := by
    rw [bend, LinearMap.comp_apply, hx0 a (show a.below K ∈ _ from ha.symm ▸ hu) hne,
      map_zero, map_zero]
  let (u : Place K) : Fintype {a : Place L // a.below K = u} := Fintype.ofFinite _
  refine ⟨tr i M x, ?_, ?_⟩
  · rw [loc_tr i (Above.fiber L v), Fintype.sum_eq_single (⟨w,h⟩ : {a : Place L // a.below K = v})]
    · change trLoc h _ (e (loc w _ x)) = _
      rw [hx, LinearEquiv.apply_symm_apply, trLoc_rest, h1, one_smul]
    · exact fun a hne => z (Or.inl rfl) a.property (fun e => hne (Subtype.ext e))
  intro u hu hne
  rw [loc_tr i (Above.fiber L u)]
  refine Finset.sum_eq_zero fun a _ => z (Or.inr hu) a.property fun e =>
    hne (a.property.symm.trans (by rw [e,h]))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
