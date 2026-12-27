module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Expert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Hammer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Resonator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CompletionLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CupOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CrossPerfect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Integral

/-!
# The local generator

From an expert score for a perfect skew pairing:

* the local test is dual to exponential and has the exponential image as kernel;
* determinant of local cohomology in basis adapted to exponential
  and its dual, by integral pairing and duality;
* rank test by global reciprocity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
open P4 _root_.CategoryTheory CategoryTheory
open Function
namespace Mute

open Module hiding Finite
open CRep ZWeight
open scoped _root_.Matrix

variable (A : AV ℚ) (p : Nat.Primes) {ι : Type}

local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]

abbrev long (q : Nat.Primes) : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[q] :=
  (ratPlace q).prolong

abbrev restrict (q : Nat.Primes) : GalAbs ℚ_[q] →ₜ* GalAbs ℚ :=
  GalAbs.restrict (long q)

abbrev W := (A.cof.matRep p).V
abbrev spot (q : Nat.Primes) := A.cof.atPrime q p
abbrev X := (W A p).H1
abbrev L (q : Nat.Primes) := (spot A p q).toCRep.H1
abbrev T := A.LieOver K
abbrev H := (spot A p p).V.H1

def width (q : Nat.Primes) := alog p ((spot A p q).toCRep.H 2)

abbrev inc : L A p p →ₛₗ[toK] H A p := (spot A p p).inc.H1

lemma invert_inc : InvertsP (inc A p) := (spot A p p).zLattice.invertsP_H1

abbrev spotT (q) :
    (spot A p q).toCRep ≅ (A.TpRep p).res (restrict q) :=
  (resFunctor (restrict q)).mapIso (A.tpCofIso p)

abbrev hammer : T A p →ₗ[K] H A p :=
  (A.cof.bub p).comp (A.cofLieChart p).symm.toLinearMap

lemma hammer_injective : Function.Injective (hammer A p) :=
  (A.cof_noCrisFixed p).bkExp_injective.comp (A.cofLieChart p).symm.injective

abbrev ell : X A p →ₗ[K] H A p := (W A p).restH1 (restrict p)

lemma card_cof :
    Nat.card A.cof.ι = 2 * A.dim := by
  obtain ⟨q⟩ := (inferInstance : Nonempty Nat.Primes)
  change Nat.card A.cofShape = _
  rw [Nat.card_eq_fintype_card, ← finrank_fintype_fun_eq_card ℤ_[q],
    (A.tateCofEquiv q).finrank_eq, GS.finrank_Tp]

lemma rankT : finrank K (T A p) = A.dim := A.finrank_lieOver.trans A.finrank_lie

lemma fgL (q) : Module.Finite R (L A p q) := A.cof.fg_latticeH1 p q

lemma fgH : Module.Finite K (H A p) :=
  letI := fgL A p p
  (invert_inc A p).finite

lemma tors_finite (M : Type) [AddCommGroup M] [Module R M] [Finite M] :
    tors p M = alog p M :=
  alog_congr p ⟨Subtype.val, fun x => ⟨x, FGP.isTorsion p M (x := x)⟩, fun _ => rfl, fun _ => rfl⟩

/-- A perfect skew pairing in integral coordinates. -/
structure Bow where
  J : Matrix A.cof.ι A.cof.ι ℤ_[p]
  h : Coeff.CrossZ p A.cof A.cof J
  skew : Jᵀ = -J
  unit : IsUnit J.det
  o : A.Score p
  expert : A.Expert p h o

namespace Bow
variable {A p} (t : Bow A p)

abbrev tip (q) := (long q).toRingHom

def cp : H A p →ₗ[K] H A p →ₗ[K] K :=
  (LinearMap.llcomp K _ _ _ (tateQ.inv p (tip p)).toLinearMap).comp
    (t.h.pairQAt (tip p)).cup

lemma cp_apply (x y) :
    t.cp x y = tateQ.inv p (tip p) ((t.h.pairQAt (tip p)).cup x y) := rfl

lemma cp_symm (x y) : t.cp x y = t.cp y x :=
  congrArg _ (t.h.cup_pairQAt_comm (tip p) t.skew x y)

private def cpZ : L A p p →ₗ[R] L A p p →ₗ[R] R :=
  (LinearMap.llcomp R _ _ _ (tateZ.inv p (tip p)).toLinearMap).comp
    (t.h.pairAt (tip p)).cup

private lemma cp_inc (x y) :
    t.cp (inc A p x) (inc A p y) = toK (t.cpZ x y) := by
  rw [cp_apply]
  exact (congrArg _ (t.h.cup_pairQAt_inc (tip p) x y)).trans (tateQ.inv_inc ..)

private lemma localLink (q : Nat.Primes) :
    Link p ((spot A p q).toCRep.H 0) (L A p q) ((spot A p q).toCRep.H 2)
      (L A p q) ((spot A p q).toCRep.H 2) (t.h.pairAt (tip q)).cup :=
  (t.h.pairAt (tip q)).localPT (tateZ.isCyclP ..) ((t.h.pairedAt _).bijective_map t.unit)

private lemma surj : Surjective t.cpZ := by
  intro y
  obtain ⟨x, h⟩ := (t.localLink p).surjective_left ((tateZ.inv p (tip p)).symm.toLinearMap.comp y)
  refine ⟨x, LinearMap.ext (fun z =>
    (congrArg (tateZ.inv p (tip p)) (LinearMap.congr_fun h z)).trans
      ((tateZ.inv p (tip p)).apply_symm_apply _))⟩

include t

lemma rigid : A.cof.Rigid p where
  h0 q :=
    have := A.subsingleton_vpInv_loc p (long q)
    (invCongr ((resFunctor (restrict q)).mapIso (A.vpCofIso p))).toEquiv.subsingleton
  h2 q := by
    have := A.subsingleton_tpInv_loc p (long q)
    have h0 : Subsingleton (spot A p q).toCRep.invariants :=
      (invCongr (spotT A p q)).toEquiv.subsingleton
    have := (spot A p q).V.finite_H_Qp 2
    change Subsingleton ((spot A p q).V.H 2)
    rw [← finrank_zero_iff («R» := K),
      ((spot A p q).zLattice.invertsP_H 2).finrank, (t.localLink q).rank_top,
      (spot A p q).toCRep.h0Equiv.finrank_eq, finrank_zero_of_subsingleton]

lemma width_eq (q) : width A p q = tors p (L A p q) :=
  haveI : Finite ((spot A p q).toCRep.H 2) := t.rigid.finite_two q
  (tors_finite p _).symm.trans (t.localLink q).tors_top

lemma length_away {q} (ne : q ≠ p) : width A p q = alog p (L A p q) :=
  letI : Finite (L A p q) := t.rigid.finite_away ne
  (t.width_eq q).trans (tors_finite p _)

private lemma test (x : H A p) :
    (t.cp x).comp (hammer A p) = t.o x := by
  apply (A.bc (algebraMap ℚ K)).ext_padicLog p
  intro y
  rw [LinearMap.comp_apply, t.cp_symm]
  exact ((congrArg (fun u => t.cp u x) (A.kummer_bkExp p y)).symm.trans
    (t.expert.cup x y).symm)

private lemma kill : t.o.comp (hammer A p) = 0 := by
  apply (A.bc (algebraMap ℚ K)).ext_padicLog p
  intro y
  exact ((congrArg t.o (A.kummer_bkExp p y)).symm.trans (t.expert.kill y))

private def tuned : Tuned (hammer A p) t.o (inc A p) where
  inv := invert_inc ..
  pair := t.cpZ
  Q := t.cp
  compat := t.cp_inc
  surj := t.surj
  symm := t.cp_symm
  test x := LinearMap.congr_fun (t.test x)
  kill := LinearMap.congr_fun t.kill
  inj := hammer_injective ..
  dim := by
    rw [rankT]
    simpa only [_root_.ite_true, card_cof] using t.rigid.local_rank p

/-- Localization of global cohomology is isotropic, by reciprocity
with all other finite places having vanishing H¹. -/
lemma iso (x y) : t.cp (ell A p x) (ell A p y) = 0 := by
  have h0 : (t.h.pairQ.res (restrict p)).cup (ell A p x) (ell A p y) = 0 := by
    refine t.h.pairQ.cup_one_place (Ref.canon ℚ) (ratPlace p) x y (fun q ne => ?_)
    have hy : (W A p).restH1 (restrict q) y = 0 := (t.rigid.away ne).allEq _ _
    exact (congrArg _ hy).trans (map_zero _)
  have h := (t.h.pairQ.res (restrict p)).cup_map (t.h.pairQAt (tip p))
    (𝟙 _) (𝟙 _) (tateQ.restrict p (long p) 1).hom (fun _ _ => rfl)
    (ell A p x) (ell A p y)
  erw [Hom.H1_id, h0, map_zero] at h
  exact (congrArg (tateQ.inv p (tip p)) h).trans (map_zero _)

lemma global (z) (x : A.pts ℚ) (hx : A.extend ℚ K x ∈ A.boundedOver K) :
    A.hear p t.o z (A.padicLogOver K ⟨_,hx⟩) = 0 := by
  change t.o (ell A p z) _ = 0
  rw [t.expert.cup]
  have h : A.kummerCofQ p (tip p) _ = ell A p (A.kummerCofGlobalQ p x) :=
    (A.rest_kummerCofGlobalQ p (tip p) x).symm
  exact (congrArg (fun y => t.cp y _) h).trans (t.iso ..)

variable [Fintype ι]

/-- Testing all global points forces rank zero if a reading is invertible. -/
lemma rank [DecidableEq ι] {b : Basis ι ℚ A.Lie} {z : ι → (W A p).Z1}
    (hne : (A.grid p t.o b z).det ≠ 0) : A.rank = 0 := by
  let G := A.bc (algebraMap ℚ K)
  have hb (x) : A.extend ℚ K x ∈ A.boundedOver K := by
    change _ ∈ G.bounded
    rw [GS.bounded_eq_top_of_isAV]; trivial
  let ext (x) : G.bounded := ⟨_, hb x⟩
  have hlog (x) : A.padicLogOver K (ext x) = 0 := by
    apply (A.lieBasisOver K b).equivFun.injective
    rw [map_zero]
    apply Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det (A.grid p t.o b z)).mpr
      (isUnit_iff_ne_zero.mpr hne))
    beta_reduce
    rw [Matrix.zero_vecMul]
    apply funext
    intro i
    have h := t.global (H1.mk (z i)) x (hb x)
    rw [← (A.lieBasisOver K b).sum_repr (A.padicLogOver K _), map_sum] at h
    simp only [map_smul] at h
    exact h
  let test (x) : G.padicLog.ker := ⟨ext x, hlog x⟩
  have : Finite (A.pts ℚ) := Finite.of_injective test fun _ _ e =>
    A.extend_injective ℚ K (congrArg (fun y => y.val.val) e)
  rw [AV.rank, finrank_eq_zero_iff_isTorsion]
  intro x
  refine ⟨⟨Nat.card (A.pts ℚ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')⟩, ?_⟩
  change (Nat.card (A.pts ℚ) : ℤ) • x = 0
  rw [Nat.cast_smul_eq_nsmul]
  cases nonempty_fintype (A.pts ℚ); rw [Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

/-- Local basis proposal. -/
abbrev joint (b : Basis ι ℚ A.Lie) (z : ι → (W A p).Z1) :=
  Sum.elim (hammer A p ∘ A.lieBasisOver K b) (fun i => ell A p (H1.mk (z i)))

lemma tune [DecidableEq ι] (b : Basis ι ℚ A.Lie) (z : ι → (W A p).Z1) :
    ((A.grid p t.o b z).det ≠ 0 ↔ LinearIndependent K (joint b z)) ∧
      (LinearIndependent K (joint b z) →
        weight p (inc A p) (joint b z) = width A p p + (A.grid p t.o b z).det.valuation) := by
  have := fgL A p p
  have := fgH A p
  rw [t.width_eq]
  exact t.tuned.tune _ _ _ (fun _ _ => rfl)

end Bow
end Mute
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
