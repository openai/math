module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BiHeight
import OAI.NumberTheory.BirchSwinnertonDyer.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BResImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.ResTamImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.EvalMaps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# Integral comparison
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.AV

open GS

variable {K : Type} [Field K] [NumberField K]

section

variable [Places K] {A B : AV K}

public lemma lie_mem_integralLieZ (f : A.toGS ⟶ B.toGS) {x : A.toGS.Lie}
    (hx : x ∈ A.integralLieZ) : f.lie x ∈ B.integralLieZ := by
  rw [mem_integralLieZ] at hx ⊢
  intro v
  rw [← f.lie_extend]
  exact (A.locAV v).lie_mem_localLie (B.locAV v) _ (hx v)

public theorem period_iso (e : A.toGS ≅ B.toGS) : A.period = B.period := by
  let l : A.archLie ≃ₗ[ℝ] B.archLie :=
    LinearEquiv.piCongrRight fun v =>
      (lieEquiv ((baseChange (algebraMap K v.Completion)).mapIso e)).restrictScalars ℝ
  let a : A.archPts ≃+ B.archPts :=
    AddEquiv.piCongrRight fun _ => isoPt e _
  let m := (lieEquiv e).restrictScalars ℚ
  apply period_equiv _ _ l m e.hom.onArchLie_diagonal
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact lie_mem_integralLieZ e.hom hx
    · exact fun hy => ⟨m.symm y, lie_mem_integralLieZ e.inv hy, m.apply_symm_apply y⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact e.hom.onArchLie_mem hx
    · exact fun hy => ⟨l.symm y, e.inv.onArchLie_mem hy, l.apply_symm_apply y⟩
  · exact index_range_eq_of_equiv _ _ l.toAddEquiv a e.hom.onArchPts_archExp

end

variable (k : Type) [Field k] [NumberField k] [Algebra k K] (A : AV K)

local notation "i" => algebraMap ℚ k
local notation "j" => algebraMap k K

section

lemma iso_of_adj (Y : GS K) [HasRes ℚ Y] (X : GS ℚ)
    (a : ℚ →+* K) (u : X.bc a ⟶ Y) (h : ∀ Z, Function.Bijective
    (fun g : Z ⟶ X => g.bc a ≫ u)) : Nonempty (X ≅ Y.res ℚ) := by
  obtain rfl : a = algebraMap ℚ K := Subsingleton.elim ..
  suffices ∃ f : X ⟶ Y.res ℚ, IsIso f from
    this.elim fun f _ => ⟨asIso f⟩
  refine ⟨resLift u, ?_⟩
  apply isIso_of_yoneda_map_bijective
  intro Z
  apply (Function.Bijective.of_comp_iff' (resAdj Z Y).symm.bijective _).mp
  refine Eq.mpr (congrArg Function.Bijective (funext fun g => ?_)) (h Z)
  change (g.bc _ ≫ (resLift u).bc _) ≫ Y.resEval ℚ = g.bc _ ≫ u
  rw [Category.assoc, resLift_resEval]

variable (Y : GS K) [HasRes k Y] [HasRes ℚ Y] [HasRes ℚ (Y.res k)]

lemma trans_iso :
    Nonempty (((Y.res k).res ℚ) ≅ (Y.res ℚ)) := by
  let P := Y.res k
  let X := P.res ℚ
  let ε : X.bc ((j).comp i) ⟶ Y :=
    (P.resEval ℚ).bc j ≫ Y.resEval k
  refine iso_of_adj Y X _ ε (fun Z => ?_)
  exact ((resAdj (Z.bc i) Y).symm.bijective.comp (resAdj Z P).symm.bijective)

end

public theorem period_res_over [Places K] [Places k] : (A.res k).period = A.period := by
  rw [← period_res (A.res k), ← period_res A]
  exact period_iso (trans_iso k A.toGS).some

end BSD.Common.AV

namespace BSDSpec.P8.Integral

open BSDSpec.Abelian BSD BSD.Common

variable (k : Type) [Field k] [NumberField k] {K : Type} [Field K] [NumberField K]
  [Algebra k K] (A : AV K)
local notation "η" => algebraMap k K

open scoped WeilSep

section Heights

variable (Q : Biext (A.res k).toGS (A.dual.res k).toGS)
  (hQ : Q.linear = (A.resDual k).inv)

include hQ

lemma adj : A.poincare.IsAdjoint (Q.bc η) (A.resIncl k) (A.dual.resEval k) := by
  rw [Biext.isAdjoint_iff_linear (C := (A.res k).bc η) (D := (A.dual.res k).bc η),
    Biext.linear_bc, Biext.linear_poincare, hQ, Category.comp_id, Category.assoc,
    ← A.resDual_resEval k]
  exact ((GS.baseChange η).mapIso (A.resDual k)).inv_hom_id_assoc _ |>.symm

lemma height [Places k] [Places K] (x y) :
    Q.spec.height x y =
      A.poincare.spec.height (A.spec.resPts k x) (A.dual.spec.resPts k y) := by
  rw [Biext.spec_height, Biext.spec_height]
  have h := ((A.res k).poincare.heightFacts (algebraMap k k)).adjoint Q.linear_isAdjoint x y
  rw [hQ] at h
  refine h.trans ((A.height_res k _ _).trans ?_)
  rw [AV.resDualPts_apply]
  have h' := (GS.isoPt (A.resDual k) (algebraMap k k)).apply_symm_apply y
  refine congrArg (fun z => A.height _ (A.resPts k x) (A.dual.resPts k z)) h'

end Heights

lemma dual : DualComparison k A.spec := by
  let := Places.canonical k
  let := Places.canonical K
  obtain ⟨Q,hQ⟩ := Biext.linear_surjective (A.res k) (A.dual.res k) (A.resDual k).inv
  refine ⟨A.dual.spec, A.poincare.spec, Q.spec, A.dual.spec_isAV,
    A.poincare.spec_isDuality.mpr A.poincare_isDuality, ?_,
    height k A Q hQ, (A.resIncl k).spec, A.toGS.spec_hasEv k,
    A.dual.toGS.spec_hasEv k, ?_, ?_, ?_⟩
  · exact Q.spec_isDuality.mpr (Q.isDuality_iff.mpr (by rw [hQ]; infer_instance))
  · exact (Biext.spec_isAdjoint ..).mpr (adj k A Q hQ)
  · exact congrArg GS.NatHom.spec (A.toGS.resIncl_resEval (K := k))
  · intro σ τ h hστ x
    exact congr($(A.toGS.resIns_resCoord_of_ne rfl hστ h).app (.id _) x)

variable [Places K] [Places k]

variable {k} (K) in
def matchPlaces (w : FPlace k) :
    {v : FPlace K // v.below k = w} ≃ Above K w.toPrime :=
  FPlace.equivPrime.subtypeEquiv fun _ => FPlace.below_eq_iff _ _

open Polynomial in
lemma localEval (v : FPlace K) (n : ℕ) :
    (A.spec.euler v.toPrime).eval ((v.q : ℂ) ^ n) = A.euler.D v (-(n.succ : ℂ)) := by
  rw [AV.spec_euler, ofCovariant_apply, eval_comp, eval_mul, eval_C, eval_X, Euler.D,
    Euler.q_fPlace, neg_neg, Complex.cpow_natCast, pow_succ']

open Polynomial in
lemma euler (w : FPlace k) :
    (A.res k).spec.euler w.toPrime =
      ∏ᶠ v : Above K w.toPrime,
        (A.spec.euler v).comp (X ^ residueDegree k v.val) := by
  have hinj : Function.Injective (fun n : ℕ => (w.q : ℂ) ^ n) := fun _ _ h =>
    (pow_right_strictMono₀ w.one_lt_q).injective (by dsimp at h; exact_mod_cast h)
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n,rfl⟩
  rw [_root_.Set.mem_ofPred_eq, localEval, AV.res_euler, Euler.D_induce,
    ← finprod_comp_equiv (matchPlaces K w), finprod_eq_prod_of_fintype, eval_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [eval_comp, eval_pow, eval_X, ← localEval]
  change _ = (A.spec.euler v.val.toPrime).eval (_ ^ v.val.inertiaDeg k)
  rw [v.val.q_eq_pow k, v.prop, Nat.cast_pow, pow_right_comm]

lemma tamagawa (w : FPlace k) :
    (A.res k).spec.tamagawa w.toPrime =
      ∏ᶠ v : Above K w.toPrime, A.spec.tamagawa v := by
  rw [AV.spec_tamagawa, Neron.Impl.tamagawa_res,
    ← finprod_comp_equiv (matchPlaces K w), finprod_eq_prod_of_fintype]
  exact Finset.prod_congr rfl fun v _ => (A.spec_tamagawa v).symm

lemma product_eq : (∏ᶠ v, A.spec.tamagawa v) = ∏ᶠ v, A.tamagawa v := by
  rw [← finprod_comp_equiv FPlace.equivPrime]
  exact finprod_congr A.spec_tamagawa

lemma product_fiber {I J : Type} (p : I → J)
    [∀ j, Fintype {i // p i = j}] (f : I → ℕ) (g : J → ℕ)
    (hf : Function.HasFiniteMulSupport f) (hg : Function.HasFiniteMulSupport g)
    (h : ∀ j, g j = ∏ i : {i // p i = j}, f i) :
    (∏ᶠ j, g j) = ∏ᶠ i, f i := by
  rw [← tprod_eq_finprod (L := .unconditional _) hf,
    ← tprod_eq_finprod (L := .unconditional _) hg]
  let e := Equiv.sigmaFiberEquiv p
  have hm : Multipliable (fun x => f (e x)) :=
    (e.multipliable_iff (f := f)).mpr (multipliable_of_hasFiniteMulSupport hf)
  rw [← e.tprod_eq f, hm.tprod_sigma' (fun _ => (hasProd_fintype _).multipliable)]
  refine tprod_congr fun j => ?_
  rw [tprod_fintype]
  exact h j

lemma product :
    (∏ᶠ w, (A.res k).tamagawa w) = ∏ᶠ v, A.tamagawa v := by
  exact product_fiber (FPlace.below k) _ _ A.finite_mulSupport_tamagawa
    (A.res k).finite_mulSupport_tamagawa (Neron.Impl.tamagawa_res A)

lemma compare : Comparison k A.spec := by
  let X := A.res k
  have hs : Nat.card X.Sha = Nat.card A.Sha :=
    Nat.card_congr (A.toGS.resSha k).toEquiv
  refine {
    isAV := X.spec_isAV
    ev := A.toGS.spec_hasEv k
    pts := (A.resPts k).bijective
    dim := ?_
    dual := dual k A
    regulator := ?_
    rank := A.rank_res k
    torsion := A.torsCount_res k
    dualTorsion := ?_
    sha := fun C D => Sel.eval_sha C D _ A.spec_isAV _
    sel := fun C D => Sel.eval_ntors C D _ A.spec_isAV _
    primary := fun C D => Sel.eval_primary C D _ A.spec_isAV _
    shaOrder := ?_
    finite := ?_
    euler := ?_
    L := ?_
    period := ?_
    tamagawa := ?_
    product := ?_
    B := ?_ }
  · change X.spec.dim = _
    rw [AV.spec_dim, AV.spec_dim, ← GS.finrank_lie, ← GS.finrank_lie, Module.finrank_mul_finrank]
    exact (A.toGS.resLie k).finrank_eq
  · exact X.spec_regulator.trans ((A.regulator_res k).trans A.spec_regulator.symm)
  · exact X.spec_dualTorsion.trans ((A.torsCount_dual_res k).trans A.spec_dualTorsion.symm)
  · exact X.spec_shaOrder.trans (hs.trans A.spec_shaOrder.symm)
  · intro w
    obtain ⟨w,rfl⟩ := FPlace.equivPrime.surjective w
    exact Finite.of_equiv _ (matchPlaces K w)
  · intro w
    obtain ⟨w,rfl⟩ := FPlace.equivPrime.surjective w
    exact euler k A w
  · intro s h
    change X.spec.euler.L s = _
    rw [AV.spec_euler, AV.spec_euler, L_ofCovariant, L_ofCovariant]
    exact A.res_L k h
  · exact X.spec_period.trans ((A.period_res_over k).trans A.spec_period.symm)
  · intro w
    obtain ⟨w,rfl⟩ := FPlace.equivPrime.surjective w
    exact tamagawa k A w
  · exact (product_eq X).trans ((product k A).trans (product_eq A).symm)
  · change (A.res k).spec.B = _
    rw [AV.spec_B, AV.spec_B, AV.B, AV.B, product, hs,
      AV.period_res_over, AV.regulator_res, AV.torsCount_res, AV.torsCount_dual_res]

end BSDSpec.P8.Integral

namespace BSDSpec.P8

public theorem integral : Integral := by
  intro k K _ _ _ _ _ A h
  let := BSD.Places.canonical k
  let := BSD.Places.canonical K
  exact Integral.compare k h.av

end BSDSpec.P8

end OAI.NumberTheory.BirchSwinnertonDyer
