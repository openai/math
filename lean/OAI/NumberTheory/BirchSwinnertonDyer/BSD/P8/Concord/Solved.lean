module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Concord.Concord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Ranks
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.ComparatorAbelianIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Simple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Zarhin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ReducedComponent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord.Peal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Monomial.Monomial

/-!
# Counting independent leading coefficients
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Concord

open Common BSDSpec

namespace ListProof

open CategoryTheory

variable {A B : AV ℚ}

/-! ## Multiplicativity via Euler products -/

section

private lemma isog (e : A.Isogenous B.toGS) :
    A.rank = B.rank ∧ A.B = B.B := by
  have h := P7.strong_bsd A
  rw [e.euler_eq] at h
  obtain ⟨r,b⟩ := h.unique (P7.strong_bsd B)
  exact ⟨by exact_mod_cast r, Complex.ofReal_injective b⟩

private lemma times (A B : AV ℚ) :
    (A.prod B).rank = A.rank + B.rank ∧ (A.prod B).B = A.B * B.B := by
  have h := P7.strong_bsd (A.prod B)
  have eq : (A.prod B).euler = A.euler * B.euler := GS.euler_prod ..
  rw [eq] at h
  obtain ⟨r,b⟩ := (h.congr fun z hz =>
      A.eulerCompatible.good.L_mul B.eulerCompatible.good (by linarith)).unique
    ((P7.strong_bsd A).mul (P7.strong_bsd B))
  exact ⟨by exact_mod_cast r, by exact_mod_cast b⟩

private lemma prod {J : Type} [Fintype J] (D : J → AV ℚ) :
    (AV.pi D).B = ∏ j, (D j).B := by
  have e : (AV.pi D).euler = ∏ j, (D j).euler := GS.euler_pi _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  have p := HasLead.prod Finset.univ (fun j _ => P7.strong_bsd (D j))
  refine ((P7.strong_bsd _).unique (p.congr fun z hz => ?_)).2
  rw [e]
  -- Euler product in the region of convergence (as in [Taylor](../VII/Taylor.lean)).
  suffices ∀ s : Finset J, let E := ∏ j ∈ s, (D j).euler
      E.Good (-1/2) ∧ ∏ j ∈ s, (D j).euler.L z = E.L z from (this _).2
  classical
  intro s
  dsimp only
  induction s using Finset.induction with
  | empty => simp [Euler.Good.one, Euler.L_one]
  | insert j s h ih =>
    have g := (D j).eulerCompatible.good
    rw [Finset.prod_insert h, Finset.prod_insert h, ih.2, g.L_mul ih.1 (by linarith)]
    exact ⟨g.mul ih.1, rfl⟩

private lemma res {K : Type} [Field K] [NumberField K] [Places K] (D : AV K) :
    (D.res ℚ).B = D.B := by
  apply Complex.ofReal_injective
  have h := P7.strong_bsd (D.res ℚ)
  rw [D.res_euler ℚ] at h
  exact ((h.congr fun z hz => D.eulerCompatible.good.L_induce ℚ (by linarith)).unique
    (P7.strong_bsd D)).2

end

/-! ## Reduction to principally polarized -/

private abbrev fourth (A : AV ℚ) := (A.prod A).prod (A.prod A)

private abbrev eight (A : AV ℚ) := (fourth A).prod (fourth A).dual

private lemma shift (A : AV ℚ) :
    (eight A).rank = A.rank * 8 ∧ (eight A).B = A.B ^ 8 := by
  have h := isog (fourth A).isogenous_dual
  rw [(times _ _).1, (times _ _).2, ← h.1, ← h.2]
  simp only [fourth, (times _ _).1, (times _ _).2]
  constructor <;> ring

private lemma orth (h : Subsingleton (A.Hom B)) :
    Subsingleton ((eight A).Hom (eight B)) := by
  rw [← not_nontrivial_iff_subsingleton, ← Module.finrank_pos_iff (R := ℤ)]
  rw [AV.finrank_prod_hom, ← AV.finrank_hom_left (fourth A).isogenous_dual,
    AV.finrank_hom_prod, ← AV.finrank_hom_right _ (fourth B).isogenous_dual]
  simp [fourth, AV.finrank_prod_hom, AV.finrank_hom_prod]
  exact Module.finrank_zero_of_subsingleton

/-! ## Simultaneous isogeny decomposition -/

open Classical in
private lemma decompose {I : Type} [Fintype I] (D : I → AV ℚ) :
    ∃ (J : Type) (_ : Fintype J) (C : J → AV ℚ) (m : I → J → ℕ),
      (∀ j, (C j).Simple) ∧
      (Pairwise fun j k => ¬ (C j).Isogenous (C k).toGS) ∧
      ∀ i, (D i).Isogenous (AV.pi fun p : Σ j, Fin (m i j) => C p.1).toGS := by
  let t := Finset.univ.biUnion (fun i => (D i).factors.support)
  let J := Fin (Fintype.card (t : Type _))
  let e : J ≃ t := (Fintype.equivFin t).symm
  let s (j) := (e j).val
  have inj : Function.Injective s := Subtype.val_injective.comp e.injective
  let m i j := (D i).factors (s j)
  refine ⟨J, inferInstance, fun j => (s j).rep, m, fun j => (s j).simple, ?_, ?_⟩
  · intro j k ne eq
    exact ne (inj (by simpa using (AV.atom_eq (s j).simple (s k).simple).mpr eq))
  · intro i
    rw [AV.isogenous_iff_factors, AV.factors_pi, Fintype.sum_sigma]
    ext a
    simp only [Finsupp.finsetSum_apply, fun j => (s j).simple.factors, AV.Atom.atom,
      Finsupp.single_apply]
    simp
    by_cases ha : a ∈ t
    · have : ∃ j, s j = a := ⟨_, congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)⟩
      obtain ⟨j,rfl⟩ := this
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ h => ite_eq_right (inj.ne h)),
        ite_eq_left rfl]
    · have ne : ∀ j, s j ≠ a := fun j eq => ha (eq ▸ (e j).property)
      simpa [ne] using (show (D i).factors a = 0 from
        by_contra fun h => ha (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩))

/-! ## Statement interface -/

open Abelian Periods BSDSpec.Concord

private lemma leading {K : Type} [Field K] [NumberField K] [Places K] (D : AV K) (z : ℂ) :
    Leading D.spec z ↔ z = D.B := by
  simp only [Leading, isEuler_iff D, exists_eq_left, BSDSpec.P8.leading_iff]
  exact ⟨fun h => (h.unique (P7.strong_bsd D)).2, fun e => e.symm ▸ P7.strong_bsd D⟩

private lemma simple (A : AV ℚ) :
    BSDSpec.Concord.Simple A.spec ↔ A.Simple := by
  unfold BSDSpec.Concord.Simple AV.Simple
  let e : (A.toGS ⟶ A.toGS) ≃ (A.spec ⟶ A.spec) := (Points.homEquiv A.toGS A.toGS).symm
  have pos : 0 < A.dim ↔ 𝟙 A.spec ≠ 0 := by
    rw [Nat.pos_iff_ne_zero, Ne, A.dim_zero_iff, GS.finiteFree_iff_isZero,
      Limits.IsZero.iff_id_eq_zero, ← e.injective.eq_iff]
    rfl
  rw [and_iff_right A.spec_isAV, pos]
  apply and_congr_right
  intro _
  rw [← e.forall_congr_right]
  apply forall_congr'
  intro f
  exact imp_congr (not_congr (e.injective.eq_iff (a := f) (b := 0))) (Points.spec_isIsogeny_iff ..)

private abbrev R (x : Entry) := x.av.av.res ℚ

private lemma lead_entry (x : Entry) (z : ℂ) :
    Leading x.A z ↔ z = (R x).B := by
  let := Places.canonical x.K
  rw [R, res]
  exact leading x.av.av z

variable {I J : Type}

private lemma presents (x : Entry) [Finite J] (D : J → AV ℚ) (m : J → ℕ) :
    Presents x (fun j => (D j).spec) m ↔
      (R x).Isogenous (AV.pi fun p : Σ j, Fin (m j) => D p.1).toGS :=
  Points.spec_isogenous_iff (R x).toGS (AV.pi fun p : Σ j, Fin (m j) => D p.1).toGS

private lemma mono (x : Entry) [Fintype J] (D : J → AV ℚ) (m : J → ℕ)
    (pm : Presents x (fun j => (D j).spec) m) :
    (R x).B = ∏ j, (D j).B ^ m j := by
  rw [(isog ((presents x D m).mp pm)).2, prod, Fintype.prod_sigma]
  simp

private lemma distinct_orth (D : J → AV ℚ)
    (h : Distinct (fun j => (D j).spec)) :
    Pairwise fun j k => Subsingleton ((D j).Hom (D k)) := by
  intro j k ne
  have sm i := (simple (D i)).mp (h.1 i)
  have k0 := (sm j).hom_zero (sm k) ((Points.spec_isogenous_iff _ _).not.mp (h.2 ne))
  exact ⟨fun x y => (k0 x).trans (k0 y).symm⟩


/-! ## Conclusion -/

private lemma independent [Finite J] (D : J → AV ℚ)
    (ho : Pairwise fun j k => Subsingleton ((D j).Hom (D k)))
    (hr : ∀ j, 0 < (D j).rank) :
    AlgebraicIndependent pureField (fun j => ((D j).B : ℂ)) := by
  apply Ratio.Monomial.ai_root 8
  have := pp (fun j => eight (D j)) (fun j => (D j).zarhin)
    (fun _ _ ne => orth (ho ne))
    (fun j => (shift (D j)).1.symm ▸ Nat.mul_pos (hr _) (by decide))
    (fun j => AV.B_ne_zero _)
  simpa only [fun a => (shift a).2, Complex.ofReal_pow] using this

private lemma rank [Finite J] (x : I → Entry) (D : J → AV ℚ) (m : I → J → ℕ)
    (ho : Pairwise fun j k => Subsingleton ((D j).Hom (D k)))
    (pm : ∀ i, Presents (x i) (fun j => (D j).spec) (m i))
    (z : I → ℂ) (hz : ∀ i, Leading (x i).A (z i)) :
    Algebra.trdeg pureField (IntermediateField.adjoin pureField (Set.range z)) =
      Module.rank ℚ (Submodule.span ℚ (Set.range fun i => positive (fun j => (D j).spec) (m i))) := by
  let p j := 0 < (D j).spec.rank
  let : DecidablePred p := fun _ => inferInstanceAs (Decidable (0 < _))
  let := Fintype.ofFinite J
  have h := independent (fun j : Subtype p => D j)
    (fun _ _ ne => ho (Subtype.val_injective.ne ne)) (fun j => j.property)
  refine Ratio.Monomial.trdeg_rule h (fun i j => m i j) (fun _ _ => (Int.cast_natCast _).symm) ?_
  intro i
  let v (j : J) := ((D j).B : ℂ) ^ m i j
  have eq : z i = ∏ j, v j := by
    rw [(lead_entry _ _).mp (hz i), mono _ D _ (pm i), Complex.ofReal_prod]
    simp [v]
  have mem : ∏ j : {j // ¬ p j}, v j ∈ pureField :=
    prod_mem fun j _ => pow_mem (rank_zero (D j) (Nat.eq_zero_of_not_pos j.property)) _
  simp only [zpow_natCast]
  refine ⟨⟨_,mem⟩, ?_, eq.trans ((Fintype.prod_subtype_mul_prod_subtype p v).symm.trans (mul_comm ..))⟩
  exact Subtype.coe_ne_coe.mp (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (by exact_mod_cast (D j).B_ne_zero))

private lemma indep [Finite J] (D : J → AV ℚ)
    (ho : Pairwise fun j k => Subsingleton ((D j).Hom (D k)))
    (hr : ∀ j, 0 < (D j).rank)
    (z : J → ℂ) (hz : ∀ j, Leading (D j).spec (z j)) :
    AlgebraicIndependent pureField z := by
  rw [funext (fun j => (leading _ _).mp (hz j))]
  exact independent D ho hr

private lemma finalProof : Theorem where
  defined {K} _ _ A h := by
    let := Places.canonical K
    exact ⟨_,(leading h.av _).mpr rfl,fun _ => (leading h.av _).mp⟩
  independent B h :=
    indep (fun j => (h.1 j).1.av) (distinct_orth _ h)
  orthogonal B hb ho := by
    apply indep (fun j => (hb j).av)
    intro j k ne
    have := ho ne
    exact (Points.homEquiv _ _).symm.injective.subsingleton
  rank_zero B hb hr z hz := by
    rw [(leading hb.av _).mp hz]
    exact rank_zero hb.av hr
  decompose {I} _ x := by
    let := Fintype.ofFinite I
    obtain ⟨J, f, D, m, s, d, pm⟩ := decompose fun i => R (x i)
    exact ⟨J, inferInstance, fun j => (D j).spec, m,
      ⟨fun j => (simple _).mpr (s j), fun _ _ ne =>
        (Points.spec_isogenous_iff _ _).not.mpr (d ne)⟩,
      fun i => (presents _ _ _).mpr (pm i)⟩
  factor x _ _ B m z hb pm hz := by
    rw [lead_entry, mono _ (fun j => (hb j).av) m pm, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [(leading (hb j).av _).mp (hz j), Complex.ofReal_pow]
  trdeg x B m h :=
    rank x (fun j => (h.1 j).1.av) m (distinct_orth _ h)
  elimination := elimination

end ListProof

public theorem solved : BSDSpec.Concord.Theorem := ListProof.finalProof

end BSD.P8.Concord

/-! ## Three quadratic twists -/

namespace BSD.P8.Concord

open Common P6.Three89
open BSDSpec BSDSpec.Periods BSDSpec.Concord

public theorem twists :
    E.spec.rank = 2 ∧ F0.spec.rank = 0 ∧ F1.spec.rank = 1 ∧
    ∃ e u v : ℂ, Leading E.spec e ∧ Leading F0.spec u ∧ Leading F1.spec v ∧
      u ∈ pureField ∧ AlgebraicIndependent pureField ![e,v] ∧
      Transcendental pureField (e*u/v^2) := by
  let x : Fin 2 → AV ℚ := ![E.toAV, F1.toAV]
  have r (i) : (x i).rank = ![2,1] i := by
    fin_cases i
    · exact rankE
    · exact rankF1
  have d : Distinct (fun i => (x i).spec) := by
    constructor
    · intro i
      apply (ListProof.simple _).mpr
      apply AV.simple_of_dim
      fin_cases i
      · exact E.dim_eq_one
      · exact F1.dim_eq_one
    · intro i j ne h
      have eq := (ListProof.isog ((Abelian.Points.spec_isogenous_iff _ _).mp h)).1
      rw [r, r] at eq
      exact ne ((by decide : Function.Injective ![(2:ℕ),1]) eq)
  let z : Fin 2 → ℂ := ![E.B, F1.B]
  have hz (i) : Leading (x i).spec (z i) := (ListProof.leading _ _).mpr (by fin_cases i <;> rfl)
  have ai := solved.independent _ d (fun i => by change 0 < (x i).rank; rw [r]; fin_cases i <;> decide) z hz
  have f := (ListProof.leading F0.toAV _).mpr rfl
  have u := solved.rank_zero _ F0.spec_isAV rankF0 _ f
  refine ⟨rankE,rankF0,rankF1,_,_,_,hz 0,f,hz 1,u,?_,?_⟩
  · rwa [show ![z 0, z 1] = z by ext i; fin_cases i <;> rfl]
  let L := IntermediateField.adjoin pureField (z '' {1})
  have tr : Transcendental L (z 0) :=
    IntermediateField.transcendental_adjoin_iff.mpr (ai.transcendental_adjoin (by decide : (0 : Fin 2) ∉ ({1} : Set _)))
  intro alg
  have b : IsAlgebraic L (z 1) := isAlgebraic_algebraMap (R := L)
    ⟨_, IntermediateField.subset_adjoin _ _ ⟨1,rfl,rfl⟩⟩
  have c : IsAlgebraic L (F0.B : ℂ) :=
    (isAlgebraic_algebraMap (R := pureField) (A := ℂ) ⟨_,u⟩).tower_top L
  have nz : (F0.B : ℂ) ≠ 0 := by exact_mod_cast F0.B_ne_zero
  have w := ((alg.tower_top L).mul (b.pow 2)).mul c.inv
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (ai.ne_zero _)), ← div_eq_mul_inv, mul_div_cancel_right₀ _ nz] at w
  exact tr w

end BSD.P8.Concord

end OAI.NumberTheory.BirchSwinnertonDyer
