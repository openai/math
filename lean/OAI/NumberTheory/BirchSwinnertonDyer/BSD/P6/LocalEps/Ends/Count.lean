module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reciprocity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base.Disc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends.Units

/-!
# Kummer count

Combining a uniformizer class and exponentials gives weight
minus the residue degree when using an integral basis.
More invariantly we relate the weight to the discriminant.

Weight convention includes all torsion of H¹.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
open Common Hodge Module Function ZWeight

variable {p : Nat.Primes} {ι : Type}
variable (K : Base p)

def expLine : K →ₗ[ℚ_[p]] (tateQ K p 1).H1 :=
  (bkExp K _).comp (((Tangent.mk K _).comp (DR.tate K 1).symm.toLinearMap).restrictScalars ℚ_[p])

def frame (π : Additive Kˣ) (d : ι → K) : Unit ⊕ ι → (tateQ K p 1).H1 :=
  Sum.elim (fun _ => tateQ.kummer p K.orientation π) (expLine K ∘ d)

section lifts
variable [Finite ι]
    {X M N E : Type} [AddCommGroup X] [Module ℤ_[p] X]
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N]
    [AddCommGroup E] [Module ℚ_[p] E]
    (g : X →ₗ[ℤ_[p]] M) (e : M ≃ₗ[ℤ_[p]] N)
    {f : N →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] E}

private lemma count_lifts [Module.Finite ℤ_[p] N]
    (hi : Injective g) (hs : Finite (M ⧸ g.range)) (hf : InvertsP f)
    (b : Basis ι ℤ_[p] X) {u : ι → E} (hu : ∀ i, f (e (g (b i))) = u i) :
    Based p f u ∧ weight p f u = alog p (M ⧸ g.range) := by
  let a := e.toLinearMap.comp g
  let q : (M ⧸ g.range) ≃ (N ⧸ a.range) :=
    (Submodule.Quotient.equiv _ _ e (LinearMap.range_comp g _).symm).toEquiv
  have ha : InvertsP (f.comp a) := by
    constructor
    · intro y
      obtain ⟨n,z,hz⟩ := hf.surj y
      let m := alog p (N ⧸ a.range)
      have := Finite.of_equiv _ q
      have h : p.val ^ m • z ∈ a.range := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Submodule.Quotient.mk_smul, Nat.cast_pow]
        exact FGP.pow_alog_smul ..
      obtain ⟨x,hx⟩ := h
      exact ⟨m+n,x,by rw [LinearMap.comp_apply, hx, map_nsmul, hz, pow_add, mul_smul]⟩
    · intro x hx
      obtain ⟨n,hn⟩ := hf.ker (show f (a x) = 0 from hx)
      exact ⟨n, (show Injective a from e.injective.comp hi) (by rw [map_nsmul, hn, map_zero])⟩
  have he : Based p f u := by
    have h : u = ha.basis b := funext fun i => by rw [ha.basis_apply, ← hu]; rfl
    rw [h]
    exact based hf _
  refine ⟨he, ?_⟩
  rw [he.weight_of_lifts_one (x := a ∘ b) hu, alog_congr p q,
    Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]

end lifts

section initial
open scoped LocalIntAlgebra IntAlg

variable (π : Additive Kˣ) (hπ : (LocalFld.ord K π.toMul).toAdd = 1)
local notation "Φ" => CRep.SHom.H1 (tateZ.inc K p 1)

private def sqScale : Unit ⊕ ι → ℚ_[p] := Sum.elim (fun _ => 1) (fun _ => (p : ℚ_[p])^2)

private lemma complete :
    ∃ e : PadicCompletion p (Additive Kˣ) ≃ₗ[ℤ_[p]] (tateZ K p 1).H1,
      ∀ x, Φ (e (PadicCompletion.of p x)) = tateQ.kummer p K.orientation x := by
  exact ⟨tateZ.kummerCompletion p K.orientation, fun x => by
    rw [tateZ.kummerCompletion_of, tateQ.kummer_apply]⟩

include hπ

private lemma initial [Fintype ι]
    (b : Basis ι ℤ_[p] (LocalInt K)) (d : ι → K) (hd : ∀ i, d i = b i) :
    Based p Φ (frame K π d) ∧ weight p Φ (frame K π d) = -(localDeg ℚ_[p] K : ℤ) := by
  obtain ⟨g,hg,hf,hc,h₀,h₁⟩ := chart K π hπ
  obtain ⟨e,he⟩ := complete K
  let B := (b.prod (Basis.singleton Unit ℤ_[p])).reindex (Equiv.sumComm ι Unit)
  let s := sqScale (p := p) (ι := ι)
  have hn i : s i ≠ 0 := by
    cases i
    · exact one_ne_zero
    · exact pow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
  have hu i : Φ (e (g (B i))) = s i • frame K π d i := by
    rw [show B _ = _ from Basis.reindex_apply .., Basis.prod_apply]
    cases i
    · simp [s,sqScale,frame,h₀,he]
    · rename_i i
      obtain ⟨y,hy,hlog,heq⟩ := h₁ (b i)
      change Φ (e (g (b i,0))) = (p : ℚ_[p])^2 • expLine K (d i)
      rw [heq, he, kummer_bkExp K y hy, hlog, hd, ← map_smul, Algebra.smul_def, map_pow,
        map_natCast, mul_neg, neg_neg, mul_comm _ ((p : K)^2)]
      rfl
  have := (tateZ K p 1).fg_H1_nonarch
  obtain ⟨hb,hw⟩ := count_lifts g e hg hf
    (show InvertsP Φ from (tateZ.lattice K p 1).invertsP_H1) B hu
  obtain ⟨h₁',h₂'⟩ := hb.scale (fun i => (s i)⁻¹) (fun i => inv_ne_zero (hn i))
  simp only [inv_smul_smul₀ (hn _)] at h₁' h₂'
  constructor
  · exact h₁'
  rw [h₂', hw, Finset.prod_inv_distrib, Padic.valuation_inv, Fintype.prod_sum_type]
  have r : finrank ℚ_[p] K = Fintype.card ι :=
    (LocalInt.finrank ℚ_[p] K).symm.trans (finrank_eq_card_basis b)
  simp [s, sqScale, Padic.valuation_pow]
  omega

theorem count [Fintype ι] [DecidableEq ι] (d : Basis ι ℚ_[p] K) :
    Based p Φ (frame K π d) ∧
      (Algebra.discr ℚ_[p] d).valuation - 2 * weight p Φ (frame K π d) =
        K.discVal + 2 * localDeg ℚ_[p] K := by
  have r : finrank ℤ_[p] (LocalInt K) = Fintype.card ι :=
    (LocalInt.finrank ℚ_[p] K).trans (finrank_eq_card_basis d)
  let b := (finBasisOfFinrankEq _ _ r).reindex (Fintype.equivFin ι).symm
  obtain ⟨c,hc,hc'⟩ := K.integralBasis_extends b
  obtain ⟨hb,hw⟩ := initial K π hπ b c hc
  let A := c.toMatrix d
  have hn : A.det ≠ 0 := (c.isUnit_det d).ne_zero
  have eq j : ∑ i, A i j • c i = d j := c.sum_repr _
  let M := Matrix.fromBlocks (1 : Matrix Unit Unit ℚ_[p]) 0 0 A
  have hd : M.det = A.det := by simp [M]
  have col j : frame K π d j = ∑ i, M i j • frame K π c i := by
    rw [Fintype.sum_sum_type]
    cases j with
    | inl j => simp [M, frame]
    | inr j =>
      simp [M, frame]
      rw [← eq, map_sum]; simp
  obtain ⟨h,h'⟩ := hb.change_matrix M col (hd ▸ hn)
  refine ⟨h, ?_⟩
  have ce : Matrix.vecMul c (A.map (algebraMap ℚ_[p] K)) = d := by
    ext j
    rw [← eq]
    exact Finset.sum_congr rfl (fun i _ => (mul_comm _ _).trans (Algebra.smul_def ..).symm)
  have de := Algebra.discr_of_matrix_vecMul c A
  rw [ce] at de
  rw [de, Padic.valuation_mul (pow_ne_zero _ hn) (Algebra.discr_not_zero_of_basis _ c),
    Padic.valuation_pow, h', hw, hd, K.discVal_eq c hc']
  ring

end initial
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
