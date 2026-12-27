module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Results

/-!
# Apply the geometry and period calculations over the two fields
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface

open Common BSDSpec.Ratio NumberField InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

/-- Reindex the period product as a product over real embeddings with one
extra factor for each complex place. -/
private theorem product [Places K] (ex : Exact K)
    (A : Curve K) (r : (K →+* ℝ) → ℝ) (c : ℝ)
    (hi : ∀ x, x ∈ A.toAV.integralLieZ ↔ IsIntegral ℤ (A.vec.symm x))
    (hr : ∀ i, Factor (A.bc i) (r i))
    (hc : ∀ w : InfinitePlace K, w.IsComplex → Factor (A.bc w.embedding) c) :
    Real.sqrt |(discr K : ℝ)| * A.toAV.period =
      (∏ i, r i) * c ^ nrComplexPlaces K := by
  classical
  let m (w : InfinitePlace K) := if hw : w.IsReal then r (embedding_of_isReal hw) else c
  have hm (w) : Local A w (m w) := ⟨fun hw => by unfold m; rw [_root_.dite_eq_left hw]; exact hr _,
    fun hw => by unfold m; rw [_root_.dite_eq_right (not_isReal_iff_isComplex.mpr hw)]; exact hc w hw⟩
  rw [ex A _ hi hm, prod_eq_prod_mul_prod]

  congr 1
  · let f (w : {_w : InfinitePlace K // IsReal _w}) := embedding_of_isReal w.prop
    have hf : Function.Injective f := by
      rintro ⟨w,hw⟩ ⟨v,hv⟩ e
      change embedding_of_isReal hw = embedding_of_isReal hv at e
      apply Subtype.ext
      change w = v
      ext x
      rw [← norm_embedding_of_isReal hw, e, norm_embedding_of_isReal]
    have bij : Function.Bijective f := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      exact ⟨hf, le_antisymm (Fintype.card_le_of_injective _ hf) (by
        rw [← Nat.card_eq_fintype_card]; exact Fields.real_card_le K)⟩
    exact Fintype.prod_equiv (Equiv.ofBijective f bij) _ _ (fun w => _root_.dite_eq_left w.prop)
  · unfold nrComplexPlaces
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_congr rfl (fun w _ => _root_.dite_eq_right (not_isReal_iff_isComplex.mpr w.prop))

variable (s : BaseField K)

namespace BaseField

open P6.Star

section

variable [Places K]

private theorem period (ex : Exact K) (r : Roots K)
    (hi : ∀ x, x ∈ r.E.integralLieZ ↔ IsIntegral ℤ (dt r.W x)) :
    Real.sqrt 8 * r.E.period =
      (2 * (r.curve.bc s.pos).width) * (2 * (r.curve.bc s.neg).width) := by
  classical
  have h := product ex r.curve (fun i => 2 * (r.curve.bc i).width) 1 (by
      intro x; rw [r.vec_symm]; exact hi x) r.real_factor (fun w hw => by
        have : Nonempty {v : InfinitePlace K // IsComplex v} := ⟨⟨w,hw⟩⟩
        exact (ne_of_gt (show 0 < nrComplexPlaces K from Fintype.card_pos)
          s.signature.2).elim)
  have all : (Finset.univ : Finset (K →+* ℝ)) = {s.pos,s.neg} := by
    ext i; simp [s.pos_or_neg i]
  rw [all, Finset.prod_pair s.pos_ne_neg, one_pow, mul_one, s.discr_value] at h
  norm_num at h
  exact h

theorem period_E (ex : Exact K) :
    Real.sqrt 8 * s.E.period = (2*s.u) * (2*s.w) :=
  s.period ex _ s.mem_lie_E

theorem period_D (ex : Exact K) :
    s.D.period = s.E.period * s.T := by
  apply mul_left_cancel₀ (show Real.sqrt 8 ≠ 0 by positivity)
  rw [← mul_assoc, s.period_E ex]
  exact (s.period ex _ s.mem_lie_D).trans s.twist_factors

end

theorem pm_exhaust (i : K →+* ℂ) : i = s.plus ∨ i = s.minus := by
  classical
  have all : ({s.plus,s.minus} : Finset _) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      simp [s.pm, Embeddings.card, s.degree])
  have : i ∈ ({s.plus,s.minus} : Finset _) := by rw [all]; exact Finset.mem_univ _
  simpa using this

abbrev A := s.E.toAV.res ℚ
abbrev Z := s.D.toAV.res ℚ
variable (M) in
abbrev B := s.E.toAV.traceKernel M

private theorem disjoint : ¬ (s.E.toGS.bc s.plus).Isogenous (s.E.toGS.bc s.minus) :=
  s.not_isogenous _ _ s.pm

theorem noncm : ¬ CM s.E.spec :=
  not_cm s.er.curve _ _ s.disjoint

theorem conjugate (σ : K →+* K) (h : σ ≠ .id _) :
    ¬ s.E.toGS.GeomIsogenous (s.E.toGS.bc σ) := by
  intro h'
  have d : s.plus ≠ s.plus.comp σ := fun e =>
    h (RingHom.ext (fun x => s.plus.injective (DFunLike.congr_fun e.symm x)))
  exact s.not_isogenous _ _ d (h'.isogenous s.plus)

private theorem rat (X : GS ℚ) (i : K →+* ℂ) :
    (X.bc (algebraMap ℚ K)).bc i = X.bc (algebraMap ℚ ℂ) :=
  congrArg X.bc (Subsingleton.elim (i.comp _) _)

theorem foreign (X : GS ℚ) :
    ¬ s.E.toGS.GeomIsogenous (X.bc (algebraMap ℚ K)) := by
  intro h
  have p := h.isogenous s.plus
  have n := h.isogenous s.minus
  rw [rat] at p n
  exact s.disjoint (p.trans n.symm)

end BaseField

namespace Intersection

variable {s} (t : Intersection s M)
include t

open ComplexConjugate

/-- The complex place is above the negative embedding. Indeed all
extensions of the positive embedding are already real. -/
private theorem negative (w : InfinitePlace M) (hw : w.IsComplex) :
    w.embedding.comp (algebraMap K M) = s.minus := by
  apply (s.pm_exhaust _).resolve_left
  let : Algebra K ℂ := s.plus.toAlgebra
  let f (i : {i : M →+* ℝ // i.comp (algebraMap K M) = s.pos}) : M →ₐ[K] ℂ :=
    { (algebraMap ℝ ℂ).comp i.val with
      commutes' := fun x => congrArg (algebraMap ℝ ℂ) (DFunLike.congr_fun i.prop x) }
  have inj : Function.Injective f := fun _ _ h => Subtype.ext
    (RingHom.ext (fun x => (algebraMap ℝ ℂ).injective (DFunLike.congr_fun h x)))
  have surj : Function.Surjective f := by
    classical
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, by
      rw [AlgHom.card, t.degree, ← Nat.card_eq_fintype_card, t.card_pos]⟩).2
  intro e
  obtain ⟨i,h⟩ := surj { w.embedding with commutes' := DFunLike.congr_fun e }
  refine not_isReal_iff_isComplex.mpr hw (isReal_iff.mpr
    (ComplexEmbedding.isReal_iff.mpr (RingHom.ext (fun x => ?_))))
  have hx : w.embedding x = i.val x := (DFunLike.congr_fun h x).symm
  change conj (w.embedding x) = _
  rw [hx, Complex.conj_ofReal]

open scoped WeilSep

open CategoryTheory in
private theorem ker :
    Scalar (s.B M).toGS ∧
      ∃ p q : (s.B M).toGS.bc s.minus ⟶ s.E.toGS.bc s.minus, Joint p q := by
  classical
  obtain ⟨w,hw⟩ : {_w : InfinitePlace M // IsComplex _w} :=
    (Fintype.card_pos_iff.mp (show 0 < nrComplexPlaces M by rw [t.signature.2]; decide)).some
  obtain ⟨i,hi⟩ : {i : M →+* ℝ // i.comp (algebraMap K M) = s.neg} :=
    (Nat.card_pos_iff.mp (by rw [t.card_neg]; decide)).1.some
  let : Algebra K ℂ := s.minus.toAlgebra
  let a : M →ₐ[K] ℂ := { (algebraMap ℝ ℂ).comp i with
    commutes' := fun x => congrArg (algebraMap ℝ ℂ) (DFunLike.congr_fun hi x) }
  let b : M →ₐ[K] ℂ := { w.embedding with
    commutes' := DFunLike.congr_fun (t.negative w hw) }
  let σ : ℂ →ₐ[K] ℂ := { conj with commutes' := fun x => Complex.conj_ofReal _ }
  let c := σ.comp b
  have ha : σ.comp a = a := AlgHom.ext (fun x => Complex.conj_ofReal _)
  have hc : σ.comp c = b := AlgHom.ext (fun x => starRingEnd_self_apply _)
  have hbc : b ≠ c := fun e => not_isReal_iff_isComplex.mpr hw (isReal_iff.mpr
    (ComplexEmbedding.isReal_iff.mpr (congrArg AlgHom.toRingHom e.symm)))
  have hba : b ≠ a := fun e => hbc (by unfold c; rw [e, ha])
  have hca : c ≠ a := fun e => hba (by rw [← hc, e, ha])
  exact cubic s.E.toGS t.degree a b c hba hca hbc (σ : ℂ →+* ℂ)
    σ.comp_algebraMap (congrArg AlgHom.toRingHom ha) rfl
    (congrArg AlgHom.toRingHom hc) (scalar s.er.curve s.noncm _)

open BaseField

theorem geometry :
    Scalar s.A.toGS ∧ Scalar (s.B M).toGS ∧
    ¬ (s.A.toGS.bc (algebraMap ℚ K)).GeomIsogenous (s.B M).toGS := by
  obtain ⟨sa,_,_,ha⟩ := quadratic s.degree s.er.curve
    s.plus.toRatAlgHom s.minus.toRatAlgHom
    (fun e => s.pm (congrArg AlgHom.toRingHom e)) s.disjoint
  obtain ⟨sb,_,_,hb⟩ := t.ker
  refine ⟨sa,sb,fun h => ?_⟩
  have hh := h.isogenous s.minus
  rw [rat] at hh
  exact different (s.er.curve.bc s.plus) (s.er.curve.bc s.minus) s.disjoint ha hb hh

variable [Places M]

open P6.Star in
private theorem product_em (ex : Exact M) :
    Real.sqrt |(discr M : ℝ)| * (s.EM M).period =
      ((2*s.u)*(2*s.w))^3 * (s.T / 2) := by
  let i := algebraMap K M
  let A := s.er.curve.bc i
  let r (j : M →+* ℝ) := 2 * (s.er.curve.bc (j.comp i)).width
  have hi (x) : x ∈ A.integralLieZ ↔ IsIntegral ℤ (A.vec.symm x) := by
    have e : dt (s.emr M).W x = A.vec.symm x := by
      obtain ⟨z,rfl⟩ := A.vec.surjective x
      rw [LinearEquiv.symm_apply_apply]
      exact s.er.vec_bc _ _
    rw [← e]
    exact t.mem_lie_EM _
  have hr (j) : Factor (A.bc j) (r j) := by
    unfold A; rw [Curve.bc_bc]; exact s.er.real_factor _
  have hc (w : InfinitePlace M) (hw : w.IsComplex) :
      Factor (A.bc w.embedding) (2*s.w*s.h) := by
    unfold A i
    rw [Curve.bc_bc, t.negative w hw]
    exact s.complex_factor
  change Real.sqrt _ * A.period = _
  rw [product ex A r _ hi hr hc, t.signature.2, pow_one, ← s.extension_factors]
  obtain ⟨c⟩ := t.chart
  rw [← Equiv.prod_comp (Equiv.ofBijective _ ⟨c.inj,c.surj⟩) r]
  change (∏ n, 2 * (s.er.curve.bc ((c.v n).comp (algebraMap K M))).width) * _ = _
  simp [Fin.prod_univ_four, c.v_comp, u, w, pow_succ]

theorem period_EM [Places K] (ex : Exact K) (ex' : Exact M) :
    Real.sqrt 367 * (s.EM M).period = s.E.period^3 * (s.T / 2) := by
  have h := t.product_em ex'
  have d : Real.sqrt |(discr M : ℝ)| = Real.sqrt 8 ^ 3 * Real.sqrt 367 := by
    rw [show (3:ℕ)=2+1 from rfl, pow_succ, pow_two,
      ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), t.discr_value]
    norm_num
  rw [d, ← s.period_E ex, mul_pow, mul_assoc, mul_assoc] at h
  exact mul_left_cancel₀ (by positivity) h

end Intersection
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
