module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Surface.Surface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Intersection.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Leading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BRes
import OAI.NumberTheory.BirchSwinnertonDyer.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Ranks
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Monomial.Monomial

/-!
# Horizontal cubic: leading coefficient relations, and assembly
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Surface

open Common BSDSpec BSDSpec.Ratio BSDSpec.Surface BSDSpec.Abelian P4

variable {K M : Type} [Field K] [NumberField K] [Places K]
  [Field M] [NumberField M] [Places M] [Algebra K M]

/-! ## Relative leading coefficients -/

def value (X : AV K) : ℝ :=
  X.B * Real.exp (Basin.chosen.degree (X.res ℚ).toGS)

theorem val_pos (X : AV K) : 0 < value X :=
  mul_pos X.B_pos (Real.exp_pos _)

theorem leading (X : AV K) :
    HasLead X.euler.L X.rank (value X) := by
  let i : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  rw [value, ← Basin.chosen.δ_bc _ i.toRingHom]
  exact P7.leading_rel ..

theorem stamp (X : AV K) {d r} (hd : X.dim = d) (hr : X.rank = r) :
    Stamp X.spec d r (value X) where
  av := X.spec_isAV
  footing := footing X
  dim := X.spec_dim.trans hd
  rank := hr
  pos := val_pos _
  leading := by
    rw [X.spec_euler, ← hr]
    exact hasLeading_ofCovariant _ (leading X)

/-! ## Restriction -/

variable (K)

theorem res_L (X : AV M) (z : ℂ) (hz : 1 / 2 < z.re) :
    (X.res K).euler.L z = X.euler.L z := by
  rw [X.res_euler K]
  exact X.eulerCompatible.good.L_induce K (by linarith)

omit [Places K] [Places M] in
theorem res_dim (X : AV M) :
    (X.res K).dim = Module.finrank K M * X.dim := by
  rw [← X.toGS.finrank_lie, Module.finrank_mul_finrank,
    ← (X.resLie K).finrank_eq]
  exact (X.res K).finrank_lie.symm

theorem res_stamp (X : EC M) (hd : Module.finrank K M = 2) (hr : X.rank = 0) :
    Stamp (X.toAV.res K).spec 2 0 (value X.toAV) := by
  have hv := (leading (X.toAV.res K)).congr (res_L K _)
  rw [← Complex.ofReal_injective (hv.unique (leading X.toAV)).2]
  exact stamp _ (by rw [res_dim, hd, X.dim_eq_one, mul_one]) (by rw [AV.rank_res, hr])

variable {K} (M)

/-- The product identity, hence also the rank identity (by uniqueness). -/
theorem kernel (X : AV K) :
    let Y := X.traceKernel M
    let R := X.bc (algebraMap K M)
    Y.dim + X.dim = Module.finrank K M * X.dim ∧
    Y.rank + X.rank = R.rank ∧
    value X * value Y = value R := by
  intro Y R
  have h := X.traceKernel_isogenous M
  have he : (R.res K).euler = Y.euler * X.euler :=
    h.euler_eq.symm.trans (GS.euler_prod ..)
  have same (z : ℂ) (hz : 1 / 2 < z.re) :
      Y.euler.L z * X.euler.L z = R.euler.L z := by
    rw [← res_L K R z hz, he]
    exact (Y.eulerCompatible.good.L_mul X.eulerCompatible.good (by linarith)).symm
  obtain ⟨hr,hv⟩ := (((leading Y).mul (leading X)).congr same).unique (leading R)
  rw [mul_comm (value X)]
  exact ⟨by rw [← Y.dim_prod X, h.dim_eq, res_dim, AV.dim_bc],
    by exact_mod_cast hr, by exact_mod_cast hv⟩

/-! ## Discrepancy cancellations -/

theorem bc_ratio (X : AV K) :
    let R := X.bc (algebraMap K M)
    value R / value X ^ Module.finrank K M = R.B / X.B ^ Module.finrank K M := by
  intro R
  let i := (IsAlgClosed.lift : M →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  have deg : Basin.chosen.degree (R.res ℚ).toGS =
      Module.finrank K M * Basin.chosen.degree (X.res ℚ).toGS := by
    rw [← Basin.chosen.δ_bc _ i, ← Basin.chosen.δ_bc _ (i.comp (algebraMap K M)),
      ← Module.finrank_mul_finrank ℚ K M, Nat.cast_mul, mul_comm (Module.finrank ℚ K : ℝ),
      mul_assoc]
    rfl
  rw [value, value, deg, Real.exp_nat_mul, mul_pow, mul_div_mul_right]
  exact pow_ne_zero _ (Real.exp_pos _).ne'

theorem twist_ratio (X Y : AV K) {b : K} (h : Twist X.spec Y.spec b) :
    value Y / value X = Y.B / X.B := by
  have iso : X.toGS.GeomIsogenous Y.toGS := by
    obtain ⟨_,_,_,f,_,hf,_⟩ := h
    exact GS.Isogenous.of_iso (GS.isoOfBijective (Points.homEquiv _ _ f) hf)
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  have he : Basin.chosen.δ (X.bc i) = Basin.chosen.δ (Y.bc i) :=
    Basin.chosen.δ_eq_of_isogenous (iso.isogenous i)
  rw [value, value, ← Basin.chosen.δ_bc _ i, ← Basin.chosen.δ_bc _ i,
    he, mul_div_mul_right]
  exact (Real.exp_pos _).ne'

variable {M}

/-! ## Rectangle and frame. Thus the shape is transcendental via Ratio. -/

private theorem frame {A : Points ℝ} {t : ℝ} (h : Rectangle A t) : ∃ b, Frame (A := A) b t := by
  obtain ⟨_,p,b,D,k⟩ := h
  refine ⟨b,p,D,fun z => ?_⟩
  simp_rw [k]
  constructor
  · rintro ⟨n,hn,x,y,e⟩
    refine ⟨x/n,y/n,?_⟩
    push_cast
    have : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    linear_combination e
  · rintro ⟨x,y,rfl⟩
    refine ⟨x.den*y.den, mul_pos x.den_pos y.den_pos, x.num*y.den, y.num*x.den, ?_⟩
    rw [Rat.cast_def (q := x), Rat.cast_def (q := y)]
    push_cast
    field_simp

omit [Places K] in
open NumberField InfinitePlace in
theorem shape_trans (s : BaseField K) : Transcendental ℚ s.T := by
  have hr : ComplexEmbedding.IsReal s.minus :=
    ComplexEmbedding.isReal_iff.mpr (RingHom.ext (fun x => Complex.conj_ofReal _))
  let w : RealPlace K := ⟨.mk s.minus, ⟨_, hr, rfl⟩⟩
  have e : s.minus = w.val.embedding := by
    have := mk_eq_iff.mp (show InfinitePlace.mk s.minus = _ from (mk_embedding w.val).symm)
    rwa [ComplexEmbedding.isReal_iff.mp hr, or_self] at this
  have f : realMap w = s.neg := RingHom.ext (fun x => Complex.ofReal_injective
    ((embedding_of_isReal_apply w.prop x).trans (DFunLike.congr_fun e.symm x)))
  have box : Rectangle (real s.E.spec w) s.T := by rw [real, f]; exact s.rectangle
  obtain ⟨b,h⟩ := frame box
  exact mt ((Ratio.theorem_proved.curves s.er.curve.elliptic).cm w b _ h).2.mpr s.noncm

private theorem trans_mul {x y : ℝ} (hx : Transcendental ℚ x)
    (hy : y ∈ algebraicClosure ℚ ℝ) (pos : 0 < y) : Transcendental ℚ (x*y) := by
  intro h
  apply hx
  rw [← mem_algebraicClosure_iff, ← mul_div_cancel_right₀ x pos.ne']
  exact div_mem (mem_algebraicClosure_iff.mpr h) hy

open Intersection

variable (s : BaseField K)

theorem independent_twist (ex : Exact K) :
    Transcendental ℚ (s.D.B / s.E.B) := by
  rw [b_twist s ex]
  exact trans_mul (shape_trans s) (div_mem (natCast_mem ..) (natCast_mem ..))
    (div_pos (sha_pos _) (sha_pos _))

variable {s} (t : Intersection s M)

theorem independent_ratio (ex : Exact K) (ex' : Exact M) :
    Transcendental ℚ ((s.EM M).B / (t.H * s.E.B^3)) := by
  have sq : Real.sqrt 367 ∈ algebraicClosure ℚ ℝ :=
    mem_algebraicClosure_iff.mpr (.of_pow (by decide : 0 < 2) (by
      rw [Real.sq_sqrt (by norm_num), ← mem_algebraicClosure_iff]
      exact ofNat_mem ..))
  rw [b_ratio t ex ex', mul_comm (32:ℝ), mul_div_assoc]
  refine trans_mul (trans_mul (shape_trans s) (div_mem (ofNat_mem ..) sq) (by positivity))
    (div_mem (natCast_mem ..) (mul_mem (pow_mem (natCast_mem ..) _)
      (pow_mem (natCast_mem ..) _))) (div_pos (sha_pos _) (mul_pos
        (pow_pos ?_ _) (pow_pos (sha_pos _) _)))
  exact_mod_cast t.index_reg.1.pos

/-! ## Comparison -/

theorem compare (ex : Exact K) (ex' : Exact M) :
    t.scene.Comparison (value s.E.toAV) (value s.D.toAV) (value (s.B M)) t.H s.T := by
  obtain ⟨dim,rank,vals⟩ := kernel M s.E.toAV
  rw [t.degree,s.E.dim_eq_one] at dim
  have rd : (s.B M).rank = 1 := by
    rw [s.rankE, add_zero] at rank
    exact rank.trans t.rankEM
  have cmp : value s.E.toAV * value (s.B M) / value s.E.toAV^3 =
      (s.EM M).B / s.E.B^3 := by
    rw [vals, ← t.degree]; exact bc_ratio M _
  have rel : value (s.B M) / (t.H * value s.E.toAV^2) =
      (s.EM M).B / (t.H * s.E.B^3) := by
    rw [mul_comm t.H, mul_comm t.H, div_mul_eq_div_div, div_mul_eq_div_div _ _ t.H,
      ← cmp, show (3:ℕ)=2+1 from rfl, pow_succ' _ 2,
      mul_div_mul_left _ _ (val_pos _).ne']
  have tw := twist_ratio _ _ s.twist
  exact {
    a_lead := res_stamp ℚ _ s.degree s.rankE
    z_lead := res_stamp ℚ _ s.degree s.rankD
    c_lead := by
      rw [t.B]
      exact stamp _ (Nat.add_right_cancel dim) rd
    e_lead := stamp _ s.E.dim_eq_one s.rankE
    d_lead := stamp _ s.D.dim_eq_one s.rankD
    em_lead := by rw [vals]; exact stamp _ (s.EM M).dim_eq_one t.rankEM
    height := t.height
    positive := t.H_pos
    shape := t.scene_shape
    comparison := by
      change _ = (s.EM M).spec.B / s.E.spec.B^3
      rw [(s.EM M).spec_B, s.E.spec_B]
      exact cmp
    shape_trans := shape_trans _
    ratio := rel.trans (b_ratio t ex ex')
    ratio_trans := rel.symm ▸ independent_ratio t ex ex'
    twist_ratio := tw.trans (b_twist s ex)
    twist_trans := tw.symm ▸ independent_twist s ex
  }

/-! ## Absolute independence -/

open IntermediateField Set

private theorem pair (L : IntermediateField Qbar ℂ) {x y : ℂ}
    (hx : Transcendental L x) (hy : Transcendental Qbar (y/x))
    (hm : y/x ∈ L) :
    AlgebraicIndependent Qbar ![x,y] := by
  let u (_ : Unit) := y/x
  let v (_ : Unit) := x
  let R := adjoin Qbar (range u)
  have le : R ≤ L := adjoin_le_iff.mpr (by rintro _ ⟨_,rfl⟩; exact hm)
  let := (IntermediateField.inclusion le).toAlgebra
  have : IsScalarTower R L ℂ := .of_algebraMap_eq (fun _ => rfl)
  have ai : AlgebraicIndependent Qbar (Sum.elim v u) :=
    AlgebraicIndependent.sumElim (algebraicIndependent_unique_type_iff.mpr hy)
      (algebraicIndependent_unique_type_iff.mpr
        (transcendental_adjoin_iff.mp (hx.of_tower_top R)))
  have field : adjoin Qbar (range ![x,y]) = adjoin Qbar (range (Sum.elim v u)) := by
    apply le_antisymm <;> apply adjoin_le_iff.mpr
    · rintro _ ⟨i,rfl⟩
      have a := subset_adjoin Qbar _ (mem_range_self (f := Sum.elim v u) (.inl ()))
      fin_cases i
      · exact a
      · change y ∈ _
        have nz : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
        rw [← div_mul_cancel₀ y nz]
        exact mul_mem (subset_adjoin _ _ ⟨.inr (),rfl⟩) a
    · rintro _ ⟨(_|_),rfl⟩
      · exact subset_adjoin _ _ ⟨0,rfl⟩
      · exact div_mem (subset_adjoin _ _ ⟨1,rfl⟩) (subset_adjoin _ _ ⟨0,rfl⟩)
  apply Monomial.ai_of_trdeg
  rw [field, Monomial.trdeg_ai ai]
  simp [Cardinal.mk_fintype]

private theorem v_zero (E : EC K) (report : Report E.spec) (hr : E.rank = 0) :
    v E.spec = E.B := by
  obtain ⟨X⟩ := E.spec_isAV.nonempty_arithmetic
  rw [(report.value X).1, X.B_eq E.toAV, E.spec_isAV.stable.regulator X.Z,
    E.spec_regulator, reg_zero E hr, div_one]

variable (s) in
theorem absolute (ex : Exact K) : AlgebraicIndependent Qbar ![
    (s.A.spec.B : ℂ), (s.Z.spec.B : ℂ)] := by
  rw [s.A.spec_B, s.Z.spec_B, s.E.B_res, s.D.B_res]
  have rep := Ratio.theorem_proved.curves s.er.curve.elliptic
  apply pair (relatives s.E.spec)
  · rw [← v_zero s.E rep s.rankE]
    exact rep.transcendence
  · rw [← Complex.ofReal_div]
    have : Algebra.IsAlgebraic ℚ Qbar := algebraicClosure.isAlgebraic _ _
    let i := (algebraMap ℝ ℂ).toRatAlgHom
    exact fun h => independent_twist s ex ((isAlgebraic_algHom_iff i i.injective).mp
      (h.restrictScalars ℚ))
  · let d : Sample s.E.spec := ⟨K, s.b, s.D.spec, s.twist⟩
    apply subset_adjoin
    refine ⟨d, ?_⟩
    change ((v s.D.spec / v s.E.spec ^ Module.finrank K K : ℝ) : ℂ) = _
    rw [v_zero s.D (Ratio.theorem_proved.curves s.dr.curve.elliptic) s.rankD,
      v_zero s.E rep s.rankE, Module.finrank_self, pow_one, Complex.ofReal_div]

theorem results (ex : Exact K) (ex' : Exact M) : t.scene.Results where
  geometry := t.scene_geometry
  numbers := t.numbers
  ratios := ⟨_,_,_,_,_,compare t ex ex'⟩
  absolute := absolute s ex

end BSD.P5.Surface

namespace BSDSpec.Surface
open BSD.P5.Surface

public theorem theorem_proved : Theorem where
  base := by
    obtain ⟨_, _, _, ⟨s⟩⟩ := BaseField.inhabited_field
    exact ⟨_, inferInstance, inferInstance, s.b, s.eqn, s.degree⟩
  cut b h := by
    obtain ⟨_, _, _, _, ⟨t⟩⟩ := BaseField.intersection ⟨b,h.1,h.2⟩
    exact ⟨_, inferInstance, inferInstance, inferInstance, t.α, t.eqn, t.degree⟩
  example_case {K M} _ _ _ _ _ b α hb ha := by
    let s : BaseField K := ⟨b,hb.1,hb.2⟩
    let t : Intersection s M := ⟨α,ha.1,ha.2⟩
    obtain ⟨_,ex⟩ := exists_exact K
    obtain ⟨_,ex'⟩ := exists_exact M
    exact ⟨t.fields, t.scene, results t ex ex'⟩

end BSDSpec.Surface

end OAI.NumberTheory.BirchSwinnertonDyer
