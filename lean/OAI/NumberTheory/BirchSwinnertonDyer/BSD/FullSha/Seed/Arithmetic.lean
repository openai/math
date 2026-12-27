module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.HouseAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.VectorGrowth.VectorGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.SmallBasis.Basis

/-!
# Two Minkowski lemmas and rounding
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed

open P2 NumberField
open Pole.VectorGrowth

private theorem log_nonneg (F : Level) : 0 ≤ Real.log (Module.finrank ℚ F) :=
  Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=F))

private theorem coe_integral {F : Level} {a : F} (ha : IsIntegral ℤ a) :
    IsIntegral ℤ (a:Qbar) :=
  (isIntegral_algebraMap_iff (A := F) (B := Qbar)).mpr ha

theorem small_basis : ∃ C : ℝ, ∀ F : Level,
    Submodule.span ℚ {a : F | House (C * (1 + Real.log (Module.finrank ℚ F) + F.logRootDisc)) (a:Qbar)} = ⊤ := by
  refine ⟨12, fun F => ?_⟩
  set H := 12 * (1 + Real.log (Module.finrank ℚ F) + F.logRootDisc)
  have h : 12 * (1 + F.logRootDisc) ≤ H := by unfold H; linarith [log_nonneg F]
  rw [eq_top_iff, ← SmallBasis.span_box h]
  refine Submodule.span_mono fun a ha =>
    House.mk ?_ (integral_iff_above.mp (coe_integral ha.1))
  intro u hu
  obtain ⟨v,hv⟩ := hu.res F
  rw [u.abs_coe, hv]
  change ‖algebraMap F v.Completion a‖ ≤ _
  rw [v.norm_eq]
  exact ha.2 _

section Scalar

variable {F : Level} {ι : Type} [Fintype ι]

private lemma width_split {p : Pole} (hp : p.AtLevel F) (h : p.IsPin) :
    p.width * Module.finrank ℚ F =
      (∑ᶠ v : FPlace F, p.down F (.finite v) * v.localDegree) +
        ∑ w : InfinitePlace F, w.mult * p.down F (.infinite (IPlace.equivInfinite.symm w)) := by
  have eq := hp.width_pin
  rw [h.pin_eq] at eq
  rw [eq, finsum_mul]
  let t (v : Place F) := p.down F v * (v.localDegree : ℝ)
  have e (v : Place F) : p.down F v * F.mass v * Module.finrank ℚ F = t v := by
    rw [mul_assoc, Level.mass, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  simp_rw [e]
  rw [Place.finsum_split t ((p.finite_support_down F).subset (Function.support_mul_subset_left ..)),
    ← finsum_eq_sum_of_fintype, ← finsum_comp_equiv IPlace.equivInfinite]
  congr 1
  refine finsum_congr fun v => ?_
  change p.down F (.infinite v) * (v.localDegree : ℝ) = _
  rw [v.localDegree_eq_mult, Equiv.symm_apply_apply, mul_comm]
  rfl

private lemma finite_eq (z : ι → F) (hz : z ≠ 0) (v : FPlace F) :
    Real.log (⨆ i, (FPlace.equivFinite v) (z i)) =
      (Pole.vecGrowth fun i => (z i:Qbar)).down F (.finite v) * v.localDegree := by
  let f := fun i => (z i:Qbar)
  have hf : f ≠ 0 := fun e => hz (funext fun i => Subtype.ext (congrFun e i))
  rw [Pole.down_eq]
  let u := F.above (.finite v)
  let a := Pole.vecGrowth f (.inl u)
  obtain ⟨i,hi : Real.exp a = _⟩ := vecGrowth_attain hf u
  have eq (i) : (FPlace.equivFinite v) (z i) = u.abs (f i) ^ v.localDegree := by
    unfold f u
    rw [← v.norm_pow_localDegree', AbsPlace.abs_coe, Level.res_above]
  have m : (⨆ i, (FPlace.equivFinite v) (z i)) = Real.exp a ^ v.localDegree := by
    let : Nonempty ι := ⟨i⟩
    refine le_antisymm (ciSup_le fun j => ?_) ?_
    · rw [eq]
      exact pow_le_pow_left₀ (u.abs.nonneg _) (vecGrowth_fits f j u) _
    · rw [hi, ← eq]
      exact le_ciSup (Set.finite_range (fun i => FPlace.equivFinite v (z i))).bddAbove i
  rw [m, Real.log_pow, Real.log_exp, mul_comm]

private lemma budget {z : ι → F} (hz : z ≠ 0) (d : ℕ) (C : ℝ)
    (hc : 1 + F.logRootDisc < C) :
    let p := Pole.vecGrowth fun i => (z i : Qbar)
    d * (∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (z i))) +
      Real.log |(discr F:ℝ)| + Module.finrank ℚ F <
    ∑ w : InfinitePlace F, w.mult *
      (C + d*p.width - d*p.down F (.infinite (IPlace.equivInfinite.symm w))) := by
  intro p
  have n : 0 < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have l := mul_lt_mul_of_pos_right hc n
  rw [add_mul, Level.logRootDisc, div_mul_cancel₀ _ n.ne'] at l
  have eq := width_split (vecGrowth_atLevel z) (isPin_vecGrowth _)
  rw [← finsum_comp_equiv FPlace.equivFinite]
  simp_rw [finite_eq z hz]
  simp_rw [mul_sub, mul_left_comm (b := (d:ℝ))]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  linarith only [l, congrArg (fun x : ℝ => d*x) eq]

private lemma integral_scalar (z : ι → F) (hz : z ≠ 0)
    (zi : ∀ i, IsIntegral ℤ (z i)) (d : ℕ) (C : ℝ)
    (hc : 1 + F.logRootDisc < C) :
    let p := Pole.vecGrowth fun i => (z i : Qbar)
    ∃ a : F, a ≠ 0 ∧ Pole.growth a + d • p ≤ (C + d*p.width) • Pole.H := by
  intro p
  let x (i : ι) : 𝓞 F := ⟨_,zi i⟩
  have hx : x ≠ 0 := fun e => hz (funext fun i => congrArg Subtype.val (congrFun e i))
  obtain ⟨a,hn,hi,hw⟩ := SmallBasis.tuple_scalar hx d
    (fun w => C + d*p.width - d*p.down F (.infinite (IPlace.equivInfinite.symm w)))
    (budget hz d C hc)
  have hf : (fun i => (z i : Qbar)) ≠ 0 := fun e => hz (funext fun i => Subtype.ext (congrFun e i))
  refine ⟨a,hn,?_⟩
  rintro (u|t)
  · rw [Pole.add_apply, Pole.growth_inl, Pole.nsmul_apply, nsmul_eq_mul, Pole.smul_apply, Pole.H_inl]
    have ap := u.abs.pos_iff.mpr (show (a:Qbar) ≠ 0 by simpa)
    split
    · rename_i hu
      obtain ⟨v,hv⟩ := hu.res F
      have g := hw (IPlace.equivInfinite v)
      rw [Equiv.symm_apply_apply, ← hv, (vecGrowth_atLevel z).down_res] at g
      rw [mul_one, ← le_sub_iff_add_le, Real.log_le_iff_le_exp ap,
        AbsPlace.abs_coe, hv]
      exact (v.norm_eq _).trans_le g.le
    · rename_i hu
      obtain ⟨i,e : Real.exp (p (.inl u)) = u.abs (z _ : Qbar)⟩ := vecGrowth_attain hf u
      have g : u.abs ((a:Qbar) * (z i:Qbar)^d) ≤ 1 := AbsPlace.abs_le_one hu (coe_integral (hi i))
      rw [mul_zero, ← Real.exp_le_exp, Real.exp_zero, Real.exp_add, Real.exp_log ap, Real.exp_nat_mul, e,
        ← map_pow, ← map_mul]
      exact g
  · simp [p, Pole.isPin_H t]

end Scalar

theorem scalar : ∃ C : ℝ, ∀ F : Level, ∀ (I : Type) [Fintype I] (z : I → Qbar),
    z ≠ 0 → (∀ i, z i ∈ F.toIntermediateField) → ∀ d : ℕ,
    ∃ a ∈ F.toIntermediateField, a ≠ 0 ∧ Pole.growth a + d • Pole.vecGrowth z ≤
      (C * (1 + Real.log (Module.finrank ℚ F) + F.logRootDisc) +
        d * (Pole.vecGrowth z).width) • Pole.H := by
  refine ⟨2, fun F I _ z hz h d => ?_⟩
  let y (i : I) : F := ⟨_,h i⟩
  obtain ⟨m,hm⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) Finset.univ y
  let b : F := m.val
  have bn : b ≠ 0 := by simp [b]
  have bq : (b:Qbar) ≠ 0 := by simpa
  have yn : y ≠ 0 := fun e => hz (funext fun i => congrArg Subtype.val (congrFun e i))
  have yi (i) : IsIntegral ℤ ((b • y) i) := by
    obtain ⟨c,hc⟩ := hm i (Finset.mem_univ _)
    change (c:F) = (b • y) i at hc
    rw [← hc]; exact c.property
  set C := 2 * (1 + Real.log (Module.finrank ℚ F) + F.logRootDisc)
  obtain ⟨a,ha,g⟩ := integral_scalar (b • y) (smul_ne_zero bn yn) yi d C (by
    unfold C; linarith [log_nonneg F, F.logRootDisc_nonneg])
  have aq : (a:Qbar) ≠ 0 := by simpa
  have e : (fun i => ((b • y) i:Qbar)) = (b:Qbar) • z := rfl
  rw [e, width_vecGrowth_smul bq, vecGrowth_smul hz bq, smul_add] at g
  refine ⟨_, mul_mem a.property (pow_mem b.property d), mul_ne_zero aq (pow_ne_zero _ bq), ?_⟩
  rw [Pole.growth_mul aq (pow_ne_zero _ bq), Pole.growth_pow, add_assoc]
  exact g

section Rounding

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem basis_of_span {S : Set V} (h : Submodule.span ℚ S = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ V)) ℚ V, ∀ i, b i ∈ S := by
  let b := Module.Basis.ofSpan h.ge
  refine ⟨b.reindex (b.indexEquiv (Module.finBasis ℚ V)),fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset h.ge ⟨_,rfl⟩

omit [FiniteDimensional ℚ V] in
private lemma span_bound {q} (u : Above q) {R : ℝ} (hp : 0 ≤ R)
    (f : V →ₗ[ℚ] Qbar) {S : Set V} (h : ∀ x ∈ S, u.abs (f x) ≤ R)
    {x : V} (hx : x ∈ Submodule.span ℤ S) : u.abs (f x) ≤ R := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simpa
  | add _ _ _ _ ih ik => rw [map_add]; exact u.add_le ih ik
  | smul m _ _ ih =>
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
    exact u.mul_le ih (AbsPlace.abs_intCast_le_one u.not_isArch m)

theorem round_tuple {ι : Type} (coord : ι → V →ₗ[ℚ] Qbar) {S : Set V}
    (h : Submodule.span ℚ S = ⊤) {C : ℝ} (hb : ∀ x ∈ S, ∀ i, House C (coord i x))
    (x : V) (hx : ∀ i q (u : Above q), u.abs (coord i x) ≤ 1) :
    ∃ y ∈ Submodule.span ℤ S, ∀ i, House (C + Real.log (Module.finrank ℚ V)) (coord i (x-y)) := by
  obtain ⟨b,hm⟩ := basis_of_span h
  let y := ∑ j, ⌊b.repr x j⌋ • b j
  have hy : y ∈ Submodule.span ℤ S :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (hm j))
  have eq : x - y = ∑ j, Int.fract (b.repr x j) • b j := by
    simp_rw [Int.fract, sub_smul, Int.cast_smul_eq_zsmul, Finset.sum_sub_distrib, b.sum_repr]
    rfl
  refine ⟨y,hy,fun i => House.mk ?_ ?_⟩
  · intro u hu
    rw [eq, map_sum, Real.exp_add, mul_comm]
    refine (u.abs.sum_le ..).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp C) ?_).trans ?_
    · intro j _
      rw [map_smul, Rat.smul_def, map_mul, hu.abs_ratCast]
      apply (mul_le_of_le_one_left (u.abs.nonneg _) ?_).trans ((hb _ (hm j) i).arch hu)
      exact_mod_cast abs_le.mpr ⟨by linarith [Int.fract_nonneg (b.repr x j)],
        (Int.fract_lt_one (b.repr x j)).le⟩
    · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rcases le_or_gt (Module.finrank ℚ V : ℝ) 0 with hz|hz
      · exact hz.trans (Real.exp_pos _).le
      · exact (Real.exp_log hz).ge
  · intro q u
    rw [map_sub]
    exact u.sub_le (hx i q u) (span_bound u zero_le_one (coord i)
      (fun z hz => (hb z hz i).above u) hy)

theorem round_scalar {E : IntermediateField ℚ Qbar} [FiniteDimensional ℚ E] {C D : ℝ}
    (h : Submodule.span ℚ {a : E | House C (a:Qbar)} = ⊤)
    (m : E) (hn : m ≠ 0) (hm : House D (m:Qbar))
    (x : E) (hx : ∀ q (u : Above q), u.abs (x:Qbar) ≤ 1) :
    ∃ y : E, House (C+D+Real.log (Module.finrank ℚ E)) (y:Qbar) ∧
      ∀ q (u : Above q), u.abs ((y:Qbar)-(x:Qbar)) ≤ u.abs (m:Qbar) := by
  let f := E.val.toLinearMap.comp (LinearMap.mulRight ℚ m)
  have e (z) : f z = ((z*m : E):Qbar) := rfl
  obtain ⟨z,hz,g⟩ := round_tuple (fun _ : Unit => f) h (fun _ ht _ => House.mul ht hm)
    (x/m) (by simpa only [e, div_mul_cancel₀ _ hn] using fun _ => hx)
  refine ⟨(x/m-z)*m,g (),fun q u => ?_⟩
  rw [sub_mul, div_mul_cancel₀ _ hn]
  change u.abs ((x:Qbar)-z*m-x) ≤ _
  rw [sub_right_comm, sub_self, zero_sub, map_neg_eq_map, mul_comm]
  exact u.mul_le le_rfl (span_bound u zero_le_one E.val.toLinearMap (fun _ ht => House.above ht u) hz)
end Rounding
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed
