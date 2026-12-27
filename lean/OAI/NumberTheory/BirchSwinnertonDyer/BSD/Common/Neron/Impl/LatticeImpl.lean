module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.SpecialImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal

/-!
# Lattice properties

Using a finite generating set that works at all but finitely many places.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl

open NumberField Module Filter

section Clearing

/-- Clearing denominators: given a multiplicatively hereditary condition with
an integer witness for each place and witness 1 cofinitely, find a common witness. -/
private lemma clear {I : Type} (P : I → ℤ → Prop)
    (hmul : ∀ i d e, P i d → P i (e*d))
    (h : ∀ i, ∃ d ≠ 0, P i d) (h1 : ∀ᶠ i in cofinite, P i 1) :
    ∃ d ≠ 0, ∀ i, P i d := by
  classical
  choose w hw hp using h
  let s : Finset I := Set.Finite.toFinset (s := {i | ¬ P i 1}) h1
  refine ⟨∏ i ∈ s, w i, Finset.prod_ne_zero_iff.mpr (fun i _ => hw i), fun i => ?_⟩
  by_cases hpi : P i 1
  · simpa only [mul_one] using hmul i 1 (∏ i ∈ s, w i) hpi
  · have : i ∈ s := Set.Finite.mem_toFinset _ |>.mpr hpi
    rw [← Finset.prod_erase_mul _ _ this]
    exact hmul _ _ _ (hp i)

variable {F V : Type} [NontriviallyNormedField F] [LocalFld F]
    [AddCommGroup V] [Module F V] [Module (LocalInt F) V]
    [IsScalarTower (LocalInt F) F V]

lemma smul_mem {L : Submodule (LocalInt F) V} {x : V} (hx : x ∈ L)
    {c : F} (hc : ‖c‖ ≤ 1) : c • x ∈ L := by
  let a : LocalInt F := ⟨c,hc⟩
  change (algebraMap _ F) a • x ∈ L
  rw [algebraMap_smul]
  exact L.smul_mem a hx

private lemma int_le (e : ℤ) {x : F} (hx : ‖x‖ ≤ 1) : ‖e • x‖ ≤ 1 :=
  (localSubring F).toSubring.zsmul_mem hx e

variable (p : Nat.Primes) [NormedAlgebra ℚ_[p] F]

omit [LocalFld F] in
lemma shrink (x : F) : ∃ n : ℕ, ‖(p.val : F)^n * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp : ‖(p.val : F)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap, norm_one, mul_one]
    exact Padic.norm_p_lt_one
  have hx := norm_pos_iff.mpr hx
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hx) hp
  refine ⟨n, ?_⟩
  rw [norm_mul, norm_pow, ← le_div_iff₀ hx]
  exact hn.le

include p

omit [LocalFld F] in
private lemma clear_one (x : F) : ∃ d : ℤ, d ≠ 0 ∧ ‖d • x‖ ≤ 1 := by
  obtain ⟨n,hn⟩ := shrink p x
  exact ⟨(p.val : ℤ)^n, pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero), by
    simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_natCast]⟩

private lemma into_lattice {L : Submodule (LocalInt F) V}
    (h : IsBaseChange F L.subtype) (x : V) : ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ L := by
  induction x using h.inductionOn with
  | tmul y => exact ⟨1, one_ne_zero, by rw [one_smul]; exact y.2⟩
  | add x y hx hy =>
    obtain ⟨d,hnd,hd⟩ := hx
    obtain ⟨e,hne,he⟩ := hy
    refine ⟨d*e,mul_ne_zero hnd hne, ?_⟩
    rw [smul_add, mul_smul d e y, mul_comm d, mul_smul]
    exact L.add_mem (L.toAddSubgroup.zsmul_mem hd _) (L.toAddSubgroup.zsmul_mem he _)
  | smul a x hx =>
    obtain ⟨d,hnd,hd⟩ := hx
    obtain ⟨e,hne,he⟩ := clear_one p a
    refine ⟨e*d, mul_ne_zero hne hnd, ?_⟩
    rw [mul_smul, smul_comm d, ← smul_assoc]
    exact smul_mem hd he

omit p [NormedAlgebra ℚ_[p] F] in
private lemma bound_span (u : V →ₗ[F] F) {s : Set V} (d : ℤ)
    (hd : ∀ x ∈ s, ‖d • u x‖ ≤ 1) :
    ∀ x ∈ Submodule.span (LocalInt F) s, ‖d • u x‖ ≤ 1 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hd x h
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, smul_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [← algebraMap_smul F a, map_smul, smul_comm d, smul_eq_mul, norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) a.prop) hx

private lemma bound_fg (u : V →ₗ[F] F) {L : Submodule (LocalInt F) V} (h : L.FG) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ L, ‖d • u x‖ ≤ 1 := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨d,hnd,hd⟩ := clear (fun (i : ↥s) d => ‖d • u i‖ ≤ 1)
    (fun _ _ _ h => by rw [mul_smul]; exact int_le _ h)
    (fun _ => clear_one p _) (by rw [cofinite_eq_bot]; simp)
  exact ⟨d,hnd,bound_span u d (fun x hx => hd ⟨x,hx⟩)⟩

end Clearing

variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

lemma eventually_lattice (x : A.toGS.Lie) :
    ∀ᶠ v : FPlace K in cofinite,
      A.toGS.lieExtend v.Completion x ∈ (A.locAV v).localLie := by
  obtain ⟨s,_,hs,he⟩ := adelic A
  have hx : x ∈ Submodule.span K s := hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    filter_upwards [he] with v hv
    rw [hv.2]
    exact Submodule.subset_span ⟨x,hx,rfl⟩
  | zero => filter_upwards with v; rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with v hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    filter_upwards [FPlace.eventually_norm_le_one a, hx] with v ha hx
    rw [map_smul, ← algebraMap_smul v.Completion a]
    exact smul_mem hx ha

lemma into_integral (x : A.toGS.Lie) :
    ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ A.integralLieZ := by
  simp only [AV.mem_integralLieZ, map_zsmul]
  apply clear (fun v d => d • A.toGS.lieExtend v.Completion x ∈ (A.locAV v).localLie)
  · intro v d e hd
    rw [mul_smul]
    exact (A.locAV v).localLie.toAddSubgroup.zsmul_mem hd _
  · exact fun v => into_lattice v.p (A.locAV v).isBaseChange_localLie _
  · simpa only [one_smul] using eventually_lattice A x

private lemma bound_adelic (u : A.toGS.Lie →ₗ[K] K) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ v : FPlace K, ∀ y ∈ (A.locAV v).localLie,
      ‖d • A.toGS.lieDualOver v.Completion u y‖ ≤ 1 := by
  apply clear (fun v d => ∀ y ∈ (A.locAV v).localLie,
    ‖d • A.toGS.lieDualOver v.Completion u y‖ ≤ 1)
  · intro v d e hd y hy
    rw [mul_smul]
    exact int_le _ (hd y hy)
  · exact fun v => bound_fg v.p _ (Module.Finite.iff_fg.mp inferInstance)
  · obtain ⟨s,hs,_,he⟩ := adelic A
    have h : ∀ᶠ v : FPlace K in cofinite, ∀ y ∈ s, ‖algebraMap K v.Completion (u y)‖ ≤ 1 :=
      (eventually_all_finite hs).mpr (fun _ _ => FPlace.eventually_norm_le_one _)
    filter_upwards [he,h] with v he h
    rw [he.2]
    apply bound_span
    rintro _ ⟨x,hx,rfl⟩
    rw [one_smul]
    exact le_of_eq_of_le (congrArg norm (A.lieDualOver_lieExtend (S := v.Completion) u x))
      (h x hx)

private lemma integral {x : K}
    (h : ∀ v : FPlace K, ‖algebraMap K v.Completion x‖ ≤ 1) :
    ∃ z : 𝓞 K, (z : K) = x :=
  IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K x (by
      intro p
      obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective p
      exact (v.norm_le_one_iff x).mp (h v))

private lemma detect (u : A.toGS.Lie →ₗ[K] K) :
    ∃ f : A.integralLieZ →ₗ[ℤ] 𝓞 K,
      ∀ x y : A.integralLieZ, f x = f y → u x = u y := by
  obtain ⟨d,hd,h⟩ := bound_adelic A u
  let g : A.integralLieZ →ₗ[ℤ] K := d • ((u.restrictScalars ℤ).comp A.integralLieZ.subtype)
  have hg (x : A.integralLieZ) : ∃ z : 𝓞 K, (z : K) = g x := by
    apply integral
    intro v
    change ‖algebraMap K _ (d • u x)‖ ≤ 1
    rw [map_zsmul, ← GS.lieDualOver_lieExtend]
    exact h v _ ((A.mem_integralLieZ x).mp x.2 v)
  choose f hf using hg
  let f' : A.integralLieZ →ₗ[ℤ] 𝓞 K := {
    toFun := f
    map_add' x y := Subtype.ext (show (f _ : K) = f x + (f y : K) by rw [hf,hf,hf,map_add])
    map_smul' e x := Subtype.ext (show (f _ : K) = e • (f x : K) by rw [hf,hf,map_smul])
  }
  refine ⟨f',fun x y hxy => ?_⟩
  have e : d • u x = d • u y := (hf x).symm.trans ((congrArg Subtype.val hxy).trans (hf y))
  exact smul_right_injective K hd e

open scoped nonZeroDivisors

theorem lattice_spec : IsBaseChange ℚ A.integralLieZ.subtype ∧ Module.Finite ℤ A.integralLieZ := by
  constructor
  · apply (isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ _).mp
    constructor
    · intro d
      rw [← (Algebra.lsmul ℤ (A := ℚ) ℤ A.toGS.Lie).commutes]
      exact (IsLocalization.map_units ℚ d).map _
    · intro x
      obtain ⟨d,hd,h⟩ := into_integral A x
      exact ⟨(⟨_,h⟩,⟨d,mem_nonZeroDivisors_of_ne_zero hd⟩),rfl⟩
    · intro x y h
      exact ⟨1,by rw [show x = y from Subtype.ext h]⟩
  · let b := Module.finBasis K A.toGS.Lie
    choose f hf using fun i => detect A (b.coord i)
    refine Module.Finite.of_injective (LinearMap.pi f) ?_
    intro x y e
    apply Subtype.ext
    apply b.repr.injective
    exact Finsupp.ext (fun i => hf i x y (congrFun e i))

section Rational

variable (p : Nat.Primes)

lemma split_coeff (x : ℚ_[p]) :
    ∃ a : ℚ, ‖x - algebraMap ℚ ℚ_[p] a‖ ≤ 1 ∧
      ∀ q : Nat.Primes, q ≠ p → ‖algebraMap ℚ ℚ_[q] a‖ ≤ 1 := by
  obtain ⟨n,hn⟩ := shrink p x
  have hz : (p.val : ℚ_[p])^n ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  let y : ℤ_[p] := ⟨_,hn⟩
  obtain ⟨m,hm⟩ := Metric.denseRange_iff.mp PadicInt.denseRange_intCast y _ (norm_pos_iff.mpr hz)
  refine ⟨m/(p.val : ℚ)^n, ?_, ?_⟩
  · rw [map_div₀, map_pow, map_natCast, map_intCast,
      ← mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz), mul_one, ← norm_mul, mul_sub,
      mul_div_cancel₀ _ hz]
    rw [dist_eq_norm] at hm
    rw [← map_intCast (algebraMap ℤ_[p] ℚ_[p])]
    exact hm.le
  · intro q hq
    have : ‖(p.val : ℚ_[q])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes q.property p.property).mpr
        (fun e => hq (Subtype.ext e)))
    rw [map_div₀, map_pow, map_natCast, map_intCast, norm_div, norm_pow, this,
      one_pow, div_one]
    exact Padic.norm_int_le_one _

/-- Global integral basis spans the local Lie lattice. -/
theorem basis_spans (A : AV ℚ) {ι : Type*} [Fintype ι]
    {b : Basis ι ℚ A.toGS.Lie} (hb : A.IsNeronBasis b) :
    Submodule.span (LocalInt ℚ_[p]) (Set.range (A.toGS.lieBasisOver ℚ_[p] b)) =
      (A.locAV p).localLie := by
  let B := A.toGS.lieBasisOver ℚ_[p] b
  let f := A.toGS.lieExtend ℚ_[p]
  have hf (i) : B i = f (b i) := GS.lieBasisOver_apply ..
  have hi (q : Nat.Primes) (i) : A.toGS.lieExtend ℚ_[q] (b i) ∈ (A.locAV q).localLie :=
    (A.mem_integralLieZ (b i)).mp (hb ▸ Submodule.subset_span ⟨i,rfl⟩) q
  let S := Submodule.span (LocalInt ℚ_[p]) (Set.range B)
  have hle : S ≤ (A.locAV p).localLie := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    rw [hf]
    exact hi p i)
  refine le_antisymm hle ?_
  intro x hx
  choose a hap ha using fun i => split_coeff p (B.repr x i)
  let y := ∑ i, a i • b i
  have hy : x - f y ∈ S := by
    conv_rhs => enter [1]; rw [← B.sum_repr x]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine S.sum_mem (fun i _ => ?_)
    rw [map_smul, ← algebraMap_smul ℚ_[p] (a i), ← hf, ← sub_smul]
    exact smul_mem (L := S) (Submodule.subset_span ⟨_,rfl⟩) (hap i)
  have hg : y ∈ A.integralLieZ := by
    rw [AV.mem_integralLieZ]
    intro (q : Nat.Primes)
    by_cases e : q = p
    · subst q
      have := Submodule.sub_mem _ hx (hle hy)
      rw [sub_sub_cancel] at this
      exact this
    · rw [map_sum]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [map_smul, ← algebraMap_smul ℚ_[q] (a i)]
      exact smul_mem (hi q i) (ha i q e)
  have hle' : Submodule.span ℤ (Set.range b) ≤
      (S.restrictScalars ℤ).comap (f.restrictScalars ℤ) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      change f (b i) ∈ S
      exact Submodule.subset_span ⟨i,hf i⟩)
  rw [show Submodule.span ℤ (Set.range b) = _ from hb] at hle'
  have hy' : f y ∈ S := hle' hg
  exact sub_add_cancel x (f y) ▸ S.add_mem hy hy'

end Rational

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
