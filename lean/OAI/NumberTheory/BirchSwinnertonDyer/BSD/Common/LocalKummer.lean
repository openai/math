module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1GalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Units
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEulerInertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
Local Kummer finiteness; ramification criterion; approximation.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Common

variable {F : Type*} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
    {A : Type*} [AddGroup A] {n : ℕ} [NeZero n] {f : Additive Fˣ →+ A}

lemma eventually_character (hf : ∀ z, f (n • z) = 0) (x : Additive Fˣ) :
    ∀ᶠ y in 𝓝 (x.toMul : F), ∃ z : Additive Fˣ, (z.toMul : F) = y ∧ f z = f x := by
  have h := (hasStrictDerivAt_pow n (1 : F)).map_nhds_eq (by simp [NeZero.ne n])
  rw [one_pow] at h
  have h' : ∀ᶠ t in 𝓝 (1 : F), ∃ z : Additive Fˣ, (z.toMul : F)^n = t := by
    rw [← h, eventually_map]
    filter_upwards [eventually_ne_nhds (one_ne_zero (α := F))] with t ht
    exact ⟨Additive.ofMul (Units.mk0 _ ht), rfl⟩
  filter_upwards [((div_self x.toMul.ne_zero) ▸ tendsto_id.div_const (x.toMul : F)).eventually h']
    with y hy
  obtain ⟨z,hz⟩ := hy
  exact ⟨n • z + x, by simp [hz], by rw [map_add,hf,zero_add]⟩

lemma finiteRange_character (hf : ∀ z, f (n • z) = 0) : (Set.range f).Finite := by
  classical
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm F
  let b : Additive Fˣ := n • Additive.ofMul (Units.mk0 a (norm_pos_iff.mp (by linarith)))
  have hb : 1 < ‖(b.toMul : F)‖ := by simp [b]; exact one_lt_pow₀ ha (NeZero.ne n)
  let s := Metric.closedBall 0 ‖(b.toMul : F)‖ ∩ {x : F | 1 ≤ ‖x‖}
  have hs : IsCompact s := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  let g (x : F) := if h : x ≠ 0 then f (Additive.ofMul (Units.mk0 _ h)) else 0
  have G (x : Additive Fˣ) : g x.toMul = f x := by simp [g]
  obtain ⟨t, -, ht⟩ := hs.elim_nhds_subcover (fun x ↦ {y | g y = g x}) (by
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx.2)
    filter_upwards [eventually_character hf (Additive.ofMul (Units.mk0 x hx0))] with y hy
    obtain ⟨z,rfl,hz⟩ := hy
    exact (G z).trans (hz.trans (G _).symm))
  refine (t.finite_toSet.image g).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,hil,hiu⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.toMul.ne_zero) hb
  let z := x - i • b
  have hz : (z.toMul : F) ∈ s := by
    rw [add_comm i, zpow_add₀ (norm_ne_zero_iff.mpr b.toMul.ne_zero), zpow_one] at hiu
    simp only [z, s, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, _root_.Set.mem_ofPred_eq,
      toMul_sub, toMul_zsmul, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow]
    exact ⟨(div_le_iff₀ (by positivity)).mpr hiu.le, (one_le_div (by positivity)).mpr hil⟩
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht hz)
  obtain ⟨hy, h⟩ := Set.mem_iUnion.mp hy
  exact ⟨y, hy, (show g y = f z from (Eq.symm h).trans (G z)).trans (by simp [z,b,hf])⟩

end BSD.Common

namespace BSD.Common
open CategoryTheory Function Filter CRep

abbrev mapAddUnits (K L : Type) [Field K] [Field L] [Algebra K L] :
    Additive Kˣ →+ Additive Lˣ :=
  MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)

lemma mapAddUnits_val (K L : Type) [Field K] [Field L] [Algebra K L] (x) :
    ((mapAddUnits K L x).toMul : L) = algebraMap K L (x.toMul : K) := rfl

namespace muRep

section

variable {K L : Type} [Field K] [Field L] [Algebra K L]

abbrev alongH1 (n : ℕ) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    (muRep K n).H1 →ₗ[ℤ] (muRep L n).H1 :=
  CRep.mapH1 (GalAbs.restrict i) (along n i)

lemma alongH1_kummer {n : ℕ} [NeZero n]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (x : Additive Kˣ) :
    alongH1 n i (kummer K n x) = kummer L n (mapAddUnits K L x) :=
  kummer_along i x

variable (K) in
lemma kummer_nsmul (n : ℕ) [NeZero n] [PerfectField K] (x) :
    kummer K n (n • x) = 0 := (kummer_eq_zero_iff _).mpr ⟨_,rfl⟩

end

lemma finite_localH1 (F : Type) [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
    (n : ℕ) [NeZero n] : Finite (muRep F n).H1 := by
  have h := finiteRange_character (kummer_nsmul F n)
  rwa [(kummer_surjective F n).range_eq, Set.finite_univ_iff] at h

section Inertia

open scoped LocalNorm

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] {n : ℕ} [NeZero n]

lemma eq_self_of_inertia (hn : ‖(n : F)‖ = 1) {y : AlgebraicClosure F} (hy : ‖y‖ = 1)
    (σ : GalAbs F) (hσ : σ ∈ localInertia F) (hy' : σ y ^ n = y ^ n) :
    σ y = y := by
  have hn' : ‖(n : AlgebraicClosure F)‖ = 1 := by
    rw [← map_natCast (algebraMap F _), norm_algebraMap', hn]
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  rw [← div_eq_one_iff_eq hy0]
  refine root_eq_one hn' _ ?_ ?_
  · rw [div_pow, hy', div_self (pow_ne_zero _ hy0)]
  · rw [div_sub_one hy0, norm_div, hy, div_one]
    exact hσ y hy.le

lemma fix_of_mem_kummer_ker {K : Type} [Field K] (x : Additive Kˣ)
    {σ : GalAbs K} (hσ : σ ∈ (kummer K n x).ker) (y : AlgebraicClosure K)
    (hy : y ^ n = algebraMap K _ (x.toMul : K)) :
    σ y = y := by
  obtain ⟨z,hz,h⟩ := exists_kummer_mk (n := n) x y hy
  rw [hz,H1.ker_mk,Z1.mem_ker] at hσ
  have hy0 : y ≠ 0 := by
    intro hy0
    simpa [hy0, NeZero.ne n] using hy.symm
  rw [← div_eq_one_iff_eq hy0, ← h, hσ.2, val_zero]

lemma unram_kummer_unit (hn : ‖(n : F)‖ = 1) {x : Additive Fˣ} (hx : ‖(x.toMul : F)‖ = 1) :
    localInertia F ≤ (kummer F n x).ker := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (kummer F n x)
  obtain ⟨y,hy,h⟩ := (kummer_eq_mk_iff x z).mp hz.symm
  have hy' : ‖y‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n), ← norm_pow, hy,
      norm_algebraMap', hx]
  rw [← hz, H1.ker_mk]
  intro σ hσ
  rw [Z1.mem_ker]
  constructor
  · refine LinearMap.ext fun a ↦ ext ?_
    rw [val_ρ, Module.End.one_apply]
    refine eq_self_of_inertia hn ?_ σ hσ ?_
    · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n), ← norm_pow, pow_val, norm_one]
    · rw [← map_pow, pow_val, map_one]
  · apply ext
    rw [h, val_zero, div_eq_one_iff_eq (norm_ne_zero_iff.mp (hy'.trans_ne one_ne_zero))]
    exact eq_self_of_inertia hn hy' σ hσ (by rw [← map_pow, hy, AlgEquiv.commutes])

/-- Local ramification criterion: the norm of x should be an n-th power
in the value group. -/
lemma unram_kummer (hn : ‖(n : F)‖ = 1) (x : Additive Fˣ) :
    localInertia F ≤ (kummer F n x).ker ↔ ∃ y : F, ‖(x.toMul : F)‖ = ‖y‖ ^ n := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := H1.mk_surjective (kummer F n x)
    obtain ⟨y,hy,-⟩ := (kummer_eq_mk_iff x z).mp hz.symm
    obtain ⟨b,hb⟩ := exists_norm_inertia y fun _ hσ ↦ fix_of_mem_kummer_ker x (h hσ) y hy
    exact ⟨b, by rw [← hb, ← norm_pow, hy, norm_algebraMap']⟩
  · rintro ⟨y,hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp [NeZero.ne n] at hy
    let z := Additive.ofMul (Units.mk0 y hy0)
    have h := unram_kummer_unit hn (x := x - n • z) (by simp [z,hy,hy0])
    rwa [map_sub, kummer_nsmul, sub_zero] at h

end Inertia

variable {K : Type} [Field K] [NumberField K] [Places K]

abbrev locAbsH1 (n : ℕ) (r : Ref K) (v : Place K) :
    (muRep K n).H1 →ₗ[ℤ] (muRep v.Completion n).H1 :=
  alongH1 n (r v)

variable {n : ℕ} [NeZero n]

lemma locAbsH1_kummer (r : Ref K) (v : Place K) (x) :
    locAbsH1 n r v (kummer K n x) =
    kummer v.Completion n (mapAddUnits K v.Completion x) :=
  alongH1_kummer (r v) x

private lemma ker_H1_of_iso {G : Type} [Group G] [TopologicalSpace G] {M N : CRep ℤ G}
    (f : M ⟶ N) [IsIso f] (c : M.H1) :
    (f.H1 c).ker = c.ker := by
  simpa [h1Congr_apply] using ker_h1Congr (asIso f) c

lemma unram_locAbsH1_iff (r : Ref K) (v : FPlace K) (c) :
    localInertia v.Completion ≤ (locAbsH1 n r (.finite v) c).ker ↔ v.inertia ≤ c.ker := by
  rw [inertia_le_ker_iff r v c, locAbsH1, alongH1, mapH1_eq, LinearMap.comp_apply]
  rw [ker_H1_of_iso]
  rfl

lemma inertia_kummer (v : FPlace K) (hn : ¬ (v.p : ℕ) ∣ n) (x : Additive Kˣ) :
    v.inertia ≤ (kummer K n x).ker ↔ (n : ℤ) ∣ globalOrd v x := by
  rw [← unram_locAbsH1_iff (Ref.canon K), locAbsH1_kummer]
  rw [unram_kummer (norm_nat_one v hn), mapAddUnits_val]
  change (∃ y : v.Completion, ‖algebraMap K v.Completion (x.toMul : K)‖ = ‖y‖^n) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz⟩ := exists_global_norm v y (by rintro rfl; simp [NeZero.ne n] at hy)
    have h : globalOrd v x = globalOrd v (n • z) := by
      rw [globalOrd_eq, toMul_nsmul, Units.val_pow_eq_pow_val, map_pow, norm_pow, hz]
      exact hy
    simp [h]
  · rintro ⟨i,hi⟩
    obtain ⟨z,hz⟩ := surjective_globalOrd v i
    have h : globalOrd v x = globalOrd v (n • z) := by simp [hi,hz]
    rw [globalOrd_eq, toMul_nsmul, Units.val_pow_eq_pow_val, map_pow, norm_pow] at h
    exact ⟨_,h⟩

open scoped Topology

/-- Simultaneous surjectivity onto local Kummer groups at any finite collection
of places. -/
lemma locAbsH1_surjective {ι : Type*} [Finite ι] (v : ι → Place K) (hv : Injective v)
    (r : Ref K) :
    Surjective (fun c i ↦ locAbsH1 n r (v i) c) := by
  cases isEmpty_or_nonempty ι with
  | inl => exact fun _ ↦ ⟨0, funext isEmptyElim⟩
  | inr => ?_
  intro c
  choose x hx using fun i ↦ kummer_surjective _ _ (c i)
  let a : ∀ i, (v i).Completion := fun i ↦ (x i).toMul
  have h : ∀ᶠ y in 𝓝 a, ∀ i, ∃ z : Additive (v i).Completionˣ,
      (z.toMul : (v i).Completion) = y i ∧ kummer _ n z = c i := by
    apply eventually_all.mpr; intro i
    rw [← hx i]
    exact ((continuous_apply i).continuousAt (x := a)).eventually (eventually_character (kummer_nsmul _ n) (x i))
  obtain ⟨_,hy,b,rfl⟩ := mem_closure_iff_nhds.mp (Place.denseRange_pi v hv a) _ h
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨z,hz,-⟩ := hy (Classical.ofNonempty : ι)
    exact z.toMul.ne_zero (hz.trans (map_zero _))
  let u := Additive.ofMul (Units.mk0 b hb)
  refine ⟨kummer K n u, funext fun i ↦ ?_⟩
  obtain ⟨z,hz,hc⟩ := hy i
  have : z = mapAddUnits K _ u := Additive.toMul.injective (Units.ext hz)
  beta_reduce
  rw [locAbsH1_kummer, ← this, hc]

lemma surjective_locAbsH1 (r : Ref K) (v : Place K) :
    Surjective (locAbsH1 n r v) := by
  intro c
  obtain ⟨b,hb⟩ := locAbsH1_surjective (n := n) (fun (_ : Unit) ↦ v) (injective_of_subsingleton _) r
    (fun _ ↦ c)
  exact ⟨b,congrFun hb ()⟩

end muRep
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
