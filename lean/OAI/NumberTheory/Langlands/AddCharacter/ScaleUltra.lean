module

public import OAI.NumberTheory.Langlands.AddCharacter
public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.Topology.Langlands.SmoothCharacter
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# All additive characters on a nonarchimedean local field are scalings

Elementary via Dedekind independence and compactness.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AddCharacter

open Topology.Langlands
open Filter _root_.Topology


section

private lemma interpolate {ι E : Type*} [AddCommGroup E] [Module ℂ E] {v : ι → E}
    (h : LinearIndependent ℂ v) (b : ι → ℂ) :
    ∃ L : E →ₗ[ℂ] ℂ, ∀ i, L (v i) = b i := by
  obtain ⟨L,hL⟩ := ((Module.Basis.span h).constr ℂ b).exists_extend
  exact ⟨L, fun i => by
    have hh := DFunLike.congr_fun hL (Module.Basis.span h i)
    rw [Module.Basis.constr_basis] at hh
    simpa using hh⟩

-- A linear functional "evaluating" each family member at the desired
-- value forces simultaneous realization, by interpolation and compactness.
private lemma realize {X I : Type*} [TopologicalSpace X] [CompactSpace X] [AddMonoid I]
    (f : I → X → ℂ) (b : I → ℂ) (h : ∀ i, IsLocallyConstant (f i))
    (hf : ∀ i j, f (i+j) = f i * f j) (hb : ∀ i j, b (i+j) = b i * b j) (h0 : b 0 ≠ 0)
    (L : (X → ℂ) →ₗ[ℂ] ℂ) (hl : ∀ i, L (f i) = b i) :
    ∃ x, ∀ i, f i x = b i := by
  classical
  by_contra! hn
  choose k hk using hn
  let c x := f (k x) x
  let P (s : Finset X) (y : X) := ∏ x ∈ s, (f (k x) y - c x)
  have hp (s : Finset X) (i : I) :
      L (P s * f i) = (∏ x ∈ s, (b (k x) - c x)) * b i := by

    induction s using Finset.induction_on generalizing i with
    | empty =>
      have : P ∅ = 1 := by funext y; simp [P]
      rw [this, one_mul, hl, Finset.prod_empty, one_mul]
    | @insert x s hx ih =>
      have : P (insert x s) * f i = P s * f (k x + i) - c x • (P s * f i) := by
        funext y
        simp only [P, Pi.mul_apply, Finset.prod_insert hx, hf, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      rw [this, map_sub, map_smul, ih, ih, hb, Finset.prod_insert hx, smul_eq_mul]
      ring
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => f (k x) ⁻¹' {c x}) (fun x => h _ _)
    (fun y _ => Set.mem_iUnion.mpr ⟨y,rfl⟩)
  have e : P s = 0 := by
    funext y
    obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact Finset.prod_eq_zero hx (sub_eq_zero.mpr hy)
  specialize hp s 0
  rw [e, zero_mul, map_zero] at hp
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun x _ => sub_ne_zero.mpr (hk x).symm)
    h0 hp.symm

end


variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma locallyConstant_ultra (ψ : AddCharacter K) : IsLocallyConstant ψ := by
  let χ : Multiplicative K →ₜ* ℂˣ :=
    ⟨Circle.toUnits.comp ψ.toDual.toMonoidHom, Units.isEmbedding_val₀.continuous_iff.mpr
      ((show Continuous (fun x : Circle => (x:ℂ)) by fun_prop).comp (map_continuous ψ.toDual))⟩
  have h : ∀ᶠ t in 𝓝 (0 : K), ψ t = 1 := by
    have : TotallyDisconnectedSpace (Multiplicative K) := inferInstanceAs (TotallyDisconnectedSpace K)
    have h₁ := eventually_eq_one_char χ
    change ∀ᶠ t in 𝓝 (0 : K), χ (Multiplicative.ofAdd t) = 1 at h₁
    exact h₁.mono fun _ ht => Subtype.ext (congrArg Units.val ht)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ht : Tendsto (· - x) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (· - x) by fun_prop).tendsto x
  exact (ht.eventually h).mono fun y hy => by
    rw [← sub_add_cancel y x]
    rw [ψ.map_add, hy, one_mul]


variable {ψ : AddCharacter K}

-- On a large enough compact subgroup of parameters, distinct ψ(x·)
-- can collapse only when φ(x) also agrees.
private lemma exists_domain (hψ : ψ ≠ 1) (φ : AddCharacter K) :
    ∃ C : AddSubgroup K, IsCompact (C : Set K) ∧
      ∀ x, (∀ a ∈ C, ψ (a*x) = 1) → φ x = 1 := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    ((IsLocallyConstant.iff_eventually_eq φ).mp φ.locallyConstant_ultra 0)
  obtain ⟨t,ht⟩ : ∃ t, ψ t ≠ 1 := by_contra fun hn => hψ (ext (not_exists_not.mp hn))
  have nt : 0 < ‖t‖ := norm_pos_iff.mpr (by rintro rfl; exact ht (by simp))
  refine ⟨(IsUltrametricDist.closedBall_openAddSubgroup K (div_pos nt hε)).toAddSubgroup,
    isCompact_closedBall .., fun x hx => ?_⟩
  by_cases hh : ‖x‖ < ε
  · simpa using h (show dist x 0 < ε by simpa)
  · have xn := hε.trans_le (not_lt.mp hh)
    have hz := hx (t/x) (show t/x ∈ Metric.closedBall 0 (‖t‖/ε) by
      rw [Metric.mem_closedBall, dist_zero_right, norm_div]
      exact div_le_div_of_nonneg_left nt.le hε (not_lt.mp hh))
    rw [div_mul_cancel₀ _ (norm_pos_iff.mp xn)] at hz
    contradiction


theorem scale_surjective_ultra (hψ : ψ ≠ 1) : Function.Surjective ψ.scale := by
  intro φ
  obtain ⟨C,hC,h⟩ := exists_domain hψ φ
  have := isCompact_iff_compactSpace.mp hC
  let χ (x : K) : Multiplicative C →* ℂ :=
    { toFun := fun a => ψ (a.toAdd.val * x)
      map_one' := by simp
      map_mul' := by intros; simp [add_mul] }
  obtain ⟨b,hb⟩ := (Function.factorsThrough_iff (fun x => (φ x : ℂ)) (f := χ)).mp (by
    intro x y hxy
    have := h (x - y) fun a ha => by
      rw [mul_sub, ψ.map_sub, div_eq_one]
      exact Subtype.ext (DFunLike.congr_fun hxy (Multiplicative.ofAdd (⟨a,ha⟩ : C)))
    rw [φ.map_sub, div_eq_one] at this
    exact congrArg _ this)
  obtain ⟨L,hL⟩ := interpolate (linearIndependent_monoidHom _ ℂ) b
  obtain ⟨a,ha⟩ := realize
    (fun x (a : C) => (ψ (a.val * x) : ℂ)) (fun x => (φ x : ℂ))
    (fun x => (ψ.locallyConstant_ultra.comp (fun z => (z : ℂ))).comp_continuous
      (continuous_subtype_val.mul (continuous_const (y := x))))
    (by intros; funext; simp [mul_add]) (by simp) (by simp)
    L (fun x => (hL (χ x)).trans (congrFun hb.symm x))
  exact ⟨a, ext fun x => Subtype.ext (ha x)⟩

end OAI.NumberTheory.Langlands.AddCharacter
