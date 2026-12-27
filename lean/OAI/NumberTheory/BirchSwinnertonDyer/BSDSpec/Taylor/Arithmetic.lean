module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Records
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Mount
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.NoMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.L


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

open Complex Filter Set Topology
open scoped ComplexOrder

open Elliptic BSD.Common Cubic BSD.Comparator.Elliptic

variable {E F : WeierstrassCurve ℚ} {P Q : Page}

theorem same_page (h : Records E P) (k : Records F Q) :
    P = Q ↔ ¬ NoQMap E F := by
  let _ := h.elliptic
  let _ := k.elliptic
  rw [h.page,k.page,nomap_iff,not_not]
  refine Iff.trans ?_ ((ec E).isogenous_iff_L (ec F).toAV).symm
  constructor
  · intro e s hs
    rw [← EC.entireL_eq_L _ hs, ← EC.entireL_eq_L _ hs, ← EC.page_L, ← EC.page_L,e]
  · intro e
    exact EC.page_ext _ _ fun s hs => by
      rw [EC.entireL_eq_L _ hs, EC.entireL_eq_L _ hs, e s hs]

variable {d : ℕ} {x : Fin d → MW E} {ℓ : Nat.Primes}

private abbrev lin (x : Fin d → MW E) := Fintype.linearCombination ℤ x

private theorem divide (h : Test E x ℓ) (c : Fin d → ℤ)
    (hc : lin x c = 0) : ∃ b, lin x b = 0 ∧ c = (ℓ.val : ℤ) • b := by
  let b i := c i / ℓ.val
  have pl : 0 < (ℓ.val : ℤ) := Int.natCast_pos.mpr ℓ.prop.pos
  let r i := c i % ℓ.val
  have ce : c = r + (ℓ.val : ℤ) • b :=
    funext fun _ => (Int.emod_add_mul_ediv _ _).symm
  rw [ce,map_add,map_smul,natCast_zsmul] at hc
  let f (i) : Fin ℓ.val := ⟨(r i).toNat, by
    have := Int.emod_lt_of_pos (c i) pl
    unfold r; omega⟩
  have fr (i) : ((f i).val : ℤ) = r i :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ pl.ne')
  have hf := h.2 f (-lin x b) (by
    simp_rw [← natCast_zsmul (a := x _),fr]
    rw [smul_neg ℓ.val (lin x b)]
    exact eq_neg_of_add_eq_zero_left hc)
  have hz : r = 0 := funext fun i => by simp [← fr,hf]
  rw [hz,map_zero,zero_add] at hc
  exact ⟨b,h.1 _ hc, by simpa [hz] using ce⟩

theorem sufficient (h : Test E x ℓ) : Independent E x := by
  intro c hc
  ext i
  change c i = 0
  suffices ∀ n, (ℓ.val : ℤ)^n ∣ c i by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (c i).natAbs ℓ.prop.one_lt
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt
      (by simpa using Int.natAbs_dvd_natAbs.mpr (this n)) hn)
  intro n
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
      obtain ⟨b,hb,rfl⟩ := divide h c hc
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih b hb)

private theorem eventually_injective (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ x : M, p.val • x = 0 → x = 0 := by
  let T := Submodule.torsion ℤ M
  have : Finite T := finite_torsion M
  have : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [this.eventually (eventually_gt_atTop (Nat.card T))] with p hp x hx
  have xm : x ∈ T := (Submodule.mem_torsion_iff _).mpr
    ⟨⟨p.val, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast p.prop.ne_zero)⟩,
      by change (p.val:ℤ) • x = 0; simpa⟩
  have dvd := addOrderOf_dvd_of_nsmul_eq_zero
    (show p.val • (⟨x,xm⟩ : T) = 0 from Subtype.ext hx)
  rcases (Nat.dvd_prime p.prop).mp dvd with ho|ho
  · have := addOrderOf_nsmul_eq_zero (⟨x,xm⟩ : T)
    rw [ho,one_smul] at this
    exact congrArg Subtype.val this
  · exact (addOrderOf_le_card.not_gt (ho.symm ▸ hp)).elim

theorem necessary [E.IsElliptic] (h : Independent E x) :
    d ≤ (ec E).rank ∧ ∀ᶠ p in cofinite, Test E x p := by
  have := AV.mordellWeil ℚ (ec E).toAV
  let e : MW E ≃ₗ[ℤ] (ec E).pts ℚ := (mw E).toIntLinearEquiv
  have : Module.Finite ℤ (MW E) := Module.Finite.equiv e.symm
  have hi : Function.Injective (lin x) := (injective_iff_map_eq_zero _).mpr h
  constructor
  · unfold AV.rank
    rw [← e.finrank_eq]
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  let T := (lin x).range
  have : Module.Finite ℤ (MW E ⧸ T) := by
    exact Module.Finite.of_surjective T.mkQ T.mkQ_surjective
  filter_upwards [eventually_injective (MW E), eventually_injective (MW E ⧸ T)] with p hp hq
  refine ⟨hp,fun c y hy i => ?_⟩
  let f (j) : ℤ := (c j).val
  have e' : lin x f = p.val • y := by
    change ∑ i, ((c i).val : ℤ) • x i = _
    simpa
  have ym : y ∈ T := by
    apply (Submodule.Quotient.mk_eq_zero T).mp
    apply hq
    change p.val • T.mkQ y = 0
    rw [← map_nsmul,← e']
    exact (Submodule.Quotient.mk_eq_zero T).mpr ⟨_,rfl⟩
  obtain ⟨g,rfl⟩ := ym
  rw [← map_nsmul] at e'
  have e'' := congrFun (hi e') i
  simp [f] at e''
  have : p.val ∣ (c i).val := by
    exact_mod_cast (show (p.val:ℤ) ∣ (c i).val from ⟨_,e''⟩)
  exact Nat.eq_zero_of_dvd_of_lt this (c i).isLt

/-- Assembly given the sampled BSD outputs and count comparison. -/
theorem arithmetic_data [E.IsElliptic]
    (s : (ec E).analyticRank = (ec E).rank ∧ (ec E).leadingCoeff = (ec E).B)
    (b : Minimal E → ∀ W : WeierstrassCurve ℤ, W.baseChange ℚ = E →
      (ec E).page.Bounds (fun p => (ec E).page.traceFromCount p (Page.count W p)))
    (a : (E.baseChange ℚ_[2]).HasAdditiveReduction ℤ_[2] → 4 ∣ (ec E).conductor) :
    ArithmeticData E (ec E).page where
  basis := by
    obtain ⟨d,y,h⟩ := has_basis E
    rw [EC.page_r,s.1,rank_eq E h]
    refine ⟨y,h,fun c hc => h.1 ?_⟩
    simp [hc]
  formula m _ h _ w := by
    rw [EC.page_B,s.2,ofReal_re]
    exact (arithmeticValue_eq E m h w).symm
  sufficient _ _ := sufficient
  necessary _ hi := by rw [EC.page_r,s.1]; exact necessary hi
  bounds := b
  additive := a

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
