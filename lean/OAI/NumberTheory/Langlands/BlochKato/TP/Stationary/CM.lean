module

public import OAI.NumberTheory.Langlands.LocalTateAPI
public import OAI.NumberTheory.Langlands.GlobalTateAPI
public import OAI.Analysis.Langlands.PontryaginAPI
public import OAI.NumberTheory.Langlands.CFT.GlobalAPI
import OAI.NumberTheory.Langlands.NormModulus
import OAI.NumberTheory.Langlands.Idele.ArchScalar
import OAI.NumberTheory.Langlands.HeckeUnitary
import OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian.Field
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.CFT.DecompGal
import OAI.NumberTheory.Langlands.CFT.CohomologyCyclic
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.BlochKato.TP.Stationary.Parity
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.FiniteOrder
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.PlacesAction
import OAI.NumberTheory.Langlands.LocalChar.Iso
import OAI.NumberTheory.Langlands.HeckeChar.EulerGrowth

/-!
# A stationary spare via Hecke

Here we find a unitary anticyclotomic character with nontrivial root number.
By functional equation this forces nonzero L-function order at center.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Stationary

open Analysis.Langlands Langlands Langlands.GaloisReciprocity

section

/-! ## Minus one at infinity is a non-norm -/

open _root_.NumberField Langlands.CFT Function

section

variable {G A : Type} [Group G] [CommGroup A]

/-- Algebraic heart of the argument: if pushing to coefficients A
is nontrivial on H², then -1 does not push to a norm. -/
lemma obstruction {L : Type} [Field L] (σ : Act G Lˣ) (ρ : Act G A)
    (card : Nat.card G = 2)
    (sq : ∀ x : Lˣ, ∃ a, a ^ 2 = x)
    (i : Lˣ →* A) (he : Equivariant σ ρ (.id _) i)
    (x : H2 σ) (hx : H2.map _ _ _ _ he x ≠ 1) :
    ∃ s : G, ∀ y : A, y * ρ s y ≠ i (-1) := by
  -- Take generator s.
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite G
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s, ne⟩ := exists_ne (1 : G)
  have u : Finset.univ = {1, s} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      simp [ne.symm, ← Nat.card_eq_fintype_card, card])).symm
  have hs : Generates s := by
    intro g
    have : g = 1 ∨ g = s := by
      simpa only [u, Finset.mem_insert, Finset.mem_singleton] using Finset.mem_univ g
    rcases this with rfl | rfl
    · exact ⟨0, pow_zero _⟩
    · exact ⟨1, pow_one _⟩
  refine ⟨s, ?_⟩
  intro y hy
  -- By cyclic theory, pushing cycEval does not give a norm.
  obtain ⟨z, rfl⟩ := H2.mk_surjective _ x
  apply hx
  rw [H2.map_mk, cyc_mk_eq_one _ hs]
  have : cycEval ρ s (zmap _ _ _ _ he z) = i (cycEval σ s z) :=
    (map_prod i (fun g => z.val g s) Finset.univ).symm
  have norm (b : A) : coeffNorm ρ b = b * ρ s b := by
    change ∏ g, ρ g b = _
    rw [u]
    simp [ne.symm]
  obtain ⟨a, ha⟩ := sq (cycEval σ s z)
  rw [this, ← ha]
  have act : i (σ s a) = ρ s (i a) := he s a
  -- But using a square root and (for contradiction) a norm expression for -1,
  -- it's a norm.
  have sign : σ s a = a ∨ σ s a = -a := by
    have eq : (σ s a) ^ 2 = a ^ 2 := by rw [← map_pow, ha, cycEval_fixed]
    simpa only [Units.ext_iff, Units.val_neg, Units.val_pow_eq_pow_val, sq_eq_sq_iff_eq_or_eq_neg]
      using eq
  rcases sign with h | h
  · exact ⟨i a, by rw [norm, ← act, h, map_pow, pow_two]⟩
  · refine ⟨i a / y, ?_⟩
    rw [map_div, norm, norm, ← act, h, hy, show -a = a * (-1) by simp, map_mul,
      map_pow, pow_two, ← mul_assoc, mul_div_cancel_right]

lemma pull_inj {H : Type} [Group H] (ρ : Act G A) (f : H →* G) (b : Bijective f) :
    Injective (H2.pull ρ f) := by
  let e := MulEquiv.ofBijective f b
  have h (x) : f (e.symm x) = x := e.apply_symm_apply _
  apply LeftInverse.injective (g := H2.map _ ρ e.symm.toMonoidHom (.id _) (by
    intro x a; change ρ (f (e.symm x)) a = _; rw [h]; rfl))
  intro x
  erw [H2.pull, H2.map_comp]
  convert H2.map_id ρ x using 2
  exact H2.map_congr _ _ h (fun _ => rfl) _ _

end

variable {E : Type} [Field E] [NumberField E]

theorem unique_inf (quad : ImagQuad E) :
    Subsingleton (InfinitePlace E) := by
  have := quad.2
  apply Fintype.card_le_one_iff_subsingleton.mp
  have h := InfinitePlace.sum_mult_eq (K := E)
  simp [quad.1, IsTotallyComplex.mult_eq] at h
  omega

theorem minus_one [GlobalFormation] (quad : ImagQuad E) (v : InfinitePlace E) :
    ∃ c : Gal(E/ℚ), ∀ y,
      y * IdeleClass.map c.toRingHom y ≠ IdeleClass.single v.toPlace (-1) := by
  have := unique_inf quad
  have := quad.2
  have := quad.galois
  let f := algebraMap ℚ E
  have hf : f.IsGalois := by simpa [f]
  have deg : f.degree = 2 := by simp [f, quad.1]
  have r : v.toPlace.restrict f = _ := rfl
  -- Full decomposition group, hence by localization nontrivial push of local class.
  have b : Bijective (decompGal hf r) := by
    refine ⟨decompGal_injective _ _, fun g => (mem_range_decompGal hf r g).mpr ?_⟩
    rw [Place.restrict_infinite]
    exact congrArg _ (Subsingleton.elim _ _)
  have hx : classSingle hf r (localFund _) ≠ 1 := by
    rw [← GlobalFormation.loc]
    intro eq
    have e : globalFund f = 1 := pull_inj _ _ b (by rw [eq, map_one])
    have h := globalInv_fund hf
    rw [deg, e, map_one] at h
    have he : QZ.frac 2 = 0 := congrArg Multiplicative.toAdd h.symm
    have := QZ.addOrderOf_frac 2 (by decide)
    simp [he] at this
  -- Apply algebraic argument.
  have card : Nat.card (Place.map f r).Gal = 2 := by
    rw [Nat.card_congr (Equiv.ofBijective _ b), Nat.card_congr (RingHom.galEquiv ℚ E).toEquiv,
      IsGalois.card_aut_eq_finrank, quad.1]
  have sq (x : v.Compˣ) : ∃ a, a ^ 2 = x := by
    let e := v.complexCompEquiv (IsTotallyComplex.isComplex _)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (e x) (by decide : 0 < 2)
    have eq : e.symm a ^ 2 = (x : v.Comp) := by rw [← map_pow, ha, e.symm_apply_apply]
    have nz : e.symm a ≠ 0 := fun h => (Units.ne_zero x) (by rw [← eq, h]; simp)
    exact ⟨Units.mk0 _ nz, Units.ext eq⟩
  obtain ⟨s, h⟩ := obstruction _ _ card sq _ (class_single_equivariant hf r) _ hx
  exact ⟨RingHom.galEquiv ℚ E (decompGal hf r s), h⟩

end

section

/-! ## Root numbers under powers

Separate into local factors. At finite places an unramified twist has
geometric effect, while at infinity we get nongeometric behavior.
-/

open _root_.NumberField Filter Langlands.MerUnits

lemma const_injective : Function.Injective const := by
  intro a b h
  ext
  simpa using congrArg (fun f : MerUnits => f 0) h

variable [LocalTate]

section Local

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

abbrev ω (χ : LocalChar K) := χ.rootNumber (stdCharacter K)

lemma finite_geometric [IsUltrametricDist K]
    (χ η : LocalChar K) (h : η.Unramified) :
    ω χ * ω (χ * η * η) = ω (χ * η) ^ 2 := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, η = LocalChar.normPow K z := ⟨_, h.eq_unram⟩
  have step (ρ : LocalChar K) :
      (ρ * η).epsilon (stdCharacter K) = (ρ.epsilon (stdCharacter K)).translate z :=
    hz.symm ▸ LocalTateAt.epsilon_mul_normPow ρ (stdCharacter_ne_one K) z
  have g := step χ
  have f := step (χ * η)
  simp only [LocalTateAt.epsilon_finite _ (stdCharacter_ne_one K),
    LocalChar.conductor_mul_of_unramified _ h,
    map_mul, translate_const] at f g
  -- Since conductors agree, same exponential factor t (and its translate u).
  have aux {a b c t u : MerUnits} (f : c * t = b * u) (g : b * t = a * u) :
      a * c = b * b := by
    apply mul_right_cancel (b := t)
    rw [mul_assoc, mul_assoc, f, g]
    ac_rfl
  rw [pow_two]
  apply const_injective
  rw [map_mul, map_mul]
  exact aux f g

section Arch

variable [IsArch K] (χ : LocalChar K)

lemma arch_format :
    ω χ = Units.mk0 Complex.I Complex.I_ne_zero ^ χ.weight.natAbs := by
  ext
  rw [ω, LocalTateAt.coe_rootNumber χ (stdCharacter_ne_one K), LocalTateAt.epsilon_arch]
  simp

lemma arch_pow (hc : absDegree K ≠ 1) (n : ℕ) : ω (χ ^ n) = ω χ ^ n := by
  rw [arch_format, arch_format, LocalChar.weight_pow, ite_eq_right hc, ← pow_mul]
  simp [Int.natAbs_mul, mul_comm]

lemma arch_inv : ω (χ⁻¹) * ω χ = χ (-1) := by
  have h := @LocalTateAt.epsilon_inv K _ inferInstance _ χ _ (stdCharacter_ne_one K)
  rw [LocalTateAt.epsilon_arch, LocalTateAt.epsilon_arch, reflect_const] at h
  rw [arch_format, arch_format, mul_comm]
  apply const_injective
  rw [map_mul]
  exact h

lemma arch_nongeom (hc : absDegree K ≠ 1) (h : χ (-1) ≠ 1) (n : ℕ) :
    ω (χ⁻¹) * ω (χ ^ (n + n + 1)) ≠ ω (χ ^ n) ^ 2 := by
  rw [arch_pow χ hc, arch_pow χ hc, pow_succ', ← mul_assoc, arch_inv, pow_add,
    pow_two, Ne, mul_eq_right]
  exact h

end Arch
end Local

variable {E : Type} [Field E] [NumberField E]

abbrev loc (χ : HeckeChar E) (v : Place E) := ω (χ.localComponent v)

lemma almost_one (χ : HeckeChar E) :
    ∀ᶠ v in cofinite, loc χ v = 1 := by
  rw [Place.eventually_iff_finite]
  filter_upwards [χ.eventually_unramified_finite, eventually_conductor_stdCharacter E]
    with v h e
  rw [loc, ω, LocalTateAt.rootNumber_unramified h (stdCharacter_ne_one _), e, zpow_zero]

lemma eventually_product (χ : HeckeChar E) :
    ∀ᶠ S : Finset (Place E) in atTop, (∏ v ∈ S, loc χ v) = χ.rootNumber := by
  have h : (Function.mulSupport (loc χ)).Finite := almost_one χ
  filter_upwards [eventually_ge_atTop h.toFinset] with S hS
  symm
  exact finprod_eq_prod_of_mulSupport_subset _ fun v hv => hS (h.mem_toFinset.mpr hv)

theorem root_varies [Subsingleton (InfinitePlace E)]
    (v : InfinitePlace E) (hc : absDegree v.toPlace.Comp ≠ 1)
    (χ : HeckeChar E) (h : χ.localComponent v.toPlace (-1) ≠ 1) :
    ∃ k : ℤ, (χ ^ k).rootNumber ≠ 1 := by
  classical
  obtain ⟨_ | n, nz, good⟩ := finite_period χ
  · exact False.elim (nz rfl)
  by_contra! all
  -- Consider three exponents with step n + 1 straddling zero.
  have e₁ : (χ⁻¹).rootNumber = 1 := by simpa using all (-1)
  have e₂ : (χ ^ n).rootNumber = 1 := by simpa using all n
  have e₃ : (χ ^ (n + n + 1)).rootNumber = 1 := by
    simpa only [zpow_natCast] using all (↑(n + n + 1 : ℕ))
  obtain ⟨S, h₁, h₂, h₃, mem⟩ := ((eventually_product χ⁻¹).and ((eventually_product
    (χ ^ n)).and ((eventually_product (χ ^ (n + n + 1))).and
    (eventually_finset_mem_atTop v.toPlace)))).exists
  -- Second difference local by local. Their product is 1, impossible.
  let d (w) := loc χ⁻¹ w * loc (χ ^ (n + n + 1)) w / loc (χ ^ n) w ^ 2
  have : ∏ w ∈ S, d w = 1 := by
    simp only [d, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
      h₁, h₂, h₃, e₁, e₂, e₃, one_pow, mul_one, div_one]
  rw [Finset.prod_eq_single_of_mem _ mem] at this
  · simp only [d, div_eq_one, loc, HeckeChar.localComponent_inv, HeckeChar.localComponent_pow]
      at this
    exact arch_nongeom _ hc h n this
  intro w _ ne
  cases w with
  | infinite w => exact (ne (congrArg _ (Subsingleton.elim w v))).elim
  | finite w =>
    simp only [d, div_eq_one, loc, HeckeChar.localComponent_inv, HeckeChar.localComponent_pow]
    let ρ := χ.localComponent w.toPlace
    have g : (ρ ^ (n + 1)).Unramified := by
      intro x hx
      rw [ContinuousMonoidHom.pow_apply]
      exact good w x hx
    have t := finite_geometric ρ⁻¹ _ g
    rw [show ρ⁻¹ * ρ ^ (n + 1) = ρ ^ n from by rw [pow_succ', inv_mul_cancel_left],
      ← pow_add, ← Nat.add_assoc] at t
    exact t

end

section

open _root_.NumberField

variable {E : Type} [Field E] [NumberField E]
  (χ : HeckeChar E) (c : Gal(E/ℚ))
  (hc : ∀ y, χ (IdeleClass.map c.toRingHom y) = (χ y)⁻¹)
include hc

/-! ## Reindexing to compare completions, then FE -/

lemma swap {v w : Place E} (h : c⁻¹ • w = v) :
    ((χ⁻¹).localComponent v).L = (χ.localComponent w).L := by
  have r : w.restrict c.toRingEquiv = v := h
  apply LocalChar.Iso.L (e := Place.congr c.toRingEquiv r)
  refine ⟨Place.continuous_map _ r, fun x => ?_⟩
  change (χ (IdeleClass.single _ x))⁻¹ = χ (IdeleClass.single _ _)
  rw [← hc, IdeleClass.map_single_equiv c.toRingEquiv r]
  rfl

lemma archFactor :
    (χ⁻¹).euler.archFactor = χ.euler.archFactor := by
  rw [HeckeChar.archFactor_eq, HeckeChar.archFactor_eq]
  apply Fintype.prod_equiv (MulAction.toPerm c)
  intro v
  apply swap χ c hc
  rw [Place.smul_infinite]
  simp

lemma eulerProduct (s : ℂ) :
    (χ⁻¹).euler.eulerProduct s = χ.euler.eulerProduct s := by
  unfold EulerData.eulerProduct
  conv_rhs => rw [← Equiv.tprod_eq (MulAction.toPerm c)]
  apply tprod_congr
  intro v
  rw [HeckeChar.euler_localFinite, HeckeChar.euler_localFinite,
    swap χ c hc (w := (c • v).toPlace) (by simp [Place.smul_finite])]
  rfl

lemma central [GlobalTate] (hr : χ.rootNumber ≠ 1) :
    χ.euler.completed.ord (1 / 2) ≠ 0 := by
  have cp : (χ⁻¹).euler.completed = χ.euler.completed := by
    have l : (χ⁻¹).euler.L = χ.euler.L := by
      apply EulerData.Continues.L_eq
      refine ⟨(GlobalTate.continuation _).exists_growth, ?_⟩
      rw [show (χ⁻¹).euler.eulerProduct = χ.euler.eulerProduct from funext (eulerProduct χ c hc)]
      exact (GlobalTate.continuation _).eventuallyEq
    unfold EulerData.completed
    rw [l, archFactor χ c hc]
    simp [EulerData.conductorFactor, HeckeChar.euler_conductor_inv]
  have e := GlobalTate.completed_FE χ
  rw [cp] at e
  have ev := congrArg (fun f : MerUnits => f (1 / 2)) e
  rw [MerUnits.const_mul_apply, MerUnits.reflect_apply, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at ev
  intro h
  apply hr
  ext
  exact mul_right_cancel₀ ((MerUnits.ord_eq_zero_iff _ _).mp h) (by simpa using ev.symm)

end

open _root_.NumberField

/-! ## Assembling the witness -/

set_option backward.isDefEq.respectTransparency.types false in
lemma separation (api : PontryaginAPI.{0,0}) (G : Type)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] (x : G) (hx : x ≠ 1) :
    ∃ χ : G →ₜ* ℂˣ, χ.IsUnitary ∧ χ x ≠ 1 := by
  by_contra! h
  apply hx
  apply (api.bidual_homeo G).injective
  rw [map_one]
  refine PontryaginDual.ext (fun χ => ?_)
  change χ x = 1
  ext
  simpa using congrArg Units.val (h _ χ.isUnitary_toUnits)

lemma deg_one {E F : Type} [Field E] [Field F] (f : E →+* F) (hf : Function.Bijective f) :
    f.degree = 1 := by
  let := f.toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hf

lemma against_time {E : Type} [Field E] [NumberField E]
    (χ : HeckeChar E) (c : E →+* E)
    (hc : ∀ y, χ (IdeleClass.map c y) = (χ y)⁻¹)
    (t : Multiplicative ℝ) :
    χ (IdeleClass.sectionTime E t) = 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, a * a = t := ⟨Multiplicative.ofAdd (t.toAdd / 2), by ext; simp⟩
  rw [map_mul, map_mul]
  have h : χ (IdeleClass.sectionTime E a) = (χ (IdeleClass.sectionTime E a))⁻¹ := by
    rw [← hc, ← IdeleClass.mk_sectionTime, IdeleClass.map_mk, Idele.map_sectionTime_self]
  nth_rw 2 [h]
  simp

/-- Find a unitary character trivial on sectionTime,
with nonzero central order in the completed L-function. -/
public theorem witness [LocalTate] [GlobalTate] [CFT.GlobalFormation]
    (api : PontryaginAPI.{0,0}) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (χ : HeckeChar E),
      χ.IsUnitary ∧ χ.euler.completed.ord (1 / 2) ≠ 0 ∧
        ∀ t, χ (IdeleClass.sectionTime E t) = 1 := by
  obtain ⟨E, _, _, D⟩ := Meridian.district_exists
  have q : ImagQuad E := D.some.quad
  have := unique_inf q
  have := q.2
  let v : InfinitePlace E := Classical.ofNonempty
  have dv : absDegree v.Comp ≠ 1 := by
    rw [v.absDegree_comp, IsTotallyComplex.mult_eq]; decide
  obtain ⟨c, hc⟩ := minus_one q v
  obtain ⟨χ, u, anti, ne⟩ := exists_anti (separation api) _
    (fun y => by rw [IdeleClass.time_map, deg_one _ c.bijective, pow_one]) _ hc
  obtain ⟨k, hk⟩ := root_varies v dv χ ne
  have anti' (y) : (χ ^ k) (IdeleClass.map c.toRingHom y) = ((χ ^ k) y)⁻¹ := by
    simp only [ContinuousMonoidHom.zpow_apply, anti, inv_zpow]
  exact ⟨E, _, _, _, u.zpow k, central _ _ anti' hk, against_time _ _ anti'⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Stationary
