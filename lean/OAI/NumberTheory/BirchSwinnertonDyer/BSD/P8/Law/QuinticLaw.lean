module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Distribution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawQuintic

/-!
# Rank-one quintic specialization
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set


variable {A : AV ℚ} {P : Biext A.toGS A.toGS}

theorem Ground.line (h : Ground P five)
    (x : A.pts ℚ) (hx : IsMWBasis (fun _ : Fin 1 => x))
    (q) (hq : q ∈ eligible A.spec five) (C) :
    SelLine (A.spec.over (K q five.val)) C (includePts A.spec _ x) ↔
    Minimal A.spec five q := by
  let := Places.canonical (K q five.val)
  rw [← card_minimal _ _ _ C, card_iff_original _ _ _ C (h.noP hq)]
  constructor
  · rintro ⟨u,hu,-,hs⟩ v
    obtain ⟨n,rfl⟩ := hs v
    exact ⟨n • Modn.mk _ x, by rw [map_zsmul, ← (kummer_iff A five _ C x u).mp hu]⟩
  · intro hs
    refine ⟨_,(kummer_iff A five _ C x _).mpr rfl,?_⟩
    have := A.mordellWeil ℚ
    obtain ⟨b,hb⟩ := hx.exists_basis_modn h.scalar.noP
    rw [← hb 0]
    constructor
    · exact (addOrderOf_injective _ (injective_original A five _ C (h.noP hq)) _).trans
        (addOrderOf_eq_prime (p := five.val) (Modn.nsmul_eq_zero _) (b.ne_zero 0))
    · intro v
      obtain ⟨w,rfl⟩ := hs v
      obtain ⟨n,hn⟩ := ZMod.intCast_surjective (b.repr w 0)
      have ew := b.sum_repr w
      rw [Fin.sum_univ_one, ← hn, Int.cast_smul_eq_zsmul] at ew
      exact ⟨n,(congrArg _ ew.symm).trans (map_zsmul _ _ _)⟩

private theorem theta_test (hd : A.spec.dim = 1) (hr : A.spec.rank = 1)
    {q} (χ : Character q five.val) (v : ℚ) (hv : ValuationLaw A.spec five χ v)
    (z : ℂ) (hz : IsPrimitiveRoot z five.val)
    (i : ℂ →+* PadicAlgCl five.val) :
    ‖i (χ.theta A.spec z)‖ ^ (five.val - 1) = 1/5 ↔ Minimal A.spec five q := by
  rw [(hv.theta hd).2.2 z hz i, ← hv.minimum, hr]
  by_cases h : v = 0
  · norm_num [h]
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr h),
    Padic.valuation_ratCast, and_iff_right h,
    show (1/5 : ℝ) = (five.val : ℝ) ^ (-(1 : ℤ)) by norm_num [five],
    (zpow_right_strictMono₀ (by exact_mod_cast five.prop.one_lt : (1:ℝ)<five.val)).injective.eq_iff,
    neg_inj, Nat.cast_one]

open scoped Classical in
private theorem formula (hd : A.spec.dim = 1) (hr : A.spec.rank = 1)
    (σ : GalAbs ℚ) (d : ℕ)
    (hf : fixedCount A.spec five σ = five.val ^ d) :
    conditional five.val A.spec.rank d =
      if ∀ x : Tors A.spec five, A.spec.act σ x.val = x.val then 0 else 4/5 := by
  rw [fixed_card] at hf
  let L := A.ρₙ five.val σ
  have de : fixed L = d := (pow_right_strictMono₀ five.prop.one_lt).injective hf
  have two : Module.finrank (ZMod five.val) (A.Short five.val) = 2 := by
    rw [A.finrank_short, ← A.spec_dim, hd, mul_one]
  let I := A.invSpace five.val L
  have e (x : A.Short five.val) : A.spec.act σ x.val = x.val ↔ x ∈ I := by
    change (L x).val = x.val ↔ L x - x = 0
    rw [sub_eq_zero,Subtype.ext_iff]
  have e' : (∀ x : Tors A.spec five, A.spec.act σ x.val = x.val) ↔ d = 2 := by
    rw [← two, ← de]
    constructor
    · intro h
      have ei : I = ⊤ := top_unique fun x _ => (e x).mp (h x)
      exact Submodule.eq_top_iff_finrank_eq.mp ei
    · intro h x
      apply (e x).mpr
      rw [show I = ⊤ from Submodule.eq_top_of_finrank_eq h]
      exact trivial
  have d2 : d ≤ 2 := by rw [← two, ← de]; exact I.finrank_le
  rw [hr, e']
  interval_cases d <;> norm_num [conditional, beta, five, Finset.prod_range_succ]

theorem quinticLaw (hd : A.spec.dim = 1) (hr : A.spec.rank = 1)
    (x : A.pts ℚ) (hx : IsMWBasis (fun _ : Fin 1 => x))
    (hy : Hypotheses A.spec five P.spec) (h : Conclusions A.spec five P.spec)
    (e : eligible A.spec five = {q | 5 ∣ q.val - 1})
    (hc : ∃ C : LiftChart A.spec 1, C.Covers P.spec (fun _ => x) 1 ∧
      ∀ q : Nat.Primes, 5 ∣ q.val - 1 → C.Good q) :
    Quintic A.spec P.spec x := by
  have mem (q : Nat.Primes) (hq : 5 ∣ q.val - 1) : q ∈ eligible A.spec five := by
    rw [e]; exact hq
  refine ⟨hd,hr,hx,hy,h,e,hc,?_,?_,?_,?_⟩
  · intro q hq
    exact (hypotheses_spec.mp hy).2.1.line x hx q (mem q hq)
  · intro q hq χ
    obtain ⟨v,hv⟩ := h.values q (mem q hq) χ
    exact theta_test hd hr χ v hv
  · have d := h.density
    rw [e, h.elliptic_eq hd, hr, show elliptic five.val 1 = 119 / 150 by
      norm_num [elliptic, beta, five]] at d
    exact d
  · intro σ hσ
    obtain ⟨d,hf,t⟩ := h.conditional_density σ hσ
    rw [formula hd hr σ d hf] at t
    exact t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
