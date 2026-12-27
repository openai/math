module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KFloor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs

/-!
# Reduction of full Kummer translation to the nonexistence of p-th parts

Work at n=p^(k+1); the Galois kernel is always taken mod n. Also handle
nonexistence for odd p here.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common Function Module

namespace BSD.P8.Key

variable (A : EC ℚ) (p : Nat.Primes) (k : ℕ)

local notation "N" => p.val ^ (k + 1)

public def red : A.Short N →+ A.Short p where
  toFun x := ⟨p.val ^ k • x.val, ntors.mem_iff.mpr <| by rw [← mul_smul, ← pow_succ',
    ntors.smul_val]⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' := fun _ _ => Subtype.ext (smul_add ..)


public lemma red_val (x) : (red A p k x).val = p.val ^ k • x.val := by rfl

public lemma red_act (σ) (x) :
    red A p k (A.ρₙ N σ x) = A.ρₙ p σ (red A p k x) :=
  Subtype.ext (smul_comm (p.val ^ k) σ x.val)

private lemma red_ker (x : A.Short N) (hx : red A p k x = 0) :
    ∃ y : A.Short N, p.val • y = x := by
  obtain ⟨y, hy⟩ := A.surjective_nsmul_ac p x.val
  change p.val • y = _ at hy
  refine ⟨⟨y, ntors.mem_iff.mpr ?_⟩, Subtype.ext hy⟩
  rw [pow_succ, mul_smul, hy, ← red_val, hx]; rfl

private lemma nakayama (b : Basis (Fin 2) (ZMod p) (A.Short p))
    (u : Fin 2 → A.Short N) (hu : ∀ i, red A p k (u i) = b i) :
    ∃ B : Basis (Fin 2) (ZMod N) (A.Short N), ∀ i, B i = u i := by
  let f := Fintype.linearCombination (ZMod N) u
  have lift (x : A.Short p) : ∃ c, red A p k (f c) = x := by
    refine ⟨fun i => (b.repr x i).val, ?_⟩
    simp only [f, Fintype.linearCombination_apply, Nat.cast_smul_eq_nsmul, map_sum,
      map_nsmul, hu]
    simp_rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    exact b.sum_repr x
  have step (m) (hm : m ≤ k + 1) (x) : ∃ c, f c = p.val ^ m • x := by
    induction hm using Nat.decreasingInduction generalizing x with
    | self => exact ⟨0, by rw [map_zero, ntors.smul]⟩
    | of_succ m _ ih =>
      obtain ⟨c, hc⟩ := lift (red A p k x)
      obtain ⟨y, hy⟩ := red_ker A p k (x - f c) (by rw [map_sub, hc, sub_self])
      obtain ⟨d, hd⟩ := ih y
      exact ⟨d + p.val ^ m • c, by rw [map_add, hd, map_nsmul, pow_succ _ m, mul_smul, hy,
        smul_sub, sub_add_cancel]⟩
  have bij : Bijective f := by
    refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨fun x => ?_, ?_⟩
    · simpa using step 0 (by omega) x
    · rw [Nat.card_fun, A.card_short, A.dim_eq_one, Nat.card_fin, Nat.card_zmod, mul_one]
  refine ⟨(Pi.basisFun _ _).map (.ofBijective f bij), fun i => ?_⟩
  rw [Basis.map_apply, Pi.basisFun_apply]
  change f _ = _
  simp [f, Fintype.linearCombination_apply, Pi.single_apply]

private lemma trans {x y : A.Short p} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : A.Short p ≃ₗ[ZMod p] A.Short p, g x = y := by
  let u := LinearEquiv.toSpanNonzeroSingleton (ZMod p) _ x hx
  let v := LinearEquiv.toSpanNonzeroSingleton (ZMod p) _ y hy
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (u.symm.trans v)
  have e := hg (u 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at e
  change (1 : ZMod p) • y = g ((1 : ZMod p) • x) at e
  exact ⟨g, by simpa using e.symm⟩

/-- A primitive vector and an appropriate conjugate give bases
upstairs and downstairs. -/
public lemma axes (surj : Surjective (A.ρₙ p))
    (x : A.Short N) (hx : red A p k x ≠ 0) :
    ∃ τ, ∃ (B : Basis (Fin 2) (ZMod N) (A.Short N)) (b : Basis (Fin 2) (ZMod p) (A.Short p)),
      B 0 = x ∧ B 1 = A.ρₙ N τ x ∧ ∀ i, red A p k (B i) = b i := by
  let b₀ := finBasisOfFinrankEq _ _ (show finrank (ZMod p) (A.Short p) = 2 by
    rw [A.finrank_short, A.dim_eq_one, mul_one])
  obtain ⟨g, hg⟩ := trans A p (b₀.ne_zero 0) hx
  let b := b₀.map g
  have h0 : b 0 = red A p k x := (b₀.map_apply g 0).trans hg
  obtain ⟨h, hh⟩ := trans A p hx (b.ne_zero 1)
  obtain ⟨τ, rfl⟩ := surj h
  let u := ![x, A.ρₙ N τ x]
  have hu (i) : red A p k (u i) = b i := by
    fin_cases i
    · exact h0.symm
    · exact (red_act ..).trans hh
  obtain ⟨B, hB⟩ := nakayama A p k b u hu
  exact ⟨τ, B, b, hB 0, hB 1, fun i => by rw [hB, hu]⟩

attribute [-instance] DivisionRing.toRatAlgebra
local notation "Ω" => AlgebraicClosure ℚ

variable (P : A.pts ℚ)

/-- Action on p-th parts factors through action mod n. -/
@[expose] public def Factors : Prop :=
  ∀ (z : A.pts Ω), p.val • z = A.extend ℚ Ω P →
    ∀ σ τ, A.ρₙ N σ = A.ρₙ N τ → σ • z = τ • z

public lemma kummer_test (surj : Surjective (A.ρₙ p))
    (avoid : ¬ Factors A p k P) :
    Surjective (fun σ => A.translation N σ (Modn.mk N P)) := by
  unfold Factors at avoid
  push Not at avoid
  obtain ⟨z, hz, σ, τ, e, ne⟩ := avoid
  let g : (A.ρₙ N).ker := ⟨τ⁻¹ * σ, by rw [MonoidHom.mem_ker, map_mul, map_inv, e,
    inv_mul_cancel]⟩
  obtain ⟨w, hw⟩ := A.surjective_nsmul _ (p.val ^ k) z
  dsimp only at hw
  have hw' : N • w = A.extend ℚ Ω P := by rw [pow_succ', mul_smul, hw, hz]
  let d := Modn.mk N P
  have hn : red A p k (A.translation N g d) ≠ 0 := by
    intro h
    have : g.val • z = z := by
      apply sub_eq_zero.mp
      rw [← hw, smul_comm, ← smul_sub, ← A.translation_mk N g hw', ← red_val, h]
      rfl
    exact ne (inv_smul_eq_iff.mp ((mul_smul ..).symm.trans this))

  obtain ⟨s, B, _, h0, h1, -⟩ := axes A p k surj _ hn
  let g' : (A.ρₙ N).ker := ⟨s * g.val * s⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_mul,
    MonoidHom.mem_ker.mp g.prop, mul_one, map_inv, mul_inv_cancel]⟩
  rw [← A.translation_conj N s g g' rfl d] at h1
  intro x
  exact ⟨g ^ (B.repr x 0).val * g' ^ (B.repr x 1).val, by
    change A.translation _ _ d = x
    rw [A.translation_mul, A.translation_pow, A.translation_pow, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, ← h0, ← h1]
    simp_rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val]
    simpa only [Fin.sum_univ_two] using B.sum_repr x⟩

public lemma rational (z) (hz : p.val • z = A.extend ℚ Ω P)
    (fix : ∀ σ : GalAbs ℚ, σ • z = z) :
    ∃ y, p.val • y = P := by
  obtain ⟨y, rfl⟩ := A.gal_descend z fix
  exact ⟨y, A.extend_injective ℚ Ω ((map_nsmul ..).trans hz)⟩

private lemma killed (x : A.pts Ω) (hx : p.val • x = 0) : N • x = 0 := by
  rw [pow_succ, mul_smul, hx, smul_zero]

private lemma central (odd : Odd p.val) (surj : Surjective (A.ρₙ p)) :
    ∃ σ : GalAbs ℚ, ∀ x : A.pts Ω, N • x = 0 → σ • x = -x := by
  induction k with
  | zero =>
    rw [pow_one]
    obtain ⟨σ, h⟩ := surj (.neg _)
    refine ⟨σ, fun x hx => ?_⟩
    exact congrArg (fun g : _ ≃ₗ[_] _ => (g ⟨x, hx⟩).val) h
  | succ k ih =>
    obtain ⟨σ, h⟩ := ih
    refine ⟨σ ^ p.val, fun x hx => ?_⟩
    rw [pow_succ, mul_smul] at hx
    let e := σ • x + x
    have he : p.val • e = 0 := by
      unfold e
      rw [smul_add, smul_comm, h _ hx, neg_add_cancel]

    have act : σ • e = -e := h _ (killed _ _ _ _ he)
    have hx' : σ • x = e - x := (add_sub_cancel_right ..).symm
    have iter (m : ℕ) : σ ^ (2 * m + 1) • x = (2 * m + 1) • e - x := by
      induction m with
      | zero => simpa using hx'
      | succ m ih =>
        rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega, pow_succ', pow_succ',
          mul_smul, mul_smul, ih, smul_sub, smul_comm σ (2 * m + 1), act, hx',
          smul_sub, smul_sub, smul_comm σ (2 * m + 1), smul_neg, act, hx']
        simp only [add_smul, one_smul, smul_neg]
        abel
    obtain ⟨m, hm⟩ := odd
    specialize iter m
    rw [← hm, he, zero_sub] at iter
    exact iter

/-- A central negative identity has a unique fixed point on p-th
parts, which is therefore rational. -/
public theorem odd_case (odd : p.val ≠ 2) (surj : Surjective (A.ρₙ p))
    (h : Factors A p k P) : ∃ y, p.val • y = P := by
  obtain ⟨σ, minus⟩ := central A p k (p.prop.odd_of_ne_two odd) surj
  obtain ⟨y, hy⟩ := A.exists_part p P
  let u := (2 : ZMod p)⁻¹ • A.bump p σ hy
  have ne : (2 : ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero _ _ odd
  let z := y + u.val
  have hz : p.val • z = A.extend ℚ Ω P := by
    unfold z
    rw [smul_add, ntors.smul_val, add_zero, hy]
  have fix : σ • z = z := by
    have hu : u.val + u.val = σ • y - y := congrArg Subtype.val
      ((two_smul (ZMod p) u).symm.trans (smul_inv_smul₀ ne _))
    unfold z
    rw [smul_add, minus u.val (killed _ _ _ _ (ntors.smul_val _)),
      sub_eq_iff_eq_add'.mp hu.symm, ← add_assoc, add_neg_cancel_right]
  apply rational A p P z hz
  intro τ
  have minus' (x) : A.ρₙ N σ x = -x := Subtype.ext (minus _ (ntors.smul_val x))
  have eq : A.ρₙ N (σ * τ) = A.ρₙ N (τ * σ) := by
    refine LinearEquiv.ext fun x => ?_
    rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, minus', minus', map_neg]
  have fix' : σ • τ • z = τ • z := by rw [← mul_smul, h z hz _ _ eq, mul_smul, fix]
  let v := A.bump p τ hz
  have hv : v = 0 := by
    have : -v = v := by
      refine Subtype.ext ?_
      change -v.val = v.val
      rw [← minus _ (killed _ _ _ _ (ntors.smul_val _))]
      unfold v
      rw [A.bump_eq, smul_sub, fix', fix]
    exact (smul_eq_zero.mp ((two_smul (ZMod p) v).trans
      (neg_eq_iff_add_eq_zero.mp this))).resolve_left ne
  exact sub_eq_zero.mp (congrArg Subtype.val hv)

end BSD.P8.Key

end OAI.NumberTheory.BirchSwinnertonDyer
