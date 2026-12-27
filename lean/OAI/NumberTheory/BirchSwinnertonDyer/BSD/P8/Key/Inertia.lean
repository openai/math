module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan.Onto
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Exists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Calc.ModImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadVp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Characters

/-!
# Multiplicative inertia

We use I₁ behavior: degree one and valuation of j equal to −1. From
Tate parametrization over inertia, we get the following three properties:

* torsion axes acted on by cyclotomic;
* some element of inertia acts nontrivially on p-torsion yet trivially
  on p-th roots of unity;
* in the prime-to-residue-characteristic case, p-divisibility of the
  inertia-invariants on points.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common Function

noncomputable section

namespace BSD.P8.Key

attribute [-instance] DivisionRing.toRatAlgebra
local notation "Ω" => AlgebraicClosure ℚ

public structure Multiplicative (A : EC ℚ) (q : Nat.Primes) : Prop where
  axis (n : ℕ) [NeZero n] :
    ∃ x : A.Short n, (∀ m : ℕ, m • x.val = 0 → n ∣ m) ∧
      ∀ σ ∈ (ratPlace q).inertia, A.ρₙ n σ x = (cycMod ℚ n σ).val • x
  moves (p : Nat.Primes) :
    ∃ σ ∈ (ratPlace q).inertia, cycMod ℚ p σ = 1 ∧ A.ρₙ p σ ≠ 1
  divide (p : Nat.Primes) (ne : q ≠ p)
      (x : A.pts Ω) (hx : ∀ σ ∈ (ratPlace q).inertia, σ • x = x) :
    ∃ y, p.val • y = x ∧ ∀ σ ∈ (ratPlace q).inertia, σ • y = y

section

open scoped LocalNorm

variable {q : Nat.Primes}

local notation "K" => ℚ_[q]
local notation "L" => AlgebraicClosure K
local notation "I" => localInertia K

private lemma step {x : L} (nz : x ≠ 0) (fix : ∀ σ ∈ I, σ x = x) :
    ∃ m : ℤ, ‖x‖ = (q.val : ℝ) ^ m := by
  obtain ⟨y, hy⟩ := exists_norm_eq_of_inertia_fixed _ fix
  refine ⟨_, hy.trans <| Padic.norm_eq_zpow_neg_valuation ?_⟩
  rwa [← norm_ne_zero_iff, ← hy, norm_ne_zero_iff]

private lemma ramifies (p : Nat.Primes) (u : L) (hu : ‖u‖ ^ p.val = (q.val : ℝ)⁻¹) :
    ∃ σ ∈ I, cycMod K p σ = 1 ∧ σ u ≠ u := by
  classical
  by_contra! h
  let χ := (cycMod K p).comp (I).subtype
  choose g hg using χ.rangeRestrict_surjective
  have agree (s t : I) (e : χ.rangeRestrict s = χ.rangeRestrict t) :
      s.val u = t.val u := by
    have a : χ (t⁻¹ * s) = 1 := by
      rw [map_mul, map_inv, inv_mul_eq_one]
      exact congrArg Subtype.val e.symm
    exact t.val.symm.injective ((h _ (t⁻¹ * s).prop a).trans (t.val.symm_apply_apply u).symm)
  let y := ∏ a, (g a).val u
  let N := Fintype.card χ.range
  have hp : (1 : ℝ) < q := by exact_mod_cast q.prop.one_lt
  have yn : ‖y‖ ^ p.val = (q.val : ℝ) ^ (-(N : ℤ)) := by
    have eq (a) := norm_algHom (g a).val.toAlgHom u
    change ∀ a, ‖(g a).val u‖ = _ at eq
    rw [norm_prod]
    simp_rw [eq, Finset.prod_const, Finset.card_univ]
    rw [pow_right_comm, hu, zpow_neg, zpow_natCast, inv_pow]
  have nz : y ≠ 0 := by
    intro e
    rw [e, norm_zero, zero_pow p.prop.ne_zero] at yn
    exact (zpow_ne_zero _ (zero_lt_one.trans hp).ne') yn.symm
  obtain ⟨m, hm⟩ := step nz fun σ hσ => by
    rw [map_prod]
    let s : I := ⟨σ, hσ⟩
    refine Fintype.prod_equiv (Equiv.mulLeft (χ.rangeRestrict s)) _ _ fun a => ?_
    exact agree (s * g a) _ (by rw [map_mul, hg, hg]; rfl)
  rw [hm, ← zpow_natCast _ p.val, ← zpow_mul] at yn
  have dvd : (p.val : ℤ) ∣ N := by
    rw [← dvd_neg, ← (zpow_right_strictMono₀ hp).injective yn]
    exact dvd_mul_left ..
  have card : N ≤ p.val - 1 := (Fintype.card_le_of_injective _ (Subtype.val_injective
    (p := (· ∈ χ.range)))).trans_eq (ZMod.card_units_eq_totient _ |>.trans
      (Nat.totient_prime p.prop))
  have : p.val ≤ N := Nat.le_of_dvd Fintype.card_pos (by exact_mod_cast dvd)
  have := p.prop.pos
  omega

private lemma unit_root {p : Nat.Primes} (ne : q ≠ p)
    {u : L} (nu : ‖u‖ = 1) (fix : ∀ σ ∈ I, σ u = u) :
    ∃ v, v ≠ 0 ∧ v ^ p.val = u ∧ ∀ σ ∈ I, σ v = v := by
  obtain ⟨v, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u p.prop.pos
  have nv : ‖v‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one p.prop.ne_zero).mp
    (by rw [← norm_pow, nu, one_pow])
  have nz := norm_ne_zero_iff.mp (nv.trans_ne one_ne_zero)
  have np : ‖(p.val : L)‖ = 1 := by
    rw [← map_natCast (algebraMap K L), norm_algebraMap']
    exact norm_prime_one (ratPlace q) ne
  refine ⟨v, nz, rfl, fun σ hσ => (div_eq_one_iff_eq nz).mp (root_eq_one np _ ?_ ?_)⟩
  · rw [div_pow, ← map_pow, fix σ hσ, div_self (pow_ne_zero _ nz)]
  · rw [div_sub_one nz, norm_div, nv, div_one]
    exact hσ v nv.le

local notation "v" => ratPlace q

variable (A : EC ℚ)

private local instance (q : Nat.Primes) : Algebra ℚ (AlgebraicClosure ℚ_[q]) :=
  DivisionRing.toRatAlgebra

private def incl (q : Nat.Primes) : A.pts Ω →+ A.pts (AlgebraicClosure ℚ_[q]) :=
  A.map (ratPlace q).prolong.toRingHom (Subsingleton.elim ..)

private lemma inj : Injective (incl A q) :=
  A.map_injective ..

private lemma tors (n : ℕ) [NeZero n] (y : A.pts L) (hy : n • y = 0) :
    ∃ x : A.Short n, incl A q x.val = y := by
  have bij : Bijective (ntors.map n (incl A q)) :=
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Subtype.ext (inj A (congrArg Subtype.val h)), (A.card_ntors _ n).trans
        (A.card_ntors _ n).symm⟩
  obtain ⟨x, hx⟩ := bij.2 ⟨y, hy⟩
  exact ⟨x, congrArg Subtype.val hx⟩

private lemma lift (n : ℕ) [NeZero n] (x) (y) (hy : n • y = incl A q x) :
    ∃ z, n • z = x ∧ incl A q z = y := by
  obtain ⟨w, hw⟩ := A.surjective_nsmul _ n x
  dsimp only at hw
  obtain ⟨t, ht⟩ := tors A n (y - incl A q w) (by rw [smul_sub, hy, ← map_nsmul, hw, sub_self])
  exact ⟨t.val + w, by rw [smul_add, ntors.smul_val, hw, zero_add],
    by rw [map_add, ht, sub_add_cancel]⟩

variable (C : A.Capstan q)

private lemma act (hd : A.degree q = 1) (σ) (hσ : σ ∈ I)
    {u} (nz : u ≠ 0) (x) (hx : incl A q x = C.t u) :
    incl A q ((v).loc σ • x) = C.t (σ u) := by
  rw [← one_smul ℤ (C.t _), ← C.unram hd σ hσ, ← C.gal σ nz, ← hx]
  unfold incl
  rw [GS.smul_pts, GS.mapPts, GS.map_map, GS.map_map]
  exact A.map_congr (RingHom.ext ((Place.finite v).loc_apply σ)) x

private lemma of_capstan (hd : A.degree q = 1) (hq : ‖C.q‖ = (q.val : ℝ)⁻¹) :
    Multiplicative A q where
  axis n _ := by
    obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
    have nz := hu.ne_zero (NeZero.ne _)
    obtain ⟨x, hx⟩ := tors A n (C.t u) (by rw [← C.pow nz, hu.pow_eq_one, C.one])
    refine ⟨x, fun m hm => hu.dvd_of_pow_eq_one m (C.inj (pow_ne_zero _ nz) ?_ ?_), ?_⟩
    · have e := (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, NeZero.pos n, hu.pow_eq_one⟩).norm_eq_one
      rw [norm_one, norm_pow, e, one_pow]
    · rw [C.one, C.pow nz, ← hx, ← map_nsmul, hm, map_zero]
    · rintro _ ⟨σ, hσ, rfl⟩
      change A.ρₙ n ((v).loc σ) x = (cycMod ℚ n ((v).loc σ)).val • x
      change GalAbs K at σ
      rw [cycMod_loc, ← ZMod.natCast_zmod_val ((cycMod (v).Completion n) σ).val,
        Nat.cast_smul_eq_nsmul]
      refine Subtype.ext (inj A (q := q) ?_)
      rw [GS.val_ρₙ, act A C hd _ hσ nz _ hx, cycMod_spec σ hu.pow_eq_one, C.pow nz, ← hx,
        ← map_nsmul]
      rfl
  moves p := by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq C.q p.prop.pos
    have nz : u ≠ 0 := by rintro rfl; rw [zero_pow p.prop.ne_zero] at hu; exact C.q_ne hu.symm
    obtain ⟨σ, hσ, hc, hn⟩ := ramifies p u (by rw [← norm_pow, hu, hq])
    obtain ⟨x, hx⟩ := tors A p (C.t u) (by rw [← C.pow nz, hu, C.ker C.q_ne]; exact ⟨1, (zpow_one _).symm⟩)
    refine ⟨(v).loc σ, ⟨_, hσ, rfl⟩, (cycMod_loc ..).trans hc, fun e =>
      hn (C.inj nz (show ‖σ u‖ = _ from norm_algHom σ.toAlgHom u) ?_).symm⟩
    rw [← act A C hd _ hσ nz _ hx, ← GS.val_ρₙ, e]
    exact hx.symm
  divide p ne x hx := by
    obtain ⟨u, nz, hu⟩ := C.onto (incl A q x)
    have fix (σ) (hσ : σ ∈ I) : σ u = u := by
      symm
      apply C.inj nz (show ‖σ u‖ = _ from norm_algHom σ.toAlgHom u)
      rw [← act A C hd _ hσ nz _ hu.symm, hx ((v).loc σ) ⟨_, hσ, rfl⟩, hu]
    obtain ⟨m, hm⟩ := step nz fix
    have unit : ‖u * C.q ^ m‖ = 1 := by
      rw [norm_mul, norm_zpow, hm, hq, inv_zpow, mul_inv_cancel₀]
      exact zpow_ne_zero _ (NeZero.ne _)
    obtain ⟨z, zn, hz, fz⟩ := unit_root ne unit (fun σ hσ => by
      rw [map_mul, fix σ hσ, map_zpow₀, C.fixed])
    have qn := zpow_ne_zero m C.q_ne
    obtain ⟨y, hy, ey⟩ := lift A p x (C.t z) (by
      rw [← C.pow zn, hz, C.mul nz qn, (C.ker qn).mpr ⟨_, rfl⟩, add_zero, hu])
    refine ⟨y, hy, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    apply inj A (q := q)
    change GalAbs K at σ
    change incl A q ((v).loc σ • y) = _
    rw [act A C hd _ hσ zn _ ey, fz σ hσ, ey]

end

open CategoryTheory BSD.P6.Three89

@[expose] public def badPrime : Nat.Primes := ⟨389, by decide +kernel⟩

private lemma at_cond (d : ℤ) (hd : (C d).degree badPrime = 1) : Multiplicative (C d) badPrime := by
  have j : (W d).j = 112 ^ 3 / 389 := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', Δ_model]
    unfold W model
    split_ifs <;> norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have one : ‖(112 : ℚ_[badPrime])‖ = 1 := by
    simpa using Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime badPrime 112)
  have norm : ‖((W d).j : ℚ_[badPrime])‖ = badPrime := by
    rw [j]; push_cast
    have eq : (389 : ℚ_[badPrime]) = badPrime := by change 389 = ((389 : ℕ) : ℚ_[badPrime]); norm_num
    rw [norm_div, norm_pow, one, one_pow, eq, Padic.norm_p, one_div, inv_inv]
  obtain ⟨t, ht, -⟩ := (C d).exists_capstan badPrime (W d) (.refl _)
    (by rw [norm]; exact_mod_cast badPrime.prop.one_lt)
  exact of_capstan (C d) t hd (by rw [ht, norm])

private lemma deg : E.degree badPrime = 1 := by rw [Calc.degreeE]; rfl

public theorem multiplicative_E : Multiplicative E badPrime := at_cond 1 deg

public theorem multiplicative_F1 : Multiplicative F1 badPrime :=
  at_cond (-4) ((geometricTwist₁.away (q := badPrime) (by decide)).1.trans deg)

end BSD.P8.Key

end
end OAI.NumberTheory.BirchSwinnertonDyer
