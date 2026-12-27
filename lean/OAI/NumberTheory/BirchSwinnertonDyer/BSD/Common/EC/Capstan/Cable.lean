module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Roots

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.MatLattice

/-!
# The Tate sequence

Directly in the Tate module, using a Kummer cocycle of the Tate parameter.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan

open Filter Topology
open scoped LocalNorm

variable {E : EC ℚ} {p : Nat.Primes} (C : E.Capstan p) (ℓ : Nat.Primes)

local notation "G" => GalAbs ℚ_[p]
local notation "I" => localInertia ℚ_[p]
local notation "K" => ℚ_[p]
local notation "Ω" => AlgebraicClosure ℚ_[p]

set_option autoImplicit false

open CRep tateZ

-- No compatible tower of roots can be fixed by an open subgroup
-- of inertia: otherwise we take their norm over the orbit and see
-- that the valuation has arbitrarily deep divisions.
lemma no_tower {u : Additive Kˣ} (hu : ‖u.toMul.val‖ < 1)
    {t} (ht : Divisions ℓ u t)
    (h : ∀ᶠ g : I in 𝓝 1, g • t = t) : False := by
  have lc : IsLocallyConstant (fun g : I => g • t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
    have : Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
      rw [← inv_mul_cancel g]; exact (continuous_const.mul continuous_id).tendsto g
    filter_upwards [this.eventually h] with x hx
    rwa [mul_smul, inv_smul_eq_iff] at hx
  let S := MulAction.orbit I t
  let : Fintype S := lc.range_finite.fintype
  let z := u.toMul.val ^ Fintype.card S
  have zne : z ≠ 0 := pow_ne_zero _ u.toMul.ne_zero
  have zn : ‖z‖ < 1 := by
    have : Nonempty S := ⟨⟨_,1,rfl⟩⟩
    unfold z; rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hu Fintype.card_ne_zero
  have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  have zv : 0 < z.valuation := neg_lt_zero.mp ((zpow_right_strictMono₀ hp).lt_iff_lt.mp (by
    rwa [← Padic.norm_eq_zpow_neg_valuation zne, zpow_zero]))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt z.valuation
    (show (1 : ℤ) < ℓ from by exact_mod_cast ℓ.prop.one_lt)
  let x := ∏ s : S, s.val n
  have xe : x ^ (ℓ.val ^ n) = algebraMap K Ω z := by
    rw [← Finset.prod_pow, map_pow, ← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    rintro ⟨_,g,rfl⟩ -
    change g.val (t n) ^ _ = _
    rw [← map_pow, ht.pow, AlgEquiv.commutes]
  obtain ⟨y,hy⟩ := exists_norm_eq_of_inertia_fixed x fun g hg => by
    rw [map_prod]
    exact Fintype.prod_equiv (MulAction.toPerm (⟨g,hg⟩ : I)) _ _ fun _ => rfl
  have he : ‖y ^ (ℓ.val ^ n)‖ = ‖z‖ := by rw [norm_pow,← hy, ← norm_pow, xe, norm_algebraMap']
  have hne := norm_ne_zero_iff.mp (he.trans_ne (norm_ne_zero_iff.mpr zne))
  apply hn.not_ge
  refine Int.le_of_dvd zv ⟨y.valuation, ?_⟩
  rw [← Nat.cast_pow, ← Padic.valuation_pow]
  rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.norm_eq_zpow_neg_valuation zne] at he
  exact neg_injective ((zpow_right_strictMono₀ hp).injective he.symm)

abbrev ori : AlgebraicClosure ℚ →+* Ω := (ratPlace p).prolong.toRingHom

local notation "ε" => cyc K ℓ

-- Clearing denominators, a splitting would give such a tower.
lemma nonsplit {u : Additive Kˣ} (hu : ‖u.toMul.val‖ < 1) (z : (tateZ K ℓ 1).Z1)
    (hz : kummer ℓ ori u = H1.mk z) (c : ℚ_[ℓ]) :
    ¬ ∀ᶠ g : I in 𝓝 1, ((z g : ℤ_[ℓ]) : ℚ_[ℓ]) = c - ((ε g).val : ℚ_[ℓ]) * c := by
  intro h
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, m ≠ 0 ∧ ‖(m : ℚ_[ℓ]) * c‖ < 1 := by
    have hf := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).mul_const c
    rw [zero_mul] at hf
    obtain ⟨n, hn⟩ := (hf.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℚ_[ℓ])‖ < 1))).exists
    exact ⟨ℓ.val^n, NeZero.ne _, by rw [Nat.cast_pow]; exact hn⟩
  let d : ℤ_[ℓ] := ⟨_,hm'.le⟩
  let w := m • z + (tateZ K ℓ 1).coboundary d
  have hw : kummer ℓ ori (m • u) = H1.mk w := by
    rw [map_nsmul,hz,map_add,map_nsmul,H1.mk_coboundary,add_zero]
  obtain ⟨t,ht,ht'⟩ := (kummer_eq_mk_iff ..).mp hw
  apply no_tower ℓ (by change ‖u.toMul.val ^ m‖ < _; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu hm) ht
  filter_upwards [h] with g hg
  have hwg : w g = 0 := by
    rw [Z1.add_apply,Z1.nsmul_apply,coboundary_apply,tateZ_ρ,tateChar_one]
    change m • (z g : ℤ_[ℓ]) + ((ε g).val * d - d) = 0
    rw [nsmul_eq_mul]
    apply Subtype.ext
    push_cast
    rw [hg]
    unfold d
    ring
  funext n
  change g.val (t n) = t n
  rw [← div_eq_one_iff_eq (ht.nz n), ← ht', hwg, map_zero, ZMod.val_zero,pow_zero]

local notation "M" => E.cof.atPrime p ℓ

def link : (M).toCRep ≃ₗ[ℤ_[ℓ]] Tate ℓ (E.pts Ω) :=
  (E.tateCofEquiv ℓ).trans (E.resTp ℓ (L := K) (ratPlace p).prolong).toLinearEquiv

lemma link_act (g : G) (x) (n) :
    link ℓ ((M).toCRep.ρ g x) n =
      E.map g.toRingHom (Subsingleton.elim ..) (link ℓ x n) :=
  congrArg (fun v : Tate ℓ (E.pts Ω) => v n) ((E.tpCofIsoAt p ℓ).hom.comm g x)

def ζ (n : ℕ) : Ω := ori (bettiRoot (ℓ.val ^ n))

lemma primitive (n : ℕ) : IsPrimitiveRoot (ζ (p := p) ℓ n) (ℓ.val ^ n) :=
  (bettiRoot_primitive (NeZero.ne _)).map_of_injective ori.injective

lemma nz (n) : ζ (p := p) ℓ n ≠ 0 :=
  (primitive ℓ n).ne_zero (NeZero.ne _)

/-- Image of the Betti roots of unity. -/
public def axis : (M).toCRep := (link ℓ).symm {
  seq n := C.t (ζ ℓ n)
  zero' := by rw [ζ,pow_zero,bettiRoot_one,map_one,C.one]
  step' n := by rw [← C.pow (nz ℓ _),ζ,ζ, ← map_pow,pow_succ,bettiRoot_mul_pow _ _ ℓ.prop.ne_zero]
}

lemma link_axis (n) : link ℓ (C.axis ℓ) n = C.t (ζ ℓ n) := by
  rw [axis,LinearEquiv.apply_symm_apply]; rfl

public lemma test (n) :
    C.t ((ratPlace p).prolong (bettiRoot (ℓ.val ^ n))) =
      (E.tpCofIsoAt p ℓ).hom (C.axis ℓ) n :=
  (link_axis C ℓ n).symm

public lemma axis_ne : C.axis ℓ ≠ 0 := by
  intro h
  have z := primitive (p := p) ℓ 1
  apply z.ne_one (by rw [pow_one]; exact ℓ.prop.one_lt)
  apply C.inj (nz ℓ _)
  · apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne (ℓ.val ^ 1))).mp
    rw [← norm_pow,one_pow,← norm_pow,z.pow_eq_one]
  · rw [← link_axis,h,map_zero,Tate.zero_apply,C.one]

public lemma act_axis (g : G) :
    (M).toCRep.ρ g (C.axis ℓ) = C.χ g • (ε g).val • C.axis ℓ := by
  refine (link ℓ).injective (Tate.ext fun n => ?_)
  rw [link_act,map_zsmul,map_smul,Tate.zsmul_apply,Tate.smul_apply,link_axis,
    C.gal g (nz ℓ _),cyc_toZModPow,cycMod_spec g (primitive ℓ n).pow_eq_one,C.pow (nz ℓ _)]

lemma twist :
    ∃ (y : (M).toCRep) (z : G → ℤ_[ℓ]),
      (∀ g : G, (M).toCRep.ρ g y = C.χ g • (y + z g • C.axis ℓ)) ∧
      ∀ c : ℚ_[ℓ], ¬ ∀ᶠ g : I in 𝓝 1,
        (z g : ℚ_[ℓ]) = c - ((ε g).val : ℚ_[ℓ]) * c := by
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr C.fixed
  let u := Additive.ofMul (Units.mk0 a ((map_ne_zero _).mp (ha.trans_ne C.q_ne)))
  have ha : algebraMap K Ω u.toMul.val = C.q := ha
  obtain ⟨z,hz⟩ := H1.mk_surjective (kummer ℓ ori u)
  obtain ⟨t,ht,ht'⟩ := (kummer_eq_mk_iff ..).mp hz.symm
  obtain ⟨y,hy⟩ := (link ℓ).surjective {
    seq n := C.t (t n)
    zero' := by rw [ht.1,ha,C.ker C.q_ne]; exact ⟨1,(zpow_one _).symm⟩
    step' n := by rw [← C.pow (ht.nz _),ht.2]
  }
  refine ⟨y,z,fun g => ?_, nonsplit ℓ (by rw [← norm_algebraMap' Ω, ha]; exact C.small) z hz.symm⟩
  refine (link ℓ).injective (Tate.ext fun n => ?_)
  have ey : link ℓ y n = C.t (t n) := congrArg (· n) hy
  rw [link_act,map_zsmul,map_add,map_smul,Tate.zsmul_apply,Tate.add_apply,Tate.smul_apply,
    ey,link_axis,C.gal g (ht.nz _),← C.pow (nz ℓ _),ζ,ht',C.div _ (ht.nz _),add_sub_cancel]
  exact (map_ne_zero _).mpr (ht.nz _)

public lemma χ_ne (g : G) : (C.χ g : ℚ_[ℓ]) ≠ 0 := by
  exact_mod_cast ((Group.isUnit g).map C.χ).ne_zero

open Module

/-- A basis exhibiting the twisted Tate sequence with its
nonsplitting (even on any open subgroup of inertia). -/
public lemma basis :
    ∃ (b : Module.Basis (Fin 2) ℚ_[ℓ] (E.cof.atPrime p ℓ).V) (s : G → ℚ_[ℓ]),
      (∀ g : G, (E.cof.atPrime p ℓ).V.ρ g (b 0) =
        ((C.χ g : ℚ_[ℓ]) * ((cyc ℚ_[p] ℓ g).val : ℚ_[ℓ])) • b 0) ∧
      (∀ g : G, (E.cof.atPrime p ℓ).V.ρ g (b 1) =
        (C.χ g : ℚ_[ℓ]) • (b 1 + s g • b 0)) ∧
      ∀ c : ℚ_[ℓ], ¬ ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1,
        s g = c - ((cyc ℚ_[p] ℓ g).val : ℚ_[ℓ]) * c := by
  obtain ⟨y₀,z,ez,hz⟩ := C.twist ℓ
  let x := (M).zInc (C.axis ℓ)
  let y := (M).zInc y₀
  have ex (g) : (M).V.ρ g x =
      ((C.χ g : ℚ_[ℓ]) * ((ε g).val : ℚ_[ℓ])) • x := by
    rw [← SHom.comm,act_axis,map_zsmul,map_smulₛₗ,mul_smul,Int.cast_smul_eq_zsmul]; rfl
  have ey (g) : (M).V.ρ g y = (C.χ g : ℚ_[ℓ]) • (y + (z g : ℚ_[ℓ]) • x) := by
    rw [← SHom.comm,ez,map_zsmul,map_add,map_smulₛₗ,Int.cast_smul_eq_zsmul]; rfl
  have hx : x ≠ 0 := fun h => C.axis_ne ℓ ((M).zLattice.injective (h.trans (map_zero _).symm))
  have hi : LinearIndependent ℚ_[ℓ] ![y,x] := by
    refine linearIndependent_fin2.mpr ⟨hx, fun c hc => hz (-c) (Eventually.of_forall fun g => ?_)⟩
    change c • x = y at hc
    have h := ey g
    rw [← hc,map_smul,ex,← add_smul,smul_smul,smul_smul] at h
    have e := smul_left_injective _ hx h
    apply mul_left_cancel₀ (C.χ_ne ℓ g)
    linear_combination -e
  have hdim : Fintype.card (Fin 2) = finrank ℚ_[ℓ] (M).V :=
    (Fintype.card_fin _).trans ((finrank_fintype_fun_eq_card ℚ_[ℓ]).trans E.card_cof).symm
  let b := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank hdim).ge
  refine ⟨b.reindex (Equiv.swap 0 1), fun g => z g, ?_, ?_, hz⟩
  · simp only [b,Basis.reindex_apply,Equiv.symm_swap,Equiv.swap_apply_left,Basis.coe_mk]
    exact ex
  · simp only [b,Basis.reindex_apply,Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_right,Basis.coe_mk]
    exact ey

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Capstan
