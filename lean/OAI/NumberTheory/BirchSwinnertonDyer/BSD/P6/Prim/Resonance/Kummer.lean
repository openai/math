module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Units
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalKummer

/-!
# Auxiliary Kummer theory
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance

open Common
open Nat (Primes)

section

/-! ## Hilbert 90 on a subgroup

Variant of `Common.unitsRep.hilbert90`, applied on a subgroup and
to a μ-valued cocycle in coordinates.
-/

open Soule
local notation "Γ" => GalAbs ℚ

variable {p : Primes} {n : ℕ}
local notation "Q" => ZMod (p.val ^ n)

/-- Cyclotomic character mod $p^n$. -/
def kappa (p : Primes) (n : ℕ) : Γ →* ZMod (p.val ^ n) :=
  ((PadicInt.toZModPow n).toMonoidHom.comp (Units.coeHom _)).comp (cyc ℚ p)

/-- Coordinate parametrization of the $p^n$-th roots of unity. -/
def omega (p : Primes) (n : ℕ) (x : ZMod (p.val ^ n)) : Ω :=
  bettiRoot (p.val ^ n) ^ x.val

theorem omega_reduce (x : ℤ_[p]) :
    omega p n (PadicInt.toZModPow n x) = eps p n x := (eps_def ..).symm

theorem omega_zero : omega p n 0 = 1 := by simp [omega]

theorem omega_add (x y : Q) : omega p n (x + y) = omega p n x * omega p n y := by
  obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) x
  obtain ⟨y, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) y
  rw [← map_add, omega_reduce, omega_reduce, omega_reduce, eps_add]

theorem omega_map (g : Γ) (x : Q) :
    g (omega p n x) = omega p n (kappa p n g * x) := by
  obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) x
  rw [omega_reduce, eps_map, ← omega_reduce, map_mul]
  rfl

private theorem omega_prim : IsPrimitiveRoot (bettiRoot (p.val ^ n)) (p.val ^ n) :=
  bettiRoot_primitive (pow_ne_zero _ p.prop.ne_zero)

theorem omega_injective : Function.Injective (omega p n) := fun x y h =>
  ZMod.val_injective _ (omega_prim.pow_inj x.val_lt y.val_lt h)

theorem omega_pow (x : Q) : omega p n x ^ (p.val ^ n) = 1 := by
  rw [omega, pow_right_comm, omega_prim.pow_eq_one, one_pow]

theorem omega_ne (x : Q) : omega p n x ≠ 0 := fun hx => by
  have := omega_pow x
  rw [hx, zero_pow (pow_ne_zero _ p.prop.ne_zero)] at this
  exact zero_ne_one this

theorem omega_onto {y : Ω} (h : y ^ (p.val ^ n) = 1) :
    ∃ x, omega p n x = y := by
  obtain ⟨i, hi, rfl⟩ := omega_prim.eq_pow_of_pow_eq_one h
  exact ⟨i, by rw [omega, ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩

theorem omega_drop {m : ℕ} (h : n ≤ m) (x : ZMod (p.val ^ m)) :
    omega p m x ^ (p.val ^ (m - n)) =
      omega p n (ZMod.castHom (pow_dvd_pow p.val h) _ x) := by
  obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow m) x
  rw [show ZMod.castHom (pow_dvd_pow p.val h) Q ((PadicInt.toZModPow m) x) =
    (PadicInt.toZModPow n) x from PadicInt.cast_toZModPow n m h x, omega_reduce, omega_reduce]
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [Nat.succ_sub h, pow_succ', pow_mul, eps_next]
    exact ih

private theorem sum_exists {E : IntermediateField ℚ Ω} {I : Type} [Fintype I]
    (f : I → E →ₐ[ℚ] Ω) (hf : Function.Injective f)
    (w : I → Ω) (j : I) (h : w j ≠ 0) :
    ∃ x : E, (∑ i, w i * (f i) x) ≠ 0 := by
  by_contra! h'
  have hz : ∑ i, w i • (f i).toLinearMap = 0 := LinearMap.ext fun x => by
    rw [LinearMap.sum_apply]
    exact h' x
  exact h (Fintype.linearIndependent_iff.mp
    ((linearIndependent_algHom_toLinearMap ℚ E Ω).comp f hf) w hz j)

open scoped Topology

/-- Produce a root from a finite cyclotomic cocycle. -/
theorem hilbert (H : Subgroup Γ) (f : Γ → Q) (ct : IsLocallyConstant f)
    (law : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g + kappa p n g * f h) :
    ∃ y : Ω, y ≠ 0 ∧ ∀ g ∈ H, g y = y * omega p n (f g) := by
  classical
  have fid : f 1 = 0 := by
    simpa using (law 1 H.one_mem 1 H.one_mem).symm
  have hz : {g | f g = 0} ∈ 𝓝 1 :=
    (ct.isOpen_fiber 0).mem_nhds fid
  obtain ⟨E, fin, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp hz
  let a (g : H) := g.val.toAlgHom.comp E.val
  have constant (g g' : H) (he : a g = a g') : f g.val = f g'.val := by
    have k : f (g.val⁻¹ * g'.val) = 0 := hE <|
      (E.mem_fixingSubgroup_iff _).mpr fun x hx => by
        rw [AlgEquiv.mul_apply,
          show g'.val x = g.val x from DFunLike.congr_fun he.symm ⟨x, hx⟩]
        exact g.val.symm_apply_apply _
    simpa [k] using (law _ g.property _
      (H.mul_mem (H.inv_mem g.property) g'.property)).symm
  let I := Set.range a
  choose rep hr using fun i : I => i.property
  let shift (g : H) (i : I) : I := ⟨g.val.toAlgHom.comp i.val, ⟨g * rep i, by
    rw [← hr i]
    rfl⟩⟩
  let perm (g : H) : Equiv.Perm I := {
    toFun := shift g
    invFun := shift g⁻¹
    left_inv _ := Subtype.ext (AlgHom.ext fun _ => g.val.symm_apply_apply _)
    right_inv _ := Subtype.ext (AlgHom.ext fun _ => g.val.apply_symm_apply _)
  }
  let w (i : I) := omega p n (f (rep i).val)
  let := Fintype.ofFinite I
  obtain ⟨x, hx⟩ := sum_exists (I := I) Subtype.val Subtype.val_injective w
    ⟨a 1, 1, rfl⟩ (omega_ne _)
  refine ⟨_, inv_ne_zero hx, fun g hg => ?_⟩
  rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ hx, ← div_eq_mul_inv,
    div_eq_iff ((map_ne_zero g).mpr hx), map_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (perm ⟨g, hg⟩)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← mul_assoc]
  unfold w
  have e := hr (perm ⟨g, hg⟩ i)
  change _ = g.toAlgHom.comp i.val at e
  rw [constant _ ((⟨g, hg⟩ : H) * rep i) (e.trans (by rw [← hr i]; rfl)),
    Subgroup.coe_mul, law g hg _ (rep i).property, omega_add, omega_map]
  rfl

end

/-! ## Coboundaries and restriction through a tame index -/

/-- Coboundary descent by averaging an H-fixed vector in the
affine action. -/
theorem average {G R M : Type} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    (H : Subgroup G) [H.Normal] (hi : H.index ≠ 0) (hu : IsUnit (H.index : R))
    (a : G → Module.End R M) (act : ∀ g h x, a (g * h) x = a g (a h x))
    (f : G → M) (law : ∀ g h, f (g * h) = f g + a g (f h))
    (v : M) (hv : ∀ h ∈ H, f h = a h v - v) :
    ∃ w, ∀ g, f g = a g w - w := by
  let t g := a g v - f g
  have rule g h : t (g * h) = a g (t h) - f g := by
    unfold t
    rw [act, law, map_sub]
    abel
  have eq {g h : G} (e : (g : G ⧸ H) = h) : t g = t h := by
    have r : t (g⁻¹ * h) = v := by unfold t; rw [hv _ (QuotientGroup.eq.mp e), sub_sub_cancel]
    simpa [r] using (rule g (g⁻¹ * h)).symm
  let : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hi
  let := Fintype.ofFinite (G ⧸ H)
  let s := ∑ i : G ⧸ H, t i.out
  obtain ⟨u, eu⟩ := hu
  refine ⟨((u⁻¹ : Rˣ) : R) • s, fun g => ?_⟩
  have h : a g s - (u : R) • f g = s := by
    unfold s
    rw [map_sum, eu, Nat.cast_smul_eq_nsmul, Subgroup.index, Nat.card_eq_fintype_card,
      ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (g : G ⧸ H)) (fun i => t i.out))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← rule]
    apply eq
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    rfl
  rw [map_smul, ← smul_sub, sub_eq_iff_eq_add.mp h, add_sub_cancel_left,
    ← mul_smul, Units.inv_mul, one_smul]

/-! ## Quiet roots and valuation divisibility -/

open scoped LocalNorm
variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
variable (ι : L →ₐ[K] AlgebraicClosure K)
    (v : FPlace K) {q : ℕ} [NeZero q]
    {x : Lˣ} {y : AlgebraicClosure K}

omit [NeZero q] in
private theorem divides_iff :
    (q : ℤ) ∣ globalOrd (v.over ι) (.ofMul x) ↔
    ∃ z : Lˣ, v.absClosure (ι x) = v.absClosure (ι z) ^ q := by
  let ord := globalOrd (v.over ι)
  have key (z : Lˣ) :
      ord (.ofMul x) = (q : ℤ) * ord (.ofMul z) ↔
      v.absClosure (ι x) = v.absClosure (ι z) ^ q := by
    rw [← nsmul_eq_mul, ← map_nsmul]
    unfold ord
    rw [globalOrd_eq, ← FPlace.abs_apply, ← FPlace.abs_apply, v.abs_over, v.abs_over,
      toMul_nsmul, Units.val_pow_eq_pow_val, map_pow, map_pow]
    rfl
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨z, rfl⟩ := surjective_globalOrd (v.over ι) i
    exact ⟨z.toMul, (key _).mp hi⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, (key z).mpr hz⟩

theorem divides_of_quiet (hy : y ^ q = ι x)
    (hk : ∀ g : GalAbs K, ∀ h ∈ v.inertia, (g⁻¹ * h * g) y = y)
    (w : FPlace L) (hw : w.below K = v) :
    (q : ℤ) ∣ globalOrd w (.ofMul x) := by
  obtain ⟨i, rfl⟩ := v.exists_over hw
  obtain ⟨g, hg⟩ := exists_gal_postcomp ι i
  obtain ⟨z, hz⟩ := exists_norm_eq_of_inertia_fixed (v.prolong (g y)) fun σ hs => by
    rw [← GalAbs.restrict_apply]
    apply congrArg v.prolong
    apply g.symm.injective
    rw [g.symm_apply_apply]
    exact hk g _ ⟨_, hs, rfl⟩
  have ny : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne q)] at hy
    exact ((map_ne_zero ι).mpr x.ne_zero) hy.symm
  have nz : z ≠ 0 := by
    rw [← norm_ne_zero_iff, ← hz, norm_ne_zero_iff, map_ne_zero, map_ne_zero]
    exact ny
  obtain ⟨a, ha⟩ := exists_global_norm v z nz
  rw [divides_iff]
  refine ⟨Units.map (algebraMap K L).toMonoidHom a.toMul, ?_⟩
  change _ = v.absClosure (i (algebraMap K L _)) ^ q
  rw [i.commutes, v.absClosure_algebraMap, FPlace.abs_apply, ha, ← hz, ← FPlace.absClosure_apply,
    ← map_pow, ← map_pow, hy, hg]

theorem quiet_of_divides (hy : y ^ q = ι x) (hn : ¬ v.p.val ∣ q)
    (hd : (q : ℤ) ∣ globalOrd (v.over ι) (.ofMul x))
    {g : GalAbs K} (hg : g ∈ v.inertia) (fix : ∀ z, g (ι z) = ι z) :
    g y = y := by
  obtain ⟨z, hz⟩ := (divides_iff _ _).mp hd
  have nz := (map_ne_zero ι).mpr z.ne_zero
  rw [← hy, map_pow, FPlace.absClosure_apply, FPlace.absClosure_apply] at hz
  have norm := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne q)).mp hz
  obtain ⟨σ, hs, rfl⟩ := hg
  change ∀ z, v.loc σ (ι z) = ι z at fix
  change v.loc σ y = y
  have h : v.loc σ (y / ι z) = y / ι z := by
    apply v.prolong.injective
    refine (GalAbs.restrict_apply v.prolong σ _).trans ?_
    change _ = v.prolong _
    apply muRep.eq_self_of_inertia (norm_nat_one v hn) _ σ hs
    · rw [← map_pow, ← map_pow, ← GalAbs.restrict_apply, div_pow, hy]
      change v.prolong (v.loc σ _) = _
      rw [map_div₀ (v.loc σ), fix, map_pow (v.loc σ), fix]
    · rw [map_div₀, norm_div, norm, div_self]
      exact norm_ne_zero_iff.mpr ((map_ne_zero _).mpr nz)
  rwa [map_div₀, fix, div_left_inj' nz] at h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance
