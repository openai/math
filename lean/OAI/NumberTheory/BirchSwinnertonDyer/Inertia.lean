module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.MulChar.Dirichlet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Cyclotomic ramification

Image of inertia at a residue characteristic dividing the modulus.
As a corollary, ramification of primitive Dirichlet characters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common

open scoped BSD.LocalNorm

section Norm
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {n : ℕ} [NeZero n] {ζ η : K}
open Polynomial

private theorem sub_le (hζ : IsPrimitiveRoot ζ n) (hη : IsPrimitiveRoot η n) :
    ‖1-ζ‖ ≤ ‖1-η‖ := by
  obtain ⟨k,-,rfl⟩ := hη.eq_pow_of_pow_eq_one hζ.pow_eq_one
  clear hζ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', show 1 - η * η^k = (1-η) + η * (1-η^k) by ring]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le le_rfl ?_)
    have hone : ‖η‖=1 := (pow_left_inj₀ (norm_nonneg η) zero_le_one (NeZero.ne n)).mp
      (by rw [← norm_pow, hη.pow_eq_one, norm_one, one_pow])
    rwa [norm_mul, hone, one_mul]

theorem norm_one_sub_primitive_eq (hζ : IsPrimitiveRoot ζ n) (hη : IsPrimitiveRoot η n) :
    ‖1-ζ‖ = ‖1-η‖ :=
  le_antisymm (sub_le hζ hη) (sub_le hη hζ)

theorem norm_one_sub_primitive (p k : ℕ) [Fact p.Prime]
    (hζ : IsPrimitiveRoot ζ (p^(k+1))) :
    ‖1-ζ‖ ^ Nat.totient (p^(k+1)) = ‖(p : K)‖ := by
  rw [← eval_one_cyclotomic_prime_pow k, cyclotomic_eq_prod_X_sub_primitiveRoots hζ,
    eval_prod, norm_prod, ← hζ.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun η hη ↦ ?_
  rw [eval_sub, eval_X, eval_C]
  exact norm_one_sub_primitive_eq hζ (isPrimitiveRoot_of_mem_primitiveRoots hη)

end Norm

section Local
variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

/-- Fractional valuations force divisibility of the extension degree. -/
theorem dvd_degree_of_norm_pow (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (x : F) {m n : ℕ} (hn : n ≠ 0) (h : ‖x‖ ^ n = ((p : ℝ)⁻¹) ^ m) :
    n ∣ m * Module.finrank ℚ_[p] F := by
  have pone : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let y := Algebra.norm ℚ_[p] x
  have H : ‖y‖ ^ n = ((p : ℝ) ^ (m * Module.finrank ℚ_[p] F))⁻¹ := by
    rw [LocalFld.norm_norm_eq, pow_right_comm, h, pow_mul, inv_pow, inv_pow]
  have ne : y ≠ 0 := fun e ↦ (show ‖y‖ ^ n ≠ 0 by rw [H]; positivity)
    (by rw [e, norm_zero, zero_pow hn])
  have : (↑(m * Module.finrank ℚ_[p] F) : ℤ) = ↑n * y.valuation := by
    apply (zpow_right_strictMono₀ pone).injective
    dsimp only
    rw [zpow_natCast, mul_comm _ y.valuation, zpow_mul, zpow_natCast,
      ← inv_inj, ← H, Padic.norm_eq_zpow_neg_valuation ne, zpow_neg, inv_pow]
  exact_mod_cast (show (n : ℤ) ∣ ↑(m * Module.finrank ℚ_[p] F) from ⟨_, this⟩)

theorem index_localInertia_cycMod (p k : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] :
    ((localInertia F).map (cycMod F (p^(k+1)))).index ∣ Module.finrank ℚ_[p] F := by
  classical
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (p^(k+1))
  let H := (localInertia F).map (cycMod F (p^(k+1)))
  let x := ∏ a : H, (1 - ζ ^ a.val.val.val)
  have fixed (σ : GalAbs F) (hσ : σ ∈ localInertia F) : σ x = x := by
    let a : H := ⟨_, σ, hσ, rfl⟩
    unfold x
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft a) _ _ fun b ↦ ?_
    rw [map_sub, map_one, map_pow, cycMod_spec σ hζ.pow_eq_one]
    change _ = 1 - ζ ^ ((cycMod F _ σ).val * b.val.val).val
    rw [ZMod.val_mul, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_mul]
  obtain ⟨y, hxy⟩ := exists_norm_eq_of_inertia_fixed x fixed
  apply Nat.dvd_of_mul_dvd_mul_left (k := Nat.card H) Nat.card_pos
  rw [H.card_mul_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  apply dvd_degree_of_norm_pow F p y (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  rw [← hxy, norm_prod, ← Finset.prod_pow, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [norm_one_sub_primitive p k (hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime a.val)),
    ← Padic.norm_p, ← norm_algebraMap' F (p : ℚ_[p]), map_natCast,
    ← norm_algebraMap' (AlgebraicClosure F) (p : F), map_natCast]

end Local

section Global
variable {K : Type} [Field K] [NumberField K] [Places K]
variable (v : FPlace K)

theorem index_inertia_cycMod (k : ℕ) :
    (v.inertia.map (cycMod K (v.p.val^(k+1)))).index ∣ v.localDegree := by
  rw [FPlace.inertia, Subgroup.map_map]
  convert! index_localInertia_cycMod v.Completion v.p.val k using 3
  exact DFunLike.ext _ _ fun g ↦ cycMod_loc _ _ _


end Global

theorem inertia_cycMod_prime_pow (v : FPlace ℚ) (k : ℕ) :
    v.inertia.map (cycMod ℚ (v.p.val^k)) = ⊤ := by
  cases k with
  | zero =>
    have : Subsingleton (ZMod (v.p.val^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ k =>
    rw [← Subgroup.index_eq_one, ← Nat.dvd_one]
    simpa only [v.localDegree_rat] using index_inertia_cycMod v k

theorem unitsMap_cycMod {K : Type*} [Field K] [CharZero K] {m n : ℕ} [NeZero n] [NeZero m]
    (d : m ∣ n) (g : GalAbs K) :
    ZMod.unitsMap d (cycMod K n g) = cycMod K m g :=
  Units.ext (cycMod_cast g d).symm

private theorem units_ext {r s n : ℕ} (hr : r ∣ n) (hs : s ∣ n)
    (e : r*s=n) (h : r.Coprime s) {x y : (ZMod n)ˣ}
    (h₁ : ZMod.unitsMap hr x = ZMod.unitsMap hr y)
    (h₂ : ZMod.unitsMap hs x = ZMod.unitsMap hs y) : x = y := by
  subst n
  have : Function.Injective ((ZMod.castHom hr (ZMod r)).prod (ZMod.castHom hs (ZMod s))) := by
    rw [Subsingleton.elim (RingHom.prod _ _) (ZMod.chineseRemainder h).toRingHom]
    exact (ZMod.chineseRemainder h).injective
  exact Units.ext (this
    (Prod.ext (congrArg Units.val h₁) (congrArg Units.val h₂)))

theorem inertia_cycMod (v : FPlace ℚ) (n : ℕ) [NeZero n] :
    v.inertia.map (cycMod ℚ n) = (ZMod.unitsMap (Nat.ordCompl_dvd n v.p.val)).ker := by
  have hd := Nat.not_dvd_ordCompl v.p.2 (NeZero.ne n)
  have : NeZero (ordCompl[v.p.val] n) := ⟨(Nat.ordCompl_pos _ (NeZero.ne _)).ne'⟩
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨g,hg,rfl⟩
    rw [unitsMap_cycMod]
    exact cycMod_inertia v hd hg
  · intro hx
    obtain ⟨g,hg,e⟩ := show ZMod.unitsMap (Nat.ordProj_dvd n v.p.val) x ∈
        v.inertia.map (cycMod ℚ _) by rw [inertia_cycMod_prime_pow]; trivial
    refine ⟨g,hg,units_ext (Nat.ordProj_dvd ..) (Nat.ordCompl_dvd ..)
      (Nat.ordProj_mul_ordCompl_eq_self n v.p.val)
      ((Nat.coprime_ordCompl v.p.2 (NeZero.ne _)).pow_left _) ?_ ?_⟩
    · rw [unitsMap_cycMod, e]
    · rw [hx, unitsMap_cycMod, cycMod_inertia v hd hg]

end BSD.Common

namespace MulChar
open _root_.MulChar
open BSD Common DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {n : ℕ} [NeZero n]
variable (χ : DirichletCharacter R n) (v : FPlace ℚ)

theorem geo_inertia_iff :
    (∀ g ∈ v.inertia, χ.geo g = 1) ↔ ¬ v.p.val ∣ χ.conductor := by
  have : χ.conductor ∣ ordCompl[v.p.val] n ↔ ¬ v.p.val ∣ χ.conductor :=
    ⟨fun h hp ↦ Nat.not_dvd_ordCompl v.p.2 (NeZero.ne _) (hp.trans h),
      Nat.dvd_ordCompl_of_dvd_not_dvd χ.conductor_dvd_level⟩
  rw [← this, ← mem_conductorSet_iff_conductor_dvd _ (Nat.ordCompl_dvd ..),
    mem_conductorSet_iff, factorsThrough_iff_ker_unitsMap (Nat.ordCompl_dvd ..),
    ← inertia_cycMod]
  constructor
  · rintro h x ⟨g,hg,rfl⟩
    specialize h _ (v.inertia.inv_mem hg)
    rw [geo_apply, map_inv, inv_inv] at h
    exact MonoidHom.mem_ker.mpr (Units.ext h)
  · intro h g hg
    have : (cycMod ℚ _ g)⁻¹ ∈ χ.toUnitHom.ker :=
      h ⟨_, v.inertia.inv_mem hg, map_inv ..⟩
    exact congrArg Units.val (MonoidHom.mem_ker.mp this)

theorem exists_geo_inertia_ne_one (hχ : χ.IsPrimitive) (hp : v.p.val ∣ n) :
    ∃ g ∈ v.inertia, χ.geo g ≠ 1 := by
  by_contra! h
  exact (geo_inertia_iff χ v).mp h (by rw [hχ]; exact hp)

end MulChar


namespace BSD.Common

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

theorem cyc_pow_localInertia (p : Nat.Primes) [NormedAlgebra ℚ_[p.val] F] (a : ℤ_[p.val]ˣ) :
    ∃ g ∈ localInertia F, cyc F p g = a ^ Module.finrank ℚ_[p.val] F := by
  let d := Module.finrank ℚ_[p.val] F
  let S (n : ℕ) := {g : localInertia F | PadicInt.toZModPow n (cyc F p g).val =
    PadicInt.toZModPow n (a ^ d).val}
  have mono (n : ℕ) : S (n+1) ⊆ S n := by
    intro g h
    unfold S
    rw [← PadicInt.zmod_cast_comp_toZModPow n (n+1) (Nat.le_succ n)]
    exact congrArg (ZMod.castHom (pow_dvd_pow _ (Nat.le_succ n)) _) h
  have step (n : ℕ) : (S (n+1)).Nonempty := by
    let H := (localInertia F).map (cycMod F (p.val^(n+1)))
    let f := Units.map (PadicInt.toZModPow (p := p.val) (n+1)).toMonoidHom
    have h : f (a^d) ∈ H := by
      obtain ⟨k,hk⟩ : H.index ∣ d := index_localInertia_cycMod F p.val n
      rw [map_pow, hk, pow_mul]
      exact H.pow_mem (H.pow_index_mem _) _
    obtain ⟨g,hg,e⟩ := h
    refine ⟨⟨g,hg⟩, ?_⟩
    exact (cyc_toZModPow g p (n+1)).trans (congrArg Units.val e)
  have ne (n : ℕ) : (S n).Nonempty := (step n).mono (mono n)
  have closed (n : ℕ) : IsClosed (S n) := by
    obtain ⟨g,hg⟩ := ne n
    have k := (cycMod F (p.val^n)).ker.isClosed_of_isOpen (cycMod_open_ker _ _)
    have c : Continuous (fun x : localInertia F ↦ x.val * g.val⁻¹) :=
      continuous_subtype_val.mul continuous_const
    convert k.preimage c using 1
    ext x
    change _ = _ ↔ cycMod F (p.val^n) (x.val * g.val⁻¹) = 1
    change _ = _ at hg
    rw [← hg, cyc_toZModPow, cyc_toZModPow, Units.val_inj, map_mul, map_inv, mul_inv_eq_one]
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S mono ne
    (closed 0).isCompact closed
  exact ⟨g, g.2, Units.ext (PadicInt.ext_of_toZModPow.mp (Set.mem_iInter.mp hg))⟩

theorem cyc_surjective_localInertia (p : Nat.Primes) (a : ℤ_[p.val]ˣ) :
    ∃ g ∈ localInertia ℚ_[p.val], cyc ℚ_[p.val] p g = a := by
  simpa using cyc_pow_localInertia ℚ_[p.val] p a

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
