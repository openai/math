module

public import OAI.NumberTheory.Langlands.FinPlace.Residue
public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal

/-! Cyclotomic exponents. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Langlands

open Function

variable {ℓ : Nat.Primes}

section

variable {K L K' L' : Type} [Field K] [Field L] [Field K'] [Field L']

def Roots (L : Type) [Field L] (ℓ : Nat.Primes) : Prop :=
  ∃ x : L, IsPrimitiveRoot x ℓ.val

theorem Roots.map (j : L →+* L') (h : Roots L ℓ) : Roots L' ℓ := by
  obtain ⟨x,hx⟩ := h
  exact ⟨_,hx.map_of_injective j.injective⟩

def exponent (f : K →+* L) (h : Roots L ℓ) : f.Gal →* (ZMod ℓ.val)ˣ :=
  letI := f.toAlgebra
  (Exists.choose_spec h).autToPow K

theorem exponent_apply {f : K →+* L} (h : Roots L ℓ) {x : L} (hx : x ^ ℓ.val = 1)
    (g : f.Gal) : g x = x ^ (exponent f h g).val.val := by
  let := f.toAlgebra
  have hz := Exists.choose_spec h
  obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  rw [map_pow, pow_right_comm (Exists.choose h)]
  exact congrArg (· ^ i) (hz.autToPow_spec K g).symm

theorem primitive_pow {x : L} (h : IsPrimitiveRoot x ℓ.val) (m n : ℕ) :
    x ^ m = x ^ n ↔ (m : ZMod ℓ.val) = n := by
  have hfin : IsOfFinOrder x := orderOf_pos_iff.mp (h.eq_orderOf ▸ ℓ.property.pos)
  rw [hfin.pow_eq_pow_iff_modEq, ZMod.natCast_eq_natCast_iff, ← h.eq_orderOf]

theorem exponent_restrict {f : K →+* L} (hf : f.IsGalois) (f' : K' →+* L')
    (i : K →+* K') (j : L →+* L') (sq : j.comp f = f'.comp i) (h : Roots L ℓ) :
    (exponent f h).comp (hf.restrict f' i j sq) = exponent f' (h.map j) := by
  obtain ⟨x,hx⟩ := show Roots L ℓ from h
  have hz := hx.map_of_injective j.injective
  ext g
  have he := hf.map_restrict f' i j sq g x
  rw [exponent_apply h hx.pow_eq_one, map_pow,
    exponent_apply (h.map j) hz.pow_eq_one, primitive_pow hz] at he
  simpa using he

end

private theorem exp_inj (K L : Type) [Field K] [Field L] [a : Algebra K L]
    [IsCyclotomicExtension {ℓ.val} K L] (h : Roots L ℓ) :
    Injective (exponent (algebraMap K L) h) := by
  have hcy : letI := (algebraMap K L).toAlgebra; IsCyclotomicExtension {ℓ.val} K L := by
    rw [show (algebraMap K L).toAlgebra = a from Algebra.algebra_ext _ _ fun _ => rfl]
    infer_instance
  let f := algebraMap K L
  change Injective (exponent f h)
  let := f.toAlgebra
  have : IsCyclotomicExtension {ℓ.val} K L := hcy
  exact (Exists.choose_spec h).autToPow_injective K

theorem cyclo (K : Type) [Field K] [NumberField K] (ℓ : Nat.Primes) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (f : K →+* L) (h : Roots L ℓ),
      f.IsGalois ∧ Injective (exponent f h) := by
  let L := CyclotomicField ℓ.val K
  have h : Roots L ℓ := ⟨_,IsCyclotomicExtension.zeta_spec _ K L⟩
  exact ⟨L,_,NumberField.of_module_finite K L, algebraMap K L, h,
    (RingHom.isGalois_algebraMap K L).mpr (IsCyclotomicExtension.isGalois {ℓ.val} K L),
    exp_inj K L h⟩


open IsLocalRing

variable {K : Type} [Field K] [NumberField K]

theorem primitive_integral (v : FinPlace K)
    {x : v.Comp} (h : IsPrimitiveRoot x ℓ.val) : ‖x‖ ≤ 1 := by
  by_contra! hn
  exact (one_lt_pow₀ hn ℓ.property.ne_zero).ne (by rw [← norm_pow, h.pow_eq_one, norm_one])

theorem residue_primitive (v : FinPlace K) (hv : v.p ≠ ℓ) (x : integers v.Comp)
    (hx : IsPrimitiveRoot (x : v.Comp) ℓ.val) :
    IsPrimitiveRoot (residue _ x) ℓ.val := by
  have hp : ‖(v.p.val : v.Comp)‖ < 1 := by
    rw [← map_natCast (algebraMap K v.Comp), Place.norm_algebraMap, FinPlace.abv_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)
  have hℓ := norm_natCast_one_of_coprime v.Comp hp ((Nat.coprime_primes
    v.p.property ℓ.property).mpr (fun h => hv (Subtype.ext h)))
  have nz : residue (integers v.Comp) ℓ.val ≠ 0 := by
    rw [Ne, residue_eq_zero_iff, integers.mem_maximalIdeal]
    simpa using not_lt_of_ge hℓ.ge
  have h : IsPrimitiveRoot x ℓ.val :=
    IsPrimitiveRoot.of_map_of_injective hx (show Injective (integers v.Comp).subtype
      from Subtype.val_injective)
  have he : residue _ x ≠ 1 := by
    intro he
    apply nz
    rw [map_natCast]
    simpa [he] using congrArg (residue _) (h.geom_sum_eq_zero ℓ.property.one_lt)
  have hh : orderOf (residue _ x) = ℓ.val :=
    (Nat.dvd_prime ℓ.property |>.mp (orderOf_dvd_of_pow_eq_one (by
      rw [← map_pow, h.pow_eq_one, map_one]))).resolve_left
      (fun h => he (orderOf_eq_one_iff.mp h))
  rw [← hh]
  exact IsPrimitiveRoot.orderOf _

theorem close_pow (v : FinPlace K) (hv : v.p ≠ ℓ)
    {x : v.Comp} (hx : IsPrimitiveRoot x ℓ.val) {m n : ℕ}
    (h : ‖x ^ m - x ^ n‖ < 1) :
    (m : ZMod ℓ.val) = n := by
  let y : integers v.Comp := ⟨x, primitive_integral v hx⟩
  rw [← primitive_pow (residue_primitive v hv y hx), ← map_pow, ← map_pow,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, integers.mem_maximalIdeal]
  exact h

theorem Roots.mod_eq_one (h : Roots K ℓ) (v : FinPlace K) (hv : v.p ≠ ℓ) :
    (v.q : ZMod ℓ.val) = 1 := by
  obtain ⟨x,hx⟩ := h.map (algebraMap K v.Comp)
  rw [← Nat.cast_one, ← primitive_pow (residue_primitive v hv
    ⟨x, primitive_integral v hx⟩ hx), pow_one, ← FinPlace.resCard_comp]
  let := Fintype.ofFinite (resField v.Comp)
  rw [resCard, Nat.card_eq_fintype_card, FiniteField.pow_card]

end OAI.NumberTheory.Langlands.CFT.Global
