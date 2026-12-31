module

public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Chalk
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Cyclotomic hue, Kummer cocycle and the auxiliary prime
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Chime

open ArithmeticGeometry.Langlands

open Function

private theorem quiet (x : AlgClosure ℚ) {α : Type} (f : Gal → α)
    (h : ∀ g k : Gal, g x = k x → f g = f k) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_exists_open f).mpr fun k => ⟨_,
    (stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage
      (continuous_const (y := k⁻¹) |>.mul continuous_id), ?_, ?_⟩
  · change (k⁻¹ * k) x = x
    rw [inv_mul_cancel]; rfl
  intro g e
  refine h g k ?_
  change (k⁻¹ * g) x = x at e
  simpa using congrArg k e

private theorem act {ℓ} [NeZero ℓ] {x : AlgClosure ℚ} (hx : x ^ ℓ = 1)
    (n : ℕ) (c : ZMod ℓ) (h : (n : ZMod ℓ) = c) : x ^ n = x ^ c.val := by
  rw [← h,ZMod.val_natCast]
  conv_lhs => rw [← Nat.mod_add_div n ℓ]
  rw [pow_add,pow_mul,hx,one_pow,mul_one]

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev U := (ZMod (ℓ ^ 2))ˣ

def pale : Gal →* U ℓ :=
  (Units.map (PadicInt.toZModPow 2).toMonoidHom).comp (cyclo ℚ ℓ).toMonoidHom

def fade : U ℓ →* (ZMod ℓ)ˣ :=
  Units.map (ZMod.castHom (dvd_pow_self ℓ (by decide : (2:ℕ) ≠ 0)) _).toMonoidHom

def χ := (fade ℓ).comp (pale ℓ)

theorem pale_act (g : Gal) {x : AlgClosure ℚ} (hx : x ^ ℓ ^ 2 = 1) :
    g x = x ^ (pale ℓ g).val.val :=
  cyclo_spec ℓ g x hx

theorem pale_lc : IsLocallyConstant ⇑(pale ℓ) := by
  obtain ⟨x,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure ℚ) (ℓ^2)
  refine quiet x _ fun g k e => Units.ext (ZMod.val_injective _
    (h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_))
  rwa [pale_act ℓ g h.pow_eq_one, pale_act ℓ k h.pow_eq_one] at e

theorem χ_act (g : Gal) {x : AlgClosure ℚ} (hx : x ^ ℓ = 1) :
    g x = x ^ (χ ℓ g).val.val := by
  rw [pale_act ℓ g (by rw [sq,pow_mul,hx,one_pow])]
  apply act hx
  change _ = ZMod.castHom (dvd_pow_self ℓ (by decide : (2:ℕ) ≠ 0)) _ (pale ℓ g).val
  rw [← map_natCast (ZMod.castHom (dvd_pow_self ℓ (by decide : (2:ℕ) ≠ 0)) (ZMod ℓ)), ZMod.natCast_zmod_val]

variable {M : Coef} {a : Dye M}

omit [Fact ℓ.Prime] in
theorem killed (t : a.Tate ℓ 1) : Killed ℓ M := by
  let := Fintype.ofFinite M
  have h := t.card
  rw [Nat.card_eq_fintype_card,pow_one] at h
  intro x
  rw [← h]
  exact card_nsmul_eq_zero

def hue (t : a.Tate ℓ 1) : Hue a ℓ where
  χ := χ ℓ
  killed := killed ℓ t
  act g x := by
    obtain ⟨ψ,i,z,e,b⟩ := t.root
    have p (n : ℕ) : ψ (n • x) = ψ x ^ n := by
      induction n <;> simp_all only [zero_smul,pow_zero,succ_nsmul,pow_succ]
    apply i
    rw [b,ink,p]
    apply χ_act
    rw [← p, killed ℓ t x,z]

structure Bell (p : ℕ) where
  α : AlgClosure ℚ
  pow : α ^ ℓ = p
  ne : α ≠ 0
  ζ : AlgClosure ℚ
  prim : IsPrimitiveRoot ζ ℓ

theorem ring_bell {p : ℕ} (hp : 0 < p) : Nonempty (Bell ℓ p) := by
  obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure ℚ) ℓ
  obtain ⟨x,e⟩ := IsAlgClosed.exists_pow_nat_eq (p : AlgClosure ℚ) (NeZero.pos ℓ)
  exact ⟨⟨x,e,fun z => (show (p : AlgClosure ℚ) ≠ 0 by exact_mod_cast hp.ne')
    (by rw [← e,z,zero_pow (NeZero.ne ℓ)]),ζ,h⟩⟩

namespace Bell

variable {ℓ} {p : ℕ} (B : Bell ℓ p)

theorem unit (g : Gal) :
    ∃ c : ZMod ℓ, g B.α = B.ζ ^ c.val * B.α := by
  have q : (g B.α / B.α) ^ ℓ = 1 := by
    rw [div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ B.ne), B.pow, map_natCast]
  obtain ⟨n,hn,e⟩ := B.prim.eq_pow_of_pow_eq_one q
  exact ⟨n, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn, e, div_mul_cancel₀ _ B.ne]⟩

def κ (g) := (B.unit g).choose

theorem apply (g : Gal) : g B.α = B.ζ ^ (B.κ g).val * B.α := (B.unit g).choose_spec

theorem equal (g : Gal) (c : ZMod ℓ) (e : g B.α = B.ζ ^ c.val * B.α) : B.κ g = c :=
  ZMod.val_injective _ (B.prim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    (mul_right_cancel₀ B.ne ((B.apply g).symm.trans e)))

theorem κ_lc : IsLocallyConstant B.κ :=
  quiet B.α _ fun g h e => B.equal g _ (e.trans (B.apply h))

theorem κ_mul (g h) : B.κ (g*h) = B.κ g + (χ ℓ g).val * B.κ h := by
  apply B.equal
  change g (h B.α) = _
  rw [B.apply h, map_mul,map_pow,χ_act ℓ g B.prim.pow_eq_one, B.apply g, ← mul_assoc,
    ← pow_mul, ← pow_add]
  refine congrArg (· * B.α) (act B.prim.pow_eq_one _ _ ?_)
  simp [add_comm]

theorem adds {g} (e : pale ℓ g = 1) (h) : B.κ (g*h) = B.κ g + B.κ h := by
  simp [κ_mul,χ,e]

theorem κ_one : B.κ 1 = 0 := by simpa using B.κ_mul 1 1

theorem all {g} (e : pale ℓ g = 1) (m : g B.α ≠ B.α) (c) :
    ∃ h, pale ℓ h = 1 ∧ B.κ h = c := by
  have ne : B.κ g ≠ 0 := fun z => m (by simpa [z] using B.apply g)
  have q (n : ℕ) : B.κ (g^n) = n * B.κ g := by

    induction n with
    | zero => simp [κ_one]
    | succ n ih => rw [pow_succ',B.adds e,ih,Nat.cast_succ,add_mul,one_mul,add_comm]
  exact ⟨g ^ (c / B.κ g).val, by simp [e], by rw [q,ZMod.natCast_zmod_val,div_mul_cancel₀ _ ne]⟩

end Bell

structure Pulse (p : ℕ) where
  f : U ℓ → ZMod ℓ
  mul (a b) : f (a*b) = f a + f b
  one (a : U ℓ) : a.val = p → f a = 1

/-- Any prime congruent mod ℓ² to a generator works. -/
theorem pick : ∃ p > ℓ, Nat.Prime p ∧ Nonempty (Pulse ℓ p) := by
  have hp : ℓ.Prime := Fact.out
  have : IsCyclic (U ℓ) := by
    by_cases h : ℓ = 2
    · subst ℓ; exact (ZMod.isCyclic_units_two_pow_iff 2).mpr le_rfl
    · exact ZMod.isCyclic_units_of_prime_pow ℓ hp h 2
  have hd : ℓ ∣ Nat.card (Additive (U ℓ)) := by
    change ℓ ∣ Nat.card (ZMod (ℓ^2))ˣ
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp 1,
      pow_one]
    exact dvd_mul_right ..
  let e := zmodAddCyclicAddEquiv (G := Additive (U ℓ)) inferInstance
  let j := ZMod.castHom hd (ZMod ℓ)
  let a := (e 1).toMul
  obtain ⟨p,g,h,c⟩ := Nat.forall_exists_prime_gt_and_eq_mod a.isUnit ℓ
  refine ⟨p,g,h,⟨⟨fun b => j (e.symm (.ofMul b)), ?_, ?_⟩⟩⟩
  · simp
  · rintro b hb
    rw [show b = (e 1).toMul from Units.ext (hb.trans c)]
    simp

variable {ℓ} {p : ℕ} (B : Bell ℓ p) (f : Pulse ℓ p)

def profile (t : a.Tate ℓ 1) : ProfileInk (hue ℓ t) where
  κ := B.κ
  pulse g := f.f (pale ℓ g)
  κ_mul := B.κ_mul
  pulse_mul _ _ := by rw [map_mul,f.mul]
  κ_lc := B.κ_lc
  pulse_lc := (pale_lc ℓ).comp f.f

end Chime
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
