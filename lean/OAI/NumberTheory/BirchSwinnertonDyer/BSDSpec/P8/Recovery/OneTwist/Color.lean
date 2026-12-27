module

public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Coind
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Line or permutation twist (and its augmentation variant)
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

inductive Mode
| line | full | aug

variable {ℓ : Nat.Primes} {m : Mode}

def width (ℓ : Nat.Primes) (m : Mode) : ℕ := if m = .line then 1 else ℓ

def degree (ℓ : Nat.Primes) (m : Mode) : ℕ := width ℓ m - if m = .aug then 1 else 0

lemma le_degree (ℓ : Nat.Primes) (h : m ≠ .line) : ℓ.val - 1 ≤ degree ℓ m := by
  unfold degree width
  rw [_root_.ite_eq_right h]; split <;> omega

lemma degree_pos (ℓ : Nat.Primes) (m : Mode) : 0 < degree ℓ m := by
  by_cases h : m = .line
  · simp [degree, width, h]
  · exact (Nat.sub_pos_of_lt ℓ.prop.one_lt).trans_le (le_degree _ h)

/-- Transitive slots and character weight.
In line mode only one slot. In permutation modes weight one. -/
structure Color (ℓ : Nat.Primes) (m : Mode) (H : Type) [Group H] where
  S : Type
  [finite : Fintype S]
  base : S
  card : Fintype.card S = width ℓ m
  perm : H →* Equiv.Perm S
  orbit (i : S) : ∃ g, perm g base = i
  weight : H →* ℂ
  plain : m ≠ .line → ∀ g, weight g = 1

namespace Color

attribute [instance] finite

variable {H : Type} [Group H] (C : Color ℓ m H)

instance : Nonempty C.S := ⟨C.base⟩

lemma card' (hp : m ≠ .line) : Fintype.card C.S = ℓ := by
  rw [C.card, width, _root_.ite_eq_right hp]

lemma lone (hl : m = .line) : Subsingleton C.S :=
  Fintype.card_le_one_iff_subsingleton.mp (by simp [C.card, width, hl])

lemma trivial_perm (hl : m = .line) (g) : C.perm g = 1 :=
  Equiv.ext fun _ => (C.lone hl).elim _ _

lemma nz (χ : H →* ℂ) (g) : χ g ≠ 0 := ((Group.isUnit g).map χ).ne_zero

structure Realizes (χ : H →* ℂ) : Prop where
  line : m = .line → C.weight = χ
  cut : m ≠ .line → ∀ g, C.perm g C.base = C.base ↔ χ g = 1

variable {C} {χ : H →* ℂ}

namespace Realizes
variable (h : C.Realizes χ)
include h

lemma same (hp : m ≠ .line) (g k : H) (i) : C.perm g i = C.perm k i ↔ χ g = χ k := by
  obtain ⟨u, rfl⟩ := C.orbit i
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul,
    ← Equiv.symm_apply_eq, ← Equiv.Perm.inv_def, ← Equiv.Perm.mul_apply,
    ← map_inv, ← map_mul, h.cut hp, map_mul, χ.map_inv, inv_mul_eq_one₀ (nz _ _)]
  rw [map_mul, map_mul, mul_left_inj' (nz _ _), eq_comm]

lemma of_eq {g k} (hh : χ g = χ k) :
    C.weight g = C.weight k ∧ C.perm g = C.perm k := by
  by_cases hl : m = .line
  · rw [h.line hl, C.trivial_perm hl, C.trivial_perm hl]
    exact ⟨hh, rfl⟩
  · rw [C.plain hl, C.plain hl]
    exact ⟨rfl, Equiv.ext fun i => (h.same hl g k i).mpr hh⟩

lemma of_trivial {g} (hh : χ g = 1) : C.weight g = 1 ∧ C.perm g = 1 := by
  simpa only [map_one] using h.of_eq (k := 1) (hh.trans (map_one _).symm)

/-- If a target realizes the pulled-back character, slot sets match. -/
lemma slots {H' : Type} [Group H'] {C' : Color ℓ m H'}
    {r : H' →* H} (h' : C'.Realizes (χ.comp r)) :
    (∀ g, C.weight (r g) = C'.weight g) ∧
    ∃ e : C'.S ≃ C.S, ∀ g i, e (C'.perm g i) = C.perm (r g) (e i) := by
  by_cases hl : m = .line
  · refine ⟨by rw [h.line hl, h'.line hl]; intro; rfl, ?_⟩
    obtain ⟨e⟩ := Fintype.card_eq.mp (C'.card.trans C.card.symm)
    exact ⟨e, fun _ _ => (C.lone hl).elim _ _⟩
  refine ⟨fun g => by rw [C.plain hl, C'.plain hl], ?_⟩
  choose u hu using C'.orbit

  have key (g k) :
      C.perm (r g) C.base = C.perm (r k) C.base ↔ C'.perm g C'.base = C'.perm k C'.base := by
    rw [h.same hl, h'.same hl]; rfl
  let f i := C.perm (r (u i)) C.base
  have bf : Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card, C.card, C'.card]
    refine ⟨fun i j e => ?_, rfl⟩
    simpa only [hu] using (key (u i) (u j)).mp e
  refine ⟨Equiv.ofBijective f bf, fun g i => ?_⟩
  change C.perm _ _ = C.perm _ (C.perm _ _)
  rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, key, hu, map_mul, Equiv.Perm.mul_apply, hu]

end Realizes

variable (C)

/-- ℓ-cycle condition (trivial in line mode). -/
structure Cycle (t : H) : Prop where
  trans (i) : ∃ n : ℕ, C.perm (t ^ n) C.base = i
  pow : C.perm (t ^ ℓ.val) = 1
  ne : m ≠ .line → ∀ a b : ℕ,
    C.perm (t ^ a) C.base = C.perm (t ^ b) C.base ↔ a ≡ b [MOD ℓ.val]

lemma line_cycle (hl : m = .line) (t : H) : C.Cycle t where
  trans _ := ⟨0, (C.lone hl).elim _ _⟩
  pow := C.trivial_perm hl _
  ne h := (h hl).elim

lemma cycle_of_pow {t : H} {s : ℕ} (hn : C.perm t ≠ 1)
    (hs : C.perm (t ^ (ℓ.val ^ s)) = 1) : C.Cycle t := by
  have hp : m ≠ .line := fun h => hn (C.trivial_perm h _)
  have card := C.card' hp
  obtain ⟨i, hi⟩ : ∃ i, C.perm t i ≠ i := by
    by_contra! e
    exact hn (Equiv.ext e)
  let f := C.perm t
  have key (j n) : minimalPeriod f j ∣ n ↔ C.perm (t ^ n) j = j := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd, map_pow, Equiv.Perm.coe_pow]; rfl
  have mp : minimalPeriod f i = ℓ := by
    refine le_antisymm (minimalPeriod_le_card.trans_eq card) ?_
    obtain ⟨k, -, e⟩ := (Nat.dvd_prime_pow ℓ.prop).mp
      ((key i (ℓ.val ^ s)).mpr (by rw [hs]; rfl))
    cases k with
    | zero =>
      have h := (key i 1).mp (by simp [e])
      rw [pow_one] at h
      exact (hi h).elim
    | succ k =>
      rw [e]

      exact Nat.le_self_pow (by omega) _
  have all (j : C.S) (hj : minimalPeriod f j = ℓ) :
      Surjective (fun a : Fin ℓ.val => (⇑f)^[a.val] j) := by
    refine ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => Fin.ext ?_, by rw [Fintype.card_fin, card]⟩).2
    exact iterate_injOn_Iio_minimalPeriod (a.isLt.trans_eq hj.symm) (b.isLt.trans_eq hj.symm) h
  have mp' (j : C.S) : minimalPeriod f j = ℓ := by
    obtain ⟨n, rfl⟩ := all i mp j
    have per : i ∈ periodicPts f :=
      ⟨_, (ℓ.prop.pos.trans_eq mp.symm), isPeriodicPt_minimalPeriod _ _⟩
    exact (minimalPeriod_apply_iterate per _).trans mp
  constructor
  · intro j; obtain ⟨n, hn⟩ := all _ (mp' C.base) j
    exact ⟨n.val, by rw [map_pow, Equiv.Perm.coe_pow]; exact hn⟩
  · exact Equiv.ext fun j => (key j _).mp (by rw [mp'])
  · intro _ a b
    rw [map_pow, map_pow, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    rw [← iterate_mod_minimalPeriod_eq, ← iterate_mod_minimalPeriod_eq (n := b)]
    change (⇑f)^[a % minimalPeriod f C.base] _ = (⇑f)^[b % minimalPeriod f C.base] _ ↔ _
    rw [mp']
    exact iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [mp']; exact Nat.mod_lt _ ℓ.prop.pos)
      (by rw [mp']; exact Nat.mod_lt _ ℓ.prop.pos)

/-- Activity of t on the twist alone. -/
structure Active (t : H) (ζ : ℂ) : Prop where
  prim : IsPrimitiveRoot ζ ℓ.val
  cycle : C.Cycle t
  line : m = .line → C.weight t = ζ

variable {C} {t : H} {ζ : ℂ}

lemma Realizes.active (h : C.Realizes χ) (hz : χ t = ζ)
    (prim : IsPrimitiveRoot ζ ℓ.val) : C.Active t ζ where
  prim := prim
  line hl := by rw [h.line hl, hz]
  cycle := by
    by_cases hl : m = .line
    · exact C.line_cycle hl t
    refine C.cycle_of_pow (s := 1) (fun e => ?_) ?_
    · have a := (h.cut hl t).mp (by rw [e]; rfl)
      exact prim.ne_one ℓ.prop.one_lt (hz.symm.trans a)
    · exact (h.of_trivial (by rw [pow_one, map_pow, hz, prim.pow_eq_one])).2

/-- A permutation centralizing our cycle is a power. -/
lemma Cycle.power (h : C.Cycle t) (g : H) (hc : Commute (C.perm g) (C.perm t)) :
    ∃ n : ℕ, C.perm g = C.perm (t ^ n) := by
  obtain ⟨n, e⟩ := h.trans (C.perm g C.base)
  refine ⟨n, Equiv.ext fun i => ?_⟩
  obtain ⟨k, rfl⟩ := h.trans i
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, map_pow, (hc.pow_right _).eq, map_pow,
    (Commute.refl _ |>.pow_pow n k).eq]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← e, map_pow]

lemma Active.recover (h : C.Active t ζ) (hc : ∀ g, Commute (C.perm g) (C.perm t)) :
    ∃ ψ, C.Realizes ψ ∧ ψ t = ζ := by
  by_cases hl : m = .line
  · exact ⟨C.weight, ⟨fun _ => rfl, fun hp => (hp hl).elim⟩, h.line hl⟩
  choose n hn using fun g => h.cycle.power g (hc g)
  have e (g) (a : ℕ) :
      C.perm g C.base = C.perm (t ^ a) C.base ↔ ζ ^ n g = ζ ^ a := by
    rw [hn g, h.cycle.ne hl, Nat.ModEq,
      pow_eq_pow_mod (n g) h.prim.pow_eq_one, pow_eq_pow_mod a h.prim.pow_eq_one]

    exact ⟨congrArg _, h.prim.pow_inj (Nat.mod_lt _ ℓ.prop.pos) (Nat.mod_lt _ ℓ.prop.pos)⟩
  have e0 (g) : C.perm g C.base = C.base ↔ ζ ^ n g = 1 := by simpa using e g 0
  let ψ : H →* ℂ :=
    { toFun g := ζ ^ n g
      map_one' := (e0 _).mp (by rw [map_one]; rfl)
      map_mul' g k := by
        rw [← pow_add, ← e, pow_add, map_mul, map_mul, ← hn, ← hn] }
  refine ⟨ψ, ⟨fun hh => (hl hh).elim, fun _ => e0⟩, ?_⟩
  exact ((e t 1).mp (by rw [pow_one])).trans (pow_one _)

/-- In permutation modes the recovered character has order ℓ. -/
lemma Active.exponent (a : C.Active t ζ) (hp : m ≠ .line) (h : C.Realizes χ)
    (hz : χ t = ζ) (g : H) : χ g ^ ℓ.val = 1 := by
  obtain ⟨n, hn⟩ := a.cycle.trans (C.perm g C.base)
  rw [← (h.same hp _ _ _).mp hn, map_pow, hz, pow_right_comm, a.prim.pow_eq_one, one_pow]

end Color

/-! ### Eigenvector from a moving orbit -/

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {ζ : ℂ}

def orbitVec (n : ℕ) (T : End ℂ V) (ζ : ℂ) (x : V) : V :=
  ∑ k ∈ Finset.range n, ζ⁻¹ ^ k • (T ^ k) x

lemma orbitVec_eigen {T : End ℂ V} {x} (hz : IsPrimitiveRoot ζ ℓ.val)
    (hx : (T ^ ℓ.val) x = x) : orbitVec ℓ T ζ x ∈ T.eigenspace ζ := by
  let f (k : ℕ) := ζ⁻¹ ^ k • (T ^ k) x
  have e (k) : T (f k) = ζ • f (k+1) := by
    dsimp [f]; rw [map_smul, pow_succ', smul_smul, mul_inv_cancel_left₀
      (hz.ne_zero ℓ.prop.pos.ne'), pow_succ']; rfl
  have s : f ℓ = f 0 := by simp [f, hx, inv_pow, hz.pow_eq_one]
  apply End.mem_eigenspace_iff.mpr
  change T (∑ k ∈ _, f k) = ζ • ∑ k ∈ _, f k
  simp_rw [map_sum, e, ← Finset.smul_sum]
  congr 1
  have a := Finset.sum_range_succ' f ℓ
  rw [Finset.sum_range_succ, s] at a
  exact add_right_cancel a.symm

lemma orbitVec_at {T : End ℂ V} {x} (p : V →ₗ[ℂ] W)
    (h : ∀ k : ℕ, 0 < k → k < ℓ → p ((T ^ k) x) = 0) :
    p (orbitVec ℓ T ζ x) = p x := by
  rw [orbitVec, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr ℓ.prop.pos)]
  · simp
  · intro k hk h0
    rw [map_smul, h _ (Nat.pos_of_ne_zero h0) (Finset.mem_range.mp hk), smul_zero]

lemma orbitVec_zero {α : ℂ} {T : End ℂ V} {x} (p : V →ₗ[ℂ] W)
    (h : ∀ k : ℕ, p ((T ^ k) x) = α ^ k • p x)
    (hz : IsPrimitiveRoot ζ ℓ.val) (ha : α ^ ℓ.val = 1) (ne : α ≠ ζ) :
    p (orbitVec ℓ T ζ x) = 0 := by
  simp_rw [orbitVec, map_sum, map_smul, h, smul_smul, ← mul_pow, ← Finset.sum_smul]

  have a := geom_sum_mul (ζ⁻¹ * α) ℓ
  rw [mul_pow, inv_pow, hz.pow_eq_one, ha, inv_one, mul_one, sub_self, mul_eq_zero,
    sub_eq_zero, inv_mul_eq_one₀ (hz.ne_zero ℓ.prop.pos.ne')] at a
  rw [a.resolve_right ne.symm, zero_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
