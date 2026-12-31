module

public import OAI.AlgebraicGeometry.Langlands.CFF.Place
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # A curve function field with its perfection -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Bundled function field with a chosen perfection. -/
structure FunctionField (k : Type) [Field k] [IsAlgClosed k] where
  F : Type
  [fieldF : Field F]
  [algebraF : Algebra k F]
  [curve : Curve k F]
  Generic : Type
  [field : Field Generic]
  [algebra : Algebra k Generic]
  [extendsF : Algebra F Generic]
  [tower : IsScalarTower k F Generic]
  [inseparable : IsPurelyInseparable F Generic]
  [perfect : PerfectField Generic]

namespace FunctionField

attribute [instance] fieldF algebraF curve field algebra extendsF tower inseparable perfect

variable (D : FunctionField k)

/-- The places, given at ordinary stage. -/
abbrev Places := Place k D.F

instance expF (p : ℕ) [ExpChar k p] : ExpChar D.F p :=
  expChar_of_injective_algebraMap (algebraMap k _).injective p
instance expGeneric (p : ℕ) [ExpChar k p] : ExpChar D.Generic p :=
  expChar_of_injective_algebraMap (algebraMap k _).injective p

instance charPF (p : ℕ) [CharP k p] : CharP D.F p :=
  charP_of_injective_algebraMap (algebraMap k _).injective p
instance charPGeneric (p : ℕ) [CharP k p] : CharP D.Generic p :=
  charP_of_injective_algebraMap (algebraMap k _).injective p

/-- Inclusion of the ordinary function field. -/
def incl : D.F →ₐ[k] D.Generic := IsScalarTower.toAlgHom _ _ _

theorem down (p : ℕ) [ExpChar k p] (x : D.Generic) :
    ∃ (n : ℕ) (y : D.F), D.incl y = x ^ (p ^ n) :=
  IsPurelyInseparable.pow_mem D.F p x

local notation "q" => ringExpChar k

/-- Order extended with values in rational numbers. -/
def ord (w : D.Places) (x : D.Generic) : ℚ :=
  (w.ord (D.down q x).choose_spec.choose : ℚ) / (q : ℚ) ^ (D.down q x).choose

/-- Perfected valuation ring at a place. -/
def localRing (w : D.Places) : Subalgebra k D.Generic where
  carrier := {x | ∀ᶠ n : ℕ in atTop, ∃ y ∈ w.ring, D.incl y = x ^ (q ^ n)}
  add_mem' {x y} hx hy := by
    filter_upwards [hx, hy] with n h h'
    obtain ⟨a, ha, ea⟩ := h; obtain ⟨b, hb, eb⟩ := h'
    exact ⟨_, add_mem ha hb, by rw [map_add, ea, eb, add_pow_expChar_pow]⟩
  mul_mem' hx hy := by
    filter_upwards [hx, hy] with n h h'
    obtain ⟨a, ha, ea⟩ := h; obtain ⟨b, hb, eb⟩ := h'
    exact ⟨_, mul_mem ha hb, by rw [map_mul, ea, eb, mul_pow]⟩
  algebraMap_mem' c := Eventually.of_forall fun n =>
    ⟨_, pow_mem (w.ring.algebraMap_mem c) (q ^ n), by rw [map_pow, D.incl.commutes]⟩

/-- Perfected functions regular off `S`. -/
def reg (S : Set D.Places) : Subalgebra k D.Generic where
  carrier := {x | ∀ w ∉ S, x ∈ D.localRing w}
  add_mem' hx hy w h := add_mem (hx w h) (hy w h)
  mul_mem' hx hy w h := mul_mem (hx w h) (hy w h)
  algebraMap_mem' c w _ := (D.localRing w).algebraMap_mem c

variable (w : D.Places) {x : D.Generic} {S : Set D.Places}

theorem eventually_down (p : ℕ) [ExpChar k p] (x : D.Generic) :
    ∀ᶠ n : ℕ in atTop, ∃ y : D.F, D.incl y = x ^ (p ^ n) := by
  obtain ⟨n, y, h⟩ := D.down p x
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact ⟨y ^ (p ^ m), by rw [map_pow, h, ← pow_mul, pow_add]⟩

omit [IsAlgClosed k] in
private theorem q_pos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)

theorem ord_down {y : D.F} {m : ℕ} (h : D.incl y = x ^ m) :
    (m : ℚ) * D.ord w x = w.ord y := by
  unfold ord
  let n := (D.down q x).choose
  let z := (D.down q x).choose_spec.choose
  have hz : D.incl z = x ^ (q ^ n) := (D.down q x).choose_spec.choose_spec
  have e : z ^ m = y ^ (q ^ n) :=
    D.incl.injective (show D.incl _ = D.incl _ by rw [map_pow, map_pow, hz, h, pow_right_comm])
  have he := congrArg w.ord e
  rw [w.ord_pow, w.ord_pow] at he
  rw [← mul_div_assoc, div_eq_iff (pow_ne_zero _ (by exact_mod_cast q_pos.ne')), mul_comm
    (w.ord y : ℚ)]
  exact_mod_cast he

@[simp] theorem ord_incl (x : D.F) : D.ord w (D.incl x) = w.ord x := by
  simpa using D.ord_down w (pow_one (D.incl x)).symm

theorem ord_pow (x : D.Generic) (m : ℕ) :
    D.ord w (x ^ m) = m * D.ord w x := by
  obtain ⟨n, y, h⟩ := D.down q (x ^ m)
  apply mul_left_cancel₀ (show ((q ^ n : ℕ) : ℚ) ≠ 0 by exact_mod_cast (pow_pos q_pos n).ne')
  rw [D.ord_down w h, ← mul_assoc, mul_comm _ (m : ℚ), ← Nat.cast_mul]
  rw [← pow_mul] at h
  rw [D.ord_down w h]

theorem mem_localRing : x ∈ D.localRing w ↔ 0 ≤ D.ord w x := by
  have iff (n : ℕ) (y) (e : D.incl y = x ^ (q ^ n)) :
      y ∈ w.ring ↔ 0 ≤ D.ord w x := by
    rw [w.mem, ← Int.cast_nonneg_iff (R := ℚ), ← D.ord_down w e,
      mul_nonneg_iff_of_pos_left (by exact_mod_cast pow_pos q_pos n)]
  constructor
  · intro h
    obtain ⟨n, y, hy, e⟩ := Eventually.exists h
    exact (iff n y e).mp hy
  · intro h
    exact (D.eventually_down q x).mono fun n ⟨y, e⟩ => ⟨y, (iff n y e).mpr h, e⟩

@[simp] theorem incl_mem_localRing {x : D.F} :
    D.incl x ∈ D.localRing w ↔ x ∈ w.ring := by
  rw [D.mem_localRing, D.ord_incl, Int.cast_nonneg_iff, w.mem]

theorem mem_reg : x ∈ D.reg S ↔ ∀ v ∉ S, x ∈ D.localRing v := .rfl

@[simp] theorem incl_mem_reg {x : D.F} : D.incl x ∈ D.reg S ↔ x ∈ affine S := by
  simp [D.mem_reg, mem_affine]

def inclLocal : w.ring →ₐ[k] D.localRing w :=
  (D.incl.comp w.ring.val).codRestrict _ fun x => (D.incl_mem_localRing w).mpr x.property

def inclReg (S) : affine S →ₐ[k] D.reg S :=
  (D.incl.comp (affine S).val).codRestrict _ fun x => D.incl_mem_reg.mpr x.property

private theorem perfect_sub (A : Subalgebra k D.Generic)
    (h : ∀ x : D.Generic, x ^ q ∈ A → x ∈ A)
    (p : ℕ) [ExpChar k p] : PerfectRing A p := by
  rw [← ringExpChar.eq k p]
  have hb : Function.Bijective (fun x : D.Generic => x ^ q) :=
    PerfectRing.bijective_frobenius
  constructor
  exact ⟨fun _ _ he => Subtype.ext (hb.1 (congrArg Subtype.val he)),
    fun x => let ⟨y, e⟩ := hb.2 x
             ⟨⟨y, h y ((show (x : D.Generic) = y ^ q from e.symm) ▸ x.property)⟩,
               Subtype.ext e⟩⟩

private theorem local_root (x : D.Generic) (h : x ^ q ∈ D.localRing w) :
    x ∈ D.localRing w := by
  rwa [D.mem_localRing, D.ord_pow,
    mul_nonneg_iff_of_pos_left (by exact_mod_cast q_pos), ← D.mem_localRing] at h

instance perfectLocal (p : ℕ) [ExpChar k p] : PerfectRing (D.localRing w) p :=
  perfect_sub _ _ (D.local_root w) _

instance perfectReg (p : ℕ) [ExpChar k p] : PerfectRing (D.reg S) p :=
  perfect_sub _ _ (fun x h => D.mem_reg.mpr fun v hv => D.local_root v x (D.mem_reg.mp h v hv)) _

instance charPLocal (p : ℕ) [CharP k p] : CharP (D.localRing w) p :=
  charP_of_injective_algebraMap (algebraMap k _).injective p

instance charPReg (p : ℕ) [CharP k p] : CharP (D.reg S) p :=
  charP_of_injective_algebraMap (algebraMap k _).injective p

end FunctionField

end OAI.AlgebraicGeometry.Langlands.CFF
