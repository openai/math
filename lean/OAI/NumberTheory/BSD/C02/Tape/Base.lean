module
public import OAI.NumberTheory.BSD.C02.Base
public import Mathlib.Data.ZMod.Basic

/-!
# Labels and rates for the first arithmetic system

Labels are residue vectors over some positive integer modulus.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Asymptotics

namespace OAI.NumberTheory.BSD.C02

@[simp] lemma Scale.ent_weight (s : Scale) (i : ℕ+) :
    s.ent.weight i = ((i : ℝ) * (s.M i : ℝ))⁻¹ := rfl

/-- Any family of finite index types of size O(s). -/
structure Coord (s : Scale) where
  ix : ℕ+ → Type
  [ft : ∀ i, Fintype (ix i)]
  bound : (fun i ↦ (Fintype.card (ix i) : ℝ)) =O[divF] (fun i ↦ (s.M i : ℝ))

attribute [instance] Coord.ft

variable {s : Scale}

instance : CoeFun (Coord s) (fun _ ↦ ℕ+ → Type) := ⟨Coord.ix⟩

namespace Coord

/-- The multiplicity is the limiting ratio of cardinality to scale. -/
def mult (X : Coord s) : ℝ := limUnder divF fun i ↦ (Fintype.card (X i) : ℝ) / s.M i

lemma tendsto_mult (X : Coord s) :
    Tendsto (fun i ↦ (Fintype.card (X i) : ℝ) / s.M i) divF (𝓝 X.mult) := by
  apply tendsto_nhds_limUnder
  obtain ⟨c,hc⟩ := isBigO_iff.mp X.bound
  let u := divUF.map fun i ↦ (Fintype.card (X i) : ℝ) / s.M i
  have h : Set.Icc 0 c ∈ u := hc.mono fun i hi ↦ by
    change (Fintype.card (X i) : ℝ) / s.M i ∈ Set.Icc 0 c
    constructor
    · positivity
    · rw [div_le_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr ((s.M i).pos))]
      simpa using hi
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds u (le_principal_iff.mpr h)
  exact ⟨x, hx⟩

lemma mult_nonneg (X : Coord s) : 0 ≤ X.mult :=
  ge_of_tendsto' X.tendsto_mult fun i ↦ by positivity

/-- Pair coordinates with a fixed finite type (e.g. a basis index type). -/
@[implicit_reducible] def times (X : Coord s) (α : Type) [Fintype α] : Coord s where
  ix i := X i × α
  bound := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    simpa only [mul_comm] using X.bound.const_mul_left (Fintype.card α : ℝ)

@[simp] lemma mult_times (X : Coord s) (α : Type) [Fintype α] :
    (X.times α).mult = X.mult * Fintype.card α := by
  refine tendsto_nhds_unique (X.times α).tendsto_mult ?_
  simp only [times, Fintype.card_prod, Nat.cast_mul]
  simpa [mul_div_right_comm] using X.tendsto_mult.mul_const (Fintype.card α : ℝ)

/-- Direct sum. -/
@[implicit_reducible] def sum (X Y : Coord s) : Coord s where
  ix i := X i ⊕ Y i
  bound := by simpa using X.bound.add Y.bound

@[simp] lemma mult_sum (X Y : Coord s) :
    (X.sum Y).mult = X.mult + Y.mult := by
  refine tendsto_nhds_unique (X.sum Y).tendsto_mult ?_
  simpa [sum, add_div] using X.tendsto_mult.add Y.tendsto_mult

end Coord

/-- An integer modulus of finite limiting width. -/
structure Modulus where
  val : ℕ+ → ℕ
  pos : ∀ i, 0 < val i
  w : ℝ
  tendsto : Tendsto (fun i ↦ Real.log (val i) / i) divF (𝓝 w)

namespace Modulus

instance (N : Modulus) (i : ℕ+) : NeZero (N.val i) := ⟨(N.pos i).ne'⟩

lemma w_nonneg (N : Modulus) : 0 ≤ N.w :=
  ge_of_tendsto' N.tendsto fun i ↦ div_nonneg
    (Real.log_nonneg (by exact_mod_cast N.pos i)) (by positivity)

@[ext] lemma ext (N N' : Modulus) (h : N.val = N'.val) : N = N' := by
  have hw : N.w = N'.w := tendsto_nhds_unique N.tendsto (h.symm ▸ N'.tendsto)
  cases N
  cases N'
  congr

def mul (N N' : Modulus) : Modulus where
  val i := N.val i * N'.val i
  pos i := Nat.mul_pos (N.pos i) (N'.pos i)
  w := N.w + N'.w
  tendsto := (N.tendsto.add N'.tendsto).congr' (Eventually.of_forall fun i ↦ by
    beta_reduce
    rw [Nat.cast_mul, Real.log_mul
      (Nat.cast_ne_zero.mpr (NeZero.ne _))
      (Nat.cast_ne_zero.mpr (NeZero.ne _)), add_div])

instance : Mul Modulus := ⟨mul⟩

@[simp] lemma mul_val (N N' : Modulus) (i : ℕ+) :
    (N*N').val i = N.val i * N'.val i := rfl

@[simp] lemma mul_w (N N' : Modulus) :
    (N*N').w = N.w + N'.w := rfl

/-- Uniform digit precisions suffice; we will only need all sufficiently large k. -/
def digit (p : Nat.Primes) (k : ℕ) : Modulus where
  val i := p.val ^ (i * k)
  pos _ := pow_pos p.property.pos _
  w := k * Real.log p.val
  tendsto := tendsto_const_nhds.congr' (Eventually.of_forall fun i ↦ by
    beta_reduce
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀]
    exact Nat.cast_ne_zero.mpr (NeZero.ne _))

@[simp] lemma digit_val (p : Nat.Primes) (k : ℕ) (i : ℕ+) :
    (digit p k).val i = p.val ^ (i * k) := rfl

@[simp] lemma digit_w (p : Nat.Primes) (k : ℕ) :
    (digit p k).w = k * Real.log p.val := rfl

end Modulus

namespace Coord

lemma tendsto_cost_lab (X : Coord s) (N : Modulus) :
    Tendsto (s.ent.cost (fun i ↦ X i → ZMod (N.val i))) divF (𝓝 (X.mult * N.w)) := by
  refine (X.tendsto_mult.mul N.tendsto).congr' (Eventually.of_forall fun i ↦ ?_)
  change _ = s.ent.weight i * Real.log (Nat.card (X i → ZMod (N.val i)))
  rw [Scale.ent_weight, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.cast_pow,
    Real.log_pow, Nat.card_eq_fintype_card, mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The residue-vector register, of rate multiplicity times width. -/
@[implicit_reducible] def lab (X : Coord s) (N : Modulus) : HeckeWeil.Ent.Reg s.ent where
  carrier i := X i → ZMod (N.val i)
  bd := ⟨_, (X.tendsto_cost_lab N).eventually (ge_mem_nhds (lt_add_one _))⟩

@[simp] lemma lab_rate (X : Coord s) (N : Modulus) :
    (X.lab N).rate = X.mult * N.w :=
  tendsto_nhds_unique (X.lab N).tendsto_rate (X.tendsto_cost_lab N)

/-- Digit reading, also used for any change of modulus. -/
def read (X : Coord s) (N N' : Modulus) :
    HeckeWeil.Ent.Value (X.lab N) (X.lab N') :=
  fun i a j ↦ (ZMod.val (a j : ZMod (N.val i)) : ZMod (N'.val i))

@[simp] lemma read_apply (X : Coord s) (N N' : Modulus) (i : ℕ+) (a : X.lab N i) (j : X i) :
    X.read N N' i a j = (ZMod.val (a j : ZMod (N.val i)) : ZMod (N'.val i)) := rfl

end Coord
end OAI.NumberTheory.BSD.C02
