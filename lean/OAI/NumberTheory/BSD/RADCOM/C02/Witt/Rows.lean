module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Base
public import OAI.NumberTheory.RankCircuits.W.Depth
import Mathlib.Algebra.Module.PID
import Mathlib.Data.ZMod.QuotientRing

set_option autoImplicit false

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

variable (p : Nat.Primes) (D : Type*) [AddCommGroup D]

/-- A row on D of weight k; additive modulo p^k. -/
structure Row where
  k : ℕ
  val : D → Ainf p
  add (x y : D) : (p.val : Ainf p) ^ k ∣ val (x + y) - (val x + val y)

/-- List of rows with depths. -/
abbrev Rows := List (Row p D × ℝ)

/-- The rectangle ideal, including at non-attained depths. -/
def rect (k : ℕ) (a : ℝ) : Ideal (Ainf p) where
  carrier := {x | W.Deep k a x}
  zero_mem' := W.deep_zero
  add_mem' := W.Deep.add
  smul_mem' c _ hx := W.Deep.mul_left hx c

variable {p D} {E : Type*} [AddCommGroup E]

lemma mem_rect {x : Ainf p} {k : ℕ} {a : ℝ} :
    x ∈ rect p k a ↔ W.Deep k a x := .rfl

namespace Row
variable (r : Row p D)

/-- Row pulled back by f. -/
def comp (f : E →+ D) : Row p E where
  k := r.k
  val x := r.val (f x)
  add x y := by rw [map_add]; exact r.add _ _

/-- Row with precision reduced to l (through first l digits). -/
def cut (l : ℕ) : Row p D where
  k := min l r.k
  val := r.val
  add x y := dvd_trans (pow_dvd_pow _ (min_le_right _ _)) (r.add x y)

/-- Power of Frobenius on coefficients. -/
def phi (j : ℤ) : Row p D where
  k := r.k
  val x := W.phi j (r.val x)
  add x y := by
    simpa only [map_pow, map_natCast, map_sub, map_add] using map_dvd (W.phi j) (r.add x y)

/-- Reading in rectangle, on an element of D. -/
def read (a : ℝ) : D →+ (Ainf p ⧸ rect p r.k a) :=
  AddMonoidHom.mk' (fun x => Ideal.Quotient.mk _ (r.val x)) <| by
    intro x y
    rw [← map_add, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact W.deep_of_p_pow_dvd (r.add x y)

/-- Linear reading on ambient module. -/
def readLin (a : ℝ) : Amb p D →ₗ[Ainf p] (Ainf p ⧸ rect p r.k a) :=
  (r.read a).toIntLinearMap.liftBaseChange _

/-- Scalar kernel. -/
def ker (a : ℝ) : Lat p D := LinearMap.ker (r.readLin a)

end Row

namespace Rows
variable (rs : Rows p D)

/-- Pullback. -/
def comp (f : E →+ D) : Rows p E :=
  rs.map fun r => (r.1.comp f, r.2)

/-- Increase all depths by t (may be negative). Does not include a record. -/
def plus (t : ℝ) : Rows p D :=
  rs.map fun r => (r.1, r.2 + t)

/-- Simultaneous scalar kernel. -/
def ker : Lat p D := ⨅ r ∈ rs, r.1.ker r.2

lemma mem_ker {x : Amb p D} : x ∈ rs.ker ↔ ∀ r ∈ rs, x ∈ r.1.ker r.2 := by
  simp only [ker, Submodule.mem_iInf]

/-- Colength. -/
def len : ℝ := colength rs.ker

end Rows

variable (p D)

/-- A cyclic decomposition of D. Zero exponents allowed. -/
structure Cyclic where
  d : ℕ
  k : Fin d → ℕ
  toAddEquiv : D ≃+ ∀ i, ZMod (p.val ^ k i)

variable {p D}

lemma Primary.exists_cyclic [Finite D] (h : Primary p D) : Nonempty (Cyclic p D) := by
  have ht : Module.IsTorsion' D (Submonoid.powers (p.val : ℤ)) := by
    intro x
    obtain ⟨k,hk⟩ := h x
    refine ⟨⟨(p.val : ℤ)^k, k, rfl⟩, ?_⟩
    change (p.val : ℤ)^k • x = 0
    rw [← Nat.cast_pow, natCast_zsmul]
    exact hk
  have : Module.Finite ℤ D := Module.Finite.of_finite
  obtain ⟨d,k,⟨e⟩⟩ := Module.torsion_by_prime_power_decomposition
    (Nat.prime_iff_prime_int.mp p.property).irreducible ht
  refine ⟨d,k,(e.trans (DirectSum.linearEquivFunOnFintype _ _ _)).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i => ?_)⟩
  change ℤ ⧸ Ideal.span {(p.val : ℤ) ^ k i} ≃+ ZMod (p.val ^ k i)
  rw [← Nat.cast_pow]
  exact (Int.quotientSpanNatEquivZMod (p.val ^ k i)).toAddEquiv

namespace Cyclic
variable (c : Cyclic p D)

/-- Integral coordinate row, with the usual representatives. -/
def row (i : Fin c.d) : Row p D where
  k := c.k i
  val x := (c.toAddEquiv x i).val
  add x y := by
    have h :
        ((p.val ^ c.k i : ℕ) : ℤ) ∣ (c.toAddEquiv (x+y) i).val -
          ((c.toAddEquiv x i).val + ((c.toAddEquiv y i).val : ℤ)) := by
      have : NeZero (p.val ^ c.k i) := ⟨pow_ne_zero _ p.property.ne_zero⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    simpa using map_dvd (Int.castRingHom (Ainf p)) h

def rows : List (Row p D) := List.ofFn c.row

lemma weight_eq : weight p D = ∑ i, (c.k i : ℝ) := by
  have hc : Nat.card D = p.val ^ ∑ i, c.k i := by
    rw [Nat.card_congr c.toAddEquiv.toEquiv, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : NeZero (p.val ^ c.k i) := ⟨pow_ne_zero _ p.property.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [weight,hc,Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ (W.log_pos p).ne']
  simp

end Cyclic

namespace Rows

/-- Uniform depth. -/
def uniform (rs : List (Row p D)) (a : ℝ) : Rows p D :=
  rs.map (fun r => (r,a))

variable (p D)

/-- Fixed choice of cyclic coordinate rows (for primary finite D). -/
@[no_expose] def coords : List (Row p D) := by
  classical
  exact if h : Nonempty (Cyclic p D) then h.some.rows else []

/-- Coordinate rows at uniform depth ("full record"). -/
def full (a : ℝ) : Rows p D := uniform (coords p D) a

variable {p D}

lemma exists_coords [Finite D] (h : Primary p D) :
    ∃ c : Cyclic p D, coords p D = c.rows := by
  classical
  rw [coords, dite_eq_left h.exists_cyclic]
  exact ⟨_, rfl⟩

lemma sum_coords [Finite D] (h : Primary p D) :
    ((coords p D).map (fun r => (r.k : ℝ))).sum = weight p D := by
  obtain ⟨c,hc⟩ := exists_coords h
  rw [hc, Cyclic.rows, List.map_ofFn, List.sum_ofFn, c.weight_eq]
  rfl

/-- Shift the rows, including the full record. -/
def shift (rs : Rows p D) (t : ℝ) : Rows p D :=
  rs.plus t ++ full p D t

end Rows

end OAI.NumberTheory.BSD.RADCOM.Witt
