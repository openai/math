module

public import OAI.ArithmeticGeometry.Langlands.Pack.PhaseStock
public import OAI.ArithmeticGeometry.Langlands.Pack.NF.RatTokens
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Rational sensor targets

Characters reading a residue or a shifted digit layer. These will be
used as targets for phase interpolation on number stocks.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

section

variable (n : ℕ) [NeZero n]

/-- Digit to residue. -/
def digit : Fin n ≃ ZMod n where
  toFun i := i.val
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
  right_inv z := ZMod.natCast_zmod_val z

theorem cell_digit (i : Fin n) : ZMod.toAddCircle (digit n i) = cell i :=
  ZMod.toAddCircle_natCast _

end

namespace NF

/-- Rational fractional part character. -/
def wrap : ℚ →+ Tor where
  toFun q := ((q : ℝ) : Tor)
  map_zero' := by simp
  map_add' := by simp

theorem wrap_int (z : ℤ) : wrap (z : ℚ) = 0 := by
  change (↑(((z : ℚ) : ℝ)) : Tor) = 0
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨z,by simp⟩

theorem wrap_div (z : ℤ) (n : ℕ) [NeZero n] :
    wrap (z / n) = ZMod.toAddCircle (z : ZMod n) := by
  rw [ZMod.toAddCircle_intCast]
  change (↑(((z / n : ℚ) : ℝ)) : Tor) = _
  push_cast
  rfl

variable {E : Type} [Field E] [NumberField E]

theorem inv_mod (n : ℕ) {z : ℤ} (h : IsCoprime z (n : ℤ)) :
    ∃ a : ℤ, (a : ZMod n) * z = 1 := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨a,?_⟩
  simpa using congrArg (Int.cast (R := ZMod n)) e

/-- Generic target, acting on one coordinate. -/
def sense (i : Axis E) (t : ℚ) : E →+ Tor where
  toFun x := wrap (t * coord x i)
  map_zero' := by simp
  map_add' := by simp [mul_add]

theorem sense_int (i : Axis E) (t : ℚ) (v : ℤ) (x : E) :
    sense i t (v*x) = wrap (v * (t * coord x i)) := by
  change wrap (t * coord _ i) = _
  rw [coord_int_mul,mul_left_comm]

/-- A residue sensor target, tuned to a particular coordinate
value y. It sees words modulo n there, but does not see words
on other coordinates (at this coordinate index) away from packet d. -/
theorem residue_sensor (i : Axis E) (y : E) (n : ℕ) [NeZero n] {d u : Bill}
    (hy : due (coord y i) ≤ u) (hd : Packet d (due (coord y i))) (hn : n ∣ pay d) :
    ∃ Ψ : E →+ Tor,
      (∀ v : ℤ, Ψ (v*y) = ZMod.toAddCircle (v : ZMod n)) ∧
      ∀ x : E, due (coord x i) ≤ u →
        Disjoint d.support (due (coord x i)).support → ∀ v : ℤ, Ψ (v*x) = 0 := by
  obtain ⟨z,ez,hz⟩ := due_unit hy hd
  obtain ⟨a,ha⟩ := inv_mod n (hz.of_isCoprime_of_dvd_right (by exact_mod_cast hn))
  obtain ⟨k,hk⟩ := hn
  let m := pay (outside d u)
  refine ⟨sense i (a * k * (m:ℚ)),fun v ↦ ?_,fun x hx h v ↦ ?_⟩
  · rw [sense_int]
    have eq : (v : ℚ) * (a * k * m * coord y i) = ((v * (a*z) : ℤ) : ℚ) / n := by
      rw [eq_div_iff (by exact_mod_cast NeZero.ne n)]
      push_cast
      rw [← ez,hk,Nat.cast_mul]
      unfold m; ring
    rw [eq, wrap_div, Int.cast_mul, Int.cast_mul, ha, mul_one]
  · obtain ⟨w,ew⟩ := due_away hx h
    change (m : ℚ) * _ = _ at ew
    rw [sense_int, mul_assoc _ (m:ℚ), ew]
    convert wrap_int (v * (a * k * w)) using 1
    push_cast; rfl

/-- Letter-shift sensor. On a station element whose coordinate pole
level is exactly e, it sees layer v mod the letter up to a permutation,
when applied at shift letter^k times v. -/
theorem layer_sensor (i : Axis E) (p : Nat.Primes) [NeZero p.val] (u : Bill)
    (e k : ℕ) (he : 0 < e) :
    ∃ Ψ : E →+ Tor, ∀ x : E, due (coord x i) ≤ u →
      let job v := Ψ (((p.val ^ k * v : ℤ) : E) * x)
      (due (coord x i) p = e → ∃ z : ZMod p.val, IsUnit z ∧
        ∀ v : ℤ, job v = ZMod.toAddCircle (z * (v : ZMod p.val))) ∧
      (due (coord x i) p < e → ∀ v : ℤ, job v = 0) := by
  obtain _|e := e; · omega
  let d := Finsupp.single p (e+1)
  let m := pay (outside d u)
  have pn : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.prop.pos.ne'
  refine ⟨sense i ((p.val:ℚ)^e * m / (p.val:ℚ)^k),?_⟩
  intro x hx job
  have act (v : ℤ) : job v = wrap ((p.val:ℚ)^e * (m * coord x i) * v) := by
    dsimp [job]
    rw [sense_int]
    push_cast
    congr 1
    field_simp
  constructor
  · intro h
    have hd : Packet d (due (coord x i)) := by
      unfold d; rw [← h]
      exact Packet.single _ _
    obtain ⟨z,ez,hz⟩ := due_unit hx hd
    have ep : pay d = p.val^(e+1) := pay_single ..
    rw [ep] at ez hz
    have div : (p.val : ℤ) ∣ (p.val^(e+1) : ℕ) := by
      rw [Int.natCast_pow]; exact dvd_pow_self _ (by omega)
    obtain ⟨a,ha⟩ := inv_mod _ (hz.of_isCoprime_of_dvd_right div)
    refine ⟨z,⟨⟨_,_,(mul_comm ..).trans ha,ha⟩,rfl⟩,fun v ↦ ?_⟩
    rw [act,← Int.cast_mul,← wrap_div]
    congr 1
    rw [eq_div_iff pn, Int.cast_mul, ← ez,Nat.cast_pow,pow_succ]
    unfold m; ring
  · intro h v
    have cap : ∀ t ∈ d.support, due (coord x i) t ≤ Finsupp.single p e t := by
      intro t ht
      rw [← support_single ht,Finsupp.single_eq_same]
      exact Nat.lt_succ_iff.mp h
    obtain ⟨w,ew⟩ := due_localize hx cap
    rw [pay_single,Nat.cast_pow] at ew
    change (p.val:ℚ)^e * (m * _) = _ at ew
    rw [act, ew, ← Int.cast_mul, wrap_int]

end NF
end OAI.ArithmeticGeometry.Langlands.Pack
