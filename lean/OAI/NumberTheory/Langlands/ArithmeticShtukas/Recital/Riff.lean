module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Tone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading

/-! Reading riff: on the pair leaf, one integral coefficient, one
frequency band translated by additive shift `s`. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
open Cyc Digit Fr LatticeModifications.Period EN Lab ArithmeticIntersections.Meters

variable {p : Nat.Primes} {G : Geo finiteKit} {m : ℕ}


open _root_.NumberField

def flip (a : leaf p m) : leaf p m :=
  if a.2 = false then ((a.1.1,a.1.2+1),true)
  else ((a.1.1,a.1.2-1),false)

lemma flip_flip : Function.Involutive (flip (p:=p) (m:=m)) := by
  rintro ⟨⟨x,y⟩,b⟩; cases b <;> simp [flip]

def value {E : GField} (c : 𝓞 E) (a : leaf p m) :=
  (ly a : 𝓞 E) - c * lx a

lemma value_flip {E : GField} (c : 𝓞 E) (a : leaf p m) :
    value c a - value c (flip a) = if a.2 then 1 else -1 := by
  obtain ⟨⟨x,y⟩,b⟩ := a
  cases b <;> simp [value, lx, ly, flip]

lemma value_active {E : GField} (c : 𝓞 E) : PairActive (value (p:=p) (m:=m) c) := by
  intro v
  refine ⟨flip, flip_flip, fun a => ?_⟩
  rw [value_flip]; split
  · exact v.isPrime.one_notMem
  · simpa using v.isPrime.one_notMem

namespace Band

variable (β : Band (p:ℕ))

def lo (s : ℝ) := Real.exp (-(β.b+s))
def hi (s : ℝ) := Real.exp (-(β.a+s))

lemma lo_pos (s) : 0 < β.lo s := Real.exp_pos _
lemma hi_pos (s) : 0 < β.hi s := Real.exp_pos _
lemma log_lo (s) : -Real.log (β.lo s) = β.b + s := by simp [lo]
lemma log_hi (s) : -Real.log (β.hi s) = β.a + s := by simp [hi]

lemma lo_lt (s) : β.lo s < β.hi s :=
  Real.exp_lt_exp.mpr (by linarith [β.lt])
lemma hi_le (s) : β.hi s ≤ 2 * β.lo s := by
  unfold lo hi
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
  linarith [β.small]

def riff (m : ℕ) {E : GField} (c : 𝓞 E) (s : ℝ) : Reading where
  lab := leaf p m
  F := E
  y := value c
  active := value_active c
  a := β.lo s
  b := β.hi s
  a_pos := β.lo_pos s
  lt := β.lo_lt s
  le := β.hi_le s

lemma tau_riff (m : ℕ) {E : GField} (c : 𝓞 E) (s : ℝ) :
    (β.riff m c s).tau = 1 - Real.exp (β.a - β.b) := by
  change 1 - β.lo s / β.hi s = _
  rw [lo, hi, ← Real.exp_sub, show -(β.b+s) - -(β.a+s) = β.a - β.b by ring]

lemma cheap (m : ℕ) {E : GField} (c : 𝓞 E) :
    ∃ b : ℝ, ∀ s : ℝ, Real.exp s * b ∈ (β.riff m c s).budget := by
  let g : Gauge (β.riff m c 0) := Classical.ofNonempty
  refine ⟨g.bill, fun s => ?_⟩
  let f : Gauge (β.riff m c s) :=
    { g with lower := by rw [tau_riff, ← β.tau_riff m c 0]; exact g.lower }
  refine ⟨f, ?_⟩
  have hd : β.lo 0 = Real.exp s * β.lo s := by
    rw [lo, lo, ← Real.exp_add]; congr 1; ring
  unfold Gauge.bill
  rw [tau_riff, tau_riff]
  change _ / β.lo s = Real.exp s * (_ / β.lo 0)
  rw [hd, ← mul_div_assoc, mul_div_mul_left _ _ (Real.exp_pos s).ne']
  rfl

end Band

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
