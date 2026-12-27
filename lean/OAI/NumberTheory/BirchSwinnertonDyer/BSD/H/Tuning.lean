module
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Field.ZMod

/-!
# Finite digit extraction

An elementary classification of rings of muffled integer signals.
Assume nested test rings starting with everything at stage 0;
x passes at stage k iff p x passes at stage k+1; and p-th powers
**gain** one stage (from stages ≥ 1).
On a finite alphabet there is then a single equivalence relation:
passing the test is exactly constancy modulo p^k on each class.
In particular all functions of the residues of passing signals
(moduli at stages where they pass) pass at every stage.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

structure Tuning (p : Nat.Primes) (D : Type*) where
  ring : ℕ → Subring (D → ℤ)
  anti : Antitone ring
  zero : ring 0 = ⊤
  shift : ∀ (x : D → ℤ) (k : ℕ),
    (p : ℕ) * x ∈ ring (k+1) ↔ x ∈ ring k
  gain : ∀ x k, k ≠ 0 → x ∈ ring k → x^(p : ℕ) ∈ ring (k+1)

namespace Tuning

variable {D : Type*} {p : Nat.Primes} (T : Tuning p D)

def Quiet (x : D → ℤ) : Prop := ∀ k, x ∈ T.ring k

def Same (a b : D) : Prop :=
  ∀ x ∈ T.ring 1, x a ≡ x b [ZMOD (p : ℕ)]


@[refl] theorem Same.refl (a) : T.Same a a := fun _ _ => .refl _

variable {T}

@[symm] theorem Same.symm {a b} (h : T.Same a b) : T.Same b a :=
  fun _ hx => (h _ hx).symm

@[trans] theorem Same.trans {a b c} (h : T.Same a b) (j : T.Same b c) : T.Same a c :=
  fun _ hx => (h _ hx).trans (j _ hx)

variable (T)

def setoid : Setoid D := ⟨T.Same,Same.refl T,Same.symm,Same.trans⟩

theorem mem_zero (x : D → ℤ) : x ∈ T.ring 0 := T.zero.symm ▸ Subring.mem_top _

theorem pow_mem (x : D → ℤ) (k : ℕ) :
    (p : ℕ)^k * x ∈ T.ring k := by
  induction k with
  | zero => exact T.mem_zero _
  | succ k ih => rw [pow_succ', mul_assoc, shift]; exact ih


variable {x y : D → ℤ} {k : ℕ}

@[local simp]
private theorem cast_eval (n : ℤ) (a : D) : (n : D → ℤ) a = n := by
  change (n : ℤ) = _
  simp

private theorem lift_mod (n : ℤ) (h : ∀ a, x a ≡ y a [ZMOD n]) :
    ∃ z : D → ℤ, y = x + n * z := by
  choose z hz using fun a => Int.modEq_iff_dvd.mp (h a)
  refine ⟨z, funext fun a => ?_⟩
  simpa using (sub_eq_iff_eq_add'.mp (hz a))

theorem mem_mod (hx : x ∈ T.ring k)
    (h : ∀ a, x a ≡ y a [ZMOD (p : ℕ)^k]) : y ∈ T.ring k := by
  obtain ⟨z,rfl⟩ := lift_mod _ h
  push_cast
  exact (T.ring k).add_mem hx (T.pow_mem ..)

private theorem quiet_of_pow (h : x ∈ T.ring 1) (e : x^(p : ℕ) = x) :
    T.Quiet x := by
  intro k
  induction k with
  | zero => exact T.mem_zero _
  | succ k ih =>
    by_cases hk : k = 0
    · subst k; exact h
    · rw [← e]
      exact T.gain x k hk ih


private theorem separate (a b) (h : ¬ T.Same a b) :
    ∃ x ∈ T.ring 1, (x a : ZMod p) = 1 ∧ (x b : ZMod p) = 0 := by
  unfold Same at h
  push Not at h
  obtain ⟨x,hx,h⟩ := h
  have d : (x a : ZMod p) - x b ≠ 0 :=
    sub_ne_zero.mpr ((ZMod.intCast_eq_intCast_iff ..).not.mpr h)
  let n : ℤ := ((x a : ZMod p) - x b)⁻¹.cast
  refine ⟨(x - (x b : ℤ)) * n, (T.ring 1).mul_mem ((T.ring 1).sub_mem hx
    (intCast_mem _ _)) (intCast_mem _ _), ?_, ?_⟩
  · simp only [Pi.mul_apply, Pi.sub_apply, cast_eval, n, Int.cast_mul, Int.cast_sub,
      ZMod.intCast_zmod_cast]
    let : Fact (p : ℕ).Prime := ⟨p.prop⟩
    exact mul_inv_cancel₀ d
  · simp


open Classical
variable [Finite D]

private theorem indicator (a : D) : T.Quiet (fun b => if T.Same a b then 1 else 0) := by
  apply T.quiet_of_pow
  · let F := { b // ¬ T.Same a b }
    let := Fintype.ofFinite F
    choose x hx xa xb using fun b : F => T.separate a b b.prop
    let y := ∏ b, x b
    have hy : y ∈ T.ring 1 := (T.ring _).prod_mem (fun b _ => hx b)
    have eval (b) : (y b : ZMod p) = ∏ i, (x i b : ZMod p) :=
      map_prod ((Int.castRingHom (ZMod p)).comp (Pi.evalRingHom (fun _ => ℤ) b)) x _
    have ha : (y a : ZMod p) = 1 := by simp [eval, xa]
    apply T.mem_mod hy
    intro b
    rw [pow_one]
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    split_ifs with h
    · rw [Int.cast_one, ← ha]
      exact (ZMod.intCast_eq_intCast_iff ..).mpr (h.symm _ hy)
    · rw [eval, Int.cast_zero]
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨b,h⟩ : F))
      exact xb ⟨b,h⟩
  · funext b
    simp [apply_ite (· ^ (p : ℕ)), zero_pow p.prop.ne_zero]


private noncomputable def rep (a : D) : D :=
  (Quotient.mk T.setoid a).out

omit [Finite D] in
private theorem same_rep (a) : T.Same (T.rep a) a :=
  Quotient.exact (Quotient.out_eq (Quotient.mk T.setoid a))

omit [Finite D] in
private theorem rep_eq {a b} (h : T.Same a b) : T.rep a = T.rep b :=
  congrArg Quotient.out (Quotient.sound h)

private theorem quiet_rep (x : D → ℤ) : T.Quiet (x ∘ T.rep) := by
  let := Fintype.ofFinite (Quotient T.setoid)
  let f (c : Quotient T.setoid) :=
    (x c.out : D → ℤ) * (fun b => if T.Same c.out b then 1 else 0)
  have e : x ∘ T.rep = ∑ c, f c := by
    funext b
    have hb : (∑ c, f c) b = ∑ c, f c b := map_sum (Pi.evalRingHom (fun _ => ℤ) b) f _
    rw [hb, Finset.sum_eq_single (Quotient.mk T.setoid b)]
    · change x (T.rep b) = _
      simp only [f, Pi.mul_apply, cast_eval]
      rw [← rep, _root_.ite_eq_left (T.same_rep b), mul_one]
    · intro c _ h
      have hc : ¬ T.Same c.out b := fun hs =>
        h ((Quotient.out_eq c).symm.trans (Quotient.sound hs))
      simp [f,hc]
    · simp
  rw [e]
  exact fun k => (T.ring k).sum_mem (fun c _ =>
    (T.ring k).mul_mem (intCast_mem _ _) (T.indicator c.out k))


theorem mem_iff :
    x ∈ T.ring k ↔ ∀ ⦃a b⦄, T.Same a b → x a ≡ x b [ZMOD (p : ℕ)^k] := by
  refine ⟨?_, fun h => T.mem_mod (T.quiet_rep x k) (fun a => h (T.same_rep a))⟩
  intro hx a b hab
  induction k generalizing x with
  | zero => simp [Int.ModEq]
  | succ k ih =>
    obtain ⟨z,e⟩ := lift_mod (x := x ∘ T.rep) (p : ℕ)
      (fun c => T.same_rep c x (T.anti (Nat.succ_pos k) hx))
    push_cast at e
    have hz := (T.shift z k).mp
      ((sub_eq_iff_eq_add'.mpr e) ▸ (T.ring _).sub_mem hx (T.quiet_rep x (k+1)))
    rw [e]
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Pi.natCast_apply,
      T.rep_eq hab, pow_succ']
    exact Int.ModEq.add (.refl _) (ih hz).mul_left'


variable (p) in
theorem eq_of_modEq {a b : ℤ} (h : ∀ k : ℕ, a ≡ b [ZMOD (p : ℕ)^k]) :
    a = b := by
  let k := (b-a).natAbs
  have hf := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (h k))
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hf
  have hk : k < (p : ℕ)^k :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.prop.two_le k)
  by_contra hn
  exact hk.not_ge (Nat.le_of_dvd (by omega) hf)

theorem quiet_iff :
    T.Quiet x ↔ ∀ ⦃a b⦄, T.Same a b → x a = x b :=
  ⟨fun h _ _ e => eq_of_modEq p (fun k => T.mem_iff.mp (h k) e),
   fun h _ => T.mem_iff.mpr (fun _ _ e => by rw [h e])⟩

/-- All integer functions of muffled digits are quiet. -/
theorem quiet_digits {ι : Type*} {k : ι → ℕ} {x : ι → D → ℤ}
    (hx : ∀ i, x i ∈ T.ring (k i))
    (h : ∀ a b, (∀ i, x i a ≡ x i b [ZMOD (p : ℕ)^k i]) → y a = y b) :
    T.Quiet y :=
  T.quiet_iff.mpr (fun _ _ e => h _ _ (fun i => T.mem_iff.mp (hx i) e))


theorem quiet_of {ι : Type*} {x : ι → D → ℤ}
    (hx : ∀ i, T.Quiet (x i))
    (h : ∀ a b, (∀ i, x i a = x i b) → y a = y b) :
    T.Quiet y :=
  T.quiet_iff.mpr (fun _ _ e => h _ _ (fun i => T.quiet_iff.mp (hx i) e))

variable (p D) in
theorem code : ∃ (x : D → ℤ) (k : ℕ),
    ∀ a b, x a ≡ x b [ZMOD (p : ℕ)^k] → a = b := by
  let := Fintype.ofFinite D
  let k := Fintype.card D
  let e := Fintype.equivFin D
  have hk : k < (p : ℕ)^k :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.prop.two_le k)
  refine ⟨fun a => (e a).val, k, fun a b h => e.injective (Fin.ext ?_)⟩
  have hm : (e a).val ≡ (e b).val [MOD (p : ℕ)^k] :=
    Nat.modEq_iff_dvd.mpr (by push_cast; exact Int.modEq_iff_dvd.mp h)
  exact hm.eq_of_lt_of_lt ((e a).isLt.trans hk) ((e b).isLt.trans hk)

end Tuning
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
