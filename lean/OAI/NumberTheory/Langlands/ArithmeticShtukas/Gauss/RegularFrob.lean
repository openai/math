module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Regular
public import OAI.NumberTheory.Langlands.Witt.FrameZPow

/-! Frobenius stability of regular functions. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
open Fr
variable {p : ℕ} [Fact p.Prime] {Z : Type*}
local notation "A" => AinfC p
local notation "R" => FrameC p

lemma Match.frob {d : ℝ} {m : ℕ} {x : R} {v : A} (h : Match d m x v) (i : ℤ) :
    Match ((p : ℝ)^i * d) m ((Witt.Frame.frob ^ i) x) ((Witt.frob ^ i) v) := by
  obtain ⟨a,ha⟩ := h
  have H := (Witt.Frame.frob_zpow_mem_ideal i).mpr ha
  refine ⟨(Witt.frob ^ i) a,?_⟩
  rw [map_sub,Witt.Frame.frob_zpow_algebraMap,map_add,map_mul,map_pow,map_natCast] at H
  unfold ideal
  rwa [mul_div_assoc]

variable {e : ℕ → Z → AinfC p} {f : Z → FrameC p}

lemma Root.level (h : Root e) (n : ℕ) (z : Z) :
    e n z = (Witt.frob ^ (-(n : ℤ))) (e 0 z) := by
  induction n with
  | zero => rw [Nat.cast_zero,neg_zero,zpow_zero]; rfl
  | succ n ih =>
    apply Witt.frob.injective
    rw [h.frob,ih]
    rw [show -(n:ℤ) = 1 + (-((n+1:ℕ) : ℤ)) by omega,zpow_add,zpow_one]
    rfl

lemma Root.shift (h : Root e) (i : ℤ) (n : ℕ) (hn : i ≤ n) (z : Z) :
    e ((n:ℤ)-i).toNat z = (Witt.frob ^ i) (e n z) := by
  rw [h.level, h.level n,
    show -(((n:ℤ)-i).toNat:ℤ) = i + -(n:ℤ) by omega,zpow_add]
  rfl

open Filter

lemma Regular.frob (h : Root e) (i : ℤ) (hf : Regular e f) :
    Regular e (fun z => (Witt.Frame.frob ^ i) (f z)) := by
  intro d
  obtain ⟨k,hk⟩ := (hf.often h (d / (p : ℝ)^i)).exists
  refine ⟨k, fun m => ?_⟩
  obtain ⟨n,hn,P,hP⟩ := ((eventually_ge_atTop i.toNat).and (hk m)).exists
  let φ := (Witt.frob ^ i : A ≃+* A).toRingHom
  refine ⟨((n:ℤ)-i).toNat, P.map φ, fun z => ?_⟩
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have H := (hP z).frob i
  rw [mul_div_cancel₀ _ (zpow_pos hp _).ne',map_mul,map_pow,map_natCast] at H
  have E : e ((n:ℤ)-i).toNat z = φ (e n z) := h.shift _ _ (by omega) _
  rw [E,Polynomial.eval_map_apply]
  exact H

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
