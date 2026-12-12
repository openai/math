module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ArithmeticReduction
import all OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.SeparationBounds
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-!
# Absolute residue formula constants

Adapts OAI.NumberTheory.Transcendence Current.Residue{,Proof}.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds ResidueTerms Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit Nonstandard
open scoped NNReal unitInterval

namespace ResidueBound

def repetitions (ε D T : ℝ) : ℕ :=
  ⌈(T * √D / (ε/16))^2⌉₊

def depth (ε D T : ℝ) :=
  T / (ε / 32 / (T*√D+ε))

def start (ε D T J : ℝ) (N : ℕ) :=
  max (Fee (J+2*depth ε D T) N / (ε/8)) 0

@[fun_prop] lemma repetitions_budgeted :
    Budgeted fun x : ℝ × ℝ × ℝ =>
      repetitions x.1 x.2.1 x.2.2 := by
  unfold repetitions
  fun_prop (disch := positivity)

@[fun_prop] lemma depth_budgeted :
    Budgeted fun x : ℝ × ℝ × ℝ =>
      depth x.1 x.2.1 x.2.2 := by
  unfold depth
  fun_prop (disch := positivity)

@[fun_prop] lemma start_budgeted :
    Budgeted fun x : ℝ × ℝ × ℝ × ℝ × ℕ =>
      start x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  unfold start Fee
  fun_prop (disch := positivity)

private lemma many {D ε : ℝ} (he : 0 < ε/16) (T : ℝ) (ht : 0 ≤ T) :
    let n := repetitions ε D T
    ∀ w s : ℝ, 0 ≤ s → w ≤ D*s^2 → T * √w / √(n+1:ℝ) ≤ ε/16*s := by
  intro n
  have hn : (T * √D / (ε/16))^2 ≤ n := Nat.le_ceil _
  have q : T * √D ≤ ε/16*√(n+1:ℝ) :=
    (div_le_iff₀' he).mp (Real.le_sqrt_of_sq_le (by linarith))
  refine fun w s hs hw => (div_le_iff₀ (by positivity)).mpr ?_
  refine (mul_le_mul_of_nonneg_left (budget hs hw) ht).trans ?_
  rw [← mul_assoc, mul_right_comm (ε/16) s]
  exact mul_le_mul_of_nonneg_right q hs

theorem available [Arena.Facts] {ε : ℝ} (he : 0 < ε) (D : ℝ) (T : ℝ≥0) :
    let m := repetitions ε D T
    ∃ (a : ℝ≥0) (t : I), a.val = depth ε D T ∧ T ≤ a ∧
    ∀ J : ℝ, a ≤ J →
    ∀ N : ℕ,
    let r := start ε D T J N
    let δ := ε/24
    ∀ [Digit] (A : Arena) (G : Glow A)
    {X Q K Y R : Type}
    [Alphabet X] [Alphabet Q] [Alphabet K] [Alphabet Y] [Alphabet R]
    [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K] [AddCommGroup Y] [AddCommGroup R]
    {e e' : X ≃ Q × K} {d d' : K ≃ Y × R} (he : GoodChart e) (hd : GoodChart d),
    BoundedCarries he N e' → BoundedCarries hd N d' →
    ∀ {x : A X}, Caps 0 T x →
    ∀ {s : ℝ}, r ≤ s → width X ≤ D * s^2 → displacement id x x ≤ δ*s →
    dist
      (G.process e' d' t a T J m (G.record (A.shift x J)))
      (G.record (A.shift (gradeQ d (gradeK e x)) J) ⊠ G.tile (Tray.slots (Q × R) m) J)
      ≤ ε*s := by
  intro m
  let K := (T:ℝ)*√D+ε
  have Kp : 0 < K := by unfold K; positivity
  have eK : ε ≤ K := le_add_of_nonneg_left (by positivity)
  let t : I := ⟨ε/32/K, by positivity,
    (div_le_iff₀ Kp).mpr (by linarith)⟩
  have tp : 0 < (t:ℝ) := by dsimp [t]; positivity
  have lim : (t:ℝ) * ((T:ℝ)*√D) ≤ ε/32 := by
    refine (mul_le_mul_of_nonneg_left (show (T:ℝ)*√D ≤ K from le_add_of_nonneg_right he.le)
      tp.le).trans ?_
    exact (div_mul_cancel₀ _ Kp.ne').le
  let a : ℝ≥0 := ⟨(T:ℝ)/t, by positivity⟩
  have eq : (t:ℝ)*(a:ℝ) = T := mul_div_cancel₀ _ tp.ne'
  have hm := many (D := D) (show 0 < ε/16 by positivity) T T.2
  refine ⟨a,t,rfl, NNReal.coe_le_coe.mp ?_, ?_⟩
  · rw [← eq]
    exact mul_le_of_le_one_left a.2 t.property.2
  intro J ja N
  dsimp only
  have hr (s : ℝ) (hs : Fee (J+2*a) N / (ε/8) ≤ s) : Fee (J+2*a) N ≤ ε/8*s :=
    (div_le_iff₀' (by positivity)).mp hs
  intro dg A G X Q Z Y R _ _ _ _ _ _ _ _ _ _ e₁ e₂ d₁ d₂ g i h j x hx s hs hw hd
  obtain ⟨sr,sp⟩ := max_le_iff.mp hs
  rw [(same i (hx.gradeK g) j).1, (same g hx h).2]
  obtain ⟨g',_⟩ := h.1
  obtain ⟨i',_⟩ := j.1
  refine (G.process_error eq ja g' hx i' m).trans ?_
  open scoped Alphabet in
    have ce := (carryCost_le h.2 (show 0 ≤ J+2*a by linarith [NNReal.coe_nonneg a])).trans (hr s sr)
  open scoped Alphabet in
    have cd := (carryCost_le j.2 (show 0 ≤ J+2*a by linarith [NNReal.coe_nonneg a])).trans (hr s sr)
  have dm : dist x (A.anchor X 0) / √(m+1:ℝ) ≤ ε/16*s :=
    (div_le_div_of_nonneg_right (cost hx) (Real.sqrt_nonneg _)).trans (hm _ _ sp hw)
  have td : (t:ℝ) * dist x (A.anchor X 0) ≤ ε/32*s := by
    refine (mul_le_mul_of_nonneg_left
      ((cost hx).trans (mul_le_mul_of_nonneg_left (budget sp hw) T.2)) tp.le).trans ?_
    rw [← mul_assoc (T:ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right lim sp
  rw [mul_div_assoc 2, mul_assoc 4]
  linarith only [td,hd,ce,cd,dm]

end ResidueBound
end OAI.AlgebraicGeometry.ZilberPink.Lengths
