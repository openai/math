module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FloorBox
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ticks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rounding.StackDefault

/-!
# Numerical division and the corresponding splice gates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Selection _root_.Filter Drawer Spool

lemma Tick.one : Tick 1 := ⟨0, 0, by simp⟩

lemma Tick.many_iff (a : PosReal) (k : ℕ) : Tick (many a k) ↔ Tick a := by
  unfold Tick
  rw [many_val]
  constructor
  · rintro ⟨m,n,e⟩
    refine ⟨m*k+m+k, n, ?_⟩
    rw [← e]
    push_cast; ring
  · rintro ⟨m,n,e⟩
    refine ⟨m,k*n+k+n,?_⟩
    rw [mul_left_comm,e]
    push_cast; ring

/-- Any physical rate, expressed as a tick at a representative physical rate. -/
lemma Tick.representative (w : PosReal) :
    ∃ t : PosReal, Tick t ∧ w.val = t.val * Rounding.rep w := by
  have p := Rounding.rep_pos w.2
  obtain ⟨m,n,hm,hn,e⟩ := Rounding.relation w
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.cast_succ,Nat.cast_succ] at e
  refine ⟨⟨_,div_pos w.2 p⟩, ⟨m,n,?_⟩, (div_mul_cancel₀ _ p.ne').symm⟩
  dsimp
  rw [← mul_div_assoc,e,mul_div_cancel_right₀ _ p.ne']

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

lemma repeat_many (h : CoherentCounts repetitions) (a : PosReal) (k : ℕ) :
    ∀ᶠ s in haze.f, repetitions (many a k) s = (k+1) * repetitions a s := by
  rw [many_val,← Nat.cast_succ]
  exact h a a.2 _ (Nat.succ_pos _)

def paste (a b c : PosReal)
    (ok : ∀ᶠ s in haze.f, repetitions a s + repetitions b s = repetitions c s) :
    Splice (spool a) (spool b) (spool c) :=
  ⟨_, ok, fun s hs =>
    ((spoolIndex a.2.le s).sumCongr (spoolIndex b.2.le s)).trans <|
      finSumFinEquiv.trans <| (finCongr hs).trans (spoolIndex c.2.le s).symm⟩

def divideRaw (h : CoherentCounts repetitions) (a : PosReal) (k : ℕ) :
    Splice (spool a) (spool (many a k)) (spool (many a (k+1))) :=
  paste a _ _ (by
    filter_upwards [repeat_many h a k, repeat_many h a (k+1)] with _ u v
    rw [u,v]
    ring)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
