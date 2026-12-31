module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Scene
public import Mathlib.Data.Finsupp.Antidiagonal

/-! Degree, freshness and monomial faces. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

variable {S : Scene ι A R} {i : R} {f g f' g' : Signal A R} {k : Mono R}

theorem convolution (f g : Signal A R) (k : Mono R) :
    (f*g).coeff k = ∑ p ∈ Finset.antidiagonal k, f.coeff p.1 * g.coeff p.2 :=
  AddMonoidAlgebra.coeff_mul_antidiag _ _ _ _ Finset.mem_antidiagonal

theorem factor (h : (f*g).coeff k ≠ 0) :
    ∃ m l, m+l = k ∧ f.coeff m ≠ 0 ∧ g.coeff l ≠ 0 := by
  rw [convolution] at h
  obtain ⟨p,hp,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨_,_,Finset.mem_antidiagonal.mp hp,left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩

theorem high_degree (hf : f.coeff 0 = 0) {n : ℕ} (h : (f ^ n).coeff k ≠ 0) : n ≤ Finsupp.degree k := by
  induction n generalizing k with
  | zero => exact zero_le
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨m,l,rfl,a,b⟩ := factor h
    rw [map_add]
    exact Nat.add_le_add (ih a) (Nat.pos_of_ne_zero fun e =>
      b (by rw [(Finsupp.degree_eq_zero_iff _).mp e, hf]))

theorem central_X (i : R) (f : Signal A R) : Commute (X i) f :=
  AddMonoidAlgebra.single_commute (add_comm _) Commute.one_left f

theorem pow_X (i : R) (n : ℕ) :
    (X i : Signal A R) ^ n = AddMonoidAlgebra.single (Finsupp.single i n) 1 := by
  rw [X, AddMonoidAlgebra.single_pow,one_pow]
  congr 1
  ext j
  by_cases h : i = j <;> simp [h]

theorem support_X (h : (X i : Signal A R).coeff k ≠ 0) : k = Finsupp.single i 1 := by
  by_contra ne
  exact h (by simp [X, Ne.symm ne])

theorem positive_X (i : R) : (X i : Signal A R).coeff 0 = 0 := by
  by_contra ne
  simpa using (support_X ne).symm

/-- Does not use row `i`. -/
def Avoid (i : R) (f : Signal A R) := ∀ k : Mono R, f.coeff k ≠ 0 → k i = 0

theorem fresh_iff : Fresh S i ↔ ∀ t ∈ S, Avoid i t.1 := by
  simp [Fresh,Avoid]

theorem Avoid.X_of_ne {j : R} (ne : i ≠ j) : Avoid i (X j : Signal A R) :=
  fun _ h => by rw [support_X h]; simp [ne]

theorem Avoid.mul (h : Avoid i f) (l : Avoid i g) : Avoid i (f*g) := by
  intro k ne
  obtain ⟨m,s,rfl,a,b⟩ := factor ne
  rw [Finsupp.add_apply,h m a,l s b,add_zero]

theorem Avoid.one : Avoid i (1 : Signal A R) := by
  intro k ne
  rcases eq_or_ne k 0 with rfl|h
  · rfl
  · simp [AddMonoidAlgebra.one_def,Ne.symm h] at ne

theorem Reads.avoid {b} (h : Reads b f) (hb : InScene S b) (hi : Fresh S i) : Avoid i f := by
  obtain ⟨l,rfl,rfl⟩ := h
  induction l with
  | nil => exact .one
  | cons t l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (fresh_iff.mp hi t (hb t (by simp))).mul (ih fun a ha =>
      hb a (List.mem_cons_of_mem _ ha))

theorem Avoid.shift (h : Avoid i f) (n m : ℕ) (hk : k i = 0) :
    (f * X i ^ n).coeff (k + Finsupp.single i m) = if m = n then f.coeff k else 0 := by
  rw [pow_X]
  split
  · subst m; simp
  · rename_i ne
    by_contra ex
    obtain ⟨a,b,eq,ha,hb⟩ := factor ex
    have : Finsupp.single i n = b :=
      by_contra fun hh => hb (by simp [hh])
    subst b
    exact ne (by simpa [hk,h a ha] using congrArg (fun l : Mono R => l i) eq.symm)

theorem Market.Chart.avoid [Algebra ℚ A] {w : Market ι A Ω} {F : Table Ω I} {u}
    (h : w.Chart S F u) (hi : Fresh S i) (j) : Avoid i (u j) := by
  obtain ⟨_,h,-⟩ := h
  exact (h.reads j).avoid (h.mem j) hi

/-- Upper y-degree and leading part at it. -/
structure Crest (i : R) (s d : ℝ) (f g : Signal A R) : Prop where
  bound (k : Mono R) : f.coeff k ≠ 0 → s * k i ≤ d
  part (k : Mono R) : g.coeff k = if s * k i = d then f.coeff k else 0

namespace Crest

variable {s d e : ℝ}

theorem mul (h : Crest i s d f g) (l : Crest i s e f' g') :
    Crest i s (d+e) (f*f') (g*g') where
  bound k ne := by
    obtain ⟨a,b,rfl,ha,hb⟩ := factor ne
    rw [Finsupp.add_apply,Nat.cast_add,mul_add]
    exact add_le_add (h.bound _ ha) (l.bound _ hb)
  part k := by
    rw [convolution,convolution]
    split
    · rename_i eq
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [h.part,l.part]
      rcases eq_or_ne (f.coeff p.1) 0 with hz|ne
      · simp [hz]
      rcases eq_or_ne (f'.coeff p.2) 0 with hz|ne'
      · simp [hz]
      rw [← Finset.mem_antidiagonal.mp hp,Finsupp.add_apply,Nat.cast_add,mul_add] at eq
      rw [ite_eq_left,ite_eq_left] <;> linarith [h.bound _ ne,l.bound _ ne']
    · rename_i ne
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [h.part,l.part]
      split
      · rename_i eq
        rw [ite_eq_right,mul_zero]
        intro eq'
        rw [← Finset.mem_antidiagonal.mp hp,Finsupp.add_apply,Nat.cast_add,mul_add,eq,eq'] at ne
        exact ne rfl
      · rw [zero_mul]

theorem self (h : ∀ k : Mono R, f.coeff k ≠ 0 → s * k i = d) : Crest i s d f f where
  bound k ne := (h k ne).le
  part k := by split; rfl; exact not_ne_iff.mp (mt (h k) ‹_›)

theorem avoid (h : Avoid i f) : Crest i s 0 f f :=
  self fun k ne => by rw [h k ne]; simp

theorem var : Crest i s s (X i : Signal A R) (X i) :=
  self fun k ne => by rw [support_X ne]; simp

theorem pow (h : Crest i s d f g) (n : ℕ) : Crest i s (d*n) (f^n) (g^n) := by
  induction n with
  | zero => simpa using (avoid (s := s) (i := i) (A := A) .one)
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

theorem raise (h : Crest i s d f g) (lt : d < e) : Crest i s e f 0 where
  bound k ne := (h.bound k ne).trans lt.le
  part k := by
    simp only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    split
    · rename_i eq
      exact (not_ne_iff.mp fun ne => (lt_of_le_of_lt (h.bound k ne) lt).ne eq).symm
    · rfl

theorem sub (h : Crest i s d f g) (l : Crest i s d f' g') :
    Crest i s d (f-f') (g-g') where
  bound k ne := by
    by_contra gt
    exact ne (by simp [not_ne_iff.mp (mt (h.bound k) gt),not_ne_iff.mp (mt (l.bound k) gt)])
  part k := by simp [h.part,l.part]; split <;> simp

theorem low (h : Avoid i f) : Crest i (-1) 0 (f - X i) f := by
  simpa using (avoid h).sub ((var (s := -1)).raise (by norm_num))

theorem high (h : Avoid i f) : Crest i 1 1 (f - X i) (-X i) := by
  simpa using (((avoid (s := 1) h).raise zero_lt_one).sub var)

end Crest

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
