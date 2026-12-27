module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Tiles

/-!
# Triangular bound via Pascal histograms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open Pulse Mat
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {P Q R P' Q' : Slot} {A B C D : Shape J}
  {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}

open Tile Strip
namespace Score

private def mass (f : ℤ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i

private theorem mass_next {n : ℕ} {a b : ℝ} {f g : ℤ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ i, 0 ≤ f i) (h : (a+b)^n ≤ mass f n)
    (e : ∀ k, g k = f (k-1)*a + f k*b) :
    (a+b)^(n+1) ≤ mass g (n+1) := by
  rw [pow_succ]
  apply (mul_le_mul_of_nonneg_right h (add_pos ha hb).le).trans
  simp only [mass,e,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ ha.le) (mul_le_mul_of_nonneg_right ?_ hb.le)
  · conv_rhs => rw [Finset.sum_range_succ']
    simp [hf]
  · conv_rhs => rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hf _)

variable (q : Score r I)
  {x : Sheet r I P} {y z : Tile x}

/-- Each same-count tile is read out separately from the n-fold sheet.
Between a row of strictly higher count and column of lower count is zero. -/
private theorem hist (h : gap y z) (hy : 0 < q y.read) (hz : 0 < q z.read) (n : ℕ) :
    ∃ (Q : Slot) (w : Sheet r I Q) (t : ℤ → Tile w),
      w.cl = x.cl ^ n ∧ (∀ i j, j < i → gap (t i) (t j)) ∧
      (∀ k, Mark y.read z.read (t k).read n k) ∧
      (q y.read + q z.read)^n ≤ mass (fun k => q (t k).read) n := by
  induction n with
  | zero =>
    refine ⟨0,1,(fun k => if k=0 then all 1 else empty 1),by simp,?_,?_,?_⟩
    · intro i j l; dsimp only; split_ifs <;> first | apply empty_gap | apply gap_empty | omega
    · intro k; dsimp only
      split
      · subst k; rw [read_all,Sheet.cl_one]; exact Mark.unit
      · exact Mark.blank rfl (blank_empty _) (by simp)
    · simp [mass,read_all]
  | succ n ih =>
    obtain ⟨Q,w,t,e,g,m,b⟩ := ih
    let t' k := ((t (k-1)).join y).pair ((t k).join z)
    have p (k) : Stair ((t (k-1)).read*y.read) ((t k).read*z.read) (t' k).read := by
      rw [← read_join,← read_join]
      exact stair (join_gap (.inr h)) (join_gap (.inl (g _ _ (by omega))))
    have mk (k) := (m (k-1)).left.pair (m k).right (p k) q hy hz
    refine ⟨_,_,t',by rw [Sheet.cl_join,pow_succ,e],?_,fun k => (mk k).1,
      mass_next hy hz (fun _ => q.nn _) b (fun k => by rw [(mk k).2,q.mul,q.mul])⟩
    intro i j l
    exact pair_gap (join_gap (.inl (g _ _ (by omega)))) (join_gap (.inr h))
      (join_gap (.inl (g _ _ (by omega)))) (join_gap (.inl (g _ _ l)))

private theorem roots {a b : ℝ} (hb : 0 ≤ b) (h : ∀ n : ℕ, a^n ≤ (n+1:ℝ)*b^n) :
    a ≤ b := by
  by_contra! l
  have ha := hb.trans_lt l
  have k (i) := tendsto_pow_const_mul_const_pow_of_lt_one i (div_nonneg hb ha.le)
    ((div_lt_one ha).mpr l)
  have : (1:ℝ) ≤ 0+0 := by
    apply ge_of_tendsto' ((k 1).add (k 0))
    intro n
    rw [← add_mul,pow_one,pow_zero,div_pow,← mul_div_assoc]
    exact (one_le_div (pow_pos ha _)).mpr (h n)
  norm_num at this

/-- Triangular estimate, with the rectangular blocks extracted by local
old maps; in particular applies to ordinary 2×2 block triangular arrays. -/
theorem triangle (h : gap y z) :
    q y.read + q z.read ≤ q x.cl := by
  rcases (q.nn y.read).eq_or_lt with e|hy
  · rw [← e,zero_add]; exact q.mono z.le
  rcases (q.nn z.read).eq_or_lt with e|hz
  · rw [← e,add_zero]; exact q.mono y.le
  refine roots (q.nn _) (fun n => ?_)
  obtain ⟨Q,w,t,e,-,-,b⟩ := q.hist h hy hz n
  rw [← q.pow,← e]
  apply b.trans
  simpa [mass] using Finset.sum_le_sum (s:=Finset.range (n+1))
    (fun i _ => q.mono (t i).le)

theorem stair_eq {a b c} (h : Stair a b c) : q c = q a + q b := by
  apply le_antisymm (q.add h)
  obtain ⟨x,z⟩ := h
  let t : Tile (x.pair z) := ⟨_,_,_,_,x.F.free_fst _,x.G.free_inl _⟩
  let u : Tile (x.pair z) := ⟨_,_,_,_,x.F.free_snd _,x.G.free_inr _⟩
  have tx : t.read = x.cl :=
    Sheet.align _ _ (.refl _) (.refl _) x.F.free_one x.G.free_one
      (by simp) (by simp) (by simp [t])
  have uz : u.read = z.cl :=
    Sheet.align _ _ (.refl _) (.refl _) z.F.free_one z.G.free_one
      (by simp) (by simp) (by simp [u])
  rw [← tx, ← uz]; exact q.triangle (by simp [gap,t,u])

end Score

theorem score {g p : Strip r I} {c} (h : (supply r I).Generates g p c) :
    ∃ q : Score r I, q g ≤ 1 ∧ c ≤ q p := by
  obtain ⟨q,k,m,b⟩ := h.build
  exact ⟨⟨q,k.mono,k.nonneg,k.add,m,k.price⟩,b⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard
