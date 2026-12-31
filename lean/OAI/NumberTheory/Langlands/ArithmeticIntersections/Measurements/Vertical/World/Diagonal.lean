module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Fork

/-!
Turning two-price splits into rays.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Oscillator Literal _root_.MeasureTheory Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {w v : World D}
variable {x y : Raw p Ls} {l u d : ℝ}

variable [CoreLaw D.rawData] {a : Apt N} {g h : Price}

lemma shorter {t α β : ℝ}
    (hx : w.Live t x) (hg : w.Secured a x g) (hb : w.Secured a x (g + β • h))
    (ha : 0 ≤ α) (hle : α ≤ β) :
    w.Secured a x (g + α • h) := by
  obtain ⟨r,s,hr,hs,he,rfl⟩ : α ∈ segment ℝ 0 β := by
    rw [segment_eq_Icc (ha.trans hle)]
    exact ⟨ha,hle⟩
  simp only [mul_zero,zero_add,smul_eq_mul]
  have hj := BaseLaw.convex_secured (show D.rawData.Live w t x from hx) a hg hb hr hs he
  simp only [Set.mem_ofPred, smul_add, ← add_assoc, ← add_smul, he, one_smul, smul_smul] at hj
  exact hj

private lemma ray {t} (hx : w.Live t x)
    (k : ∀ n : ℕ, w.Secured a x (g + (n:ℝ) • h)) :
    w.Ray a x h := by
  refine ⟨g,fun r hr => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt r
  exact shorter hx (by simpa using k 0) (k n) hr hn.le

variable [Process] [Helpers] [Nontrivial N]

omit [Nontrivial N] in
private lemma diag_seg (v : ℕ → World D) (z : ℕ → Raw p Ls)
    (rails : ∀ n, (v n).Rails (z n) l u d)
    (k : ∀ n, (v n).Secured a (z n) (vert 0 d + ((n:ℝ)+1) • h)) :
    ∀ᶠ m in D.diagonal, ∀ i : ℕ,
      (diag m v).Secured a (splice m z) (vert 0 d + (i:ℝ) • h) := by
  refine eventually_countable_forall.mpr fun i => diag_read ?_
  filter_upwards [eventually_ge_atTop i] with n hn
  exact shorter ((rails n).live 0) ((rails n).baseline a) (k n)
    (Nat.cast_nonneg _) ((Nat.cast_le.mpr hn).trans (lt_add_one _).le)

variable [PlusLaw D] [Pad.Law] [GateAPI] [StripAPI] [Bose.NuAPI] [IncrementAPI]

private lemma split (hx : w.Rails x l u d)
    (hl : l < 0) (hu : 0 < u) (a : Apt N) (hh : 0 < h.2) :
    ∃ v, w.Cost v 0 ∧ w.Prints v ∧ ∃ y, v.Compact y ∧ v.Ray a y h ∧ v.Ray a (x-y) (-h) := by
  obtain ⟨r,-,hr,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have prog (n : ℕ) :
      ∃ v, w.Cost v (r n) ∧ w.Prints v ∧ ∃ y, v.Fork a x l u d (((n:ℝ)+1) • h) y :=
    CanFork.any hl hu (mul_pos (by positivity) hh) (hr n) w x hx
  choose v hc hp y k using prog
  have hd := diag_cost_of_gt (a := 0)
    (fun b hb => (ht.eventually_le_const hb).mono fun n => (hc n).mono)
  have dl := diag_left (.of_forall fun n => (k n).rails.left)
    (.of_forall fun n => (k n).sight.mono (Set.subset_univ _))
  have dr := diag_right (.of_forall fun n => (k n).rails.right)
    (.of_forall fun n => (k n).sight.mono (Set.subset_univ _))
  have p := diag_seg v y (fun n => (k n).rails) (fun n => (k n).first)
  have q := diag_seg (a := a) (h := -h) v (fun n => x-y n)
    (fun n => (hx.extend (hc n).le).sub (k n).rails)
    (fun n => by rw [smul_neg]; exact (k n).second)
  obtain ⟨m,c,mk,b,e,i,j⟩ := (hd.and ((diag_prints hp).and (dl.and (dr.and (p.and q))))).exists
  rw [diag_const] at c
  have R : (diag m v).Rails (splice m y) l u d := ⟨b,e⟩
  exact ⟨_,c,mk,_,R.compact,ray (R.live 0) i,ray (((hx.extend c.le).sub R).live 0) j⟩

lemma split_prints (hx : w.Compact x) (a : Apt N) (hh : 0 < h.2) :
    ∃ v, w.Cost v 0 ∧ w.Prints v ∧ ∃ y,
      v.Compact y ∧ v.Ray a y h ∧ v.Ray a (x-y) (-h) := by
  obtain ⟨d,l,u,k,b⟩ := hx.at_time 0
  exact split ⟨k.mono le_rfl (min_le_left l (-1)),b.mono le_rfl (le_max_left u 1)⟩
    ((min_le_right ..).trans_lt (by norm_num))
    (zero_lt_one.trans_le (le_max_right ..)) a hh

theorem splitLaw : SplitLaw D where
  split hx a _ _ hh := by
    obtain ⟨_,k,_,t⟩ := split_prints hx a hh
    exact ⟨_,k,t⟩

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
