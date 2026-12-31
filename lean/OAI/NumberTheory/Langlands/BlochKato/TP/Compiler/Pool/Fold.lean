module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool.Entry

import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool.Sheet

/-!
# Collections by anchor

The preparation for folding: collect all terms of a bilinear equation
into the same sheet. This works because each pair of anchors extends
along at most two fixed axes.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool
open Stock Spec

variable {ι R A T : Type} [CommRing R] [Ring A] {δ : ℝ}
variable (g : Speed) (S : Site ι R A g.N) (C : ℕ) (D : ℝ)
  (i j : ι) (P : Pool R → Prop)

/-- Terms coalesce by anchor in an array. Every pool meeting P has
an expression at each entry of the array; their reconstruction will
be the global formula. -/
private def Weave (v : ℤ → R) (F : ∀ p : Pool R, p.Code ι) : Prop :=
  ∃ w : ℤ → ℤ → R,
    (∀ m n, S.shift (w m n) (post g.N (rowVec i j m n) + pad (2*D/g.N))) ∧
    (∀ m, ∑ n ∈ band (C*g.N), w m n = v m) ∧
    ∀ p, P p → ∃ f : ℤ → ℤ → p.Code ι,
      (∀ m n, p.Fine g.N (f m n) 0 2 1) ∧
      (∀ m n, p.Reads S (f m n) (raw S (rowVec i j m n) (w m n))) ∧
      ∑ m ∈ band (C*g.N), ∑ n ∈ band (C*g.N), p.zp (rowVec i j m n) * f m n = F p

private lemma weave_zero : Weave g S C D i j P (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ _ => 0, fun _ _ => S.laws.zero _,by simp,fun p _ =>
    ⟨fun _ _ => 0, fun _ _ => p.fine_zero _ _ _ _, ?_, by simp⟩⟩
  intro m n
  simpa [raw] using p.reads_zero S

variable {g S C D i j P}

private lemma Weave.add {v v' : ℤ → R} {F F' : ∀ p : Pool R, p.Code ι}
    (h : Weave g S C D i j P v F) (k : Weave g S C D i j P v' F') :
    Weave g S C D i j P (fun m => v m + v' m) (fun p => F p + F' p) := by
  obtain ⟨w,s,b,h⟩ := h
  obtain ⟨w',s',b',k⟩ := k
  refine ⟨fun m n => w m n + w' m n, fun m n => S.laws.add (s m n) (s' m n), ?_,?_⟩
  · simp only [Finset.sum_add_distrib,b,b',implies_true]
  intro p hp
  obtain ⟨f,hf,r,e⟩ := h p hp
  obtain ⟨f',hf',r',e'⟩ := k p hp
  refine ⟨fun m n => f m n + f' m n, fun m n => (hf m n).add (hf' m n), ?_,?_⟩
  · intro m n
    simpa only [raw,mul_add] using (r m n).add (r' m n)
  · simp only [mul_add,Finset.sum_add_distrib,e,e']

private lemma weave_sum {J : Type} {I : Finset J} {v : ℤ → J → R}
    {F : ∀ p : Pool R, J → p.Code ι}
    (h : ∀ t ∈ I, Weave g S C D i j P (fun m => v m t) (fun p => F p t)) :
    Weave g S C D i j P (fun m => ∑ t ∈ I, v m t) (fun p => ∑ t ∈ I, F p t) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact weave_zero ..
  | insert t I ht ih =>
    rw [Finset.forall_mem_insert] at h
    simp_rw [Finset.sum_insert ht]
    exact h.1.add (ih h.2)

private lemma weave_single {x : R} {m₀ n₀ : ℤ} {F : ∀ p : Pool R, p.Code ι}
    (hm : m₀ ∈ band (C*g.N)) (hn : n₀ ∈ band (C*g.N))
    (hs : S.shift x (post g.N (rowVec i j m₀ n₀) + pad (2*D/g.N)))
    (h : ∀ p, P p → ∃ f : p.Code ι,
      p.Fine g.N f 0 2 1 ∧ p.Reads S f (raw S (rowVec i j m₀ n₀) x) ∧
      p.zp (rowVec i j m₀ n₀) * f = F p) :
    Weave g S C D i j P (fun m => if m₀=m then x else 0) F := by
  refine ⟨fun m n => if m₀=m ∧ n₀=n then x else 0, ?_,?_,?_⟩
  · intro m n
    dsimp only
    split
    · rename_i he; rwa [← he.1, ← he.2]
    · exact S.laws.zero _
  · intro m
    by_cases he : m₀=m <;> simp [he,hn]
  intro p hp
  obtain ⟨f,hf,r,e⟩ := h p hp
  refine ⟨fun m n => if m₀=m ∧ n₀=n then f else 0, ?_,?_,?_⟩
  · intro m n
    dsimp only
    split
    · exact hf
    · exact p.fine_zero _ _ _ _
  · intro m n
    dsimp only
    split
    · rename_i he; rwa [← he.1, ← he.2]
    · simpa [raw] using p.reads_zero S
  · simp [mul_ite, ite_and, Finset.sum_ite_irrel,hm,hn,e]

private lemma weave_pair {a b : Stencil ι R}
    (ha : a.On i) (hb : b.OnPair i j)
    (ta : Trim g S C D a) (tb : Trim g S C D b)
    (picks : ∀ p, P p → p.Has S a ∧ p.Has S b) :
    Weave g S C D i j P (fun m => a.total * b.slice j m)
      (fun p => p.direct S a * p.direct S b) := by
  simp only [direct,Stencil.total,Stencil.slice,Finsupp.sum,
    Finset.sum_mul]
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  refine weave_sum (fun z hz => weave_sum (fun y hy => ?_))
  have za := ha z (Finsupp.mem_support_iff.mp hz)
  have yb := hb y (Finsupp.mem_support_iff.mp hy)
  have row : rowVec i j (y j) (z i + y i) = z+y := by
    funext k
    rw [rowVec,Pi.add_apply]
    split
    · rename_i e; rw [e]
    rename_i h
    rw [za k h,zero_add]
    split
    · rename_i e; rw [e]
    · exact (yb k h (by assumption)).symm
  refine weave_single (n₀ := z i + y i) ?_ ?_ ?_ ?_
  · rw [mem_band]
    exact_mod_cast tb.bound y hy j
  · rw [mem_band]
    have h := (abs_add_le (z i:ℝ) (y i:ℝ)).trans
      ((add_le_add (ta.half z hz i) (tb.half y hy i)).trans_eq (add_halves _))
    exact_mod_cast h
  · rw [row,post_add,two_mul,add_div,pad_add,add_add_add_comm]
    exact S.laws.mul (ta.piece _) (tb.piece _)
  · intro p hp
    obtain ⟨pa,pb⟩ := picks p hp
    rw [row,p.zp_add]
    refine ⟨p.symbol (raw S z (a z)) * p.symbol (raw S y (b y)), ?_,?_,?_⟩
    · simpa only [add_zero,one_add_one_eq_two] using
        (p.fine_driver g.N (pa.thin ha.thin z hz)).mul (p.fine_symbol _ _)
    · rw [← raw_mul]
      exact (p.reads_symbol S (pa.actor z hz)).mul (p.reads_symbol S (pb.actor y hy))
    · rw [mul_assoc, (p.zp_comm y _).left_comm, ← mul_assoc]

private lemma weave_list {s : T → Stencil ι R} (l : List (T × T))
    (hl : ∀ z ∈ l, (s z.1).On i ∧ (s z.2).OnPair i j ∧
      Trim g S C D (s z.1) ∧ Trim g S C D (s z.2) ∧
      ∀ p, P p → p.Has S (s z.1) ∧ p.Has S (s z.2)) :
    Weave g S C D i j P
      (fun m => (l.map (fun z => (s z.1).total * (s z.2).slice j m)).sum)
      (fun p => (l.map (fun z => p.direct S (s z.1) * p.direct S (s z.2))).sum) := by
  induction l with
  | nil => exact weave_zero ..
  | cons z l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨⟨ha,hb,ta,tb,pick⟩,hl⟩ := hl
    simp only [List.map_cons,List.sum_cons]
    exact (weave_pair ha hb ta tb pick).add (ih hl)

public lemma can_fold (guard : Guard g C D δ) {s : T → Stencil ι R} {l : List (T × T)}
    (hd : ∀ z ∈ l, (s z.1).On i)
    (hx : ∀ z ∈ l, (s z.2).OnPair i j)
    (eqn : ∀ m, (l.map (fun z => (s z.1).total * (s z.2).slice j m)).sum = 0)
    (trim : ∀ t ∈ (Word.bilinear l).vars, Trim g S C D (s t)) :
    Can (Tiny g S) (chips g C) (fun p =>
      (∀ t ∈ (Word.bilinear l).vars, p.Has S (s t)) →
      ∀ (u : T → R) (F : T → p.Code ι),
      (∀ t ∈ (Word.bilinear l).vars, F t = p.direct S (s t)) →
      (Word.bilinear l).eval F ∈ (p.script S u F).certifiable C g.N) := by
  let P (p : Pool R) := ∀ t ∈ (Word.bilinear l).vars, p.Has S (s t)
  obtain ⟨w,hs,b,h⟩ := weave_list (g := g) (S := S) (C := C) (D := D)
    (i := i) (j := j) (P := P) (s := s) l (by
      intro z hz
      have a := Word.mem_vars_bilinear.mpr ⟨z,hz,.inl rfl⟩
      have b := Word.mem_vars_bilinear.mpr ⟨z,hz,.inr rfl⟩
      exact ⟨hd z hz,hx z hz,trim _ a,trim _ b,fun p hp => ⟨hp _ a,hp _ b⟩⟩)
  let sheet : Sheet g S C D i j := ⟨w,hs,fun m => (b m).trans (eqn m)⟩
  refine (sheet.stock guard).imp ?_
  intro p stocked hp u F dir
  obtain ⟨f,hf,hr,e⟩ := h p hp
  dsimp only at e
  rw [Word.via_eq _ (g := fun t => p.direct S (s t)) dir,
    Word.eval_bilinear, ← e]
  exact stocked.cert guard f hf hr

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool
