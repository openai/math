module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Add

/-!
## Disk inequalities on ordinary sections

A disk law transfers lower bounds from source disks to a target,
at all scales and allowing overall vertical translation.
We exhibit disk laws from common nodes and outgoing fans.
We give also a finite lattice lemma for meshes of levels,
used later to transfer the laws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
open Real

variable {P : Pencil} {v : AbsPlace} {a : ℚ} {x y : P.Point} {l : ℝ}

/-- Degree constraint at scale K. -/
def Fits (P : Pencil) (n : ℕ) (K : ℝ) (a : ℚ) : Prop :=
  (n:ℝ) * P.deg ≤ K * a

/-- Transferable disk inequality on ordinary sections. -/
def DiskLaw (P : Pencil) (v : AbsPlace) (a : ℚ) {ι : Type*}
    (x : ι → P.Point) (l h : ι → ℝ) (y : P.Point) (m j : ℝ) :=
  ∀ {s : P.USec} {n K z}, Fits P n K a → 0 < K → P.At n s → s ≠ 0 →
    (∀ i, K * (h i + z) ≤ P.gauss v s (x i) (l i)) →
      K * (j+z) ≤ P.gauss v s y m

namespace DiskLaw

variable (g : P.Sound v)

private lemma le_cap {m : ℝ} :
    m ≤ P.cap v x y l ↔ m ≤ l ∧ P.chord v x y ≤ exp (-m) := by
  by_cases h : x = y <;> simp [Pencil.cap,Pencil.chord,h,(exp_pos _).le]

include g

private lemma move (h : P.chord v x y ≤ exp (-l)) (z : P.Point) :
    P.cap v x z l = P.cap v y z l := by
  apply eq_of_forall_le_iff
  intro m
  rw [le_cap,le_cap]
  apply and_congr_right
  intro le
  have hv := h.trans (exp_le_exp.mpr (neg_le_neg le))
  exact ⟨fun a => (g.metric.ultra ..).trans (max_le ((g.metric.chord_comm ..).trans_le hv) a),
    fun a => (g.metric.ultra ..).trans (max_le hv a)⟩

lemma common (h : P.chord v x y ≤ exp (-l)) (r) :
    DiskLaw P v a (fun _ : Unit => x) (fun _ => l) (fun _ => r) y l r := by
  intro s n K z _ _ _ _ hs
  specialize hs ()
  simpa [Pencil.gauss,move g h] using hs

/-! Outgoing fan: h forward, t backward, arbitrary coefficient b
weighting the back step with b t ≤ h. -/

variable {ι : Type*} [Fintype ι] {t h b : ℝ} (q : ι → P.Point)
  (hq : ∀ i, P.chord v x (q i) ≤ exp (-l))
  (apart : Pairwise fun i j => exp (-l) ≤ P.chord v (q i) (q j))
  (ht : 0 ≤ t) (hb : 0 ≤ b) (he : b*t ≤ h)

include hq apart ht hb he

private lemma fan_zero (z : P.Point) :
    ∑ i, (P.cap v (q i) z (l+h) - P.cap v x z l) +
      b * (P.cap v x z (l-t) - P.cap v x z l) ≤ h-b*t := by
  let d i := P.cap v (q i) z (l+h)
  have high (i) (hi : P.cap v x z l < d i) :
      l < d i ∧ P.chord v (q i) z < exp (-l) := by
    rw [move g (hq i)] at hi
    have nz := (le_cap.mp (show d i ≤ P.cap v (q i) z (l+h) from le_rfl)).2
    have lt : l < d i := lt_of_not_ge fun le => hi.not_ge (le_cap.mpr ⟨le,nz⟩)
    exact ⟨lt,nz.trans_lt (exp_lt_exp.mpr (neg_lt_neg lt))⟩
  by_cases hn : ∃ i, P.cap v x z l < d i
  swap
  · push Not at hn
    exact le_trans (add_nonpos
      (Finset.sum_nonpos fun i _ => sub_nonpos.mpr (hn i))
      (mul_nonpos_of_nonneg_of_nonpos hb
        (sub_nonpos.mpr (P.mono_cap v x z (sub_le_self _ ht)))))
      (sub_nonneg.mpr he)
  obtain ⟨i,hi⟩ := hn
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have base : l ≤ P.cap v x z l := by
      rw [move g (hq i)]
      exact le_cap.mpr ⟨le_rfl,(high i hi).2.le⟩
    apply le_trans (add_le_add
      (sub_le_sub (le_cap.mp le_rfl).1 base)
      (mul_le_mul_of_nonneg_left (sub_le_sub (le_cap.mp le_rfl).1 base) hb))
    linarith
  intro j _ ne
  rw [sub_eq_zero]
  apply le_antisymm
  · by_contra! gt
    exact (apart ne).not_gt <| (g.metric.ultra (q j) z _).trans_lt <| max_lt (high j gt).2
      ((g.metric.chord_comm ..).trans_lt (high i hi).2)
  rw [move g (hq j)]
  exact P.mono_cap _ _ _ (le_add_of_nonneg_right ((mul_nonneg hb ht).trans he))

private lemma fan_charge {s : P.USec} {n K} (hs : P.At n s) (hn : s ≠ 0)
    (hf : Fits P n K a) :
    ∑ i, (P.gauss v s (q i) (l+h) - P.gauss v s x l) +
      b * (P.gauss v s x (l-t) - P.gauss v s x l) ≤ K*a*(h-b*t) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr he))
  rw [← show (∑ z ∈ s.zeros.support, (s.zeros z : ℝ)) = n * (P.deg : ℝ) by
      exact_mod_cast hs.zeros_sum hn]
  simp only [Pencil.gauss,add_sub_add_left_eq_sub,Finsupp.sum, ← Finset.sum_sub_distrib,
    ← mul_sub]
  rw [Finset.sum_comm,Finset.mul_sum, ← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.mul_sum,mul_left_comm b, ← mul_add]
  exact mul_le_mul_of_nonneg_left (fan_zero g q hq apart ht hb he z) (Nat.cast_nonneg _)

lemma fan [Nonempty ι] (R : ℝ) (F : ι → ℝ) :
    DiskLaw P v a
      (fun i : Option ι => i.elim x q)
      (fun i => i.elim (l-t) (fun _ => l+h))
      (fun i => i.elim R F)
      x l ((b*R + ∑ i, F i - a*(h-b*t))/(Fintype.card ι + b)) := by
  intro s n K z hf _ hs hn hi
  have hc : (0:ℝ) < Fintype.card ι + b := by positivity
  have eq := div_mul_cancel₀ (b*R + ∑ i, F i - a*(h-b*t)) hc.ne'
  have target := fan_charge g q hq apart ht hb he hs hn hf
  rw [Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at target
  have su := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi (some i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at su
  apply (mul_le_mul_iff_left₀ hc).mp
  specialize hi none
  simp only [Option.elim] at hi su
  linarith [congrArg (K * ·) eq, mul_le_mul_of_nonneg_left hi hb]

end DiskLaw

/-!
## Finite meshes
-/

structure Stencil (a : ℚ) (l ε : ℝ) where
  length : 0 ≤ l
  slack : 0 < ε
  n : ℕ
  u : ℕ → ℚ
  mono : Monotone u
  first : u 0 = 0
  last : u n = a
  step (i) : l * ((u (i+1):ℝ) - u i) ≤ ε

namespace Stencil

variable {ε : ℝ}

lemma exists_stencil (ha : 0 < a) (hl : 0 ≤ l) (hε : 0 < ε) :
    Nonempty (Stencil a l ε) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (l*a/ε)
  have hn₀ : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn₀' : (0:ℚ) < n := by exact_mod_cast hn₀
  refine ⟨hl,hε,n, fun i => i * (a/n), ?_, by simp, mul_div_cancel₀ _ hn₀'.ne', ?_⟩
  · intro i j h; dsimp; gcongr
  intro i
  push_cast
  rw [add_mul, add_sub_cancel_left, one_mul, ← mul_div_assoc, div_le_iff₀ hn₀]
  linarith [(div_lt_iff₀ hε).mp hn]

variable (M : Stencil a l ε)

def nodes : Finset ℚ := (Finset.range (M.n+1)).image M.u

lemma mem (i) (hi : i ≤ M.n) : M.u i ∈ M.nodes :=
  Finset.mem_image_of_mem M.u (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

lemma range (x) (hx : x ∈ M.nodes) : 0 ≤ x ∧ x ≤ a := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨M.first.symm.trans_le (M.mono (Nat.zero_le i)),
    (M.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans M.last.le⟩

variable {L : Type*} [CompleteLattice L] [Score.HasGap L]
variable (r j : Score L)

private lemma telescope (lo : j.level 0 = ⊤) (hi : j.level a = ⊥) (h) :
    M.nodes.inf (fun u => r.level (h-l*u) ⊔ j.level u) ≤
      M.nodes.sup (fun u => r.level (h-ε-l*u) ⊓ j.level u) := by
  obtain ⟨_,_,_⟩ := Score.gap L
  set d : L := Finset.inf ..
  set y : L := Finset.sup ..
  have climb (k : ℕ) (hk : k ≤ M.n) :
      d ≤ j.level (M.u k) ⊔ y ⊓ r.level (h-l*M.u k) := by
    induction k with
    | zero => simp [M.first,lo]
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have le : (M.u k:ℝ) ≤ M.u (k+1) := Rat.cast_le.mpr (M.mono (by omega))
      refine (le_inf ?_ (ih hk')).trans (Score.staircase_step _ _ _ _ _
        (j.antitone le) (r.antitone (sub_le_sub_left
          (mul_le_mul_of_nonneg_left le M.length) h)) ?_)
      · rw [sup_comm]
        exact Finset.inf_le (M.mem _ hk)
      · rw [inf_comm]
        refine le_trans ?_ (Finset.le_sup (M.mem k hk'))
        exact inf_le_inf (r.antitone (by linarith [M.step k])) le_rfl
  apply (climb M.n le_rfl).trans
  rw [M.last,hi,bot_sup_eq]
  exact inf_le_left

/-- Finite probing suffices with slack. -/
lemma dual (lo : j.level 0 = ⊤) (hi : j.level a = ⊥) (h) :
    M.nodes.inf (fun u => r.level (h-l*u) ⊔ j.level u) ≤
      (r + j.scale l).level (h-ε) := by
  refine (M.telescope r j lo hi h).trans (Finset.sup_le fun u _ => ?_)
  rcases M.length.eq_or_lt with e|hl

  · subst l
    simp
  refine le_trans ?_ (Score.inf_le_level_add (sub_add_cancel (h-ε) (l*u)).ge)
  rw [Score.level_scale _ hl,mul_div_cancel_left₀ _ hl.ne']

/-- Extraction from any level by the dual formula (no slack). -/
lemma extract (hl : 0 ≤ l) (h u : ℝ) :
    (r + j.scale l).level h ≤ r.level (h-l*u) ⊔ j.level u := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  apply (Score.level_add_le_sup (sub_add_cancel h (l*u)).le).trans
  rw [Score.level_scale _ hl,mul_div_cancel_left₀ _ hl.ne']

/-- Decompose a level into pieces controlled simultaneously in root and jet. -/
lemma primal (lo : j.level 0 = ⊤) (hi : j.level a = ⊥) (h) :
    (r + j.scale l).level h ≤
      M.nodes.sup (fun u => r.level (h-ε-l*u) ⊓ j.level u) := by
  refine le_trans ?_ (M.telescope r j lo hi h)
  exact Finset.le_inf fun _ _ => extract r j M.length _ _

end Stencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
