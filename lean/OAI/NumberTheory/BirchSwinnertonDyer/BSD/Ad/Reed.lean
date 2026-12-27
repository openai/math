module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Air
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Tape readers

Conversions between matrices, coefficient bounds, and vector actions.
Norm recovery lemma: no need to compute an exact matrix factorization if
a uniform norm inequality is available.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2
open scoped Classical _root_.Matrix
variable {e : Env} {A P Q R : Slot}

abbrev Vec (P : Slot) (n : ℕ) := P n → ℂ

def play (f : Op Q P) (n : ℕ) : Vec P n →ₗ[ℂ] Vec Q n :=
  (f n).mulVecLin

def build (f : ∀ n, Vec P n →ₗ[ℂ] Vec Q n) : Op Q P :=
  fun n => LinearMap.toMatrix' (f n)

@[simp] theorem play_build (f : ∀ n, Vec P n →ₗ[ℂ] Vec Q n) (n) :
    play (build f) n = f n :=
  Matrix.toLin'_toMatrix' _

def key {ι : Type} (i : ι) : ι → ℂ := Pi.single i 1

@[simp] theorem norm_key {ι : Type} [Fintype ι] (i : ι) : ‖key i‖ = 1 := by simp [key, Pi.norm_single]

variable {n : ℕ} {f : Op Q P}

theorem play_sum_entries (v : Vec P n) (i) :
    play f n v i = ∑ j, f n i j * v j := rfl

theorem play_key (j : P n) (i : Q n) :
    play f n (key j) i = f n i j := by
  simp [play_sum_entries,key,Pi.single_apply]

theorem play_ext {g : Op Q P} (h : ∀ v, play f n v = play g n v) :
    f n = g n := by
  ext i j : 2
  simpa only [play_key] using congrFun (h (key j)) i

theorem play_ext' {g : Op Q P} (h : ∀ n v, play f n v = play g n v) :
    f = g := funext fun n => play_ext (h n)

variable (f)

@[simp] theorem play_mm (g : Op R Q) (v : Vec P n) :
    play (g ◆ f) n v = play g n (play f n v) :=
  (Matrix.mulVec_mulVec ..).symm

@[simp] theorem play_zero (v : Vec P n) :
    play (0 : Op Q P) n v = 0 := Matrix.zero_mulVec v

@[simp] theorem play_one (v : Vec P n) :
    play (1 : Op P P) n v = v := Matrix.one_mulVec v


@[simp] theorem play_add (g : Op Q P) (v : Vec P n) :
    play (f+g) n v = play f n v + play g n v := Matrix.add_mulVec ..

@[simp] theorem play_neg (v : Vec P n) :
    play (-f) n v = -play f n v := Matrix.neg_mulVec ..

@[simp] theorem play_sub (g : Op Q P) (v : Vec P n) :
    play (f-g) n v = play f n v - play g n v := Matrix.sub_mulVec ..

@[simp] theorem play_smul (a : ℕ → ℂ) (v : Vec P n) :
    play (a • f) n v = a n • play f n v := Matrix.smul_mulVec (a n) (f n) v

@[simp] theorem play_sum {ι : Type*} (g : ι → Op Q P) (s : Finset ι) (v : Vec P n) :
    play (∑ i ∈ s, g i) n v = ∑ i ∈ s, play (g i) n v := by
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => simp [hi,ih]

variable {f} {s : ℝ}

theorem norm_play {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, ‖f n i j‖ ≤ c)
    (v : Vec P n) :
    ‖play f n v‖ ≤ P.dim n * c * ‖v‖ := by
  have d : 0 ≤ P.dim n := by unfold Shape.dim; positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  rw [play_sum_entries, mul_assoc,Shape.dim, ← nsmul_eq_mul]
  exact (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ (fun j _ => by
    rw [norm_mul]
    exact mul_le_mul (h i j) (norm_le_pi_norm v j) (norm_nonneg _) hc))


section
variable [Live P] [Live Q]

private theorem op_entries {c : ℝ} (h : ∀ i j, ‖f n i j‖ ≤ c) :
    (f n).opNorm ≤ c * (Q.dim n * P.dim n) := by
  let m := Q.dim n * P.dim n
  obtain ⟨i⟩ := Live.nonempty (A:=Q) n
  obtain ⟨j⟩ := Live.nonempty (A:=P) n
  have c0 := (norm_nonneg _).trans (h i j)
  have m1 : 1 ≤ m := by
    unfold m Shape.dim
    exact_mod_cast Nat.mul_pos (Live.pos n) (Live.pos n)
  apply (f n).opNorm_le_hsNorm.trans
  change _ ≤ c * m
  rw [← sq_le_sq₀ (f n).hsNorm_nonneg (by positivity),mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (show m ≤ m^2 by nlinarith) (sq_nonneg _))
  unfold m
  rw [Matrix.hsNorm_sq_row, mul_comm, mul_assoc]
  unfold Shape.dim
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun i _ => ?_)
  rw [l2_sq, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i j) 2)


variable [Span e P] [Span e Q]

theorem cost_entries {k : ℕ → ℝ} (hk : e.Pays k s)
    (h : ∀ᶠ n in e.u, ∀ i j, ‖f n i j‖ ≤ k n) :
    e.Cost f s := by
  have d := hk.mul ((dim_pays (P:=Q)).mul (dim_pays (P:=P)) fun n => (P.dim_pos n).le)
    (fun n => mul_nonneg (Q.dim_pos n).le (P.dim_pos n).le)
  rw [add_zero,add_zero] at d
  exact d.smaller (h.mono fun _ hn => op_entries hn)

theorem cost_play {k : ℕ → ℝ} (hk : e.Pays k s)
    (h : ∀ᶠ n in e.u, ∀ v, ‖play f n v‖ ≤ k n * ‖v‖) :
    e.Cost f s := by
  apply cost_entries hk
  filter_upwards [h] with n hn i j
  simpa [play_key] using (norm_le_pi_norm _ i).trans (hn (key j))

theorem cost_free
    (h : ∀ᶠ n in e.u, ∀ v, ‖play f n v‖ ≤ ‖v‖) :
    e.Cost f 0 :=
  cost_play (.const 1) (by simpa using h)

end


theorem cost_play_bound [Span e P] (h : e.Cost f s) :
    ∃ k : ℕ → ℝ, e.Pays k s ∧ (∀ n, 0 ≤ k n) ∧
      ∀ n v, ‖play f n v‖ ≤ k n * ‖v‖ := by
  have m := (dim_pays (P:=P)).mul h (fun n => (f n).opNorm_nonneg)
  rw [zero_add] at m
  exact ⟨_, m, fun n => mul_nonneg (by unfold Shape.dim; positivity) (f n).opNorm_nonneg,
    fun n => norm_play (f n).opNorm_nonneg (f n).norm_apply_le_opNorm⟩

open scoped NNReal in
private theorem line_recovery {V W : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (p : V →ₗ[ℂ] W) (f : V →ₗ[ℂ] ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v, ‖f v‖ ≤ c * ‖p v‖) :
    ∃ g : W →ₗ[ℂ] ℂ, (∀ v, g (p v) = f v) ∧ ∀ w, ‖g w‖ ≤ c * ‖w‖ := by
  obtain ⟨s,hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  have hs' (x) : p (s x) = x := congrArg Subtype.val (LinearMap.congr_fun hs x)
  let q := (Real.toNNReal c) • normSeminorm ℂ W

  have hq (w) : q w = c * ‖w‖ := by
    change (c.toNNReal : ℝ) * _ = _
    rw [Real.coe_toNNReal c hc]; rfl
  obtain ⟨g,hg,hb⟩ := Module.Dual.exists_extension_of_le_seminorm _ (f.comp s)
    (p:=q) (fun x => by have := h (s x); rw [hs'] at this; rw [hq]; exact this)
  refine ⟨g,fun v => (hg (p.rangeRestrict v)).trans ?_, fun w => (hb w).trans_eq (hq w)⟩
  have k := h (s (p.rangeRestrict v) - v)
  rw [map_sub,map_sub,hs',show (p.rangeRestrict v).val = p v from rfl, sub_self, norm_zero,
    mul_zero,norm_le_zero_iff, sub_eq_zero] at k
  exact k

private theorem play_recovery_at (g : Op R P) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v, ‖play g n v‖ ≤ c * ‖play f n v‖) :
    ∃ L : Vec Q n →ₗ[ℂ] Vec R n,
      (∀ v, L (play f n v) = play g n v) ∧ ∀ w, ‖L w‖ ≤ c * ‖w‖ := by
  choose l hl hb using fun i : R n => line_recovery (play f n)
    ((LinearMap.proj i).comp (play g n)) c hc (fun v => (norm_le_pi_norm _ i).trans (h v))
  exact ⟨LinearMap.pi l, fun v => funext (fun i => hl i v),
    fun w => (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => hb i w)⟩


theorem eventually_select {α : Type*} {β : α → Type*} [∀ i, Nonempty (β i)]
    {p : (i : α) → β i → Prop} {l : Filter α}
    (h : ∀ᶠ i in l, ∃ b, p i b) :
    ∃ f : ∀ i, β i, ∀ᶠ i in l, p i (f i) := by
  exact ⟨fun i => Classical.epsilon (p i), h.mono (fun _ => Classical.epsilon_spec)⟩

variable [Live Q] [Live R] [Span e Q] [Span e R]

theorem recovery {g : Op R P}
    {k : ℕ → ℝ} (hk : e.Pays k s)
    (h : ∀ᶠ n in e.u, ∀ v, ‖play g n v‖ ≤ k n * ‖play f n v‖) :
    ∃ L : Op R Q, e.Cost L s ∧ ∀ᶠ n in e.u, (L ◆ f) n = g n := by
  let c n := max (k n) 0
  have hc : e.Pays c s := fun t ht => (hk t ht).mono fun n h => max_le h (e.budget_pos t n).le

  obtain ⟨l,hl⟩ := eventually_select (h.mono (fun n hn =>
    play_recovery_at g (c n) (le_max_right ..) (fun v => (hn v).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))))
  refine ⟨build l,cost_play hc ?_,?_⟩
  · simpa using hl.mono (fun _ hn => hn.2)
  · filter_upwards [hl] with n hn
    exact play_ext (by simpa using hn.1)

theorem Send.recover [Live A] [Live P] {X : Cell e A P} {x : Cloud e A}
    (hf : Send X f (batch Q x)) {g : Op R P}
    {k : ℕ → ℝ} (hk : e.Pays k s)
    (h : ∀ᶠ n in e.u, ∀ v, ‖play g n v‖ ≤ k n * ‖play f n v‖) :
    Send X g (batch R (shift s x)) := by
  obtain ⟨_,hl,he⟩ := recovery hk h
  exact (hf.mix hl).congr he


theorem pays_exp {f : ℕ → ℝ}
    (h : Tendsto (fun n => e.lam n * f n) e.u (𝓝 s)) :
    e.Pays (fun n => Real.exp (f n)) s := fun _ ht =>
  (h.eventually (ge_mem_nhds ht)).mono fun n hn =>
    Real.exp_le_exp.mpr ((le_div_iff₀' (e.pos n)).mpr hn)

theorem pays_pow {c : ℝ} (hc : 0 < c)
    {f : ℕ → ℕ} (h : Tendsto (fun n => e.lam n * f n) e.u (𝓝 s)) :
    e.Pays (fun n => c ^ f n) (s * Real.log c) := by
  have t : Tendsto (fun n => e.lam n * ((f n : ℝ) * Real.log c))
      e.u (𝓝 (s * Real.log c)) := by
    simpa [mul_assoc] using h.mul_const (Real.log c)
  simpa [Real.exp_nat_mul, Real.exp_log hc] using pays_exp t

namespace Run
variable (L : Run e)

theorem pays : e.Pays (fun n => (L n : ℝ)) 0 := by
  apply dim_pays (P:=L.slot) |>.smaller
  simp

theorem pays_growth (t : ℝ) :
    e.Pays (fun n => Real.exp (t * L n)) (t * L.w) := by
  apply pays_exp
  simp_rw [mul_left_comm _ t]
  exact L.limit.const_mul t

end Run


end BSD.Ad.Sound

namespace BSD.Ad.Place
open H.Row Mat

variable {p : Place} {s : ℝ} {f g : ℕ → ℝ}

theorem Pays.mul0 (hf : p.Pays f s) (hg : p.Pays g 0) (ng : ∀ n, 0 ≤ g n) :
    p.Pays (fun n => f n * g n) s := by simpa using hf.mul hg ng

theorem Pays.mul0' (hf : p.Pays f s) (hg : p.Pays g 0) (ng : ∀ n, 0 ≤ g n) :
    p.Pays (fun n => g n * f n) s := by simpa [mul_comm] using hf.mul0 hg ng

theorem Pays.pref (hf : p.Pays f s) {c : ℝ} (hc : 0 ≤ c) :
    p.Pays (fun n => c * f n) s :=
  hf.mul0' (.const _) (fun _ => hc)

variable {ι : Type*} {Q P : Slot} {g : ι → Op Q P}

theorem Cost.sumAll [Fintype ι] (h : ∀ i, p.Cost (g i) s) :
    p.Cost (∑ i, g i) s :=
  Finset.sum_induction _ (fun f => p.Cost f s) (fun _ _ a b => a.add b) .zero (fun i _ => h i)

theorem Tame.sumAll [Fintype ι] (h : ∀ i, p.Tame (g i)) :
    p.Tame (∑ i, g i) :=
  Finset.sum_induction _ (fun f => p.Tame f) (fun _ _ a b => a.add b) .zero (fun i _ => h i)

end BSD.Ad.Place

end OAI.NumberTheory.BirchSwinnertonDyer
