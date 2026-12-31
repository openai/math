module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lane.Center
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lane.LaneSmooth
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Window

/-!
# Positive interpolation restricted to disjoint lanes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Lane

open Real Window

def loc (i : Bool) (n : ℕ) : ℝ := (if i then 30 else 20) * L n

def lane (i : Bool) : Set ℝ := {x | ∃ n, |x - loc i n| < L n + 1}

theorem safe (i) : lane i ⊆ Set.Ici 0 := by
  rintro x ⟨n,hn⟩
  rw [abs_lt,loc] at hn
  change 0 ≤ x
  split at hn <;> linarith [one_le n]

theorem apart : ∀ x ∈ lane false, ∀ y ∈ lane true, 1 ≤ |x-y| := by
  rintro x ⟨n,hx⟩ y ⟨m,hy⟩
  simp [abs_lt,loc] at hx hy
  by_cases h : n ≤ m
  · apply le_trans _ (neg_le_abs _)
    have : L n ≤ L m := pow_le_pow_right₀ (by norm_num) h
    linarith [one_le m]
  apply le_trans _ (le_abs_self _)
  have : L (m+1) ≤ L n := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [L,pow_succ,← L] at this
  linarith [one_le m]

private theorem loc_le (i n) : |loc i n| ≤ 30 * L n := by
  rw [abs_le,loc]
  split <;> constructor <;> linarith [pos n]

local notation "w" => cone (1/4)
local notation "W" => cone 500

private def fee (j : ℕ) := (2:ℝ)^j * (1 + 2*Window.bill j)

private theorem fee_nn (j : ℕ) : 0 ≤ fee j := by
  have := bill_nonneg j
  unfold fee
  positivity

private def keep (i : Bool) (n : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  tr (loc i n) (fun y => lamp (L n) y • g y)

variable {j n : ℕ} {g : ℝ → ℝ} {D : ℝ}

private theorem core (i) (hd : 0 ≤ D) (h : JetBound W j g (D * exp (10*L n))) :
    JetBound (cone 4) j (keep i n g) (fee j * D * exp (200*L n)) := by
  have h1 : JetBound 0 j (lamp (L n)) (1+2*Window.bill j) :=
    (lamp_bound ..).weaken (by linarith)
  have le : cone 4 ≤ W := fun x => mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  apply ((h1.cut (h.relax le)).translate (by norm_num) (loc i n)).weaken
  calc
    _ = fee j * D * exp (cone 4 (loc i n) + 10*L n) := by rw [exp_add,fee]; ring
    _ ≤ _ := by
      have := fee_nn j
      gcongr
      rw [cone]
      linarith [loc_le i n,pos n]

private theorem tail (i) (hd : 0 ≤ D) (h : JetBound W j g (D * exp (10*L n))) :
    JetBound w j (tr (loc i n) g - keep i n g) (fee j * D * exp (-402*L n)) := by
  let s : ℝ → ℝ := (fun _ => 1) - lamp (L n)
  have hs : JetBound 0 j s (1+2*Window.bill j) := JetBound.one.sub (lamp_bound ..)
  have hsupp (x) (hx : s x • g x ≠ 0) : w x ≤ -450*L n + W x := by
    have : L n < |x| := lt_of_not_ge (fun h => hx (by simp [s, lamp_one h]))
    rw [cone,cone]; linarith [pos n]
  rw [show tr (loc i n) g - keep i n g = tr (loc i n) (fun x => s x • g x) by
    ext; simp [s,keep,tr,sub_mul]]
  apply (((hs.cut h).on_support _ (cone_cont _) (cone_cont _) hsupp).translate
    (by norm_num) (loc i n)).weaken
  calc
    _ = fee j * D * exp (w (loc i n) + -450*L n + 10*L n) := by
      rw [exp_add, exp_add, fee]; ring
    _ ≤ _ := by
      have := fee_nn j
      gcongr
      rw [cone]
      linarith [loc_le i n,pos n]

private theorem major (c : ℕ → ℝ) : ∃ A, Good A ∧ c ≤ A := by
  let A n := ∑ j ∈ Finset.range (n+1), |c j|
  have mono : Monotone A := fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (by intros; positivity)
  exact ⟨A, ⟨fun n => Finset.sum_nonneg (by intros; positivity),mono⟩,
    fun j => (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |c j|)
      (by intros; positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j)))⟩

theorem steps {X : Set ℝ} (h : Thin X) (simple : Masks.Simple) :
    ∃ A K, Good A ∧ ∀ i, Steps X (lane i) A K := by
  obtain ⟨k,C,hC,refocus⟩ := center h simple
  obtain ⟨K,M,hM,smooth⟩ := split k
  obtain ⟨A,hA,a⟩ := major (fun j => M + fee j * (C j * M))
  refine ⟨A, K, hA, fun i n r hr => ?_⟩
  obtain ⟨d,zd,solve⟩ := refocus (loc i n) _
    (hr.scale (show 0 ≤ M * exp (L n) by positivity))
  refine ⟨d,zd,fun f hf => ?_⟩
  obtain ⟨u,bu,err⟩ := smooth n r hr f hf
  obtain ⟨g,pg,bg,eq⟩ := solve u bu
  let D j := C j * M * r j
  have hd (j) : 0 ≤ D j := mul_nonneg (mul_nonneg (hC j) hM) (hr.nonneg _)
  have bd (j) : JetBound W j g (D j * exp (10*L n)) := by
    apply (bg j).weaken
    calc
      _ = D j * exp (w (loc i n) + L n) := by unfold D; rw [exp_add]; ring
      _ ≤ _ := by
        have := hd j
        gcongr
        rw [cone]
        linarith [loc_le i n,pos n]
  have bq (j) : JetBound (cone 4) j (keep i n g) (cost A n r j) := by
    apply (core i (hd j) (bd j)).weaken
    unfold cost D
    rw [← mul_assoc, mul_right_comm _ (r j)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left hM).trans (a j)) (exp_pos _).le) (hr.nonneg _)
  have be : Holds (f-u + (tr (loc i n) g - keep i n g)) (carry A K n r) := by
    intro j
    apply ((err j).add (tail i (hd j) (bd j))).weaken
    apply le_trans _ (mul_le_mul_of_nonneg_right (a j) (small_nn hr K n j))
    rw [add_mul]
    exact add_le_add le_rfl (le_trans (le_of_eq (by unfold D; ring))
      (mul_le_mul_of_nonneg_left (lower hr K n j)
        (mul_nonneg (fee_nn _) (mul_nonneg (hC _) hM))))
  refine ⟨keep i n g,_, ⟨fun x => mul_nonneg (lamp_nonneg (pos n) _) (pg _),
      fun x hx => ⟨n, lamp_support (pos n) (fun h => hx (by simp [keep,tr,h]))⟩,
      bq⟩, be, fun t ht => ?_⟩
  have rq : Rapid w (keep i n g) := Rapid.relax (fun j => ⟨_, bq j⟩)
    (fun x => mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have rg : Rapid w (tr (loc i n) g) := Rapid.relax
    (fun j => ⟨_, (bg j).translate (by norm_num) (loc i n)⟩)
    (fun x => mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have rf : Rapid w f := fun j => ⟨_, hf j⟩
  have ru : Rapid w u := fun j => ⟨_, (bu j).lower (Nat.le_add_right ..)⟩
  have hp : (0:ℝ) < 1/4 := by norm_num
  rw [(rf.sub ru).pick_add (rg.sub rq) hp, rf.pick_sub ru hp, rg.pick_sub rq hp, eq t ht]
  ring

end Lane

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
