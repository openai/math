module

public import OAI.NumberTheory.ABC.Effective.Line.Statement
public import OAI.NumberTheory.ABC.Effective.Line.GenericSpan
public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
import OAI.NumberTheory.ABC.Effective.Line.Division
import OAI.NumberTheory.ABC.Effective.Line.Denominator
import OAI.NumberTheory.ABC.Witt.TranslateBounds
import OAI.NumberTheory.ABC.Effective.Line.DirectionalLoss

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Specialize

open ABC.Witt ABC.Vanishing ABC.Count MvPolynomial Filter

variable {K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
  {c : Fin 3 → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
  {ε : ℝ} {T : ℕ}

local notation "P" => (p ^ (s - 1) : ℕ)

local notation "Base" => Span.base (Fin 2) s K
local notation "R" => WP (Fin 2) s K
local notation "Y" => (X (1, 0) : R)

variable (c ε) in
/-- Space at weight B, with directional vanishing at nominal scale D less loss L. -/
def forms (B D L : ℕ) : Submodule K R where
  carrier := {f | Homog (wt p) B f ∧ Loss p ε D L c f}
  zero_mem' := ⟨Homog.zero, Loss.zero⟩
  add_mem' h g := ⟨h.1.add g.1, Loss.add h.2 g.2⟩
  smul_mem' a _ h := ⟨h.1.smul a, by rw [← C_mul']; exact Loss.mul_left h.2 _⟩

variable {B D L : ℕ} {f : WP (Fin 2) s K}

omit [Fact p.Prime] in
lemma Y_base : Y ∈ Base :=
  ⟨X 1, rename_X _ _⟩

omit [Fact p.Prime] in
lemma Y_deg (r : ℕ) : Homog (wt p) r (Y^r) := by
  have h : Homog (wt p) 1 Y := Homog.X (by simp [wt])
  simpa only [mul_one] using h.pow r

lemma product {l : List R} {n : ℕ} (hn : n ≤ l.length)
    (h : ∀ g ∈ l, g ∈ forms c ε B D L) :
    l.prod ∈ forms c ε (l.length * B) (n * D) (n * L) := by
  constructor
  · clear hn n
    induction l with
    | nil =>
      rw [List.prod_nil, List.length_nil, zero_mul, Nat.cast_zero]
      exact Homog.one rfl
    | cons g l ih =>
      rw [List.forall_mem_cons] at h
      rw [List.prod_cons, List.length_cons, add_comm _ 1, add_mul, one_mul, Nat.cast_add]
      exact h.1.1.mul (ih h.2)
  · rw [Nat.cast_mul, Nat.cast_mul]
    exact Loss.list_prod_of_le (fun g hg => (h g hg).2) hn

/-- Pad to a common weight. -/
lemma pad {d : ℕ} (h : f ∈ forms c ε d D L) (hd : d ≤ B) :
    Y ^ B * f ∈ Submodule.span Base (forms c ε B D L : Set R) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr]
  have hm : Y ^ r * f ∈ forms c ε (d + r) D L := by
    refine ⟨?_, Loss.mul_left h.2 _⟩
    rw [Nat.cast_add, add_comm]
    exact (Y_deg r).mul h.1
  rw [pow_add, mul_assoc]
  exact Submodule.smul_mem _
    (⟨Y ^ d, pow_mem Y_base d⟩ : Base) (Submodule.subset_span hm)

def slot (p : ℕ) (i : Fin 2 × Fin s) := p ^ i.2.val

omit [NeZero s] [Fact p.Prime] in
lemma slot_cast : (fun i : Fin 2 × Fin s => (slot p i : ℝ)) = wt p :=
  funext fun _ => Nat.cast_pow _ _

/-- Put the generators into an auxiliary space of degree (T+1)P,
keeping the vanishing relative to degree (T+2)P. -/
lemma generator [CharP K p]
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * P) ((T+2) * P) P)
    (m : Fin 2 × Fin s →₀ ℕ) (hm : Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1))
    (j : Fin 2 × Fin s) :
    ∃ n : ℕ, Y ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈
      forms c ε ((T+1) * P) ((T+2) * P) (2*P) := by
  refine ⟨Finsupp.weight (slot p) m, ?_, ?_⟩
  · have hpow : Homog (wt p) P ((X j : R) ^ (p ^ (s-1-j.2.val))) := by
      have hx : Homog (wt p) ((p : ℝ) ^ j.2.val) (X j : R) := Homog.X rfl
      have hh := hx.pow (p ^ (s-1-j.2.val))
      rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel (by omega)] at hh
      simpa only [Nat.cast_pow] using hh
    convert ((Y_deg _).mul hpow).mul (hf.1.invDeriv m) using 1
    rw [← ABC.Witt.weight_natCast, slot_cast]
    push_cast
    ring
  · exact Loss.mul_left ((hf.2.invDeriv hc m).mono (by push_cast; linarith only [hm])) _

/-- Pad an identity to degree `p^n*(T+2)P` after clearing denominators. -/
lemma exists_base [CharP K p] [PerfectRing K p]
    (hs : Span.Identity (Fin 2) s T p)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * P) ((T+2) * P) P) (hne : f ≠ 0) :
    ∃ (n : ℕ) (g : R), let b := p^n * ((T+2) * P)
      g ≠ 0 ∧ g ∈ Base ∧
      g ∈ Submodule.span Base (forms c ε b b (p^n * (2*P)) : Set R) := by
  obtain ⟨n, g, hg, hgbase, hgspan⟩ :=
    hs 1 _ hne (by simpa only [Nat.cast_mul, Nat.cast_pow] using hf.1.deg)
      (generator hc hf) (T+1)
  let b := p^n * ((T+2) * P)
  refine ⟨n, Y^b * g, mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hg,
    mul_mem (pow_mem Y_base _) hgbase, ?_⟩
  refine Submodule.span_induction (p := fun h _ =>
    Y^b * h ∈ Submodule.span Base (forms c ε b b (p^n * (2*P)) : Set R))
    ?_ ?_ ?_ ?_ hgspan
  · rintro _ ⟨l, hl, hlo, hhi, rfl⟩
    exact pad (product hlo hl) (by
      unfold b
      rw [← mul_assoc, mul_comm _ (T+1), ← mul_assoc, mul_comm _ (T+2)]
      exact Nat.mul_le_mul_right _ hhi)
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro a _ _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hx

lemma nonvanishing_of_base
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0)
    (hne : f ≠ 0) (hf : f ∈ Base)
    (hspan : f ∈ Submodule.span Base (forms c ε B D L : Set R)) :
    ∃ g ∈ forms c ε B D L, waeval z g ≠ 0 := by
  refine Division.specialization (i := fun i => (i, 0)) (B := B)
    (by simp) (slot p) (by simp [slot]) _ hz ?_ ?_ hne hf hspan
  · rw [slot_cast]
    exact fun _ h => h.1
  · exact fun _ h => ⟨homo_step h.1, loss_step ha h.2⟩

lemma conclude [CharP K p] [PerfectRing K p]
    (count : AuxBound) (span : Span.Identity (Fin 2) s T p) (restore : Restore)
    (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (hlog : 40 ≤ ε * Real.log s) (hs : 2 ≤ s) (hT : s^6 ≤ T)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0) :
    ∃ g, TargetGood ε (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1)) c g ∧ waeval z g ≠ 0 := by
  have hcast : ((T * P : ℕ) : ℝ) = T * (p : ℝ) ^ (s-1) := by simp
  obtain ⟨q, hq, hhomog, hstrong⟩ :=
    count hcast (le_trans (by norm_num) hlog) hs hT hε hε' c
  have hforms : q ∈ forms c ε (T * P) ((T+2)*P) P := by
    refine ⟨hhomog, ?_⟩
    have loss : Loss p ε (T * P : ℕ) 0 c q := fun i => start_loss (hstrong i)
    rw [add_mul, Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat]
    simpa only [zero_add] using loss.raise hε.le (Nat.cast_nonneg P)
  obtain ⟨n, h, hne, hb, hspan⟩ := exists_base span hc hforms hq
  obtain ⟨g, ⟨hg, hl⟩, heval⟩ := nonvanishing_of_base z hz ha hne hb hspan
  have hnum : 12 * (s : ℝ) ≤ ε * (T+2 : ℕ) := calc
    _ ≤ (ε * (s : ℝ)) * s := mul_le_mul_of_nonneg_right
      ((by norm_num : (12 : ℝ) ≤ 40).trans (hlog.trans
        (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) hε.le))) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← sq]
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6))
        (hT.trans (Nat.le_add_right T 2))
  apply restore (n := n) hnum hc _ _ heval
  · simpa only [Nat.cast_mul, Nat.cast_pow] using hg.deg
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hl

/-- Deduction of line nonvanishing at every allowed target. -/
public theorem reduction (count : AuxBound)
    (span : ∀ s T : ℕ, ∀ [NeZero s],
      ∀ᶠ p in atTop, Span.Identity (Fin 2) s T p)
    (restore : Restore) :
    Nonvanishing := by
  intro ε s T _ hε hε' hlog hs hT
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 2 := ⟨T-2, by omega⟩
  filter_upwards [span s T] with p hp
  intro _ K _ _ _ c hc x y hy ha
  exact conclude count hp restore hε hε' hlog hs (by omega) hc ![x,y] hy ha

end OAI.NumberTheory.ABC.Effective.Line.Specialize
