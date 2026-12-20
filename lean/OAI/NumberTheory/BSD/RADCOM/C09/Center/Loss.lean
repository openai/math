module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.ProbeLine
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Center.SolveBase

/-!
# Raw loss bound and basic loss properties

The raw loss has an upper bound uniform in the probe width; we also
control the cost of adding more probe packets (at fixed effective widths).
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

open Filter
open scoped Topology

lemma optimize {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 < t → a ≤ (1+t) * (b^2 + c^2 / t)) : √a ≤ b + c := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  obtain ⟨x,hb',hx⟩ := exists_between (lt_sub_iff_add_lt.mpr hd)
  let y := d-x
  have xp := lt_of_le_of_lt hb hb'
  have hc' : c < y := by unfold y; linarith
  have yp := lt_of_le_of_lt hc hc'
  rw [show d = x+y from by unfold y; ring]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ _ := h (y/x) (by positivity)
    _ ≤ (1+y/x) * (x^2 + y^2 / (y/x)) := by gcongr
    _ = (x+y)^2 := by field_simp

variable {ι α : Type} {G : QGroup} {a : ℕ}
variable (S : Sky G a)

section
variable [S.Laws]

lemma sqrt_step [Finite ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p : ι → Packet) (i : ι) (q : Packet) {t : ℝ} (ht : 0 ≤ t) :
    √(S.probeLoss B k (p + atOne i q) t) ≤
      √(S.probeLoss B k p t) + √(budget k * Real.exp 1) * S.p q := by
  have hq := S.p_nonneg q
  rcases ht.eq_or_lt with he|ht'
  · simp [← he]; positivity
  by_cases hi : k i ≤ 0
  · simp [S.probeLoss_vanish _ _ hi]; positivity
  have hb := budget_pos k
  apply optimize (by positivity) (by positivity)
  intro r hr
  rw [Real.sq_sqrt (S.probeLoss_nonneg _ _ _ ht), mul_pow, Real.sq_sqrt (by positivity)]
  let s := r*t
  have hs : 0 < s := by unfold s; positivity
  let v' := S.v (B.aug p) (vaug k t - atOne (.inl i) (S.energy q s/s))
  have he : 0 ≤ S.energy q s/s := div_nonneg (S.energy_nonneg q hs) hs.le
  have hv : S.v (B.aug p) (vaug k t) - v' ≤ budget k * Real.exp 1 * S.p q ^ 2 / r := by
    calc
      _ ≤ _ := (S.v_secant_sub _ _ _ he).2
      _ ≤ (S.energy q s/s) * (t * (budget k * Real.exp 1)) := by
        apply mul_le_mul_of_nonneg_left _ he
        rw [S.v_erase_aug_inl]
        exact (S.v_aug_le _ _ _ ht).trans (mul_le_mul_of_nonneg_left
          ((S.v_budget _ _).trans (budget_verase_le (le_of_not_ge hi))) ht)
      _ ≤ (S.p q ^ 2/s) * (t * (budget k * Real.exp 1)) := by
        gcongr; exact S.energy_le _ hs
      _ = _ := by dsimp [s]; field_simp
  have hw := Layered.width (S := S) (B.aug p) (vaug k t)
    (x := .inl i) (y := .inr ()) (by simp) ht' q hs
  rw [Edges.aug_add_single, vaug_add_atOne_inr, vaug_inr,
    le_div_iff₀ (by positivity)] at hw
  rw [show v' / t * (t+s) = (1+r)*v' by dsimp [s]; field_simp] at hw
  calc
    _ ≤ _ := S.probeLoss_mono _ _ _ (le_add_of_nonneg_right hs.le)
    _ ≤ (t+s)*S.v B k - (1+r)*v' := sub_le_sub_left hw _
    _ = (1+r)*(S.probeLoss B k p t + (S.v (B.aug p) (vaug k t) - v')) := by
      unfold probeLoss s; ring
    _ ≤ _ := by gcongr

lemma many_steps {M : Type} [AddCommMonoid M] [Fintype ι] (f : (ι → M) → ℝ)
    (q : ι → M) (c : ι → ℝ)
    (h : ∀ p i, f (p + atOne i (q i)) ≤ f p + c i) (p : ι → M) :
    f (p + q) ≤ f p + ∑ i, c i := by
  classical
  have aux (s : Finset ι) :
      f (p + ∑ i ∈ s, atOne i (q i)) ≤ f p + ∑ i ∈ s, c i := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (atOne i (q i)), ← add_assoc,
        add_comm (c i), ← add_assoc]
      exact (h _ _).trans (add_le_add_left ih _)
  simpa [sum_atOne] using aux Finset.univ

public lemma sqrt_probeLoss_add [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p q : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    √(S.probeLoss B k (p + q) t) ≤
      √(S.probeLoss B k p t) + √(budget k * Real.exp 1) * ∑ i, S.p (q i) := by
  rw [Finset.mul_sum]
  exact many_steps (fun p => √(S.probeLoss B k p t)) q _
    (fun _ _ => S.sqrt_step _ _ _ _ _ ht) p

public lemma probeLoss_bound [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    S.probeLoss B k p t ≤ budget k * Real.exp 1 * (∑ i, S.p (p i))^2 := by
  have h := S.sqrt_probeLoss_add B k 0 p ht
  rw [zero_add, S.probeLoss_empty _ _ ht, Real.sqrt_zero, zero_add] at h
  have hb := budget_pos k
  simpa only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ budget k * Real.exp 1)] using
    (Real.sqrt_le_iff.mp h).2

public lemma probeLoss_width [Finite ι] (B : Edges ι Packet)
    {k l : ι → ℝ} (h : k ≤ l) (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    S.probeLoss B k p t ≤ S.probeLoss B l p t := by
  let := Fintype.ofFinite ι
  apply neg_le_neg_iff.mp
  suffices h' : -S.probeLoss B (k+(l-k)) p t ≤ -S.probeLoss B k p t + ∑ _ : ι, (0:ℝ) by
    simpa using h'
  refine many_steps (fun k => -S.probeLoss B k p t) _ _ (fun w i => ?_) _
  have hi := Laws.projectTwo (S := S) B w i p ((sub_nonneg.mpr h) i) le_rfl ht
  rw [sub_zero, S.v_aug_zero_width, mul_zero, add_zero] at hi
  unfold probeLoss
  linarith only [hi]

end

public section

section
variable [Fintype ι]

@[expose] def charge (x : QCol ι) (p : ι → Packet) : ℝ :=
  ∑ i, (Real.sqrt a * ‖star (p i).q - x i ()‖ + Real.sqrt S.C * (p i).δ)

@[simp] lemma charge_zero (p : ι → Packet) : S.charge 0 p = ∑ i, S.p (p i) := by
  simp [charge, Sky.p]

@[simp] lemma charge_empty (x : QCol ι) :
    S.charge x 0 = Real.sqrt a * ∑ i, ‖x i ()‖ := by
  simp [charge, Finset.mul_sum]

lemma tendsto_charge_add {l : Filter α} {p : α → ι → Packet} {x : QCol ι}
    (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
    (hδ : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
    (y : QCol ι) (p' : ι → Packet) :
    Tendsto (fun n => S.charge y (p n + p')) l (𝓝 (S.charge (y-x) p')) := by
  unfold charge
  refine tendsto_finsetSum _ fun i _ => Tendsto.add
    (Tendsto.const_mul _ (Tendsto.norm ?_)) (Tendsto.const_mul _ ?_)
  · simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      ((hq i).add_const (star (p' i).q)).sub_const (y i ())
  · simpa using (hδ i).add_const (p' i).δ

lemma tendsto_p_add {l : Filter α} {p : α → ι → Packet} {r s} {x : QCol ι}
    (hp : ProbeLines l r s p x) (p' : ι → Packet) :
    Tendsto (fun n => ∑ i, S.p ((p n + p') i)) l (𝓝 (S.charge (-x) p')) := by
  simpa only [charge_zero, zero_sub] using S.tendsto_charge_add
    (fun i => (hp i).entry) (fun i => (hp i).error) 0 p'

end

variable [S.BaseLaw]

lemma tendsto_probeLoss [Finite ι] (B : Edges ι Packet)
    {l : Filter α} {r A k} {D : HMat ι} (h : Centering a l r A k D)
    {s p x} (hp : ProbeLines l r s p x) (t : ℝ) :
    Tendsto (fun n => S.probeLoss (B + A n) (k n) (p n) t) l (𝓝 (S.loss B D x t)) :=
  ((h.vol S B).const_mul _).sub (h.probe_vol hp t S B)

include S in
lemma recoverProbe [Finite ι] (D : HMat ι) (x : QCol ι) :
    ∃ r A s p, Centering a (atTop : Filter ℕ) r A (fun _ => widths a D) D ∧
      ProbeLines (atTop : Filter ℕ) r s p x := by
  obtain ⟨r,A,h⟩ := S.recoverD D
  obtain ⟨s,hs⟩ := exists_higher_rank r
  obtain ⟨p,hp⟩ := ProbeLines.exists_forward x hs
  exact ⟨_,_,_,_,h,hp⟩

variable (B : Edges ι Packet) (D : HMat ι) (x : QCol ι)

lemma loss_bound [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    S.loss B D x t ≤ budget (widths a D) * Real.exp 1 *
      (Real.sqrt a * ∑ i, ‖x i ()‖)^2 := by
  obtain ⟨_,_,_,p,h,hp⟩ := S.recoverProbe D x
  have hc : Tendsto (fun n => ∑ i, S.p (p n i)) atTop (𝓝 (Real.sqrt a * ∑ i, ‖x i ()‖)) := by
    simpa using S.tendsto_p_add hp 0
  exact le_of_tendsto_of_tendsto' (S.tendsto_probeLoss B h hp t) ((hc.pow 2).const_mul _)
    fun _ => S.probeLoss_bound _ _ _ ht

section
variable [Finite ι]

lemma loss_nonneg' {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.loss B D x t := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  exact ge_of_tendsto' (S.tendsto_probeLoss B h hp t) fun _ => S.probeLoss_nonneg _ _ _ ht

lemma loss_monotone : Monotone (S.loss B D x) := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  exact fun _ _ hle => le_of_tendsto_of_tendsto' (S.tendsto_probeLoss B h hp _)
    (S.tendsto_probeLoss B h hp _) fun _ => S.probeLoss_mono _ _ _ hle

lemma loss_width {k l : ι → ℝ} (hkl : k ≤ l) {t : ℝ} (ht : 0 ≤ t) :
    S.loss B (D + wdiag a k) x t ≤ S.loss B (D + wdiag a l) x t := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  exact le_of_tendsto_of_tendsto' (S.tendsto_probeLoss B (h.shift_const k) hp t)
    (S.tendsto_probeLoss B (h.shift_const l) hp t) fun _ =>
      S.probeLoss_width _ (add_le_add_right hkl _) _ ht

lemma loss_le' {t : ℝ} (ht : 0 ≤ t) : S.loss B D x t ≤ S.rate B D x := by
  let := Fintype.ofFinite ι
  have hb : BddAbove (Set.range (fun s : Set.Ici (0:ℝ) => S.loss B D x s)) :=
    ⟨_, by rintro _ ⟨s,rfl⟩; exact S.loss_bound _ _ _ s.2⟩
  exact le_ciSup hb ⟨t,ht⟩

lemma loss_limit : Tendsto (S.loss B D x) atTop (𝓝 (S.rate B D x)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hb
    filter_upwards [eventually_ge_atTop (t:ℝ)] with _ hs
    exact ht.trans_le (S.loss_monotone B D x hs)
  · intro b hb
    filter_upwards [eventually_ge_atTop 0] with _ hs
    exact lt_of_le_of_lt (S.loss_le' B D x hs) hb

end

/-- Controlling raw losses by centered ones and discrepancies, uniformly in
the probe width. To prove this we add `q' + p` to `q`, where the q and q'
columns center at `x` and `-x` respectively. -/
lemma raw_le_loss [Fintype ι] (k : ι → ℝ) (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    √(S.probeLoss B k p t) ≤ √(S.loss B (wdiag a k) x t) +
      √(budget k * Real.exp 1) * S.charge x p := by
  have hr : ∀ _ : ι, (0:ℕ) < 1 := fun _ => Nat.zero_lt_succ _
  obtain ⟨q,hq⟩ := ProbeLines.exists_forward x (r := 0) hr
  obtain ⟨q',hq'⟩ := ProbeLines.exists_forward (-x) (r := 0) hr
  have hqq : ProbeLines atTop 0 1 (fun n => q n + q' n) 0 := by
    intro i
    constructor
    · simpa using (hq i).entry.add (hq' i).entry
    · simpa using (hq i).error.add (hq' i).error
    · exact fun h => by simpa using ((hq i).comass h).add ((hq' i).comass h)
    · exact fun h => ((hr i).not_ge h).elim
  have h : Centering a (atTop : Filter ℕ) 0 0 (fun _ => k) (wdiag a k) :=
    .zero_edges tendsto_const_nhds
  have h₁ := S.tendsto_probeLoss B h hq t
  simp only [Pi.zero_apply,add_zero] at h₁
  have h₂ := S.tendsto_p_add hq' p
  rw [neg_neg] at h₂
  have h₃ : Tendsto (fun n => S.probeLoss B k (q n + (q' n + p)) t) atTop
      (𝓝 (S.probeLoss B k p t)) := by
    unfold probeLoss
    refine tendsto_const_nhds.sub ?_
    have hv := (h.probe hqq t).vol S (B.aug p)
    rw [← wdiag_vaug, S.center_wdiag] at hv
    simpa only [← Edges.aug_add, Pi.zero_apply, add_zero,
      add_comm p, add_assoc] using hv
  exact le_of_tendsto_of_tendsto' h₃.sqrt (h₁.sqrt.add (h₂.const_mul _))
    fun _ => S.sqrt_probeLoss_add _ _ _ _ ht

end
end OAI.NumberTheory.BSD.RADCOM.C09.Sky
