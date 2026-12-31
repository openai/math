module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHeGlyph
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Renewal summation (He7)

We use the restart idea directly as a recursion, without formal
series. Also some tools for applying fixed-length bounds.

* `combine` joins red and outside bounds.
* `chop`: iterate a fixed-length bound.
* `restart` reduces a power bound with loss to single-shell
  bounds at stopping times. In `wins_growth`, this is applied
  to reduce to estimates with annular windows, using also
  bounds at shifted levels to control the spill.
* `Caps.strict`, `Caps.missing`: turn a sharp estimate for
  weak-null data, with infinitesimal error, into an actual
  operator bound, if there's a leading high pass. In case
  of a vanishing main term we gain derivatives and a small
  factor.
* `Sim.growth`: transport power estimates through a frame.
* `Duration` for costs at logarithmic stopping times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FilterAll RealArith Ultra.Grow

open Set Filter Micro Ultra

variable {I : Type}

/-! ## Combining red and outside -/

section
variable {u v : Wt I}

/-- Geometric correction. R (red) decays strictly at the input level;
outside O decays strictly with loss; the return R O recovers the loss
with small norm. Use variables x (full iterate) and y = R x:

    x' = O x + y      y' = R y + R O x .

This closes directly by induction if we control all O-futures of x
and R-futures of y. -/
private lemma combine_aux {p q r c d e A B : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    {R O : Op I I}
    (hR : ∀ m : ℕ, Bd u u (R ^ m) (c * p ^ m))
    (hO : ∀ m : ℕ, Bd u v (O ^ m) (d * q ^ m))
    (hs : Bd v u (R ∘ₗ O) e)
    (ha : d ≤ A) (hb : c * p ≤ B)
    (hx : d * B ≤ A * (r - q))
    (hy : c * e * A ≤ B * (r - p)) (n : ℕ) :
    Bd u v ((R + O) ^ n) (A * r ^ n) := by
  apply Bd.of_unit_ball
  intro f hf
  let x (i : ℕ) := ((R + O) ^ i) f
  let y (i : ℕ) := R (x i)
  suffices
      (∀ m : ℕ, Ball v ((O ^ m) (x n)) (A * q ^ m * r ^ n)) ∧
      (∀ m : ℕ, Ball u ((R ^ m) (y n)) (B * p ^ m * r ^ n))
    from by simpa only [pow_zero, mul_one] using! this.1 0
  induction n with
  | zero =>
    have h0 : x 0 = f := by simp [x]
    simp only [y, h0, pow_zero, mul_one]
    refine ⟨fun m => ((hO m).ap_one hf).mono
      (mul_le_mul_of_nonneg_right ha (pow_nonneg hq _)), fun m => ?_⟩
    have h := (hR (m+1)).ap_one hf
    rw [pow_succ, pow_succ' p, ← mul_assoc] at h
    exact h.mono (mul_le_mul_of_nonneg_right hb (pow_nonneg hp _))
  | succ n ih =>
    have e₁ : x (n+1) = y n + O (x n) := by unfold x; rw [pow_succ']; rfl
    have e₂ : y (n+1) = R (y n) + R (O (x n)) := (congrArg R e₁).trans (map_add ..)
    have i₁ := ih.1 0
    have i₂ := ih.2 0
    simp only [pow_zero, mul_one, Module.End.one_apply] at i₁ i₂
    constructor
    · intro m
      rw [e₁, map_add, pow_succ]
      have h := ih.1 (m+1)
      rw [pow_succ, pow_succ] at h
      refine (((hO m).ap i₂).add h).mono ?_
      linarith only [mul_le_mul_of_nonneg_right hx
        (mul_nonneg (pow_nonneg hq m) (pow_nonneg hr n))]
    · intro m
      rw [e₂, map_add, pow_succ]
      have h := ih.2 (m+1)
      rw [pow_succ, pow_succ] at h
      refine (h.add ((hR m).ap (hs.ap i₁))).mono ?_
      linarith only [mul_le_mul_of_nonneg_right hy
        (mul_nonneg (pow_nonneg hp m) (pow_nonneg hr n))]

variable {P r : ℝ} {b : Budget}

/-- Exponential growth as a multiplier per period. -/
def factor (P r : ℝ) : ℝ := Real.exp (r*P)

lemma factor_pos (P r : ℝ) : 0 < factor P r := Real.exp_pos _

lemma factor_mono (hp : 0 < P) : StrictMono (factor P) :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h hp)

lemma exp_eq (P r : ℝ) (n : ℕ) : Real.exp (r * (n * P)) = factor P r ^ n := by
  rw [factor, mul_left_comm, Real.exp_nat_mul]

lemma combine {s t : ℝ} {R O : Hy (Op I I)} (hp : 0 < P)
    (hs : s < r) (ht : t < r)
    (hR : Growth b P s u u R)
    (hO : Growth b P t u v O)
    (h : RBd b.Little v u (R ∘ₗ O) 1) :
    Growth b P r u v (R + O) := by
  obtain ⟨c, hc, hR⟩ := hR
  obtain ⟨d, hd, hO⟩ := hO
  obtain ⟨e, he, he'⟩ := h
  simp only [Grows, exp_eq] at hR hO
  let f := factor P r - factor P t
  have hf : 0 < f := sub_pos.mpr (factor_mono hp ht)
  have hg : 0 < factor P r - factor P s := sub_pos.mpr (factor_mono hp hs)
  let B : Hy ℝ := 1 + |c * factor P s|
  let A : Hy ℝ := |d| + |d * B| / f
  have hB : B ≲[b] 1 := by unfold B; ugrow [hc]
  have hA : A ≲[b] 1 := by unfold A; ugrow [hd, hB]
  have hy : Ev (c * e * A ≤ factor P r - factor P s) := by ugrow [hc, he', hA, hg]
  simp only [Growth, Grows, exp_eq]
  refine ⟨A, hA, ?_⟩
  filter_upwards [hR, hO, he, hy] with i hR hO h h'
  apply combine_aux (factor_pos ..).le (factor_pos ..).le (factor_pos ..).le hR hO h (B := B)
  · exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  · exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  · apply (div_le_iff₀ hf).mp
    exact (div_le_div_of_nonneg_right (le_abs_self _) hf.le).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  · exact h'.trans (le_mul_of_one_le_left hg.le (le_add_of_nonneg_right (abs_nonneg _)))

end

/-! ## Fixed block iteration -/

section

private lemma chop_aux {u : Wt I} {q C : ℝ} (hq : 0 < q) (hc : 1 ≤ C)
    {a m : ℕ} (ha : 0 < a) {T : ℕ → Op I I}
    (hone : ∀ i < m, Bd u u (T i) (C*q))
    (hstep : ∀ i, i+a ≤ m → Bd u u (chain T i (i+a)) (q^a)) :
    Bd u u (chain T 0 m) (C^a * q^m) := by
  have short {k} (hk : k ≤ m) : Bd u u (chain T 0 k) ((C*q)^k) := by
    induction k with
    | zero => rw [chain_self, pow_zero]; exact .id
    | succ k ih =>
      rw [chain_succ _ (Nat.zero_le _), pow_succ']
      exact (hone k hk).comp (ih (by omega))
  suffices ∀ k ≤ m, Bd u u (chain T 0 k) (C^a * q^k) from this _ le_rfl
  intro k
  induction k using Nat.strong_induction_on with | h k ih =>
    intro hk
    rcases le_total k a with h | h
    · exact (short hk).mono (by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc h) (by positivity))
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [chain_cut _ (Nat.zero_le i) (by omega), pow_add, ← mul_assoc, mul_comm _ (q^a)]
      exact (hstep i hk).comp (ih _ (by omega) (by omega))

/-- If blocks of a fixed length land within the target rate,
so does the whole chain (at cost of the short end piece). -/
lemma chop {b : Budget} {u : Wt I} {q : ℝ} (hq : 0 < q)
    {a : ℕ} (ha : 0 < a) {m : Hy ℕ} {T : Hy (ℕ → Op I I)}
    (hone : ∀ i : Hy ℕ, Ev (i < m) → OBd b u u (T i) 1)
    (hstep : ∀ i : Hy ℕ, Ev (i+a ≤ m) →
      Ev (Bd u u (chain (fun j => T (i+j)) 0 a) (q^a))) :
    OBd b u u (chain T 0 m) (q^m) := by
  obtain ⟨C, hc, _, hone⟩ :=
    (opGauge_evValid u u).uniform_const (· < m) T 1 hone
  simp only [chain_shift, Nat.add_zero] at hstep
  have h : Ev (∀ i, i+a ≤ m → Bd u u (chain T i (i+a)) (q^a)) :=
    ev_forall.mpr fun i => ev_imp.mpr (hstep i)
  let D : Hy ℝ := max 1 (C/q)
  have hd : D ≲[b] 1 := Budget.Bound.max (.refl _) (by ugrow [hc])
  have hb : D^a ≲[b] 1 := by simpa only [one_pow] using hd.pow a
  refine ⟨D^a * q^m, ?_, by simpa only [one_mul] using hb.mul (.refl (q^m))⟩
  filter_upwards [hone, h] with i hone h
  exact chop_aux hq (le_max_left _ _) ha (fun j hj =>
    Bd.mono (hone j hj) ((div_le_iff₀ hq).mp (le_max_right _ _))) h

end

/-! ## Restarting after annular stopping times -/

local notation "Wt3 " I:arg => Wt (Λ 3 × I)
local notation "Seq3 " I:arg => FSeq 3 I
local notation "Op3 " I:arg => FOp 3 I I

section
/-- The cost dyadic k can afford at a single stop. -/
private def toll (s k : ℝ) : ℝ := (1 - (2:ℝ)^s) * k^s

private lemma toll_sum {s : ℝ} (hs : s < 0) (j : Finset ℕ) :
    ∑ i ∈ j, toll s (dyad i) ≤ 1 := by
  have h : (2:ℝ)^s < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs
  have e (i : ℕ) : dyad i ^ s = ((2:ℝ) ^ s) ^ i := by
    rw [dyad, ← Real.rpow_natCast_mul (by positivity), mul_comm,
      Real.rpow_mul_natCast (by positivity)]
  simp only [toll, e, ← Finset.mul_sum]
  have h₁ := hasSum_geometric_of_lt_one (by positivity) h
  have h₂ := (h₁.summable.sum_le_tsum j (fun _ _ => by positivity)).trans_eq h₁.tsum_eq
  exact (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h.le)).trans_eq
    (mul_inv_cancel₀ (sub_ne_zero.mpr h.ne'))

private lemma of_shells {u v : Wt3 I} {T : Op3 I} {q s : ℝ}
    (hq : 0 ≤ q) (hs : s < 0) (hr : ByRows u T)
    (h : ∀ k : ℝ, 1 ≤ k → ∀ x, Supported (belt k (2*k)) x →
        Ball u x 1 → Ball v (T x) (toll s k * q)) :
    Bd u v T q := by
  classical
  refine .of_test hr (fun x hfin hx => ?_)
  have ex (i : Λ 3 × I) : ∃ n, i ∈ belt (dyad n) (2 * dyad n) := by
    obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near (one_le_brk (freq i.1)) one_lt_two
    rw [pow_succ'] at h₂
    exact ⟨n, h₁, h₂.le⟩
  choose p hp using ex
  have b (n) := h _ (one_le_dyad n) (partOp p n x)
    (by
      intro i hi
      exact (projOp_apply _ _ _).trans (ite_eq_right (fun he : p i = n => hi (he ▸ hp i))))
    (hx.part p n)
  rw [← hfin.sum_part p, map_sum]
  refine (Ball.sum (fun n _ => b n)).mono ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hq (toll_sum hs _)

private lemma restart_aux {u v : Wt3 I} {T : Op3 I} {q s : ℝ}
    (hq : 0 < q) (hs : s < 0) (hT : Maps u u T) (hi : Bd u v LinearMap.id 1)
    (h : ∀ m : ℕ, 0 < m → ∀ k : ℝ, 1 ≤ k → ∀ x, Supported (belt k (2*k)) x → Ball u x 1 →
      Ball v ((T ^ m) x) (toll s k * q ^ m) ∨ ∃ n : ℕ, 0 < n ∧ n ≤ m ∧
        Ball u ((T ^ n) x) (toll s k * q ^ n)) (m : ℕ) :
    Bd u v (T ^ m) (q ^ m) := by
  have maps (m : ℕ) : Maps u u (T ^ m) := by
    induction m with
    | zero => rw [pow_zero]; exact Bd.id.maps
    | succ m ih => rw [pow_succ]; exact ih.comp hT
  induction m using Nat.strong_induction_on with | h m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · rw [pow_zero, pow_zero]; exact hi
    refine of_shells (pow_nonneg hq.le m) hs (maps m).byRows (fun k hk x hx hu => ?_)
    rcases h m hm k hk x hx hu with e | ⟨n, hn, hn', he⟩
    · exact e
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn'
      rw [pow_add, pow_add, mul_left_comm]
      exact (ih l (Nat.lt_add_of_pos_right hn)).ap he

variable {u v : Wt3 I} {b : Budget} {P r s : ℝ} {T : Hy (Op3 I)}

private lemma below_toll (hs : s < 0) {k : Hy ℝ} (hk : Ev (1 ≤ k))
    {x : Hy (Seq3 I)} {n : Hy ℕ}
    (h : RBall b.Little u x (k ^ s * factor P r ^ n)) :
    Ev (Ball u x (toll s k * factor P r ^ n)) := by
  obtain ⟨d, hd, hd'⟩ := h
  have hp : Ev (0 < k ^ s * factor P r ^ n) := hk.mono fun g =>
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le g) _) (pow_pos (factor_pos ..) _)
  have hq : 0 < 1 - (2 : ℝ)^s :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs)
  have le : Ev (d ≤ (1 - (2 : ℝ)^s) * (k ^ s * factor P r ^ n)) := by ugrow [hd', hp, hq]
  simp only [toll, mul_assoc]
  exact (hd.and le).mono fun g => Ball.mono g.1 g.2

/-- Restart criterion. For each frequency piece either reach the
target time with a loss, or stop at a positive time at full regularity.
No losses accumulate because we only restart from the latter case. -/
lemma restart (hs : s < 0)
    (hT : Ev (Maps u u T)) (hi : Bd u v LinearMap.id 1)
    (h : ∀ (m : Hy ℕ), Ev (0 < m) →
      ∀ (k : Hy ℝ), Ev (1 ≤ k) →
      ∀ x : Hy (Seq3 I), Ev (Supported (belt k (2*k)) x) → Ev (Ball u x 1) →
      RBall b.Little v ((T ^ m) x) (k ^ s * factor P r ^ m) ∨
        ∃ n : Hy ℕ, Ev (0 < n) ∧ Ev (n ≤ m) ∧
          RBall b.Little u ((T ^ n) x) (k ^ s * factor P r ^ n)) :
    Growth b P r u v T := by
  refine ⟨1, .refl _, ?_⟩
  simp only [Grows, exp_eq, one_mul]
  refine Ev.mp ?_ (filter_all _ => restart_aux (factor_pos ..) hs ¡hT hi)
  refine ev_forall.mpr fun m => ev_imp.mpr fun hm =>
    ev_forall.mpr fun k => ev_imp.mpr fun hk =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hu => ?_
  rcases h m hm k hk x hx hu with e | ⟨n, hn, hn', he⟩
  · exact (below_toll hs hk e).mono Or.inl
  · exact ((hn.and hn').and (below_toll hs hk he)).mono fun g =>
      Or.inr ⟨n, g.1.1, g.1.2, g.2⟩

end

/-! ## Cutting the Fourier tail -/

def floorCut (k : ℝ) : Op3 I := projOp {i | brk (freq i.1) ≤ k}
def ceilCut (k : ℝ) : Op3 I := projOp ({i | brk (freq i.1) ≤ k}ᶜ)

lemma cut_add (k : ℝ) (x : Seq3 I) : floorCut k x + ceilCut k x = x :=
  projOp_add_compl _ _

lemma bd_floor (w : Wt3 I) (k : ℝ) : Bd w w (floorCut k) 1 := bd_projOp ..
lemma bd_ceil (w : Wt3 I) (k : ℝ) : Bd w w (ceilCut k) 1 := bd_projOp ..

section
variable {s t k : ℝ}

lemma bd_floor_up (hk : 0 < k) (h : s ≤ t) :
    Bd (vsob s) (vsob t) (floorCut (I := I) k) (k ^ (t-s)) := by
  refine .of_unit_ball fun x hx => ?_
  have h' : Supported (belt 1 k) (floorCut k x) :=
    (supported_projOp _ _).mono fun _ hi => ⟨one_le_brk _, hi⟩
  simpa only [mul_one] using belt_up hk h h' (hx.proj _)

lemma bd_ceil_down (hk : 0 < k) (h : t ≤ s) :
    Bd (vsob s) (vsob t) (ceilCut (I := I) k) (k ^ (t-s)) := by
  classical
  unfold ceilCut projOp
  apply bd_diagOp (by positivity)
  intro i
  simp only [indicator_apply, mem_compl_iff, mem_ofPred_eq, ite_not]
  split
  · rw [norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (Wt.nonneg ..)
  · rename_i hi
    rw [norm_one, mul_one]
    have he : vsob t i = brk (freq i.1) ^ (t-s) * vsob s i := by
      simpa only [sub_add_cancel] using! Real.rpow_add (brk_pos (freq i.1)) (t-s) s
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hk (le_of_not_ge hi) (sub_nonpos.mpr h)) (Wt.nonneg ..)

lemma spill {l h : ℝ} (hl : 0 < l) (hlh : 2*l ≤ h/2) (x : Seq3 I) :
    let y := x - band l h x
    floorCut (2*l) y + ceilCut (h/2) y = y := by
  classical
  intro y
  refine (congrArg (floorCut (2*l) y + ·) ?_).trans (cut_add _ _)
  funext i
  simp only [ceilCut, projOp_apply, mem_compl_iff, mem_ofPred_eq, ite_not]
  split
  · rename_i hi
    split
    · rfl
    · rename_i hi'
      rw [show y i = x i - band l h x i from rfl, band_apply,
        bandSym_plateau hl ⟨le_of_not_ge hi', hi⟩, Complex.ofReal_one, one_mul, sub_self]
  · rename_i hi
    rw [ite_eq_right (fun he => hi (he.trans hlh))]

end

variable {b : Budget}

lemma floor_up {k : Hy ℝ} (hk : Ev (0 < k)) (s t : ℝ) (h : s ≤ t := by rarith) :
    OBd b (vsob s) (vsob t) (floorCut (I := I) k) (k ^ (t-s)) :=
  .of_ball (hk.mono fun g => bd_floor_up g h)

lemma ceil_down {k : Hy ℝ} (hk : Ev (0 < k)) (s t : ℝ) (h : t ≤ s := by rarith) :
    OBd b (vsob s) (vsob t) (ceilCut (I := I) k) (k ^ (t-s)) :=
  .of_ball (hk.mono fun g => bd_ceil_down g h)

lemma move_down (s t : ℝ) (h : t ≤ s := by rarith) :
    OBd (I := Λ 3 × I) b (vsob s) (vsob t) LinearMap.id 1 :=
  .of_ball (.of_forall (Bd.id.wmono le_rfl (vsob_mono h)))

/-- Tail outside the window for an input with both shifted bounds. -/
lemma tail {k : Hy ℝ} (hk : Ev (0 < k)) (hh : 1 ≺[b] k)
    {x : Hy (Seq3 I)}
    (hx : OBall b (vsob (-1)) x (k ^ (-99/100 : ℝ)))
    (hx' : OBall b (vsob 1) x (k ^ (101/100 : ℝ))) :
    OBall b 1 (x - window k x) (k ^ (-2/100 : ℝ)) := by
  let l : Hy ℝ := k ^ (97/100 : ℝ)
  let h : Hy ℝ := k ^ (103/100 : ℝ)
  have hl : Ev (0 < l) := hk.mono fun g => Real.rpow_pos_of_pos g _
  have hl' : Ev (0 < 2*l) := hl.mono fun g => mul_pos two_pos g
  have hlh : Ev (2*l ≤ h/2) := by unfold l h; ugrow [hk,hh]
  have hh' : Ev (0 < h/2) := (hl'.and hlh).mono fun g => g.1.trans_le g.2
  have H (w : Wt3 I) : OBd b w w (LinearMap.id - band l h) 1 :=
    .of_ball (.of_forall (bd_sub_band ..))
  rw [← vsob_zero]
  refine RBall.congr ?_ (filter_all _ => spill ¡hl ¡hlh x)
  refine RBall.add ((floor_up hl' (-1) 0).ap ((H _).ap₁ hx) |>.trans ?_)
    ((ceil_down hh' 1 0).ap ((H _).ap₁ hx') |>.trans ?_)
  · unfold l; ugrow [hk]
  · unfold h; ugrow [hk]

lemma wins (k : Hy ℝ) (w : Wt3 I) : OBd b w w (window k) 1 :=
  .of_ball (.of_forall (bd_band ..))

lemma wins_down {k : Hy ℝ} (hk : Ev (0 < k)) (t : ℝ) (ht : t ≤ 0 := by rarith) :
    OBd b 1 (vsob t) (window (I := I) k) (k ^ (97/100 * t)) := by
  rw [← vsob_zero]
  refine .of_ball ?_
  filter_upwards [hk] with i hk
  rw [window, Real.rpow_mul hk.le]
  refine .of_unit_ball (fun x hx => ?_)
  have hl : 0 < k ^ (97/100 : ℝ) := by positivity
  have hh : 0 < k ^ (103/100 : ℝ) := by positivity
  simpa only [sub_zero, mul_one] using
    belt_down hl ht (band_out _ hh x) ((bd_band ..).ap_one hx)

/-! ## Restart reduction -/

variable {P : ℝ} {T : Hy (Op3 I)}

def boxOp (k : ℝ) (S : Op3 I) : Op3 I :=
  window k ∘ₗ S ∘ₗ window k

lemma drift {u : Wt I} {f : Hy (ℕ → Arr I)} {n : Hy ℕ} {c : Hy ℝ}
    (h : ∀ j : Hy ℕ, Ev (j < n) → OBall b u (f (j+1) - f j) c) :
    OBall b u (f n - f 0) (n * c) := by
  obtain ⟨d, hd, _, h⟩ := (wg_evValid u).uniform_const (· < n) (fun i => f (i+1)-f i) c h
  refine ⟨n*d, ?_, (Budget.Bound.refl _).mul hd⟩
  filter_upwards [h] with i h
  have h' (j) (hj : j ∈ Finset.range n) : Ball u (f (j+1)-f j) d := h _ (Finset.mem_range.mp hj)
  simpa only [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    using! Ball.sum h'

lemma compare {Y : Hy (Op3 I)} {f : Hy (ℕ → Seq3 I)}
    {n : Hy ℕ} {c d : Hy ℝ}
    (hp : ∀ j : Hy ℕ, Ev (j ≤ n) → OBd b 1 1 (Y ^ j) c)
    (h : ∀ j : Hy ℕ, Ev (j < n) → OBall b 1 (f (j+1) - Y (f j)) d) :
    OBall b 1 (f n - (Y ^ n) (f 0)) (n * (c*d)) := by
  let g : Hy (ℕ → Seq3 I) := fun j => (Y ^ (n-j)) (f j)
  apply RBall.congr (drift (f := g) (n := n) ?_)
  · exact .of_forall (by intro; simp [g])
  · intro j hj
    apply RBall.congr ((hp (n-(j+1)) (.of_forall (Nat.sub_le ..))).ap (h j hj))
    filter_upwards [hj] with i hi
    unfold g
    rw [map_sub, show n-j = n-(j+1)+1 by omega, pow_succ]; rfl

/-- Win on an annular time scale n. -/
structure Win (b : Budget) (P : ℝ) (T : Hy (Op3 I)) (k : Hy ℝ) (n : Hy ℕ) : Prop where
  length : Ev (0 < n)
  cheap : Ev (factor P 3 ^ n ≤ k ^ (1/100000 : ℝ))
  cost {j : Hy ℕ} (hj : Ev (j ≤ n)) :
    OBd b 1 1 (boxOp k T ^ j) (k ^ (1/100000 : ℝ))
  decay : OBd b 1 1 (boxOp k T ^ n) (k ^ (-1/200 : ℝ))

structure WeakGrowth (b : Budget) (P : ℝ) (T : Hy (Op3 I)) : Prop where
  mid : Growth b P 3 1 1 T
  up : Growth b P 3 (vsob 1) (vsob 1) T
  dn : Growth b P 3 (vsob (-1)) (vsob (-1)) T

lemma one_step {r : ℝ} {w v : Wt I} {S : Hy (Op I I)} (h : Growth b P r w v S) :
    OBd b w v S 1 := by
  simpa only [pow_one] using (h.pow 1).trans (b.of_bound (.const _))

section
variable {k : Hy ℝ} {n j : Hy ℕ}

lemma exp_long (hp : 1 ≤ P) (m : ℕ) : (m : ℝ) + 1 ≤ factor P 3 ^ m := by
  rw [← exp_eq]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) m),
    Nat.cast_nonneg (α := ℝ) m]

namespace Win

variable (g : Win b P T k n) (hp : 1 ≤ P)
include g hp

lemma span : ↑n ≲[b] k ^ (1/100000 : ℝ) :=
  b.of_bound (.of_le (.of_forall (Nat.cast_nonneg _))
    (g.cheap.mono fun e => (le_add_of_nonneg_right zero_le_one).trans ((exp_long hp _).trans e)))

lemma cheap_all (hj : Ev (j ≤ n)) :
    Ev (Real.exp (3 * (j * P)) ≤ k ^ (1/100000 : ℝ)) := by
  have hu : 1 ≤ factor P 3 :=
    Real.one_le_exp (mul_nonneg (by norm_num) (zero_le_one.trans hp))
  simp only [exp_eq]
  exact (hj.and g.cheap).mono fun h => (pow_le_pow_right₀ hu h.1).trans h.2

lemma pay {w : Wt3 I} (h : Growth b P 3 w w T) (hj : Ev (j ≤ n)) :
    OBd b w w (T ^ j) (k ^ (1/100000 : ℝ)) :=
  (h.pow j).trans (b.of_bound (.of_le (.of_forall (Real.exp_pos _).le) (g.cheap_all hp hj)))

variable (hk : Ev (0 < k)) (hh : 1 ≺[b] k)
include hk hh

lemma afford (hj : Ev (j ≤ n)) :
    k ^ (-1/200 : ℝ) ≺₀[b] k ^ (-1/1000 : ℝ) * factor P (-3) ^ j := by
  simp only [← exp_eq, neg_mul, Real.exp_neg]
  have e : Ev (0 < Real.exp (3 * (j * P))) := .of_forall (Real.exp_pos _)
  ugrow [hk, hh, e, g.cheap_all hp hj]

end Win

variable {x : Hy (Seq3 I)}

lemma belt_more (hk : Ev (0 < k))
    (hx : Ev (Supported (belt k (2*k)) x)) (hu : Ev (Ball 1 x 1)) :
    OBall b (vsob 1) x (2*k) := by
  rw [← vsob_zero] at hu
  apply RBall.of_ball
  filter_upwards [hk, hx, hu] with i hi hx hu
  simpa only [sub_zero, Real.rpow_one, mul_one] using
    belt_up (mul_pos two_pos hi) zero_le_one hx hu

namespace Win

variable (g : Win b P T k n) (hp : 1 ≤ P) (h : WeakGrowth b P T)
variable (hk : Ev (0 < k)) (hh : 1 ≺[b] k)
variable (hx : Ev (Supported (belt k (2*k)) x)) (hu : Ev (Ball 1 x 1))
include g hp h hk hh hx hu

lemma tails (hj : Ev (j ≤ n)) :
    OBall b 1 ((T ^ j) x - window k ((T ^ j) x)) (k ^ (-2/100 : ℝ)) := by
  apply tail hk hh
  · have hx' : OBall b (vsob (-1)) x (k ^ (-1-0 : ℝ) * 1) := by
      rw [← vsob_zero] at hu
      exact .of_ball (filter_all _ => belt_down ¡hk (by norm_num) ¡hx ¡hu)
    exact ((g.pay hp h.dn hj).ap hx').trans (by ugrow [hk, hh])
  · exact ((g.pay hp h.up hj).ap (belt_more hk hx hu)).trans (by ugrow [hk, hh])

lemma short (hj : Ev (j ≤ n)) :
    OBall b (vsob (-0.009)) ((T ^ j) x) (k ^ (-1/200 : ℝ)) := by
  have h₁ := (wins_down hk (-0.009) (by norm_num)).ap
    ((g.pay hp h.mid hj).ap_one (.of_ball hu))
  have hi := move_down (I := I) (b := b) 0 (-0.009) (by norm_num)
  rw [vsob_zero] at hi
  have h₂ := hi.ap₁ (g.tails hp h hk hh hx hu hj)
  refine RBall.congr ((h₂.trans ?_).add (h₁.trans ?_)) (.of_forall (sub_add_cancel ..))
  all_goals ugrow [hk, hh]

lemma stop :
    OBall b 1 ((T ^ n) x) (k ^ (-1/200 : ℝ)) := by
  let f : Hy (ℕ → Seq3 I) := fun j => (T ^ j) x
  have hc (j : Hy ℕ) (hj : Ev (j < n)) :
      OBall b 1 (f (j+1) - boxOp k T (f j)) (k ^ (-2/100 : ℝ)) := by
    have h₁ := g.tails hp h hk hh hx hu (j := j+1) hj
    have h₂ := (wins k _).ap₁ ((one_step h.mid).ap₁
      (g.tails hp h hk hh hx hu (hj.mono fun e => le_of_lt e)))
    apply (h₁.add h₂).congr
    exact .of_forall (by
      intro
      unfold f
      rw [map_sub, map_sub, pow_succ', Module.End.mul_apply, ← add_sub_assoc, sub_add_cancel]
      rfl)
  have e := compare (fun _ => g.cost) hc
  simp only [f, pow_zero, Module.End.one_apply] at e
  exact ((e.trans (by ugrow [hk, hh, g.span hp])).add
    (g.decay.ap_one (.of_ball hu))).congr (.of_forall (sub_add_cancel ..))

end Win
end

/-- Win in each high annulus implies long-term decay with a loss of 0.009.
At low frequency a single step suffices by high-pass suppression. -/
lemma wins_growth (hp : 1 ≤ P) (h : WeakGrowth b P T)
    (hf : RBd b.Little (vsob 1) 1 T 1)
    (hw : ∀ k : Hy ℝ, Ev (0 < k) → 1 ≺[b] k → ∃ n : Hy ℕ, Win b P T k n) :
    Growth b P (-3) 1 (vsob (-0.009)) T := by
  apply restart (s := -1/1000) (by norm_num) (one_step h.mid).maps
  · rw [← vsob_zero]
    exact Bd.id.wmono le_rfl (vsob_mono (by norm_num))
  intro m hm k hk x hx hu
  have hk' : Ev (0 < k) := hk.mono fun e => zero_lt_one.trans_le e
  by_cases hh : 1 ≺[b] k
  · obtain ⟨n, g⟩ := hw k hk' hh
    rcases ev_or.mp (.of_forall (le_total m n)) with hm' | hn
    · exact .inl ((g.short hp h hk' hh hx hu hm').trans_rel (g.afford hp hk' hh hm'))
    · exact .inr ⟨n, g.length, hn,
        (g.stop hp h hk' hh hx hu).trans_rel (g.afford hp hk' hh (.of_forall le_rfl))⟩
  · right
    refine ⟨1, .of_forall Nat.zero_lt_one, hm, ?_⟩
    simp only [pow_one]
    exact (hf.ap₁ (belt_more hk' hx hu)).trans (by ugrow [hk, hh, factor_pos P (-3)])

/-! ## Bounds up to an infinitesimal -/

/-- Comparison allowing a tiny absolute error. -/
def Leak (b : Budget) (x y : Hy ℝ) : Prop :=
  ∃ d : Hy ℝ, d ≺₀[b] 1 ∧ Ev (x ≤ y+d)

namespace Leak
variable {x y z u v : Hy ℝ}

lemma sub (h : Leak b x y) : max 0 (x-y) ≺[b] 1 := by
  obtain ⟨d, hd, he⟩ := h
  have hf : Ev (0 ≤ max 0 (x-y) ∧ max 0 (x-y) ≤ |d|) :=
    he.mono fun g => ⟨le_max_left .., max_le (abs_nonneg _)
      ((sub_le_iff_le_add'.mpr g).trans (le_abs_self _))⟩
  ugrow [hf, hd]

lemma of_sub (h : max 0 (x-y) ≺[b] 1) : Leak b x y :=
  ⟨max 0 (x-y), by ugrow [h], .of_forall (sub_le_iff_le_add'.mp (le_max_right ..))⟩

lemma le (h : Ev (x ≤ y)) : Leak b x y := ⟨0, by ugrow [], by simpa⟩

lemma refl (x : Hy ℝ) : Leak b x x := le (.of_forall le_rfl)

lemma trans (h : Leak b x y) (k : Leak b y z) : Leak b x z :=
  let ⟨d, hd, e⟩ := h
  let ⟨d', hd', e'⟩ := k
  ⟨d'+d, by ugrow [hd, hd'], by simpa only [← add_assoc] using!
    (filter_all _ => (¡e).trans (add_le_add_left ¡e' _))⟩

lemma of_tiny (h : x-y ≺₀[b] 1) : Leak b x y :=
  ⟨x-y, h, .of_forall (by intro; simp)⟩

lemma of_zero (h : x ≺₀[b] 1) : Leak b x 0 :=
  of_tiny (by simpa)

lemma of_square (h : Leak b (x^2) (y^2)) (hy : Ev (0 ≤ y)) : Leak b x y := by
  obtain ⟨d, hd, e⟩ := h
  refine ⟨Real.sqrt |d|, by ugrow [hd], ?_⟩
  filter_upwards [hy, e] with i hy e
  apply le_of_sq_le_sq _ (add_nonneg hy (Real.sqrt_nonneg _))
  refine e.trans ?_
  rw [add_sq, Real.sq_sqrt (abs_nonneg _)]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_abs_self _)

lemma zero (h : Leak b x 0) (hx : Ev (0 ≤ x)) : x ≺₀[b] 1 := by
  obtain ⟨d, hd, e⟩ := h
  simp only [zero_add] at e
  ugrow [hx, hd, e]

lemma add (h : Leak b x y) (k : Leak b u v) : Leak b (x+u) (y+v) :=
  let ⟨d, hd, e⟩ := h
  let ⟨d', hd', e'⟩ := k
  ⟨d+d', by ugrow [hd, hd'], filter_all _ =>
    (add_le_add ¡e ¡e').trans_eq (add_add_add_comm ..)⟩

lemma mul (h : Leak b x y) (hz : Ev (0 ≤ z)) (hc : z ≲[b] 1) :
    Leak b (z*x) (z*y) :=
  let ⟨d, hd, e⟩ := h
  ⟨z*d, by ugrow [hd, hc],
    filter_all _ => (mul_le_mul_of_nonneg_left ¡e ¡hz).trans_eq (mul_add ..)⟩

lemma lt {s t : ℝ} (h : Leak b x s) (hst : s < t) : Ev (x ≤ t) := by
  obtain ⟨d, hd, e⟩ := h
  have g : Ev (d ≤ t-s) := by ugrow [hd, sub_pos.mpr hst]
  exact filter_all _ => (¡e).trans (le_sub_iff_add_le'.mp ¡g)

end Leak

/-! ## Turning fixed-length bounds into operator bounds

The energy comparison gives a fixed-length estimate (`Caps`)
when the input qualifies (`Neutral`). Qualification requires
smallness with a small loss of derivatives, and in one case also
boundedness at the top. To use this estimate for operator bounds,
we pair it with a rough estimate gaining from the high pass at the
front (`Front`); this allows the input to be replaced by a slightly
wider high-frequency cut.

With no top bound required and no admissible ray, this gives a strong
decay rate even with inputs of *lower* regularity.
-/

structure Mode where
  b : Budget
  tol : Hy ℝ
  small : tol ≲[b] 1
  quiet : Prop

def Mode.core (b : Budget) : Mode := ⟨b,1,.refl _,False⟩

def Mode.rough : Mode := ⟨.base,1,.refl _,True⟩

structure Neutral (m : Mode) (x : Hy (Seq3 I)) : Prop where
  fits : Ev (Fits 1 x)
  tiny : RBall m.b.Little (vsob (-(2/5))) x m.tol
  bound : m.quiet → OBall m.b 1 x 1

def Caps (m : Mode) (T : Hy (Op3 I)) (c : ℝ) : Prop :=
  ∀ x : Hy (Seq3 I), Neutral m x →
    Neutral m (T x) ∧ Leak m.b (wnorm 1 (T x)) (c * wnorm 1 x)

/-- Rough bound at high-pass scale k. -/
def Front (b : Budget) (T : Hy (Op3 I)) (k : Hy ℝ) : Prop :=
  OBd b (vsob 1) 1 T (k ^ (-97/100 : ℝ))

structure Headroom (m : Mode) (k : Hy ℝ) : Prop where
  pos : Ev (0 < k)
  high : 1 ≺[m.b] k
  margin : k ^ (-1/5 : ℝ) ≲[m.b] m.tol

variable {m : Mode} {k : Hy ℝ} {x : Hy (Seq3 I)}

lemma core_room (hp : Ev (0 < k)) (hh : 1 ≺[b] k) : Headroom (.core b) k :=
  ⟨hp, hh, show _ ≲[b] 1 by ugrow [hp, hh]⟩

lemma rough_room (hp : Ev (0 < k)) (hh : 1 ≺[.base] k) : Headroom .rough k :=
  ⟨hp, hh, (core_room hp hh).margin⟩

section
variable {J : Type} {S : Hy (FOp 3 I J)} {r : ℝ}

lemma level (h : OrdOp b r S) (s t : ℝ) (hs : t + r ≤ s := by rarith) :
    OBd b (vsob s) (vsob t) S 1 :=
  let ⟨_, hc, e⟩ := h t
  ⟨_, e.mono (fun g => g.wmono (vsob_mono hs) le_rfl), hc⟩

lemma level_zero (h : OrdOp b 0 S) : OBd b 1 1 S 1 := by
  simpa only [vsob_zero] using level h 0 0

lemma Neutral.apply (hx : Neutral m x) (hs : OBd m.b 1 1 S 1)
    (hs' : OBd m.b (vsob (-(2/5))) (vsob (-(2/5))) S 1) :
    Neutral m (S x) :=
  ⟨filter_all _ => (¡hs.maps).ap ¡hx.fits,
   by simpa only [one_mul] using hs'.ap_right hx.tiny,
   fun h => hs.ap_one (hx.bound h)⟩

lemma Neutral.ordinal (hx : Neutral m x) (hs : OrdOp m.b 0 S) :
    Neutral m (S x) :=
  hx.apply (level_zero hs) (level hs _ _)

end

lemma Neutral.congr (hx : Neutral m x) {y : Hy (Seq3 I)} (he : Ev (x = y)) :
    Neutral m y :=
  ⟨(hx.fits.and he).mono (fun g => g.2 ▸ g.1), hx.tiny.congr he,
    fun h => (hx.bound h).congr he⟩

lemma Neutral.thin (hx : Neutral m x) : RBall m.b.Little (vsob (-(2/5))) x 1 :=
  hx.tiny.trans m.small

section
variable {J K : Type} {u : Wt I} {v : Wt J} {w : Wt K}
variable {S : Hy (Op I J)} {U : Hy (Op J K)} {r : Hy ℝ}

/-- Compose when the left cost is one. -/
lemma join (hu : OBd b v w U 1) (hs : OBd b u v S r) :
    OBd b u w (U ∘ₗ S) r := by simpa only [one_mul] using hu.comp hs

/-- Compose when the right cost is one. -/
lemma join' (hu : OBd b v w U r) (hs : OBd b u v S 1) :
    OBd b u w (U ∘ₗ S) r := by simpa only [mul_one] using hu.comp hs

lemma chain_cost {i j : ℕ} (hij : i ≤ j) {V : Hy (ℕ → Op I I)}
    (h : ∀ l, i ≤ l → l < j → OBd b u u (V l) 1) :
    OBd b u u (chain V i j) 1 := by
  induction j, hij using Nat.le_induction with
  | base =>
    simp only [chain_self]
    exact .of_ball (.of_forall Bd.id)
  | succ j hij ih =>
    simp only [chain_succ _ hij]
    exact join (h j hij (Nat.lt_succ_self _)) (ih (fun l hl hlj => h l hl (by omega)))

end

namespace Front

lemma bd (h : Front b T k) : OBd b (vsob 1) 1 T (k ^ (-97/100 : ℝ)) := h

lemma tiny (h : Front b T k) (hp : Ev (0 < k)) (hh : 1 ≺[b] k) :
    RBd b.Little (vsob 1) 1 T 1 :=
  h.bd.trans_rel (by ugrow [hp, hh])

lemma push (h : Front b T k) {S : Hy (Op3 I)} (hs : OBd b 1 1 S 1) :
    Front b (S ∘ₗ T) k :=
  join hs h.bd

lemma chain_front {V : Hy (ℕ → Op3 I)} {n : ℕ} (hn : 0 < n)
    (h : ∀ l < n, OBd b 1 1 (V l) 1) (hf : Front b (V 0) k) :
    Front b (chain V 0 n) k := by
  simp only [chain_cons _ hn]
  exact hf.push (chain_cost hn (fun l _ => h l))

lemma win (hp : Ev (0 < k)) : Front b (window (I := I) k) k := by
  unfold Front
  rw [← vsob_zero]
  refine .of_ball ?_
  filter_upwards [hp] with i hp
  have hl : 0 < k ^ (97/100 : ℝ) := by positivity
  have hh : 0 < k ^ (103/100 : ℝ) := by positivity
  rw [show (-97/100 : ℝ) = 97/100 * (0-1) by norm_num, Real.rpow_mul hp.le]
  refine .of_unit_ball (fun x hx => ?_)
  simpa only [mul_one] using! belt_down hl zero_le_one
    (band_out _ hh x) ((bd_band ..).ap_one hx)

end Front

namespace Caps

variable {c : ℝ}

local notation "wLoss" => vsob (-0.009)

/-- Upgrade a cap, also allowing inputs in a rather large ball
with 0.009 loss (unless the mode requires a top bound). -/
lemma upgrade (h : Caps m T c) (hc : 0 ≤ c)
    (hr : Headroom m k) (hf : Front m.b T k)
    (hx : Ev (Fits 1 x)) (hx' : OBall m.b wLoss x (k ^ (1/10 : ℝ)))
    (hq : m.quiet → OBall m.b 1 x 1) :
    Ev (Fits 1 (T x)) ∧ Leak m.b (wnorm 1 (T x)) (c * wnorm 1 x) := by
  let t : Hy ℝ := k ^ (4/5 : ℝ)
  have ht : Ev (0 < t) := hr.pos.mono fun e => Real.rpow_pos_of_pos e _
  have low : RBall m.b.Little 1 (T (floorCut t x)) 1 :=
    (hf.bd.ap ((floor_up ht (-0.009) 1 (by norm_num)).ap hx')).trans_rel (by
      unfold t
      ugrow [hr.pos, hr.high])
  have ceilBd : OBd m.b 1 1 (ceilCut (I := I) t) 1 := .of_ball (.of_forall (bd_ceil ..))
  have high : Neutral m (ceilCut t x) :=
    ⟨hx.mono fun e => e.proj _,
     ((ceil_down ht (-0.009) _ (by norm_num)).ap hx').trans_rel (by
       unfold t
       ugrow [hr.pos, hr.high, hr.margin]), fun e => ceilBd.ap_one (hq e)⟩
  obtain ⟨g, e⟩ := h _ high
  have add : Ev (Ball 1 (T x) (wnorm 1 (T (floorCut t x)) + wnorm 1 (T (ceilCut t x)))) := by
    filter_upwards [low.fits, g.fits] with i a b
    simpa only [← map_add, cut_add] using a.self.add b.self
  refine ⟨add.mono (fun a => a.fits), (Leak.le (add.mono fun a => a.wnorm_le)).trans ?_⟩
  refine ((Leak.of_zero low.norm).add e).trans (.le ?_)
  simp only [zero_add]
  exact hx.mono fun g => mul_le_mul_of_nonneg_left (g.self.proj _).wnorm_le hc

lemma strict (h : Caps m T c) (hc : 0 ≤ c) (hr : Headroom m k)
    (hf : Front m.b T k) {d : ℝ} (hd : c < d) :
    Ev (Bd 1 1 T d) := by
  refine Ev.mp ?_ (.of_forall Bd.of_unit_ball)
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hy : OBall m.b 1 x 1 := .of_ball hx
  have hy' : OBall m.b wLoss x (k ^ (1/10 : ℝ)) := by
    rw [← vsob_zero] at hy
    exact ((move_down 0 (-0.009) (by norm_num)).ap_one hy).trans (by ugrow [hr.pos, hr.high])
  obtain ⟨g, e⟩ := h.upgrade hc hr hf hy.fits hy' (fun _ => hy)
  have le : Ev (wnorm 1 (T x) ≤ d) :=
    (e.trans (.le (hx.mono fun g => mul_le_of_le_one_right hc g.wnorm_le))).lt hd
  exact (g.and le).mono fun y => y.1.self.mono y.2

lemma missing (h : Caps m T 0) (hq : ¬ m.quiet) (hr : Headroom m k) (hf : Front m.b T k)
    (ht : Ev (Maps wLoss wLoss T)) :
    Ev (Bd wLoss 1 T (k ^ (-1/10 : ℝ))) := by
  refine Ev.mp ?_ (ht.mono fun a => Bd.of_test a.byRows)
  unfold TestBd
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hx' => ?_
  let u : Hy ℝ := k ^ (1/10 : ℝ)
  have up : Ev (0 < u) := hr.pos.mono fun e => Real.rpow_pos_of_pos e _
  have hf' : Ev (Fits 1 (u • x)) := hx.mono fun e => ((e.fits 1).self.rsmul u).fits
  have hb : Ev (Ball wLoss (u • x) u) := by
    filter_upwards [up, hx'] with i hi hx'
    simpa only [mul_one, abs_of_pos hi] using hx'.rsmul u
  obtain ⟨g, e⟩ := h.upgrade le_rfl hr hf hf' (.of_ball hb) (fun q => (hq q).elim)
  simp only [zero_mul] at e
  filter_upwards [hr.pos, up, g, e.lt zero_lt_one] with i hp hi gi le
  rw [neg_div, Real.rpow_neg hp.le]
  have hm : T (u • x) = u • T x := map_smul (T.restrictScalars ℝ) u x
  simpa only [hm, abs_of_pos (inv_pos.mpr hi), mul_one, inv_smul_smul₀ hi.ne']
    using (gi.self.mono le).rsmul u⁻¹

end Caps

/-! ## Returning through frames

A signed step S serves as a model for an actual wave step U.
We require a decoding E with encoding D satisfying E D = id. Also
U E = E' S, but *only on fitting signed inputs*. This lets us use
an extension based on lower Sobolev levels on the signed side.
-/

section
variable {J : Type} {v : Wt J}

def Simulates (v : Wt J) (E E' : Op J I) (S : Op J J) (U : Op I I) : Prop :=
  Maps v v S ∧ ∀ y, Fits v y → E' (S y) = U (E y)

def Sim (v : Wt J) (E E' : Hy (Op J I)) (S : Hy (Op J J)) (U : Hy (Op I I)) : Prop :=
  Ev (Simulates v E E' S U)

namespace Simulates

variable {E E' E'' : Op J I}
variable {S S' : Op J J} {U U' : Op I I}

lemma comp (h' : Simulates v E' E'' S' U') (h : Simulates v E E' S U) :
    Simulates v E E'' (S' ∘ₗ S) (U' ∘ₗ U) :=
  ⟨h'.1.comp h.1, fun _ hy => (h'.2 _ (h.1.ap hy)).trans (congrArg U' (h.2 _ hy))⟩

lemma pow (h : Simulates v E E S U) (n : ℕ) : Simulates v E E (S^n) (U^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Bd.id.maps, fun _ _ => rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.comp h

lemma chained {E : ℕ → Op J I} {S : ℕ → Op J J} {U : ℕ → Op I I} {n : ℕ}
    (h : ∀ i < n, Simulates v (E i) (E (i+1)) (S i) (U i)) :
    Simulates v (E 0) (E n) (chain S 0 n) (chain U 0 n) := by
  induction n with
  | zero => rw [chain_self, chain_self]; exact ⟨Bd.id.maps, fun _ _ => rfl⟩
  | succ n ih =>
    rw [chain_succ _ (Nat.zero_le _), chain_succ _ (Nat.zero_le _)]
    exact (h n (Nat.lt_succ_self n)).comp (ih (fun i hi => h i (by omega)))

end Simulates

namespace Sim

variable {E E' E'' : Hy (Op J I)} {D : Hy (Op I J)}
variable {S S' : Hy (Op J J)} {U U' : Hy (Op I I)}

lemma mk (hs : Ev (Maps v v S))
    (he : ∀ y : Hy (Arr J), Ev (Fits v y) → Ev (E' (S y) = U (E y))) :
    Sim v E E' S U :=
  hs.and (ev_forall.mpr fun y => ev_imp.mpr (he y))

lemma comp (h' : Sim v E' E'' S' U') (h : Sim v E E' S U) :
    Sim v E E'' (S' ∘ₗ S) (U' ∘ₗ U) := by
  unfold Sim at *
  exact filter_all _ => (¡h').comp ¡h

lemma chained {E : Hy (ℕ → Op J I)} {S : Hy (ℕ → Op J J)} {U : Hy (ℕ → Op I I)}
    {n : Hy ℕ}
    (h : ∀ i : Hy ℕ, Ev (i < n) → Sim v (E i) (E (i+1)) (S i) (U i)) :
    Sim v (E 0) (E n) (chain S 0 n) (chain U 0 n) := by
  unfold Sim
  refine Ev.mp ?_ (.of_forall Simulates.chained)
  exact ev_forall.mpr fun i => ev_imp.mpr (h i)

variable {u u' : Wt I} {v' : Wt J}

lemma cost {r : Hy ℝ} (h : Sim v E E' S U)
    (he : Ev (∀ x, E (D x) = x))
    (hd : OBd b u v D 1) (he' : OBd b v' u' E' 1)
    (hs : OBd b v v' S r) :
    OBd b u u' U r := by
  unfold Sim at h
  refine (join he' (join' hs hd)).congr_ap (fun x hx => ?_)
  filter_upwards [h, he, (hd.ap_one hx).fits] with i h he g
  simp only [LinearMap.comp_apply, h.2 _ g, he]

lemma growth {r : ℝ} (h : Sim v E E S U)
    (he : Ev (∀ x, E (D x) = x))
    (hd : OBd b u v D 1) (he' : OBd b v' u' E 1)
    (hs : Growth b P r v v' S) :
    Growth b P r u u' U := by
  unfold Sim at h
  exact Growth.of_pow fun n =>
    cost (h.mono fun g => g.pow n) he hd he' (hs.pow n)

end Sim
end

/-! ## Shifting the level -/

def rung (s : ℝ) : Op3 I := weightOp (vsob s)

lemma rung_neg (s : ℝ) (x : Seq3 I) : rung s (rung (-s) x) = x := by
  rw [rung, rung, vsob_neg, weightOp_cancel_inv_left]

lemma neg_rung (s : ℝ) (x : Seq3 I) : rung (-s) (rung s x) = x := by
  rw [rung, rung, vsob_neg, weightOp_inv_cancel_left]

lemma rung_up (s t : ℝ) : OBd b (vsob (t+s)) (vsob t) (rung (I := I) s) 1 := by
  rw [vsob_add]
  exact .of_ball (.of_forall (bd_weightOp ..))

lemma rung_down (s t : ℝ) : OBd b (vsob t) (vsob (t+s)) (rung (I := I) (-s)) 1 := by
  simpa using rung_up (I := I) (b := b) (-s) (t+s)

lemma raised (s : ℝ) (S : Op3 I) :
    liftSob s S = rung s ∘ₗ S ∘ₗ rung (-s) := rfl

lemma raise_comp (s : ℝ) (S U : Op3 I) :
    liftSob s (S ∘ₗ U) = liftSob s S ∘ₗ liftSob s U := by
  exact LinearMap.ext fun _ => by simp only [raised, LinearMap.comp_apply, neg_rung]

lemma raise_pow (s : ℝ) (S : Op3 I) (n : ℕ) :
    liftSob s (S^n) = liftSob s S ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact LinearMap.ext (rung_neg s)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (raise_comp ..).trans (congrArg (· ∘ₗ _) ih)

lemma raise {s t u : ℝ} {c : Hy ℝ}
    (h : OBd b (vsob (t+s)) (vsob (u+s)) T c) :
    OBd b (vsob t) (vsob u) (liftSob s T) c :=
  join (rung_up s u) (join' h (rung_down s t))

lemma raise_growth {s r : ℝ} (h : Growth b P r 1 1 (liftSob s T)) :
    Growth b P r (vsob s) (vsob s) T := by
  obtain ⟨_, hc, hg⟩ := h
  refine ⟨_, hc, ?_⟩
  simp only [Grows, ← raise_pow] at hg
  simpa only [Grows, liftSob, bd_weightOp_comp_iff, bd_comp_weightOp_iff,
    one_mul, one_div, vsob_neg, inv_inv] using hg

/-! ## Margins at the logarithmic stopping time

Enlarge the budget to absorb logarithmic losses. -/

structure Duration (b : Budget) (p r : ℝ) (k : Hy ℝ) (n : Hy ℕ) : Prop where
  period : 1 ≤ p
  rate : 10^12 ≤ r
  pos : Ev (0 < k)
  high : 1 ≺[b] k
  log : Real.log k ≲[b] 1
  eqn : Ev (n = ⌈100 * Real.log k / (r*p)⌉₊)

namespace Duration

variable {p r : ℝ} {n : Hy ℕ} (h : Duration b p r k n)
include h

lemma big_log (x : ℝ) : Ev (x ≤ Real.log k) := by
  have hx : Ev (Real.exp x ≤ k) := by ugrow [h.pos, h.high]
  filter_upwards [hx, h.pos] with _ he hk using (Real.le_log_iff_exp_le hk).mpr he

lemma product : 10^12 ≤ r * p :=
  h.rate.trans (le_mul_of_one_le_right (by rarith [h.rate]) h.period)

lemma product_pos : 0 < r * p := by rarith [h.product]

lemma lower : Ev (100 * Real.log k ≤ n * (r*p)) :=
  h.eqn.mono fun he => by
    rw [he, ← div_le_iff₀ h.product_pos]
    apply Nat.le_ceil

lemma upper : Ev (n * (r*p) ≤ 200 * Real.log k) := by
  filter_upwards [h.eqn, h.big_log (r*p)] with _ he hb
  have hn : (n : ℝ) - 1 ≤ 100 * Real.log k / (r*p) := by
    rw [he, sub_le_iff_le_add]
    apply (Nat.ceil_lt_add_one _).le
    exact div_nonneg (by rarith [hb, h.product_pos]) h.product_pos.le
  rarith [hb, h.product_pos, (le_div_iff₀ h.product_pos).mp hn]

lemma long (m : ℕ) : Ev (m ≤ n) := by
  filter_upwards [h.lower, h.big_log ((m:ℝ) * (r*p)/100)] with _ hl hb
  have : (m : ℝ) ≤ (n : ℝ) := by
    apply le_of_mul_le_mul_right _ h.product_pos
    rarith [hl, hb]
  exact_mod_cast this

lemma large : 1 ≺ ↑n := by
  rintro ⟨C,-,hn⟩
  obtain ⟨m,hm⟩ := exists_nat_gt C
  obtain ⟨i,hi,hle⟩ := (hn.and (h.long m)).exists
  rw [abs_one, mul_one, abs_of_nonneg (Nat.cast_nonneg _)] at hi
  exact (hm.trans_le (Nat.cast_le.mpr hle)).not_ge hi

lemma cheap : ↑n ≲[b] 1 := by
  ugrow [h.log, h.upper, h.product_pos,
    show Ev (0 ≤ (n : ℝ)) from .of_forall (Nat.cast_nonneg _)]

lemma grow : Ev (factor p 3 ^ n ≤ k ^ (1/1000000 : ℝ)) := by
  filter_upwards [h.pos, h.upper] with _ hk hu
  rw [← exp_eq, Real.rpow_def_of_pos hk, Real.exp_le_exp]
  have hc : 600000000 ≤ r := by rarith [h.rate]
  have hn : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) (by rarith [h.period])
  rarith [hu, mul_le_mul_of_nonneg_right hc hn]

lemma one : Ev (1 ≤ k) := by ugrow [h.pos, h.high]

lemma grow' : Ev (factor p 3 ^ n ≤ k ^ (1/100000 : ℝ)) :=
  (h.grow.and h.one).mono fun e =>
    e.1.trans (Real.rpow_le_rpow_of_exponent_le e.2 (by rarith))

lemma words : Ev (3 ^ n ≤ k ^ (1/100000 : ℝ)) := by
  refine h.grow'.mono fun hg => le_trans ?_ hg
  exact pow_le_pow_left₀ (by norm_num)
    (le_trans (by rarith [h.period]) (Real.add_one_le_exp _)) _

lemma squeeze : Ev (∀ l : ℕ, n ≤ 10*l →
    (2 * Real.exp (-0.8 * r * p))^l ≤ k ^ (-4 : ℝ)) := by
  have ht : 2 * Real.exp (-0.8 * r * p) ≤ Real.exp (-(r*p)/2) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (-0.8 * r * p) :=
        mul_le_mul_of_nonneg_right
          (by rarith [Real.add_one_le_exp 1])
          (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [h.product]
  filter_upwards [h.lower, h.pos, h.big_log 0] with _ hl hk hb l hle
  refine (pow_le_pow_left₀ (by positivity) ht l).trans ?_
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hk, Real.exp_le_exp]
  have he : (n:ℝ) ≤ 10*l := by exact_mod_cast hle
  rarith [hl, hb, mul_le_mul_of_nonneg_right he h.product_pos.le]

lemma decay : Ev (factor p (-r)^n ≤ k ^ (-100 : ℝ)) := by
  filter_upwards [h.lower, h.pos] with _ hl hk
  rw [← exp_eq, Real.rpow_def_of_pos hk, Real.exp_le_exp]
  rarith [hl]

lemma timing {D : Hy ℝ} (hw : Ev (n * D ≤ 1/100)) :
    Timing b p r D k n :=
  ⟨h.pos, h.high, h.large, h.cheap, hw, h.words, h.squeeze⟩

lemma late {a D : Hy ℝ}
    (hf : Ev (1/100 < n * D))
    (ha : Ev (1 ≤ a ∧ D * Real.log (max a 2) ≤ r * p / 10^5)) :
    Ev (a ≤ k ^ (1/2 : ℝ)) := by
  filter_upwards [hf, ha, h.upper, h.pos, h.big_log 0] with i hf ha hu hp hb
  refine (le_max_left a 2).trans ?_
  rw [Real.rpow_def_of_pos hp, ← Real.log_le_iff_le_exp
    (two_pos.trans_le (le_max_right a 2))]
  have he : 0 ≤ Real.log (max a 2) := Real.log_nonneg (ha.1.trans (le_max_left ..))
  rarith [hu, hb, mul_le_mul_of_nonneg_right hf.le he,
    mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg n)]

omit h in
lemma exists_more (hp : 1 ≤ p) (hr : 10^12 ≤ r)
    (hk : Ev (0 < k)) (hh : 1 ≺[b] k) :
    ∃ b' ≥ b, ∃ m : Hy ℕ, Duration b' p r k m := by
  have hv : Huge 0 k := by
    intro x hx
    obtain ⟨a,e⟩ := std_zero_iff.mp hx
    ugrow [hk, hh, e]
  rcases total_of (· ≤ ·) b (Budget.subpow 0 k) with he | he
  · exact ⟨_, he, _, hp, hr, hk, hv.one_strict, hv.log_subpow, .of_forall rfl⟩
  · exact ⟨_, le_rfl, _, hp, hr, hk, hh, hv.log_subpow.mono he, .of_forall rfl⟩

lemma early_cost {u : Wt I} {S : Hy (Op I I)} {j : Hy ℕ} (hj : Ev (j ≤ n))
    (hs : OBd b u u S (factor p 3 ^ j)) :
    Ev (Bd u u S (k ^ (1/100000 : ℝ))) := by
  have he : Ev (0 ≤ factor p 3 ^ j ∧ factor p 3 ^ j ≤ k ^ (1/1000000 : ℝ)) := by
    filter_upwards [hj, h.grow] with i hj hg
    have hu : 1 ≤ factor p 3 := Real.one_le_exp (by rarith [h.period])
    exact ⟨pow_nonneg (zero_le_one.trans hu) _, (pow_le_pow_right₀ hu hj).trans hg⟩
  obtain ⟨c, hc, hc'⟩ := hs
  have le : Ev (c ≤ k ^ (1/100000 : ℝ)) := by ugrow [hc', he, h.pos, h.high]
  exact (hc.and le).mono fun g => Bd.mono g.1 g.2

lemma final_cost {u : Wt I} {S : Hy (Op I I)}
    (hs : OBd b u u S (factor p (-r) ^ n)) :
    Ev (Bd u u S (k ^ (-1/200 : ℝ))) := by
  obtain ⟨c, hc, hc'⟩ := hs
  have e : Ev (0 ≤ factor p (-r) ^ n) := .of_forall (pow_nonneg (factor_pos ..).le _)
  have le : Ev (c ≤ k ^ (-1/200 : ℝ)) := by ugrow [hc', h.decay, h.pos, h.high, e]
  exact (hc.and le).mono fun g => Bd.mono g.1 g.2

end Duration

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Proof
