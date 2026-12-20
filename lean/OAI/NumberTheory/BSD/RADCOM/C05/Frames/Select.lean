module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.SelectScore
import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Score
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Bipartite

/-!

# Dense frame selection

A product-weight argument meets the test requirements and moment
bounds uniform in number of columns. We obtain output frames in
the requested dense set.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

variable {l : ℕ}

section

variable {A : Arena κ}

namespace Arena

variable (A)

/-- Entry statistic (also accounts for the norm). -/
def stat (j) (v) := A.moment j v + ‖v‖ ^ 2

/-- Weight for a finite list of moment bounds. -/
def weight (a : ℕ → ℝ) (k : ℕ) (v) :=
  max (1 - ∑ j ∈ Finset.range k, a j * A.stat j v) 0

theorem weight_nn (a k v) : 0 ≤ A.weight a k v := le_max_right ..

variable [A.Valid]

theorem stat_nn (j v) : 0 ≤ A.stat j v := add_nonneg (moment_nonneg ..) (sq_nonneg _)

@[fun_prop] theorem ple_stat (j) : Pleasant (A.stat j) := by unfold stat; fun_prop

@[fun_prop] theorem cont_stat (j) : Continuous (A.stat j) :=
  (cont_moment _).add (by fun_prop)

@[fun_prop] theorem ple_weight (a k) : Pleasant (A.weight a k) := by unfold weight; fun_prop

@[fun_prop] theorem cont_weight (a k) : Continuous (A.weight a k) := by unfold weight; fun_prop

theorem weight_le {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (k v) : A.weight a k v ≤ 1 :=
  max_le (sub_le_self _ (Finset.sum_nonneg fun j _ =>
    mul_nonneg (ha j).le (A.stat_nn ..))) zero_le_one

theorem of_weight {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {k v}
    (h : A.weight a k v ≠ 0) {j} (hj : j < k) :
    A.stat j v ≤ 1 / a j := by
  by_contra! hn
  apply h
  have hone : 1 ≤ a j * A.stat j v := by
    rw [mul_comm]; exact (div_le_iff₀ (ha j)).mp hn.le
  exact max_eq_right (sub_nonpos.mpr (hone.trans <|
    Finset.single_le_sum (f := fun i => a i * A.stat i v)
      (fun i _ => mul_nonneg (ha i).le (A.stat_nn ..)) (Finset.mem_range.mpr hj)))

end Arena

namespace Shape

variable {m : ℕ} (p : Shape A m)

/-- Product weight across entries. -/
def mass (a : ℕ → ℝ) (k : ℕ) (w : Col m l) :=
  ∏ x, ∏ y, A.weight a k (p.entry w x y)

@[fun_prop] theorem ple_entry (x y : Fin l) : Pleasant (fun w => p.entry w x y) := by
  unfold entry; fun_prop

@[fun_prop] theorem cont_entry (x y : Fin l) : Continuous (fun w => p.entry w x y) :=
  Fast.cont_bilin _ (by fun_prop) (by fun_prop)

variable [A.Valid]

@[fun_prop] theorem ple_mass (a k) : Pleasant (p.mass (l := l) a k) := by
  unfold mass; fun_prop

@[fun_prop] theorem cont_mass (a k) : Continuous (p.mass (l := l) a k) := by
  unfold mass; fun_prop

theorem mass_le {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (k) (w : Col m l) :
    p.mass a k w ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => Finset.prod_nonneg fun _ _ => A.weight_nn ..)
    (fun _ _ => Finset.prod_le_one₀ (fun _ _ => A.weight_nn ..) (fun _ _ => A.weight_le ha ..))

theorem of_mass {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {k} {w : Col m l}
    (h : 0 < p.mass a k w) (x y) {j} (hj : j < k) :
    A.stat j (p.entry w x y) ≤ 1 / a j := by
  have := h.ne'
  simp only [mass, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at this
  exact A.of_weight ha (this x y) hj

theorem avg_mass (l : ℕ) {a : ℕ → ℝ} {k}
    (h : ∑ j ∈ Finset.range k, a j * (p.M j + p.S) ≤ 1/2) :
    (1/2 : ℝ)^(l*l) ≤ avg (gauss (Col m l)) (p.mass a k) := by
  have hl : 1/2 ≤ avg (gauss _) (fun z => A.weight a k (p.c z)) := by
    have hh := amono (gauss _) (fun z =>
      show 1 - (∑ j ∈ Finset.range k, a j * A.stat j (p.c z)) ≤ A.weight a k (p.c z)
        from le_max_left ..)
    simp only [Arena.stat, avg_pull] at hh
    unfold M S at h
    linarith
  exact (pow_le_pow_left₀ (by norm_num) hl _).trans
    (bipartite (by fun_prop) (fun z => A.weight_nn a k (p.c z)) l l)

end Shape

namespace Plan

variable {m : ℕ} (p : Plan A m)
  (α : ℝ) (a : ℕ → ℝ) (k : ℕ) (s : Finset (Test l))

/-- Positivity of reward is an open finite requirement. -/
def reward (w : Col m l) :=
  p.mass a k w - ((k : ℝ) + 1) * ∑ q ∈ s, p.cost α q w

theorem reward_send (w) :
    (Plan.init A p.h).reward α a k s (p.send w) = p.reward α a k s w := by
  simp only [reward, p.cost_send]
  rfl

variable [A.Valid]

@[fun_prop] theorem ple_reward : Pleasant (p.reward α a k s) := by
  unfold reward; fun_prop

@[fun_prop] theorem cont_reward : Continuous (p.reward α a k s) := by
  unfold reward; fun_prop

theorem select {T : Set (Col A.r l)} (ht : Dense T)
    (h : 0 < avg (gauss _) (p.reward α a k s)) :
    ∃ w : T, 0 < (Plan.init A p.h).reward α a k s w := by
  obtain ⟨w, hw⟩ : ∃ w, 0 < p.reward α a k s w := by
    by_contra! hn
    have hh := amono (gauss _) hn
    rw [avg_const] at hh
    exact h.not_ge hh
  obtain ⟨v,hv,hp⟩ := ht.exists_mem_open
    (isOpen_lt continuous_const ((Plan.init A p.h).cont_reward α a k s))
    ⟨p.send w, (p.reward_send ..).symm ▸ hw⟩
  exact ⟨⟨v,hv⟩,hp⟩

variable {p α a k s}

omit [A.Valid] in
theorem mass_pos {w} (h : 0 < p.reward α a k s w) : 0 < p.mass a k w := by
  rw [reward, sub_pos] at h
  exact lt_of_le_of_lt (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => p.cost_nn ..)) h

theorem cost_le (ha : ∀ j, 0 < a j) {w} (h : 0 < p.reward α a k s w)
    {q} (hq : q ∈ s) :
    ((k : ℝ) + 1) * p.cost α q w ≤ 1 := by
  rw [reward, sub_pos] at h
  refine le_trans ?_ (h.le.trans (p.mass_le ha k w))
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => p.cost α j w)
      (fun _ _ => p.cost_nn ..) hq) (by positivity)

end Plan

end

variable {u : Line} {A : ℕ → Arena κ} [∀ n, (A n).Valid]
  {m : ℕ → ℕ} {p : Plans A m}

namespace Ready

variable (h : Ready u p)
include h

/-- Coefficients allowing finite selection. -/
theorem coefficients :
    ∃ a : ℕ → ℝ, (∀ j, 0 < a j) ∧
      ∀ (l k : ℕ) (s : Finset (Test l)), ∀ᶠ n in u.l,
        0 < avg (gauss _) ((p n).reward (p.alpha u) a k s) := by
  have hb (j : ℕ) : u.g (fun n => (p n).M j + (p n).S) ≼ 1 := by
    gtrop u [h.moment j, h.S]
  obtain ⟨a,ha,hm⟩ := u.weights hb (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨a,ha,fun l k s => ?_⟩
  have hc : u.g (fun n => ∑ q ∈ s, avg (gauss _) ((p n).cost (p.alpha u) q)) ≺ 1 := by
    rw [Line.g_sum]
    exact Line.sum_much fun q _ => h.cost q
  let b := (1/2 : ℝ)^(l*l)
  have hb : 0 < b := by unfold b; positivity
  have hw : ∀ᶠ n in u.l, b ≤ avg (gauss (Col (m n) l)) ((p n).mass a k) :=
    (hm k).mono fun n hn => (p n).avg_mass l hn
  apply u.lt_iff.mp
  unfold Plan.reward
  gtrop u [hb, hw, hc] with [avg_pull]

end Ready

/-- From any sequence positive on the diagonal. -/
theorem pass_diag
    {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {α : ℝ}
    {k : ℕ → ℕ} (hk : Tendsto k u.l atTop)
    {s : ℕ → Finset (Test l)} (hs : Tendsto s u.l atTop)
    {w : FramesOn m l}
    (h : ∀ᶠ n in u.l, 0 < (p n).reward α a (k n) (s n) (w n)) :
    Pass u p α w ∧
    ∀ j x y, ∀ᶠ n in u.l, (A n).moment j ((p n).entry (w n) x y) ≤ 1 / a j := by
  have hm j x y : ∀ᶠ n in u.l,
      (A n).stat j ((p n).entry (w n) x y) ≤ 1 / a j := by
    filter_upwards [h, hk.eventually (eventually_gt_atTop j)] with n hn hj
    exact (p n).of_mass ha (Plan.mass_pos hn) x y hj
  refine ⟨Pass.of_cost ?_ ?_, fun j x y =>
    (hm j x y).mono fun n hn => (le_add_of_nonneg_right (sq_nonneg _)).trans hn⟩
  · intro x y
    gtrop u [hm 0 x y,
      fun n => moment_nonneg 0 ((p n).entry (w n) x y), ha 0] with [Arena.stat]
  · intro q
    have hc : ∀ᶠ n in u.l, ((k n : ℝ) + 1) * (p n).cost α q (w n) ≤ 1 := by
      filter_upwards [h, hs.eventually (eventually_ge_atTop {q})] with n hn hq
      exact Plan.cost_le ha hn (hq (Finset.mem_singleton_self _))
    gtrop u [hc, u.infinite hk, fun n => Nat.cast_nonneg (α := ℝ) (k n),
      fun n => (p n).cost_nn α q (w n)]

theorem Ready.select (h : Ready u p) :
    ∃ M : ℕ → ℝ,
      ∀ (l : ℕ) (T : (n : ℕ) → Set (Col (A n).r l)), (∀ n, Dense (T n)) →
      ∃ W : FramesOn (fun n => (A n).r) l,
        (∀ n, W n ∈ T n) ∧ Output u.l A (p.alpha u) M (fun n => (p n).h) W := by
  classical
  obtain ⟨a,ha,hpos⟩ := h.coefficients
  refine ⟨fun j => 1 / a j, fun l T hT => ?_⟩
  let v : Filter (ℕ × Finset (Test l)) := atTop ×ˢ atTop
  obtain ⟨d,hd,hpos'⟩ := ((u.diag_self v).and (u.diag_eventually
    (.of_forall fun i => hpos l i.1 i.2))).exists
  have hne (n) : Nonempty (T n) := (hT n).nonempty.to_subtype
  obtain ⟨W,hW⟩ := u.choose (hpos'.mono fun n hn => (p n).select _ _ _ _ (hT n) hn)
  obtain ⟨hp,hm⟩ := pass_diag (p := Plans.init A (fun n => (p n).h))
    (w := fun n => (W n).1) ha hd.fst hd.snd hW
  exact ⟨_, fun n => (W n).2, hp.output hm⟩

end OAI.NumberTheory.BSD.RADCOM.Frames
