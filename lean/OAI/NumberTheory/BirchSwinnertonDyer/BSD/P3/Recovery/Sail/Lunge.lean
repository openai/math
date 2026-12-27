module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail.Radius

/-!
# Connector windows and costs for the remote recurrence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail

open Stars P2 P4 Real Set Filter
open scoped NNReal Topology

variable {F : Level} {γ : F.G} {p q : Window} {v : Place ℚ}

variable {x y : ℝ}

abbrev ceiling (x : ℝ) := exp (-x/8)
abbrev decay (x : ℝ) := exp (7*x/8)

lemma ceiling_anti : Antitone ceiling := fun _ _ h => exp_le_exp.mpr (by linarith)

lemma ceiling_add (x y : ℝ) : ceiling (x+y) = ceiling x * ceiling y := by
  unfold ceiling; rw [← exp_add]; congr 1; ring

lemma exp_ceiling (x : ℝ) : exp x * ceiling x = decay x := by
  unfold ceiling decay; rw [← exp_add]; congr 1; ring

structure Current (x : ℝ) (p : Window) : Prop where
  band : ∀ t, 0 < p t → t ∈ Icc x (x+0.1)
  under : ∀ t, p t ≤ ceiling t

lemma Current.max (h : Current x p) (t) : p t ≤ ceiling x := by
  rcases (p.nonneg t).eq_or_lt with e|e
  · exact e.ge.trans (exp_pos _).le
  exact (h.under t).trans (ceiling_anti (h.band t e).1)

def hill (a b d : ℝ) : Window where
  toFun := ceiling * (Window.plateau a b d).toFun
  nonneg' _ := mul_nonneg (exp_pos _).le (Window.nonneg ..)
  smooth' := ContDiff.mul (by unfold ceiling; fun_prop) (Window.smooth' _)
  compact' := (Window.compact' _).mul_left

lemma hill_band {a b d t : ℝ} (hd : 0 < d) (h : 0 < hill a b d t) :
    t ∈ Ioo (a-d) (b+d) :=
  (Window.plateau_pos hd).mp (pos_of_mul_pos_right h (exp_pos _).le)

lemma hill_under (a b d t : ℝ) : hill a b d t ≤ ceiling t :=
  mul_le_of_le_one_right (exp_pos _).le (Window.plateau_le_one ..)

lemma hill_top {a b d t : ℝ} (hd : 0 < d) (ht : t ∈ Icc a b) :
    hill a b d t = ceiling t := by
  simp [hill,Window.plateau_one hd ht]

/-- Connector window on x+[1.95,2.11]. -/
def bridge (x : ℝ) := hill (x+1.96) (x+2.1) 0.01

lemma bridge_band {t} (h : 0 < bridge x t) : t ∈ Icc (x+1.95) (x+2.11) := by
  obtain ⟨a,b⟩ := hill_band (by norm_num) h
  exact ⟨by linarith,by linarith⟩

lemma tendsto_ceiling : Tendsto ceiling atBot atTop :=
  tendsto_exp_atTop.comp ((tendsto_neg_atBot_atTop).atTop_div_const (by norm_num))

lemma covers_bridge {a : Window} (band : ∀ s, 0 < a s → s ∈ Ioo 1.96 2) :
    ∀ᶠ x in atBot, ∀ p, Current x p → Covers p.transpose a (bridge x) := by
  obtain ⟨M,hM⟩ := a.upper_bound
  have pos : 0 < ceiling 2 - exp (-1.96) := sub_pos.mpr (exp_lt_exp.mpr (by norm_num))
  filter_upwards [((tendsto_ceiling.comp (tendsto_atBot_add_const_right _ (0.1 : ℝ) tendsto_id)).const_mul_atTop
      pos).eventually (eventually_ge_atTop M)] with x hx
  intro p cur t s ht hs
  rw [Window.transpose_apply] at ht ⊢
  obtain ⟨l,u⟩ := cur.band _ (pos_of_mul_pos_right ht (exp_pos _).le)
  obtain ⟨l',u'⟩ := band s hs
  have avail : a s ≤ (ceiling s - exp (-s)) * ceiling (-t) := by
    refine ((hM s).trans hx).trans (mul_le_mul_of_nonneg ?_ (ceiling_anti u) pos.le (exp_pos _).le)
    exact sub_le_sub (ceiling_anti u'.le) (exp_le_exp.mpr (by linarith))
  rw [← mul_assoc, ← exp_add, show t-s + -t = -s by ring,
    bridge, hill_top (by norm_num) ⟨by linarith, by linarith⟩, sub_eq_add_neg, ceiling_add]
  rw [sub_mul,le_sub_iff_add_le] at avail
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cur.under _) (exp_pos _).le)).trans avail

private lemma delta_exists (h : p ≤ q) : ∃ m, q = p + m := by
  refine ⟨⟨q.toFun - p.toFun, fun t => sub_nonneg.mpr (h t),
    q.smooth.sub p.smooth, q.compact.sub p.compact⟩, ?_⟩
  ext t; exact (add_sub_cancel _ _).symm

/-- Remove window increment, tapered near each end of the removal range. -/
private lemma cut (q : Window) (a b : ℝ) :
    ∃ l ≤ q,
      (∀ t, 0 < l t → t ∈ Ioo (a-0.008) (b+0.008)) ∧
      ∀ t ∈ Icc a b, q t = l t := by
  refine ⟨q * Window.plateau a b 0.008,
    fun t => mul_le_of_le_one_right (q.nonneg _) (Window.plateau_le_one ..),
    fun t ht => (Window.plateau_pos (by norm_num)).mp (pos_of_mul_pos_right ht (q.nonneg t)),
    fun t ht => ?_⟩
  rw [Window.mul_apply,Window.plateau_one (by norm_num) ht,mul_one]

/-- Radius slack constant. -/
def slack : ℝ := (exp (-2.022) - exp (-2.038))/2

lemma slack_pos : 0 < slack :=
  half_pos (sub_pos.mpr (exp_lt_exp.mpr (by norm_num)))

private lemma measure_bridge (x : ℝ) : (bridge x).mass ≤ ceiling x := by
  have high : ∀ t ∈ Icc (x+1.95) (x+2.11), bridge x t ≤ ceiling x :=
    fun _ h => (hill_under ..).trans (ceiling_anti (by linarith [h.1]))
  refine (mass_span (by linarith) (fun _ h => bridge_band h) high).trans ?_
  exact mul_le_of_le_one_left (exp_pos _).le (by linarith)

lemma no_wrap {s : ℝ} (l : 0 < s) (h : s < stride v) (k : ℤ) :
    s ≠ k * stride v := by
  rintro rfl
  have pos : 0 < stride v := l.trans h
  have kp : 0 < k := by exact_mod_cast pos_of_mul_pos_left l pos.le
  have c : (1:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr kp
  exact h.not_ge (le_mul_of_one_le_left pos.le c)

private lemma split_fee {l r : Window} (small : l+r ≤ bridge x)
    (left : ∀ t, 0 < l t → t ∈ Ioo (x+1.942) (x+2.022))
    (right : ∀ t, 0 < r t → t ∈ Ioo (x+2.038) (x+2.118)) :
    Cheap v (slack⁻¹ * decay x) γ l r := by
  let z := exp (-x) * (exp (-2.022) + exp (-2.038))/2
  apply cheap_radius (mul_pos (exp_pos (-x)) slack_pos) (show 0 ≤ z by unfold z; positivity)
  · intro t h
    have a := exp_le_exp.mpr (show -x + -2.022 ≤ -t by linarith [(left _ h).2])
    rw [exp_add] at a
    exact (show z + exp (-x) * slack = _ by unfold z slack; ring).trans_le a
  · intro t h
    have a := exp_le_exp.mpr (show -t ≤ -x + -2.038 by linarith [(right _ h).1])
    rw [exp_add] at a
    apply a.trans_eq
    unfold z slack; ring
  · intro s t hs ht
    obtain ⟨_,_⟩ := left _ hs
    obtain ⟨_,_⟩ := right _ ht
    exact no_wrap (by linarith) (by linarith [stride_lower v])
  · rw [← Window.mass_add]
    apply ((Window.mass_mono small).trans (measure_bridge x)).trans_eq
    rw [← exp_ceiling, exp_neg]
    have := slack_pos
    field_simp

lemma split (F : Level) (v : Place ℚ) (x : ℝ) :
    ∃ l m r : Window,
      bridge x = l+m+r ∧ Current (x+1.95) (l+m) ∧ Current (x+2.014) (m+r) ∧
      ∀ γ : F.G, Cheap v (slack⁻¹ * decay x) γ l r := by
  obtain ⟨l,le_l,b_l,full_l⟩ := cut (bridge x) (x+1.95) (x+2.014)
  obtain ⟨r,le_r,b_r,full_r⟩ := cut (bridge x) (x+2.046) (x+2.11)
  have small : l + r ≤ bridge x := by
    intro t
    rw [Window.add_apply]
    rcases (l.nonneg t).eq_or_lt with e|e
    · rw [← e,zero_add]; exact le_r t
    rcases (r.nonneg t).eq_or_lt with f|f
    · rw [← f,add_zero]; exact le_l t
    linarith [(b_l t e).2,(b_r t f).1]
  obtain ⟨m,e⟩ := delta_exists small
  rw [add_right_comm] at e
  have L : l+m ≤ bridge x := by rw [e]; exact le_add_of_nonneg_right r.zero_le
  have R : m+r ≤ bridge x := by rw [e,add_assoc]; exact le_add_of_nonneg_left l.zero_le
  refine ⟨l,m,r,e,⟨?_,fun t => (L t).trans (hill_under ..)⟩,
    ⟨?_,fun t => (R t).trans (hill_under ..)⟩,fun γ => split_fee small ?_ ?_⟩
  · intro t h
    obtain ⟨a,b⟩ := bridge_band (h.trans_le (L t))
    refine ⟨a,?_⟩
    by_contra! u
    have f := full_r _ ⟨by linarith,b⟩
    rw [e,Window.add_apply] at f
    linarith
  · intro t h
    obtain ⟨a,b⟩ := bridge_band (h.trans_le (R t))
    refine ⟨?_,by linarith⟩
    by_contra! u
    have f := full_l _ ⟨a,u.le⟩
    rw [e,add_assoc,Window.add_apply] at f
    linarith
  · convert b_l using 4 <;> ring
  · convert b_r using 4 <;> ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sail
