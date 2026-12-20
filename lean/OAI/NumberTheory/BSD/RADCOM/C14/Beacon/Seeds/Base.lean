module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Seeds.Glow

/-!
# Initial movement

At the initial grid size, all chart profiles approximate a common,
unbinned grid score. A digit shear makes a whole coordinate independent,
so displacement d₂ is large. Pass to d₁ on rounded profiles and fold.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open OAI.NumberTheory.HeckeWeil.Information OAI.NumberTheory.ShaFiniteness Sheet Real

variable {W : Coh} [W.Metric] {G : Type} [AddCommGroup G] {D : ℕ}
  {σ : Type} {p : Polar W G D σ} {q : Param}
  {K : W.Book} {α α' : Type}

namespace Seed
open NFlag

abbrev Digit (q : Param) := ZMod (B q)

lemma digit_binary (q : Param) : Binary (Digit q) :=
  ⟨initialExp q, by rw [Nat.card_zmod, B_dyadic]⟩

def kick (q : Param) (t : G) (a : Digit q) : G := (a.val : ℤ) • t

variable (s : Seed p q)
  {U : Type} [AddCommGroup U] {n : ℕ}

def gap (l : Grid G n U) (e : K.Enc (Digit q × U)) (t : G) : ℝ :=
  (s.image e (fun x => l.val x.2)).d₁
    (s.image e (fun x => l.val x.2 + kick q t x.1))

private lemma d₂_cap {x y : Fl W} (h : x.host = y.host)
    (hx : x.InCap (-1) 1) (hy : y.InCap (-1) 1) :
    x.d₂ y ^ 2 ≤ (1 - (-1)) * x.d₁ y := by
  flag_at x.host at hx hy ⊢
  exact OAI.NumberTheory.HeckeWeil.AR.dist_sq_cap hx hy

variable [Coh.Book.Enc.Laws K] (e : K.Enc α)

-- Distance to the coarser reading via a complementary reading.
private lemma bin_error {γ : Type} [Finite γ] [Nonempty γ]
    (hc : Nat.card γ = B q ^ 2) {r : α → γ} (hr : Uniform r)
    {b : γ → Dig (H q)} (hb : Uniform b) :
    (e.scaled q r).d₂ (e.scaled q (b ∘ r)) ≤ 1e-26 := by
  have := e.finite
  have := e.nonempty
  let R := Slack γ (Dig (H q))
  let t : α → R := fun a => (hb.chart (r a)).2
  have he : (fun a => ((b ∘ r) a,t a)) = fun a => hb.chart (r a) := by
    ext a : 1
    exact Prod.ext (hb.chart_fst _).symm rfl
  have hj := (uniform_equiv hb.chart).comp hr
  have ht : Uniform t := (uniform_snd _ _).comp hj
  rw [← he] at hj
  have eq := e.scaled_joint q hj
  rw [he,e.scaled_map q hr hb.chart] at eq
  calc
    _ ≤ (e.scaled q t).size := by
      have H₂ := d₂_add (x := e.scaled q (b ∘ r)) (y := e.scaled q t)
        (w := (W.H e.box).anchor 0) (by wt) rfl (by wt)
      rwa [← eq, add_anchor (by wt), NFlag.shift_zero, d₂_self, zero_add,
        d₂_zero (by wt)] at H₂
    _ ≤ _ := by
      have card : B q ^ 2 = H q ^ 2 * Nat.card R := by
        rw [← hc, Nat.card_congr hb.chart, Nat.card_prod, card_dig]
      rw [e.size_scaled q ht]
      have c : (B q : ℝ)^2 = (H q : ℝ)^2 * Nat.card R := by exact_mod_cast card
      have hr1 : (1 : ℝ) ≤ Nat.card R := by exact_mod_cast Nat.card_pos (α := R)
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow, sq_sqrt (log_nonneg hr1), show (1e-26:ℝ)^2 = 1e-52 by norm_num]
      have re := refine_error q
      rwa [c, log_mul (pow_ne_zero _ (by exact_mod_cast NeZero.ne (H q))) (by linarith only [hr1]), add_sub_cancel_left] at re

variable [BackAPI]

private structure Approx (r : α → G) (x : Fl W) : Prop where
  host : x.host = W.H e.box
  usable : s.Usable r
  error (v : σ) : x.d₂ (s.profile e r v) ≤ 2e-26

private lemma accurate {γ : Type} [Finite γ] [Nonempty γ]
    (hc : Nat.card γ = B q ^ 2) {b : γ → G} (hb : s.Usable b)
    {r : α → γ} (hr : Uniform r) :
    Approx s e (b ∘ r) (e.scaled q r) := by
  have := e.finite
  have := e.nonempty
  have hu : s.Usable (b ∘ r) := fun v => (hb v).comp hr
  refine ⟨e.host_scaled q r,hu,fun v => ?_⟩
  apply (d₂_triangle (y := e.scaled q (s.label v ∘ b ∘ r)) (by wt) (by wt)).trans
  exact (add_le_add (bin_error e hc hr (hb v)) (s.profile_error e hu v)).trans (by norm_num)

private lemma fold_error {r : α → G} {x} (hx : Approx s e r x) (v : σ) :
    (s.image e r).d₁ (s.profile e r v) ≤ 4e-26 := by
  have g := s.good_profile e hx.usable
  rw [← s.valid.const e.register (g.test v)]
  refine s.valid.d₁ g.toFamily ⟨e.register, fun _ => g.test v⟩ (fun w => ?_)
  have := hx.host
  apply (d₁_le_d₂ ..).trans
  apply (d₂_triangle (y := x) (by wt) (by wt)).trans
  rw [d₂_comm (by wt)]
  exact (add_le_add (hx.error w) (hx.error v)).trans (by norm_num)

private lemma separation {r t : α → G} {x y}
    (hx : Approx s e r x) (hy : Approx s e t y)
    (far : x.d₂ y ^ 2 = 1e-16) (v : σ) :
    2e-17 ≤ (s.image e r).d₁ (s.image e t) := by
  have := hx.host
  have := hy.host
  have h₂ : 9e-9 ≤ (s.profile e r v).d₂ (s.profile e t v) := by
    have h : 1e-8 ≤ x.d₂ y := le_of_sq_le_sq (by rw [far]; norm_num) (d₂_nonneg ..)
    have a := d₂_triangle (x := x) (y := s.profile e r v) (z := y) (by wt) (by wt)
    have b := d₂_triangle (x := s.profile e r v) (y := s.profile e t v) (z := y)
      (by wt) (by wt)
    rw [d₂_comm (x := s.profile e t v) (by wt)] at b
    linarith only [a,b,h,hx.error v,hy.error v]
  have cap := d₂_cap (by wt) ((s.good_profile e hx.usable).small v)
    ((s.good_profile e hy.usable).small v)
  have := s.host_image e hx.usable
  have := s.host_image e hy.usable
  have a := d₁_triangle (x := s.profile e r v) (y := s.image e r)
    (z := s.profile e t v) (by wt) (by wt)
  rw [d₁_comm (y := s.image e r) (by wt)] at a
  have b := d₁_triangle (x := s.image e r) (y := s.image e t)
    (z := s.profile e t v) (by wt) (by wt)
  linarith only [pow_le_pow_left₀ (by norm_num) h₂ 2, cap, a, b,
    s.fold_error e hx v,s.fold_error e hy v]

private lemma two_copies (a : K.Enc (Digit q)) :
    ((a.prod a).scaled q Prod.fst).d₂ ((a.prod a).scaled q Prod.snd) ^ 2 = 1e-16 := by
  have hi := uniform_id (Digit q)
  rw [a.scaled_fst a q hi, a.scaled_snd a q hi, rr_eq, ll_eq]
  rw [d₂_mul_sq (a.scaled_pos q _) (by rw [host_anchor]; exact a.box_rk_pos) (by wt) (by wt)]
  have lb : (1 : ℝ) ≤ B q := by exact_mod_cast (NeZero.one_le : 1 ≤ B q)
  rw [a.mean_scaled q hi, mean_anchor a.box_rk_pos,
    d₂_comm (x := (W.H a.box).anchor 0) (by wt), d₂_zero (by wt),
    a.size_scaled q hi, Nat.card_zmod, mul_pow, sq_sqrt (log_nonneg lb), ← base_var q, log_pow]
  push_cast
  ring

private abbrev PairD (q : Param) := Digit q × Digit q
private abbrev Tri (q : Param) := PairD q × Digit q
private def first (x : Tri q) : PairD q := (x.1.1,x.2)
private def second (x : Tri q) : PairD q := (x.1.2,x.2)

private lemma independent (a : K.Enc (Digit q)) (b : PairD q → G)
    (hb : s.Usable b) (v : σ) :
    2e-17 ≤ (s.image ((a.prod a).prod a) (b ∘ first)).d₁
      (s.image ((a.prod a).prod a) (b ∘ second)) := by
  have hc : Nat.card (PairD q) = B q ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, sq]
  have hx := uniform_fst (Digit q) (Digit q)
  have hy := uniform_snd (Digit q) (Digit q)
  have hi := uniform_id (Digit q)
  refine s.separation _ (s.accurate _ hc hb (hx.prod hi))
    (s.accurate _ hc hb (hy.prod hi)) ?_ v
  unfold first second
  rw [(a.prod a).scaled_prod a q hx hi,(a.prod a).scaled_prod a q hy hi,
    d₂_mul_right (by wt) (a.scaled_pos q _)]
  exact two_copies a

private def rotate (j : PairD q ≃+ U) : Tri q ≃ Digit q × U where
  toFun x := (x.1.2 - x.1.1, j (first x))
  invFun y := let u := j.symm y.2; ((u.1,y.1 + u.1),u.2)
  left_inv x := by simp [first]
  right_inv y := by simp [first]

omit [BackAPI] [Coh.Book.Enc.Laws K] in
private lemma rotate_second (l : Grid G n U) (j : PairD q ≃+ U) (x : Tri q) :
    l.val (rotate j x).2 + kick q (l.val (j (1,0))) (rotate j x).1 =
      l.val (j (second x)) := by
  let d := x.1.2 - x.1.1
  change l.val (j (first x)) + (d.val : ℤ) • l.val (j (1,0)) = _
  rw [← map_zsmul, ← map_zsmul, ← map_add, ← map_add]
  have he : (d.val : ℤ) • ((1,0) : PairD q) = ((d,0) : PairD q) := by
    apply Prod.ext <;> simp
  rw [he]
  congr 2
  simp [first,second,d]

variable [Finite U]

omit [BackAPI] in
lemma usable_grid (l : Grid G n U) (hn : n ∣ D) (hH : H q ∣ n) :
    s.Usable l.val := by simpa using s.usable_translate l hn hH 0

omit [BackAPI] in
lemma usable_digit (l : Grid G n U) (hn : n ∣ D) (hH : H q ∣ n) :
    s.Usable (fun x : Digit q × U => l.val x.2) := by
  simpa using s.usable_joint l hn hH (fun _ : Digit q => 0)

lemma base (l : Grid G (B q) U) (e : K.Enc (Digit q × U))
    (hn : B q ∣ D) (v : σ) :
    ∃ t, B q • t = 0 ∧ 2e-17 ≤ s.gap l e t := by
  obtain ⟨j',-⟩ := (torGrid (B q)).equiv_exists ((p.c v).comp l hn)
  let f : Dig (B q) ≃+ PairD q :=
    { finTwoArrowEquiv (Digit q) with map_add' := fun _ _ => rfl }
  let j := f.symm.trans j'
  let t := l.val (j (1,0))
  let b := fun y => l.val (j y)
  have hH := H_dvd_B q
  have hb : s.Usable b :=
    fun w => (s.usable_grid l hn hH w).comp (uniform_equiv j.toEquiv)
  let a := K.encode (digit_binary q)
  refine ⟨t,l.kill _,?_⟩
  exact (s.independent a b hb v).trans_eq
    (s.dist_recode e ((a.prod a).prod a) (s.usable_digit l hn hH)
      (s.usable_joint l hn hH (kick q t)) (rotate j)
      (t := b ∘ first) (t' := b ∘ second)
      rfl (funext (rotate_second l j)))

end Seed
end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
