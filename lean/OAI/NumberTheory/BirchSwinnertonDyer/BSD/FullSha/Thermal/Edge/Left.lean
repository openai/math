module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Round
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.ToScoreMetric

/-!
Left associative means on score space.
No claim of associativity. Two windows with a common same-order subsequence
of high density are close in sup as we may drop terms for a controlled cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge
open SharedCat P2 Score

variable {L : Type*} [CompleteLattice L]

section Ops
variable (x : Score L) {s t : ℝ}
theorem shift_shift (s t : ℝ) : (x.shift s).shift t = x.shift (t+s) := by
  ext
  simp [← sub_add_eq_sub_sub]

theorem scale_scale (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (x.scale s).scale t = x.scale (t*s) := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · simp
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  ext
  rw [level_scale _ ht, level_scale _ hs, level_scale _ (by positivity), div_div]

theorem scale_shift (s) (ht : 0 ≤ t) :
    (x.shift s).scale t = (x.scale t).shift (t*s) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  ext
  rw [level_scale _ ht, level_shift, level_shift, level_scale _ ht]
  congr 1
  field_simp

variable [HasGap L]


theorem scale_add_scale (hs : 0 ≤ s) (ht : 0 ≤ t) :
    x.scale s + x.scale t = x.scale (s+t) := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · simp
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  rw [Score.add_eq_iff']
  intro a b
  rw [level_scale _ hs, level_scale _ ht, level_scale _ (add_pos hs ht)]
  set k := (a+b)/(s+t)
  have hk : k * (s+t) = a+b := by unfold k; field_simp
  rcases le_total k (a/s) with h | h
  · have : b/t ≤ k := by
      rw [le_div_iff₀ hs] at h
      rw [div_le_iff₀ ht]
      linarith
    exact ⟨inf_le_left.trans (x.antitone h), (x.antitone this).trans le_sup_right⟩
  · have : k ≤ b/t := by
      rw [div_le_iff₀ hs] at h
      rw [le_div_iff₀ ht]
      linarith
    exact ⟨inf_le_right.trans (x.antitone this), (x.antitone h).trans le_sup_left⟩

end Ops

/-- Uniform distance bound, metrizing two-sided score comparison. -/
structure Near (x y : Score L) (ε : ℝ) : Prop where
  forth : x ≤ y.shift ε
  back : y ≤ x.shift ε

namespace Near
variable {x y z w : Score L} {ε δ : ℝ}

theorem refl (x : Score L) : Near x x 0 := ⟨by simp, by simp⟩
theorem symm (h : Near x y ε) : Near y x ε := ⟨h.back, h.forth⟩

theorem trans (h : Near x y ε) (h' : Near y z δ) : Near x z (ε+δ) := by
  constructor
  · rw [← shift_shift]
    exact h.forth.trans (shift_mono h'.forth le_rfl)
  · rw [add_comm, ← shift_shift]
    exact h'.back.trans (shift_mono h.back le_rfl)

theorem mono (h : Near x y ε) (h' : ε ≤ δ) : Near x y δ :=
  ⟨h.forth.trans (shift_mono le_rfl h'), h.back.trans (shift_mono le_rfl h')⟩

theorem shift (h : Near x y ε) (a) : Near (x.shift a) (y.shift a) ε := by
  constructor
  · rw [shift_shift, add_comm, ← shift_shift]
    exact shift_mono h.forth le_rfl
  · rw [shift_shift, add_comm, ← shift_shift]
    exact shift_mono h.back le_rfl

theorem scale (h : Near x y ε) {t} (ht : 0 ≤ t) :
    Near (x.scale t) (y.scale t) (t*ε) := by
  constructor
  · rw [← scale_shift _ _ ht]
    exact scale_mono _ h.forth
  · rw [← scale_shift _ _ ht]
    exact scale_mono _ h.back

theorem add [HasGap L] (h : Near x y ε) (h' : Near z w δ) :
    Near (x+z) (y+w) (ε+δ) := by
  constructor
  · rw [← add_shift_shift]
    exact add_mono h.forth h'.forth
  · rw [← add_shift_shift]
    exact add_mono h.back h'.back

theorem zero_iff : Near x 0 ε ↔ Score.const (-ε) ≤ x ∧ x ≤ Score.const ε := by
  have : (0 : Score L) ≤ x.shift ε ↔ Score.const (-ε) ≤ x := by
    rw [← shift_le_shift (c := -ε), shift_shift]
    simp
  rw [← this, ← zero_shift]
  exact ⟨fun h => ⟨h.back, h.forth⟩, fun h => ⟨h.2,h.1⟩⟩

end Near

section Left
variable [HasGap L]

def total (f : ℕ → Score L) : ℕ → Score L
  | 0 => 0
  | n+1 => total f n + f n

def center (f : ℕ → Score L) (n : ℕ) : Score L :=
  (total f n).scale (n:ℝ)⁻¹

variable {f g : ℕ → Score L} {n : ℕ}

theorem total_mono (h : ∀ i, f i ≤ g i) (n) : total f n ≤ total g n := by
  induction n with
  | zero => exact le_rfl
  | succ _ ih => exact add_mono ih (h _)

theorem center_mono (h : ∀ i, f i ≤ g i) (n) : center f n ≤ center g n :=
  scale_mono _ (total_mono h n)


theorem center_same (x : Score L) (hn : 0 < n) :
    center (fun _ => x) n = x := by
  have H (k : ℕ) : total (fun _ => x) k = x.scale k := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [total, ih, Nat.cast_succ, ← scale_add_scale _ (by positivity) (by positivity)]
      simp
  have hp : (0:ℝ) < n := by positivity
  rw [center, H, scale_scale _ hp.le (by positivity), inv_mul_cancel₀ hp.ne', scale_one]

theorem center_shift (f : ℕ → Score L) (a) (hn : 0 < n) :
    center (fun i => (f i).shift a) n = (center f n).shift a := by
  have H (k : ℕ) : total (fun i => (f i).shift a) k = (total f k).shift (k*a) := by
    induction k with
    | zero => simp [total]
    | succ k ih => rw [total, total, ih, add_shift_shift, Nat.cast_succ, add_mul, one_mul]
  have hp : (0:ℝ) < n := by positivity
  rw [center, H, scale_shift _ _ (by positivity), ← mul_assoc,
    inv_mul_cancel₀ hp.ne', one_mul]
  rfl

theorem center_scale (f : ℕ → Score L) (n) {t} (ht : 0 ≤ t) :
    center (fun i => (f i).scale t) n = (center f n).scale t := by
  have H (k : ℕ) : total (fun i => (f i).scale t) k = (total f k).scale t := by
    induction k with
    | zero => simp [total]
    | succ k ih => rw [total, total, ih, scale_add]
  rw [center, H, center, scale_scale _ ht (by positivity), scale_scale _ (by positivity) ht,
    mul_comm]

theorem center_rec {p : Score L → Prop} (hf : ∀ i, p (f i))
    (add : ∀ {x y}, p x → p y → ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 →
      p (x.scale a + y.scale b))
    (hn : 0 < n) : p (center f n) := by
  induction n, hn using Nat.le_induction with
  | base => simpa [center,total] using hf 0
  | succ n hn ih =>
    let a := ((n.succ:ℝ))⁻¹
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have ha : 0 < a := by unfold a; positivity
    have h := add ih (hf n) (a*n) a (by positivity) ha (by
      dsimp only [a]; push_cast; field_simp)
    rw [center, scale_scale _ (by positivity) (by positivity), mul_assoc,
      mul_inv_cancel₀ hp.ne', mul_one] at h
    rw [center,total,scale_add]
    exact h

theorem bounded_center (hf : ∀ i, (f i).Bounded) (hn : 0 < n) : (center f n).Bounded :=
  center_rec hf (fun hx hy _ _ _ _ _ => (hx.scale _).add (hy.scale _)) hn

/-- The first and last summands are cheap, enough to control sliding window costs. -/
theorem center_slide_one {B : ℝ} (hf : ∀ i, Near (f i) 0 B) (n) :
    Near (center f n) (center (fun i => f (i+1)) n) ((n:ℝ)⁻¹ * (2*B)) := by
  have H (k : ℕ) : Near (total f (k+1)) (total (fun i => f (i+1)) k) B := by
    induction k with
    | zero => simpa [total] using hf 0
    | succ k ih =>
      have h := ih.add (Near.refl (f (k+1)))
      rw [add_zero] at h
      exact h
  unfold center
  refine Near.scale ?_ (by positivity)
  rw [two_mul]
  refine Near.trans ?_ (H n)
  simpa [total] using (Near.refl (total f n)).add (hf n).symm

theorem center_slide {B : ℝ} (hf : ∀ i, Near (f i) 0 B) (n j) :
    Near (center f n) (center (fun i => f (i+j)) n) (2*B*j/n) := by
  induction j with
  | zero => simpa using Near.refl (center f n)
  | succ j ih =>
    have h := center_slide_one (f := fun i => f (i+j)) (fun _ => hf _) n
    simp only [add_assoc, add_comm 1 j] at h
    rw [Nat.cast_succ, show (2*B * (j + 1) / n : ℝ) = 2*B*j/n + (n:ℝ)⁻¹*(2*B) by ring]
    exact ih.trans h

end Left

section Metric
variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]


theorem d₁_add_add {x y z w : Score L}
    (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded) (hw : w.Bounded) :
    (x+y).d₁ (z+w) ≤ x.d₁ z + y.d₁ w := by
  refine (d₁_triangle (hx.add hy).l1 (hz.add hy).l1 (hz.add hw).l1).trans
    (_root_.add_le_add (d₁_add hx.l1 hz.l1 hy.l1) ?_)
  rw [add_comm z y, add_comm z w]
  exact d₁_add hy.l1 hw.l1 hz.l1

variable {f : ℕ → Score L} {n : ℕ}

theorem trace_center (hb : ∀ i, (f i).Bounded) {c : ℝ} (h : ∀ i, (f i).trace = c)
    (hn : 0 < n) : (center f n).trace = c := by
  refine (center_rec (p := fun x => x.Bounded ∧ x.trace = c)
    (fun i => ⟨hb i,h i⟩) ?_ hn).2
  rintro x y ⟨hx,tx⟩ ⟨hy,ty⟩ a b ha h'b e
  refine ⟨(hx.scale _).add (hy.scale _), ?_⟩
  rw [trace_add (hx.scale _).l1 (hy.scale _).l1, trace_scale _ ha.le,
    trace_scale _ h'b.le, tx, ty, ← add_mul, e, one_mul]

theorem shadow_center (S : SimpleScore L → Prop)
    (cv : ∀ {x y}, S x → S y → ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 →
      S (x.scale a + y.scale b))
    (hfb : ∀ i, (f i).Bounded) {ε : ℝ}
    (hf : ∀ i, ∃ x, S x ∧ (f i).d₁ x.toScore ≤ ε) (hn : 0 < n) :
    ∃ x, S x ∧ (center f n).d₁ x.toScore ≤ ε := by
  refine (center_rec (p := fun z => z.Bounded ∧ ∃ x, S x ∧ z.d₁ x.toScore ≤ ε)
    (fun i => ⟨hfb i,hf i⟩) ?_ hn).2
  rintro x y ⟨hx,u,su,xu⟩ ⟨hy,v,sv,yv⟩ a b ha hb e
  refine ⟨(hx.scale _).add (hy.scale _), _, cv su sv a b ha hb e, ?_⟩
  rw [SimpleScore.toScore_add]
  refine (d₁_add_add (hx.scale _) (hy.scale _) (SimpleScore.bounded_toScore _)
    (SimpleScore.bounded_toScore _)).trans ?_
  rw [SimpleScore.toScore_scale, SimpleScore.toScore_scale, d₁_scale hx.l1
    u.bounded_toScore.l1 ha.le, d₁_scale hy.l1 v.bounded_toScore.l1 hb.le]
  calc
    _ ≤ a*ε + b*ε := by gcongr
    _ = _ := by rw [← add_mul, e, one_mul]

end Metric

section Near

variable {x y : Score L} {ε : ℝ}

theorem Near.bounded (h : Near x y ε) (hx : x.Bounded) : y.Bounded := by
  obtain ⟨a,b,l,r⟩ := hx
  refine ⟨a - ε, b + ε, ?_, ?_⟩
  · rw [← shift_le_shift (c := ε), shift_const, sub_add_cancel]
    exact l.trans h.forth
  · rw [← shift_const]
    exact h.back.trans (shift_mono r le_rfl)

theorem Near.shift_right (x : Score L) (he : 0 ≤ ε) : Near x (x.shift ε) ε := by
  refine ⟨?_, le_rfl⟩
  rw [shift_shift]
  simpa using shift_mono (le_refl x) (add_nonneg he he)

theorem Near.round_lo (hx : x.Bounded) (he : 0 < ε) :
    ∃ y : SimpleScore L, Near x y.toScore ε ∧ y.toScore ≤ x := by
  obtain ⟨a,b,l,r⟩ := hx
  refine ⟨x.round a b ε, ⟨le_round_shift _ he r,
    (round_le _ l).trans ?_⟩, round_le _ l⟩
  simpa using shift_mono (le_refl x) he.le

theorem Near.round_hi (hx : x.Bounded) (he : 0 < ε) :
    ∃ y : SimpleScore L, Near x y.toScore ε ∧ x ≤ y.toScore := by
  obtain ⟨y,h,k⟩ := round_lo hx he
  refine ⟨y.shift ε, ?_⟩
  rw [SimpleScore.toScore_shift]
  refine ⟨⟨h.forth.trans ?_, shift_mono k le_rfl⟩, h.forth⟩
  simpa using shift_mono (le_refl (y.toScore.shift ε)) he.le

variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]

theorem d₁_le (hm : size (⊤ : L) = 1) (hx : x.Bounded) (hy : y.Bounded) : x.d₁ y ≤ x.d₂ y := by
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  simpa [hm] using d₁_sq_le hx.l2 hy.l2

theorem Near.d₂ (h : Near x y ε) (hm : size (⊤ : L) = 1)
    (hx : x.Bounded) (he : 0 ≤ ε) : x.d₂ y ≤ ε := by
  have hy := h.bounded hx
  have H := (d₂_sq_le hx.l2 hy.l2 h.forth h.back).trans
    (mul_le_mul_of_nonneg_left (d₁_le hm hx hy) he)
  by_contra! H'
  nlinarith

theorem Near.d₁ (h : Near x y ε) (hm : size (⊤ : L) = 1)
    (hx : x.Bounded) (he : 0 ≤ ε) : x.d₁ y ≤ ε :=
  (d₁_le hm hx (h.bounded hx)).trans (h.d₂ hm hx he)

theorem Near.trace (h : Near x y ε) (hm : size (⊤ : L) = 1)
    (hx : x.Bounded) (he : 0 ≤ ε) : |x.trace - y.trace| ≤ ε :=
  (abs_trace_sub_le hx.l1 (h.bounded hx).l1).trans (h.d₁ hm hx he)


theorem d₂_shift (hx : x.Bounded) (hy : y.Bounded) (a) :
    (x.shift a).d₂ (y.shift a) = x.d₂ y := by
  apply le_antisymm
  · simpa using d₂_add hx.l2 hy.l2 (Bounded.const a).l2
  · simpa [shift_shift] using d₂_add (hx.shift a).l2 (hy.shift a).l2 (Bounded.const (-a)).l2

variable {z w : Score L}

theorem d₂_sub_le (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded) (hw : w.Bounded) :
    |x.d₂ y - z.d₂ w| ≤ x.d₂ z + y.d₂ w := by
  rw [abs_sub_le_iff]
  constructor
  · rw [d₂_comm y w]
    linarith [d₂_triangle hx.l2 hz.l2 hy.l2, d₂_triangle hz.l2 hw.l2 hy.l2]
  · rw [d₂_comm x z]
    linarith [d₂_triangle hz.l2 hx.l2 hw.l2, d₂_triangle hx.l2 hy.l2 hw.l2]

theorem d₁_sub_le (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded) (hw : w.Bounded) :
    |x.d₁ y - z.d₁ w| ≤ x.d₁ z + y.d₁ w := by
  rw [abs_sub_le_iff]
  constructor
  · rw [d₁_comm y w]
    linarith [d₁_triangle hx.l1 hz.l1 hy.l1, d₁_triangle hz.l1 hw.l1 hy.l1]
  · rw [d₁_comm x z]
    linarith [d₁_triangle hz.l1 hx.l1 hw.l1, d₁_triangle hx.l1 hy.l1 hw.l1]

end Near

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge
