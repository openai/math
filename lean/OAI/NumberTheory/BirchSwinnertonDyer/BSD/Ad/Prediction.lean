module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Info.Uniform

/-!
# Band prediction estimates

For `x` uniform on a band, under translation by a dyadic `s` with sufficient granularity
the expected absolute change in a floor of width `2^k` is precisely `|s|/2^k`. This
holds for the jump on the real line (not modulo periods), with `k` within the band.
Proof by telescoping modulo periods.

Deduce prediction estimates: given a guess for the value of a uniform band label, the
chance of simultaneously guessing a band digit wrong and having small error. Errors may
be taken modulo a period sufficient to read the digit. No constant dependent on granularity
if guess has the same granularity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Info

namespace Band

variable (b : Band)

/-- Integer change in floor when adding `s`, before folding back on the period. -/
def jump (k : ℤ) (x : b.Label) (s : ℝ) : ℤ :=
  ⌊(b.decode x + s) / 2^k⌋ - ⌊b.decode x / 2^k⌋

@[simp] lemma jump_zero (k : ℤ) (x : b.Label) : b.jump k x 0 = 0 := by simp [jump]

lemma jump_mul (k : ℤ) (x : b.Label) (s : ℝ) :
    b.jump k x s * (2:ℝ)^k = dyFloor k (b.decode x + s) - dyFloor k (b.decode x) := by
  rw [jump, Int.cast_sub, sub_mul]
  rfl

lemma jump_mono (k : ℤ) (x : b.Label) : Monotone (b.jump k x) := by
  intro s t h
  exact sub_le_sub_right (Int.floor_mono (div_le_div_of_nonneg_right
    (add_le_add le_rfl h) (by positivity))) _

lemma jump_nonneg (k : ℤ) (x : b.Label) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ b.jump k x s :=
  (b.jump_zero k x).ge.trans (b.jump_mono k x hs)

lemma jump_nonpos (k : ℤ) (x : b.Label) {s : ℝ} (hs : s ≤ 0) : b.jump k x s ≤ 0 :=
  (b.jump_mono k x hs).trans (b.jump_zero k x).le

variable {b} {c : Band} {k : ℤ} {s : ℝ}

lemma encode_plus_jump (c : Band) (x : b.Label) (s : ℝ) :
    c.encode (b.decode x + s) = c.extract b x + b.jump c.lo x s := by
  simp [extract, encode, jump]

lemma shift_grid (hs : s ∈ dyGrid b.lo) (x : b.Label) :
    b.decode x + s - b.decode (x + b.encode s) ∈ dyGrid b.hi := by
  simpa [encode_add _ _ hs] using
    b.decode_encode_grid ((dyGrid _).add_mem (b.decode_grid x) hs)

lemma shift_extract (hc : c.hi ≤ b.hi) (hs : s ∈ dyGrid b.lo) (x : b.Label) :
    c.extract b (x + b.encode s) = c.extract b x + b.jump c.lo x s := by
  rw [← encode_plus_jump]
  exact (c.encode_congr (dyGrid_anti hc <| shift_grid hs x)).symm

lemma jump_dyFloor (hk : b.lo ≤ k) (x : b.Label) (s : ℝ) :
    b.jump k x (dyFloor b.lo s) = b.jump k x s := by
  have h : b.decode x + dyFloor b.lo s = dyFloor b.lo (b.decode x + s) := by
    rw [add_comm, add_comm _ s, dyFloor_add _ (b.decode_grid x)]
  have h₁ := b.jump_mul k x (dyFloor b.lo s)

  rwa [h, dyFloor_dyFloor hk, ← jump_mul, mul_left_inj' (by positivity),
    Int.cast_inj] at h₁

lemma avg_jump (hk : k ≤ b.hi) (hs : s ∈ dyGrid b.lo) :
    avg (fun x ↦ (b.jump k x s : ℝ)) = s / 2^k := by
  rw [eq_div_iff (by positivity), ← avg_mul_right]
  let rem (x : b.Label) := b.decode x - dyFloor k (b.decode x)
  let e := Equiv.addRight (b.encode s)
  have h (x : b.Label) :
      b.jump k x s * (2:ℝ)^k = s + (rem x - rem (e x)) := by
    unfold rem
    have h := dyFloor_add (b.decode (e x))
      (show b.decode x + s - b.decode (e x) ∈ dyGrid k from dyGrid_anti hk <| shift_grid hs x)
    rw [add_sub_cancel] at h
    rw [jump_mul, h]
    ring
  rw [avg_congr h, avg_add, avg_const, avg_sub, avg_relabel, sub_self, add_zero]

lemma avg_jump' (hl : b.lo ≤ k) (hk : k ≤ b.hi) (s : ℝ) :
    avg (fun x ↦ (b.jump k x s : ℝ)) = dyFloor b.lo s / 2^k := by
  simpa [jump_dyFloor hl] using avg_jump hk (dyFloor_mem b.lo s)

lemma avg_abs_jump (hk : k ≤ b.hi) (hs : s ∈ dyGrid b.lo) :
    avg (fun x ↦ |(b.jump k x s : ℝ)|) = |s| / 2^k := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h, ← avg_jump hk hs]
    exact avg_congr fun x ↦ abs_of_nonneg (by exact_mod_cast b.jump_nonneg _ x h)

  · rw [abs_of_nonpos h, neg_div, ← avg_jump hk hs, ← avg_neg]
    exact avg_congr fun x ↦ abs_of_nonpos (by exact_mod_cast b.jump_nonpos _ x h)

lemma prob_jump (hk : k ≤ b.hi) (hs : s ∈ dyGrid b.lo) :
    prob (fun x ↦ b.jump k x s ≠ 0) ≤ |s| / 2^k := by
  rw [prob, ← avg_abs_jump hk hs]
  refine avg_mono fun x ↦ ?_
  rw [tick_eq]
  split
  next h => exact_mod_cast (show 1 ≤ |b.jump k x s| from abs_pos.mpr h)
  · exact abs_nonneg _

lemma prob_shift (hc : c.hi ≤ b.hi) (hs : s ∈ dyGrid b.lo) :
    prob (fun x ↦ c.extract b (x + b.encode s) ≠ c.extract b x) ≤ |s| / 2^c.lo :=
  (prob_mono (fun x h he ↦ h (by simp [shift_extract hc hs, he]))).trans
    (prob_jump (c.le.trans hc) hs)

/-- Necessary condition to guess wrong at scale k with tolerance t. -/
def border (b : Band) (k : ℤ) (t : ℝ) (x : b.Label) : Prop :=
  b.jump k x (-t) < b.jump k x t

lemma prob_border_aux {t : ℝ} (ht : 0 ≤ t) :
    prob (b.border k t) ≤ avg (fun x ↦ (b.jump k x t : ℝ)) -
      avg (fun x ↦ (b.jump k x (-t) : ℝ)) := by
  rw [prob, ← avg_sub]
  refine avg_mono fun x ↦ ?_
  unfold border
  rw [tick_eq]
  have h := b.jump_mono k x (show -t ≤ t by linarith)
  split <;> norm_cast <;> omega

lemma prob_border (hl : b.lo ≤ k) (hk : k ≤ b.hi) {t : ℝ} (ht : 0 ≤ t) :
    prob (b.border k t) ≤ (2*t + 2^b.lo) / 2^k := by
  apply (prob_border_aux ht).trans
  rw [avg_jump' hl hk, avg_jump' hl hk, ← sub_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [dyFloor_le b.lo t, (sub_dyFloor b.lo (-t)).2]) (by positivity)

lemma prob_border_grid (hk : k ≤ b.hi) {t : ℝ} (ht : 0 ≤ t) (hg : t ∈ dyGrid b.lo) :
    prob (b.border k t) ≤ 2*t / 2^k := by
  apply (prob_border_aux ht).trans
  rw [avg_jump hk hg,avg_jump hk ((dyGrid _).neg_mem hg), ← sub_div]
  exact le_of_eq (by ring)

lemma jump_eq_zero_of_not_border {x : b.Label} {t : ℝ}
    (h : ¬b.border k t x) (hs : |s| ≤ t) : b.jump k x s = 0 := by
  have ht : 0 ≤ t := (abs_nonneg _).trans hs
  have h₁ := b.jump_nonneg k x ht
  have h₂ := b.jump_nonpos k x (neg_nonpos.mpr ht)
  have h₃ := b.jump_mono k x (abs_le.mp hs).1
  have h₄ := b.jump_mono k x (abs_le.mp hs).2
  unfold border at h
  omega

lemma border_of_miss {x : b.Label} {a t : ℝ}
    (ha : b.decode x - a - s ∈ dyGrid c.hi) (hs : |s| ≤ t)
    (hm : c.extract b x ≠ c.encode a) :
    b.border c.lo t x := by
  by_contra h
  apply hm

  have hz := jump_eq_zero_of_not_border h (show |(-s)| ≤ t by simpa)
  rw [sub_right_comm, sub_eq_add_neg (b.decode x)] at ha
  rw [← c.encode_congr ha, encode_plus_jump, hz, Int.cast_zero, add_zero]

lemma border_of_miss_grid (hc : b.lo ≤ c.hi) {x : b.Label} {a t : ℝ}
    (ha : b.decode x - a - s ∈ dyGrid c.hi) (hs : |s| ≤ t) (hg : a ∈ dyGrid b.lo)
    (hm : c.extract b x ≠ c.encode a) :
    b.border c.lo (dyFloor b.lo t) x := by
  have he := (dyGrid b.lo).sub_mem ((dyGrid b.lo).sub_mem (b.decode_grid x) hg)
    (dyGrid_anti hc ha)
  rw [sub_sub_cancel] at he
  apply border_of_miss ha (le_dyFloor _ hs) hm
  rcases le_total 0 s with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact (dyGrid _).neg_mem he

variable {X : Type*} [Finite X]

lemma mispredict (hc : c ≤ b) {t : ℝ} (ht : 0 ≤ t)
    {y : X → b.Label} (hy : UniformLaw y) {a d : X → ℝ}
    (ha : ∀ x, b.decode (y x) - a x - d x ∈ dyGrid c.hi) :
    prob (fun x ↦ c.extract b (y x) ≠ c.encode (a x) ∧ |d x| ≤ t) ≤
      (2*t + 2^b.lo) / 2^c.lo := by
  refine le_trans ?_ (prob_border hc.1 (c.le.trans hc.2) ht)
  rw [← hy.prob]
  exact prob_mono (fun x h ↦ border_of_miss (ha x) h.2 h.1)

lemma mispredict_grid (hc : c ≤ b) {t : ℝ} (ht : 0 ≤ t)
    {y : X → b.Label} (hy : UniformLaw y) {a d : X → ℝ}
    (ha : ∀ x, b.decode (y x) - a x - d x ∈ dyGrid c.hi)
    (hg : ∀ x, a x ∈ dyGrid b.lo) :
    prob (fun x ↦ c.extract b (y x) ≠ c.encode (a x) ∧ |d x| ≤ t) ≤ 2*t / 2^c.lo := by
  let u := dyFloor b.lo t
  have hu : 0 ≤ u := le_dyFloor ((dyGrid _).zero_mem) ht
  calc
    _ ≤ prob (b.border c.lo u) := by
      rw [← hy.prob]
      exact prob_mono (fun x h ↦ border_of_miss_grid (hc.1.trans c.le) (ha x) h.2 (hg x) h.1)
    _ ≤ _ := prob_border_grid (c.le.trans hc.2) hu (dyFloor_mem ..)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (dyFloor_le ..) (by positivity)) (by positivity)

lemma mispredict_label (hc : c ≤ b) {t : ℝ} (ht : 0 ≤ t)
    {y z : X → b.Label} (hy : UniformLaw y)
    (ha : ∀ x, ∃ d : ℝ, |d| ≤ t ∧ b.decode (y x) - b.decode (z x) - d ∈ dyGrid c.hi) :
    prob (fun x ↦ c.extract b (y x) ≠ c.extract b (z x)) ≤ 2*t / 2^c.lo := by
  choose d hs hd using ha
  exact (prob_mono fun x h ↦ ⟨h,hs x⟩).trans
    (mispredict_grid hc ht hy hd (fun _ ↦ b.decode_grid _))

lemma uniform_extract (h : c ≤ b) : UniformLaw (c.extract b) := by
  let l : Band := ⟨b.lo,c.lo,h.1⟩
  let r : Band := ⟨c.hi,b.hi,h.2⟩
  let d : Band := ⟨c.lo,b.hi,c.le.trans h.2⟩
  have s : b.Split l d := ⟨rfl,rfl,rfl⟩
  have t : d.Split c r := ⟨rfl,rfl,rfl⟩
  have u : UniformLaw (d.extract b) := UniformLaw.snd.comp (.relabel s.equiv)
  have v : UniformLaw (c.extract d) := UniformLaw.fst.comp (.relabel t.equiv)
  simpa only [extract_comp t.left] using v.comp u

end Band

lemma Labels.uniform_extract {α : Type*} [Finite α] {b c : α → Band}
    (h : c ≤ b) : UniformLaw (extract c b) := by
  let l : α → Band := fun i ↦ ⟨_,_,(h i).1⟩
  let r : α → Band := fun i ↦ ⟨_,_,(h i).2⟩
  let d : α → Band := fun i ↦ ⟨_,_,(c i).le.trans (h i).2⟩
  have s : Split b l d := fun _ ↦ ⟨rfl,rfl,rfl⟩
  have t : Split d c r := fun _ ↦ ⟨rfl,rfl,rfl⟩
  have u : UniformLaw (extract d b) := UniformLaw.snd.comp (.relabel s.equiv)
  have v : UniformLaw (extract c d) := UniformLaw.fst.comp (.relabel t.equiv)
  simpa only [extract_comp t.left] using v.comp u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
