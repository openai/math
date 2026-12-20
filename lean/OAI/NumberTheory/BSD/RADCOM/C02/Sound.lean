module
public import OAI.NumberTheory.BSD.RADCOM.C02.Listen
public import OAI.NumberTheory.HeckeWeil.AR.TitsLat
public import OAI.NumberTheory.HeckeWeil.G.Mix

/-!
# Uniform ray bounds for cues and broadcasts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

variable {σ : Type*} {X : σ → Type*} [∀ i, WBT (X i)]

/-- Uniform ray control. -/
structure Sound (x : ∀ i : σ, ℝ → X i) : Prop where
  zero (i) : x i 0 = 0
  ray (i) : IsRay (x i)
  speed : ∃ C, ∀ i, size (x i 1) ≤ C
  len_eq (i j) : len (x i 1) = len (x j 1)
  tails (ε : ℝ) (_ : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, dist (clip (x i 1) (-C) C) (x i 1) ≤ ε

section Metric
variable {Z : Type*} [WBT Z]

lemma heading_apply {Z' : Type*} [Cat Z'] {p : ℝ → Z'} (hp : IsRay p) (h0 : p 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    heading p t = p t := by
  rw [hp.rayed.heading.ray_eq hp ht, h0, flow_zero]

private lemma clip_heading_bd (D : Tits Z) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (h : 2 * size (D 1) * dist (clip (D 1) (-c) c) (D 1) ≤ ε ^ 2) :
    dist (clip D (-c) c) D ≤ ε := by
  let E := clip D (-c) c
  have p := (projects_clip D (neg_le_self hc)).sq_le
    (show InCap (-c) c (0 : Tits Z) from
      ⟨anchor_nonpos (neg_nonpos.mpr hc), anchor_nonneg hc⟩)
  rw [dist_origin, dist_origin] at p
  have eq : E 1 = clip (D 1) (-c) c :=
    Tits.axialSolar_evalOne.map_clip (fun _ _ e => e 1) _ _ _
  rw [← eq, ← Tits.size_eq] at h
  have q : size D - size E ≤ dist (E 1) (D 1) := by
    rw [D.size_eq, E.size_eq, dist_comm]
    exact (le_abs_self _).trans (abs_size_sub ..)
  rw [dist_comm]
  suffices dist D E ^ 2 ≤ ε ^ 2 from le_of_sq_le_sq this hε
  have p' : dist D E ^ 2 + size E ^ 2 ≤ size D ^ 2 := p
  linarith [mul_le_mul_of_nonneg_left q (mul_nonneg zero_le_two (size_nonneg _) : 0 ≤ 2 * size D),
    sq_nonneg (size D - size E)]

lemma clip_tits_apply (D : Tits Z) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    clip (D t) (t * a) (t * b) = (clip D a b) t := by
  have he (E : Tits Z) : Tits.evalOne (dil t E) = E t := by
    rw [Tits.evalOne, Tits.dil_apply ht, mul_one]
  rw [← he D, ← he (clip D a b), dil_clip ht,
    Tits.axialSolar_evalOne.map_clip (fun _ _ e => e 1)]

lemma dist_clip_minimal (z : Z) {a b : ℝ} (h : a ≤ b)
    {y : Z} (hy : InCap a b y) : dist (clip z a b) z ≤ dist y z := by
  rw [dist_comm _ z, dist_comm y]
  exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans
    ((projects_clip z h).sq_le hy)) dist_nonneg

end Metric

namespace Sound

variable {x : ∀ i : σ, ℝ → X i} (hx : Sound x)

include hx

lemma size_apply (i) {t : ℝ} (ht : 0 ≤ t) : size (x i t) = t * size (x i 1) := by
  simpa only [heading_apply (hx.ray i) (hx.zero i) ht,
    heading_apply (hx.ray i) (hx.zero i) zero_le_one]
    using (heading (x i)).size_apply ht

lemma len_apply (i) {t : ℝ} (ht : 0 ≤ t) : len (x i t) = t * len (x i 1) := by
  simpa only [Tits.len_eq, Tits.dil_apply ht, mul_one,
    heading_apply (hx.ray i) (hx.zero i) ht, heading_apply (hx.ray i) (hx.zero i) zero_le_one]
    using len_dil ht (heading (x i))

lemma tails_all (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i {t : ℝ}, 0 ≤ t →
      dist (clip (x i t) (-(t * C)) (t * C)) (x i t) ≤ t * ε := by
  obtain ⟨v, hv⟩ := hx.speed
  let K := max v 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨C, hC, ep⟩ := hx.tails (ε ^ 2 / (2 * K)) (by positivity)
  refine ⟨C, hC, fun i t ht => ?_⟩
  rw [← heading_apply (hx.ray i) (hx.zero i) ht, ← mul_neg, clip_tits_apply _ _ _ ht]
  refine (Tits.apply_dist _ _ ht).trans (mul_le_mul_of_nonneg_left
    (clip_heading_bd _ hC hε.le ?_) ht)
  rw [heading_apply (hx.ray i) (hx.zero i) zero_le_one, mul_comm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hv i).trans (le_max_left ..)) zero_le_two) dist_nonneg).trans
    ((le_div_iff₀ (by positivity)).mp (ep i))

lemma tails_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ C in Filter.atTop, ∀ i, dist (clip (x i 1) (-C) C) (x i 1) ≤ ε := by
  obtain ⟨c, hc, b⟩ := hx.tails ε hε
  filter_upwards [Filter.eventually_ge_atTop c] with C hC i
  have d := inCap_clip (x i 1) (neg_le_self hc)
  exact (dist_clip_minimal _ (neg_le_self (hc.trans hC))
    ⟨(anchor_mono (neg_le_neg hC)).trans d.1, d.2.trans (anchor_mono hC)⟩).trans (b i)

lemma accel {c : ℝ} (hc : 0 < c) : Sound (fun i t => x i (t * c)) where
  zero i := by rw [zero_mul, hx.zero]
  ray i := by
    refine isRay_of_dist (v := c * dist (x i 0) (x i 1)) (fun s t hs ht => ?_)
    rw [hx.ray i (mul_nonneg hs hc.le) (mul_nonneg ht hc.le),
      ← sub_mul, abs_mul, abs_of_pos hc, mul_assoc]
  speed := by
    obtain ⟨v, hv⟩ := hx.speed
    exact ⟨c * v, fun i => by rw [one_mul, hx.size_apply i hc.le]; gcongr; exact hv i⟩
  len_eq i j := by rw [one_mul, hx.len_apply i hc.le, hx.len_apply j hc.le, hx.len_eq i j]
  tails ε hε := by
    obtain ⟨b, hb, u⟩ := hx.tails_all (ε / c) (by positivity)
    refine ⟨c * b, by positivity, fun i => ?_⟩
    rw [one_mul]
    exact (u i hc.le).trans (by field_simp; exact le_rfl)

end Sound

variable {F : Frame} {A B : F}

lemma ray_act {W : Web F} (g : A ⟶ᵍ B) {x : ℝ → W A} (hx : IsRay x) :
    IsRay (fun t => g ▷ᵍ x t) := by
  intro s t hs ht
  rw [Web.dist_act, Web.dist_act]
  exact hx hs ht

lemma ray_ten {W : Web F} [CompleteCat W]
    {x : ℝ → W A} {y : ℝ → W B} (hx : IsRay x) (hy : IsRay y) :
    IsRay (fun t => x t ⊗ᵍ y t) :=
  isRay_of_radial fun _ _ _ hs ht => by
    rw [← ten_chord, hx.chord_fraction hs ht, hy.chord_fraction hs ht]

lemma ray_mix [Copies F] {W : Web F} [Lat W] [Blocks W] (I : Slots) (g : I.GLQ)
    {x : ℝ → W (F.copy I ▣ A)} (hx : IsRay x) :
    IsRay (fun t => mix I g (x t)) := by
  intro s t hs ht
  rw [Blocks.dist_mix, Blocks.dist_mix]
  exact hx hs ht

lemma ray_stack [Copies F] {W : Web F} [Lat W] [Blocks W] (I : Slots)
    (x : I → ℝ → W A) (hx : ∀ j, IsRay (x j)) :
    IsRay (fun t => stack I (fun j => x j t)) :=
  isRay_of_radial fun t _ s hs hst => by
    rw [← stack_chord]
    exact stack_congr I fun j => (hx j).chord_fraction hs hst

namespace Sound

variable {W : σ → Web F} [∀ i, Lat (W i)]

lemma act (g : A ⟶ᵍ B) {x : ∀ i, ℝ → W i A} (hx : Sound x) :
    Sound (fun i t => g ▷ᵍ x i t) where
  zero i := by rw [hx.zero, Web.act_zero]
  ray i := ray_act g (hx.ray i)
  speed := by simpa only [Web.size_act] using hx.speed
  len_eq i j := by simpa only [len_act] using hx.len_eq i j
  tails ε hε := by
    obtain ⟨c, hc, u⟩ := hx.tails ε hε
    exact ⟨c, hc, fun i => by simpa [clip, Lat.act_sup, Lat.act_inf] using
      (le_trans (Web.dist_act (W i) g _ _).le (u i))⟩

lemma ten {x : ∀ i, ℝ → W i A} {y : ∀ i, ℝ → W i B} (hx : Sound x) (hy : Sound y) :
    Sound (fun i t => x i t ⊗ᵍ y i t) where
  zero i := by rw [hx.zero, hy.zero, Web.ten_zero]
  ray i := ray_ten (hx.ray i) (hy.ray i)
  speed :=
    let ⟨v, hv⟩ := hx.speed
    let ⟨w, hw⟩ := hy.speed
    ⟨v+w, fun i => (Web.size_ten_le ..).trans (add_le_add (hv i) (hw i))⟩
  len_eq i j := by rw [len_ten, len_ten, hx.len_eq i j, hy.len_eq i j]
  tails ε hε := by
    obtain ⟨c, hc, u⟩ := hx.tails _ (half_pos hε)
    obtain ⟨d, hd, v⟩ := hy.tails _ (half_pos hε)
    refine ⟨c+d, add_nonneg hc hd, fun i => ?_⟩
    have cap := (inCap_clip (x i 1) (neg_le_self hc)).gten
      (inCap_clip (y i 1) (neg_le_self hd))
    rw [← neg_add] at cap
    exact (dist_clip_minimal _ (neg_le_self (add_nonneg hc hd)) cap).trans
      ((Web.dist_ten_le ..).trans (by linarith [u i, v i]))

lemma scalar (W : σ → Web F) [∀ i, Lat (W i)] (A : F) (s : ℝ) :
    Sound (fun i t => (anchor (t*s) : W i A)) where
  zero _ := by simp
  ray i := isRay_of_dist (v := |s|) (by intros; rw [dist_anchor, Lat.rate_one,
    Real.sqrt_one, one_mul, ← sub_mul, abs_mul])
  speed := ⟨|s|, fun i => by rw [one_mul, size_anchor, Lat.rate_one]; simp⟩
  len_eq i j := by simp [len_anchor, Lat.rate_one]
  tails ε hε := ⟨|s|, abs_nonneg _, fun i => by
    have cap : InCap (-|s|) |s| (anchor s : W i A) :=
      ⟨anchor_mono (neg_abs_le _), anchor_mono (le_abs_self _)⟩
    rw [one_mul, cap.clip_eq, dist_self]; exact hε.le⟩

variable [Copies F] [∀ i, Blocks (W i)]

lemma mix (I : Slots) (g : I.GLQ) {x : ∀ i, ℝ → W i (F.copy I ▣ A)} (hx : Sound x) :
    Sound (fun i t => G.mix I g (x i t)) where
  zero i := by rw [hx.zero, mix_zero]
  ray i := ray_mix I g (hx.ray i)
  speed := by simpa only [size_mix] using hx.speed
  len_eq i j := by simpa only [len_mix] using hx.len_eq i j
  tails ε hε := by simpa only [clip_mix, Blocks.dist_mix] using hx.tails ε hε

lemma stack (I : Slots) (x : I → ∀ i, ℝ → W i A) (hx : ∀ j, Sound (x j)) :
    Sound (fun i t => G.stack I (fun j => x j i t)) where
  zero i := by simp only [(hx _).zero, stack_zero]
  ray i := ray_stack I _ fun j => (hx j).ray i
  speed := by
    choose v hv using fun j => (hx j).speed
    obtain ⟨c, hc⟩ := Set.finite_range v |>.bddAbove
    exact ⟨c, fun i => by
      rw [size, ← stack_zero I]
      exact dist_stack_le I fun j => (hv j i).trans (hc (Set.mem_range_self j))⟩
  len_eq i k := by simp only [len_stack, (hx _).len_eq i k]
  tails ε hε := by
    obtain ⟨c, hc, u⟩ := ((Filter.eventually_ge_atTop 0).and
      (Filter.eventually_all.mpr (fun j => (hx j).tails_eventually ε hε))).exists
    exact ⟨c, hc, fun i => by rw [clip_stack]; exact dist_stack_le I fun j => u j i⟩

end Sound

variable [Copies F]

lemma Cue.sound (W : σ → Web F) [∀ i, Lat (W i)] [∀ i, Blocks (W i)] (m : Cue A) :
    Sound (fun i => m.run (W i)) := by
  induction m with
  | anchor => exact Sound.scalar ..
  | act g _ h => exact h.act g
  | ten _ _ h k => exact h.ten k
  | stack I _ h => exact Sound.stack I _ h
  | mix I g _ h => exact h.mix I g

variable {S : Signals F} {r : σ → Room S}

lemma Clear.sound (hr : Clear r) (x : S.Var A) : Sound (fun i => (r i).play x) :=
  ⟨fun i => hr.zero i x, fun i => hr.ray i x, hr.speed x, fun i j => hr.len_eq i j x, hr.tails x⟩

lemma Broadcast.sound (hr : Clear r) (z : Broadcast S A) :
    Sound (fun i => z.run (r i).play) := by
  induction z with
  | var x c hc => exact (hr.sound x).accel hc
  | cue m => exact m.sound _
  | ten _ _ h k => exact h.ten k

end OAI.NumberTheory.BSD.RADCOM.C02
