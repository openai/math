module
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.FlagCone
import OAI.NumberTheory.BSD.RADCOM.ALE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Observable limits on uniformly bounded flags
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankCone
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology MeasureTheory Set

variable {ι : Type*} {l : Filter ι}

section Integral
open intervalIntegral

private lemma estimate (f g : ℝ → ℝ) (hf : Antitone f) (hg : Antitone g) {a b : ℝ}
    (hab : a ≤ b) :
    ((∫ x in a..b, f x) - ∫ x in a..b, g x) ≤ (b - a) * (f a - g b) := by
  rw [← integral_sub (hf.intervalIntegrable) (hg.intervalIntegrable)]
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  exact integral_mono_on hab (hf.intervalIntegrable.sub hg.intervalIntegrable)
    intervalIntegrable_const (fun _ h => sub_le_sub (hf h.1) (hg h.2))

private lemma upper (f g : ι → ℝ → ℝ) (z : ℝ → ℝ)
    (hf : ∀ᶠ i in l, Antitone (f i)) (hg : ∀ᶠ i in l, Antitone (g i))
    (hfz : ∀ t, Tendsto (fun i => f i t) l (𝓝 (z t)))
    (hgz : ∀ t, Tendsto (fun i => g i t) l (𝓝 (z t)))
    {a b : ℝ} (hab : a ≤ b) :
    (fun i => ∫ x in a..b, f i x) ≤ᵃ[l] (fun i => ∫ x in a..b, g i x) := by
  have k (n : ℕ) : (fun i => (∫ x in a..b, f i x) - ∫ x in a..b, g i x) ≤ᵃ[l]
      (fun _ => (1/2)^n * (b - a) * (z a - z b)) := by
    induction n generalizing a b with
    | zero =>
      rw [pow_zero, one_mul]
      refine ALE.trans (ALE.of_eventually ?_) (((hfz a).sub (hgz b)).const_mul (b - a)).ale
      filter_upwards [hf, hg] with i hi gi
      exact estimate _ _ hi gi hab
    | succ n ih =>
      apply ((ih (show a ≤ (a+b)/2 by linarith)).add (ih (show (a+b)/2 ≤ b by linarith))).congr
      · filter_upwards [hf, hg] with i hi gi
        rw [sub_add_sub_comm, integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
          integral_add_adjacent_intervals gi.intervalIntegrable gi.intervalIntegrable]
      · exact .of_forall fun _ => by ring
  have t : Tendsto (fun n : ℕ => (1/2)^n * (b - a) * (z a - z b)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const
        (b - a)).mul_const (z a - z b)
  exact (ALE.const_right_limit t (.of_forall k)).mono_sub' fun _ => by rw [sub_zero]

private lemma integral_limit_antitone {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ i in l, Antitone (f i)) (hg : Antitone g)
    (h : ∀ t, Tendsto (fun i => f i t) l (𝓝 (g t))) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => ∫ x in a..b, f i x) l (𝓝 (∫ x in a..b, g x)) :=
  ALE.tendsto
    (upper (fun _ => g) f g (.of_forall fun _ => hg) hf (fun _ => tendsto_const_nhds) h hab)
    (upper f (fun _ => g) g hf (.of_forall fun _ => hg) h (fun _ => tendsto_const_nhds) hab)

attribute [local instance] cutTheoryCone

private lemma layer {N : Type*} [RankLat N] [FTh N] {x : F N} {a b : ℝ}
    (hab : a ≤ b) (hx : InCap a b x) :
    len x = (∫ t in a..b, len (cut x t)) + total N * a := by
  rw [← rate_F, ← len_anchor, ← sub_eq_iff_eq_add, integral_of_le hab]
  rw [← gap_of_ge hx.1, ← integral_gap_cut,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp
    rw [cut_anchor, ite_eq_right ht.1.not_ge, gap_of_ge bot_le, len_bot, sub_zero]
  · intro t ht
    apply gap_of_le
    rcases le_or_gt t a with h|h
    · rw [cut_anchor, ite_eq_left h]; exact le_top
    · rw [hx.cut_bot (lt_of_not_ge (fun g => ht ⟨h,g⟩))]
      exact bot_le

private lemma area_formula {N : Type*} [RankLat N] [FTh N] {x y : F N} {a b : ℝ}
    (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y) :
    dist x y ^ 2 = 2 * ∫ t in 0..(b - a), call x y t + call y x t := by
  let := FTh.theory N
  rw [integral_of_le (sub_nonneg.mpr hab), ← area_bt, area]
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro t ht
  have h : b - a < t := lt_of_not_ge fun g => ht.2 ⟨ht.1,g⟩
  rw [call, call, gap_of_le (hy.2.trans ((anchor_mono (by linarith : b ≤ a+t)).trans (hx.shift _).1)),
    gap_of_le (hx.2.trans ((anchor_mono (by linarith : b ≤ a+t)).trans (hy.shift _).1)), add_zero]

end Integral

attribute [local instance] cutTheoryCone

variable [l.NeBot] {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, RankLat (L i)] [∀ i, FTh (L i)]
variable {M : Type*} [RankLat M] [FTh M] (c : RankCone l L M r)
variable {x y : ∀ i, F (L i)}

lemma tendsto_len_limF (hx : Uniform l x) :
    Tendsto (fun i => r i * len (x i)) l (𝓝 (len (c.limF x))) := by
  obtain ⟨a,b,hab,he,-⟩ := hx.common hx
  let g (t : ℝ) := len (c.lim (fun i => cut (x i) t))
  have e : (∫ t in a..b, len (cut (c.limF x) t)) = ∫ t in a..b, g t := by
    have h : ∀ᵐ t ∂volume, ContinuousAt (cut (c.limF x)) t :=
      ae_iff.mpr ((countable_cut _).measure_zero _)
    exact intervalIntegral.integral_congr_ae (h.mono fun _ ht _ => congrArg _ (c.cut_limF_eq hx ht))
  rw [layer hab (c.inCap_limF he), e]
  have ht : Tendsto (fun i => ∫ t in a..b, r i * len (cut (x i) t)) l (𝓝 (∫ t in a..b, g t)) :=
    integral_limit_antitone (f := fun i t => r i * len (cut (x i) t)) (g := g)
      (c.nonneg.mono fun _ hi _ _ h => mul_le_mul_of_nonneg_left (len_mono (antitone_cut _ h)) hi)
      (fun _ _ h => len_mono (c.monotone fun _ => antitone_cut _ h))
      (fun _ => c.tendsto_len _) hab
  apply (ht.add (c.tendsto_total.mul_const a)).congr'
  filter_upwards [he] with i hi
  rw [intervalIntegral.integral_const_mul, layer hab hi, mul_add, mul_assoc]

lemma tendsto_gap_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * gap (x i) (y i)) l (𝓝 (gap (c.limF x) (c.limF y))) := by
  simp_rw [gap_eq, mul_sub]
  rw [← c.limF_inf hx hy]
  exact (c.tendsto_len_limF hx).sub (c.tendsto_len_limF (hx.inf hy))

lemma tendsto_call_limF (hx : Uniform l x) (hy : Uniform l y) (t : ℝ) :
    Tendsto (fun i => r i * call (x i) (y i) t) l (𝓝 (call (c.limF x) (c.limF y) t)) := by
  simp_rw [call]
  rw [← c.limF_shift hx]
  exact c.tendsto_gap_limF hy (hx.shift _)

lemma tendsto_d1_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * d1 (x i) (y i)) l (𝓝 (d1 (c.limF x) (c.limF y))) := by
  simp_rw [d1, mul_add]
  exact (c.tendsto_gap_limF hx hy).add (c.tendsto_gap_limF hy hx)

lemma tendsto_dist_sq_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * dist (x i) (y i)^2) l (𝓝 (dist (c.limF x) (c.limF y)^2)) := by
  obtain ⟨a,b,hab,h,g⟩ := hx.common hy
  have ht := integral_limit_antitone
    (f := fun i t => r i * (call (x i) (y i) t + call (y i) (x i) t))
    (g := fun t => call (c.limF x) (c.limF y) t + call (c.limF y) (c.limF x) t)
    (c.nonneg.mono fun _ hi => ((antitone_call ..).add (antitone_call ..)).const_mul hi)
    ((antitone_call ..).add (antitone_call ..))
    (fun t => ((c.tendsto_call_limF hx hy t).add (c.tendsto_call_limF hy hx t)).congr fun _ =>
      (mul_add ..).symm)
    (sub_nonneg.mpr hab)
  rw [area_formula hab (c.inCap_limF h) (c.inCap_limF g)]
  apply (ht.const_mul 2).congr'
  filter_upwards [h,g] with i hi gi
  rw [intervalIntegral.integral_const_mul, area_formula hab hi gi, mul_left_comm]

lemma tendsto_size_sq_limF (hx : Uniform l x) :
    Tendsto (fun i => r i * size (x i)^2) l (𝓝 (size (c.limF x)^2)) := by
  simpa only [size, c.limF_zero] using c.tendsto_dist_sq_limF hx uniform_zero

lemma tendsto_dist_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => Real.sqrt (r i) * dist (x i) (y i)) l
      (𝓝 (dist (c.limF x) (c.limF y))) := by
  simpa only [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq dist_nonneg]
    using (c.tendsto_dist_sq_limF hx hy).sqrt

lemma tendsto_size_limF (hx : Uniform l x) :
    Tendsto (fun i => Real.sqrt (r i) * size (x i)) l (𝓝 (size (c.limF x))) := by
  simpa only [size, c.limF_zero] using c.tendsto_dist_limF hx uniform_zero

lemma tendsto_pair_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * pair (x i) (y i)) l (𝓝 (pair (c.limF x) (c.limF y))) := by
  simp_rw [pair]
  refine ((((c.tendsto_size_sq_limF hx).add (c.tendsto_size_sq_limF hy)).sub
    (c.tendsto_dist_sq_limF hx hy)).div_const 2).congr fun i => ?_
  ring

open scoped unitInterval

omit [l.NeBot] in
lemma Uniform.chord (hx : Uniform l x) (hy : Uniform l y) (t : I) :
    Uniform l (fun i => chord (x i) (y i) t) := by
  simp_rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _)

lemma limF_chord (hx : Uniform l x) (hy : Uniform l y) (t : I) :
    c.limF (fun i => chord (x i) (y i) t) = chord (c.limF x) (c.limF y) t := by
  apply eq_chord
  · exact le_of_tendsto_of_tendsto' (c.tendsto_dist_limF (hx.chord hy _) hx)
      ((c.tendsto_dist_limF hx hy).const_mul _) fun _ => by rw [dist_chord_left, mul_left_comm]
  · exact le_of_tendsto_of_tendsto' (c.tendsto_dist_limF (hx.chord hy _) hy)
      ((c.tendsto_dist_limF hx hy).const_mul _) fun _ => by rw [dist_chord_right, mul_left_comm]

lemma limF_cadd (hx : Uniform l x) (hy : Uniform l y) :
    c.limF (fun i => cadd (x i) (y i)) = cadd (c.limF x) (c.limF y) := by
  simp_rw [cadd_eq]
  rw [c.limF_dil (hx.chord hy _), c.limF_chord hx hy]

lemma limF_le_iff (hx : Uniform l x) (hy : Uniform l y) :
    c.limF x ≤ c.limF y ↔ Tendsto (fun i => r i * gap (x i) (y i)) l (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun h => h ▸ c.tendsto_gap_limF hx hy, tendsto_nhds_unique (c.tendsto_gap_limF hx hy)⟩

lemma limF_eq_iff (hx : Uniform l x) (hy : Uniform l y) :
    c.limF x = c.limF y ↔ Tendsto (fun i => r i * d1 (x i) (y i)) l (𝓝 0) := by
  rw [← d1_eq_zero]
  exact ⟨fun h => h ▸ c.tendsto_d1_limF hx hy, tendsto_nhds_unique (c.tendsto_d1_limF hx hy)⟩

section Unit
variable (c : RankCone l L M)

lemma tendsto_len_limF' (hx : Uniform l x) :
    Tendsto (fun i => len (x i)) l (𝓝 (len (c.limF x))) := by
  simpa only [one_mul] using c.tendsto_len_limF hx

lemma tendsto_gap_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => gap (x i) (y i)) l (𝓝 (gap (c.limF x) (c.limF y))) := by
  simpa only [one_mul] using c.tendsto_gap_limF hx hy

lemma tendsto_call_limF' (hx : Uniform l x) (hy : Uniform l y) (t : ℝ) :
    Tendsto (fun i => call (x i) (y i) t) l (𝓝 (call (c.limF x) (c.limF y) t)) := by
  simpa only [one_mul] using c.tendsto_call_limF hx hy t

lemma tendsto_d1_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => d1 (x i) (y i)) l (𝓝 (d1 (c.limF x) (c.limF y))) := by
  simpa only [one_mul] using c.tendsto_d1_limF hx hy

lemma tendsto_dist_sq_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => dist (x i) (y i)^2) l (𝓝 (dist (c.limF x) (c.limF y)^2)) := by
  simpa only [one_mul] using c.tendsto_dist_sq_limF hx hy

lemma tendsto_size_sq_limF' (hx : Uniform l x) :
    Tendsto (fun i => size (x i)^2) l (𝓝 (size (c.limF x)^2)) := by
  simpa only [one_mul] using c.tendsto_size_sq_limF hx

lemma tendsto_dist_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => dist (x i) (y i)) l
      (𝓝 (dist (c.limF x) (c.limF y))) := by
  simpa only [Real.sqrt_one, one_mul] using c.tendsto_dist_limF hx hy

lemma tendsto_size_limF' (hx : Uniform l x) :
    Tendsto (fun i => size (x i)) l (𝓝 (size (c.limF x))) := by
  simpa only [Real.sqrt_one, one_mul] using c.tendsto_size_limF hx

lemma tendsto_pair_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair (c.limF x) (c.limF y))) := by
  simpa only [one_mul] using c.tendsto_pair_limF hx hy

lemma limF_le_iff' (hx : Uniform l x) (hy : Uniform l y) :
    c.limF x ≤ c.limF y ↔ Tendsto (fun i => gap (x i) (y i)) l (𝓝 0) := by
  simpa only [one_mul] using c.limF_le_iff hx hy

lemma limF_eq_iff' (hx : Uniform l x) (hy : Uniform l y) :
    c.limF x = c.limF y ↔ Tendsto (fun i => d1 (x i) (y i)) l (𝓝 0) := by
  simpa only [one_mul] using c.limF_eq_iff hx hy

end Unit

section Lifting

variable {a b : ℝ}

private abbrev Cap (a b : ℝ) (x : ∀ i, F (L i)) : Prop := ∀ i, InCap a b (x i)

omit [l.NeBot] in
private lemma unif (h : Cap a b x) : Uniform l x :=
  ⟨a,b,.of_forall h⟩

private lemma interpolate (x y : ℕ → ∀ i, F (L i))
    (hx : ∀ n, Cap a b (x n)) (hy : ∀ n, Cap a b (y n))
    (h : ∀ n m, c.limF (x n) ≤ c.limF (y m)) :
    ∃ z, Cap a b z ∧ (∀ n, c.limF (x n) ≤ c.limF z) ∧ (∀ m, c.limF z ≤ c.limF (y m)) := by
  have lo (n k : ℕ) : ∃ f, Cap a b f ∧ c.limF f = c.limF (x n) ∧
      f ≤ x n ∧ ∀ m < k, f ≤ y m := by
    induction k with
    | zero => exact ⟨_,hx n,rfl,le_rfl,by simp⟩
    | succ k ih =>
      obtain ⟨f,u,e,t,w⟩ := ih
      refine ⟨f ⊓ y k, fun i => (u i).inf (hy k i), ?_, inf_le_left.trans t, ?_⟩
      · exact (c.limF_inf (unif u) (unif (hy k))).trans (by rw [e, inf_eq_left.mpr (h ..)])
      · intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with g|rfl
        · exact inf_le_left.trans (w m g)
        · exact inf_le_right
  choose f u e t w using fun n => lo n n
  have hi (m k : ℕ) : ∃ g, Cap a b g ∧ c.limF g = c.limF (y m) ∧
      ∀ n, n < k ∨ m < n → f n ≤ g := by
    induction k with
    | zero => exact ⟨_,hy m,rfl,fun n hn => w n m (by omega)⟩
    | succ k ih =>
      obtain ⟨g,v,d,p⟩ := ih
      refine ⟨x k ⊔ g, fun i => (hx k i).sup (v i), ?_, ?_⟩
      · exact (c.limF_sup (unif (hx k)) (unif v)).trans (by rw [d, sup_eq_right.mpr (h ..)])
      · intro n hn
        rcases eq_or_ne n k with rfl|g
        · exact (t _).trans le_sup_left
        · exact (p n (by omega)).trans le_sup_right
  let := fun i => WBT.cond (F (L i))
  let z i := ⨆ n, f n i
  have hle n i : f n i ≤ z i := le_ciSup (f := fun n => f n i)
    ⟨anchor b, forall_mem_range.mpr fun n => (u n i).2⟩ n
  have hz : Cap a b z := fun i => ⟨(u 0 i).1.trans (hle ..), ciSup_le fun n => (u n i).2⟩
  refine ⟨z,hz,fun n => (e n).ge.trans
    (c.limF_mono (unif (u n)) (unif hz) (.of_forall (hle n))), fun m => ?_⟩
  obtain ⟨g,v,d,p⟩ := hi m (m+1)
  rw [← d]
  exact c.limF_mono (unif hz) (unif v) (.of_forall fun i => ciSup_le fun n => p n (by omega) i)

private def step {N : Type*} [RankLat N] [FTh N] (a b : ℝ) (u : N) : F N :=
  shift (dil (b-a) (indic u)) a

private lemma cut_step {N : Type*} [RankLat N] [FTh N] (u : N) (t : ℝ) :
    cut (step a b u) t = if t ≤ a then ⊤ else if t ≤ b then u else ⊥ := by
  rw [step, cut_shift, cut_dil_ind]
  simp only [sub_nonpos, sub_le_sub_iff_right]

omit [l.NeBot] in
private lemma step_cap (hab : a ≤ b) (u : ∀ i, L i) :
    Cap a b (fun i => step a b (u i)) := fun _ =>
  ⟨anchor_le_iff.mpr (by rw [cut_step, ite_eq_left le_rfl]), le_anchor_iff.mpr fun _ h => by
    rw [cut_step, ite_eq_right (hab.trans_lt h).not_ge, ite_eq_right h.not_ge]⟩

private lemma limF_step (u : ∀ i, L i) (a b : ℝ) :
    c.limF (fun i => step a b (u i)) = step a b (c.lim u) := by
  unfold step
  rw [c.limF_shift ((uniform_indic u).dil _), c.limF_dil (uniform_indic u), c.limF_indic]

/-- Any bounded flag in the limit is represented (no countable
incompleteness needed if surjective on cuts). Interpolate between
countably many lifted lower and upper bounds; the countable
interpolation is by the lattice-priority trick above. -/
lemma exists_limF (surj : Function.Surjective c.lim) (hab : a ≤ b)
    {z : F M} (hz : InCap a b z) :
    ∃ x, (∀ i, InCap a b (x i)) ∧ c.limF x = z := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ℚ
  let r n := max a (min (f n : ℝ) b)
  have l n : a ≤ r n := le_max_left ..
  have g n : r n ≤ b := max_le hab (min_le_right ..)
  choose u hu using fun n => surj (cut z (r n))
  let x n i := step a (r n) (u n i)
  let y n i := step (r n) b (u n i)
  have lo n : c.limF (x n) ≤ z := by
    rw [limF_step, hu]
    apply le_iff_cut.mpr
    intro t
    rw [cut_step]
    split
    · exact (hz.cut_top (by assumption)).ge
    · split
      · exact antitone_cut z (by assumption)
      · exact bot_le
  have hi n : z ≤ c.limF (y n) := by
    rw [limF_step, hu]
    apply le_iff_cut.mpr
    intro t
    rw [cut_step]
    split
    · exact le_top
    · split
      · exact antitone_cut z (le_of_not_ge (by assumption))
      · exact (hz.cut_bot (lt_of_not_ge (by assumption))).le
  obtain ⟨w,p,hx,hy⟩ := c.interpolate (a := a) (b := b) x y
    (fun n i => (step_cap (l n) _ i).mono le_rfl (g n))
    (fun n i => (step_cap (g n) _ i).mono (l n) le_rfl) (fun n m => (lo n).trans (hi m))
  refine ⟨w,p, cut_ext fun t => ?_⟩
  have hw := c.inCap_limF (.of_forall p)
  rcases le_or_gt t a with h|ha
  · rw [hw.cut_top h, hz.cut_top h]
  rcases lt_or_ge b t with h|hb
  · rw [hw.cut_bot h, hz.cut_bot h]
  have dense s (hs : s < t) : ∃ n, max s a < r n ∧ r n < t := by
    obtain ⟨q, h, ht⟩ := exists_rat_btwn (max_lt hs ha)
    obtain ⟨n,rfl⟩ := hf q
    have e : r n = f n := by
      dsimp [r]
      rw [min_eq_left (ht.le.trans hb), max_eq_right (max_lt_iff.mp h).2.le]
    exact ⟨n, e.symm ▸ h, e.symm ▸ ht⟩
  apply le_antisymm
  · apply ge_of_tendsto ((cut_left z t).mono Iio_subset_Iic_self)
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨n,e,d⟩ := dense _ hs
    refine (cut_mono (hy n) _).trans ?_
    rw [limF_step, hu, cut_step, ite_eq_right d.not_ge, ite_eq_left hb]
    exact antitone_cut z (max_lt_iff.mp e).1.le
  · apply ge_of_tendsto ((cut_left (c.limF w) t).mono Iio_subset_Iic_self)
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨n,e,d⟩ := dense _ hs
    refine le_trans ?_ ((cut_mono (hx n) (r n)).trans (antitone_cut _ (max_lt_iff.mp e).1.le))
    rw [limF_step, hu, cut_step, ite_eq_right (max_lt_iff.mp e).2.not_ge, ite_eq_left le_rfl]
    exact antitone_cut z d.le

end Lifting
end OAI.NumberTheory.BSD.RADCOM.RankCone
