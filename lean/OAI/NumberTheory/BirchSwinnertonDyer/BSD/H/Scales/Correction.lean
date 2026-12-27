module
public import Mathlib.Algebra.Order.Sub.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Scales.Scales

/-!
# The lexicographic linear correction

A regular function of the scales is sublinear with bounded additive
increments, and depends on finitely many slots. In particular the global
pressure of a dynamic configuration will be regular.

We prove that there is a linear minorant `m` such that `p - m` tends to zero
along lex. Moreover this holds after translating the argument by any
fixed vector. This strong form gives easy stripping results even with
separately delayed groups of scales.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Scales
open Filter Set
open scoped Topology NNReal

/-! ## Single rays -/

/-- Strip with slope `m`. -/
structure Slope (f : ℝ≥0 → ℝ) (m : ℝ) : Prop where
  upper (s t : ℝ≥0) : f (s+t) ≤ f s + t * m
  lower : ∃ C : ℝ, ∀ t : ℝ≥0, t * m ≤ f t + C

namespace Slope
variable {f : ℝ≥0 → ℝ} {m : ℝ}

lemma antitone (h : Slope f m) : Antitone (fun t => f t - t*m) := by
  intro s t le
  obtain ⟨t,rfl⟩ := exists_add_of_le le
  push_cast; linarith [h.upper s t]

lemma bdd (h : Slope f m) : BddBelow (range (fun t => f t - t*m)) := by
  obtain ⟨C,hC⟩ := h.lower
  exact ⟨-C, forall_mem_range.mpr fun t => by linarith [hC t]⟩

lemma tends (h : Slope f m) :
    Tendsto (fun t => f t - t*m) atTop (𝓝 (⨅ t, f t - t*m)) :=
  tendsto_atTop_ciInf h.antitone h.bdd

lemma add (h : Slope f m) (s : ℝ≥0) :
    Tendsto (fun t => f (t+s) - f t) atTop (𝓝 (s*m)) := by
  have g := (h.tends.comp
    (tendsto_atTop_mono (fun t => show t ≤ t+s by simp) tendsto_id
      : Tendsto (· + s) atTop atTop)).sub h.tends
  rw [sub_self] at g
  have g' := g.add_const (s*m)
  rw [zero_add] at g'
  exact g'.congr fun t => by simp only [Function.comp_apply]; push_cast; ring
end Slope

lemma tends_shift (s : ℝ≥0) : Tendsto (· - s) atTop atTop :=
  tendsto_atTop.2 fun x =>
    (eventually_ge_atTop (x+s)).mono fun _ ht => le_tsub_of_add_le_right ht

lemma Slope.sub {f m} (h : Slope f m) (s : ℝ≥0) :
    Tendsto (fun t => f t - f (t-s)) atTop (𝓝 (s*m)) := by
  refine ((h.add s).comp (tends_shift s)).congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  simp only [Function.comp_apply, tsub_add_cancel_of_le ht]

/-! ## Regularity -/

variable {X Y Z : Type*}

/-- Finite coordinate dependence. -/
def Short (f : Scales → X) : Prop := ∃ n, DependsOn f (Iio n)

lemma Short.map {f : Scales → X} (h : Short f) (g : X → Y) : Short (fun s => g (f s)) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n, fun _ _ h => congrArg g (hn h)⟩

lemma Short.map₂ {f : Scales → X} {g : Scales → Y} (hf : Short f) (hg : Short g) (h : X → Y → Z) :
    Short (fun s => h (f s) (g s)) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨max n m, fun s t e => congrArg₂ h ?_ ?_⟩
  · exact hn.mono (Iio_subset_Iio (le_max_left ..)) e
  · exact hm.mono (Iio_subset_Iio (le_max_right ..)) e

structure Regular (p : Scales → ℝ) : Prop where
  short : Short p
  add (s t : Scales) : p (s+t) ≤ p s + p t
  smul (a : ℝ≥0) (s : Scales) : p (a • s) = a * p s
  lower (y : Scales) : ∃ c, ∀ x, p x ≤ p (x+y) + c

lemma Regular.zero {p} (h : Regular p) : p 0 = 0 := by simpa using h.smul 0 0

def AddFirst (p : Scales → ℝ) (b : ℕ) : Prop :=
  ∀ x y, First b x → First b y → p (x+y) = p x + p y

structure Correction (p : Scales → ℝ) (m : Scales →ₗ[ℝ≥0] ℝ) : Prop where
  short : Short m
  le (s) : m s ≤ p s
  tends (x y : Scales) : Tendsto (fun s => p (s-x+y) - m (s-x+y)) stream (𝓝 0)
  exact_first (b) (h : AddFirst p b) {s} (hs : First b s) : m s = p s

lemma Short.shift {f : Scales → X} (h : Short f) (x y) :
    Short (fun s => f (s-x+y)) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n, fun _ _ h' => h (fun i hi => by simp [h' i hi])⟩

lemma Short.tendsto_drop {f : Scales → X} (h : Short f) (k) {l : Filter X} :
    Tendsto (fun s => f (drop k s)) stream l ↔ Tendsto f stream l := by
  obtain ⟨_,h⟩ := h
  exact Scales.tendsto_drop h k

lemma Short.dropped {f : Scales → X} (h : Short f) (k) :
    Short (fun s => f (drop k s)) := by
  obtain ⟨n,h⟩ := h
  exact ⟨k+n, fun _ _ h' => h fun i hi => h' (k+i) (Nat.add_lt_add_left hi k)⟩

lemma cons_first {b s} (h : First b s) (r) : First (b+1) (cons r s) := by
  rintro (_|i) hi
  · omega
  · exact h i (by omega)

lemma First.zero {s} (h : First 0 s) : s = 0 :=
  funext fun i => h i (by omega)

/-! ## Strip the first scale -/
namespace Regular
variable {p : Scales → ℝ}

/-- Slope in scale zero. -/
def d (p : Scales → ℝ) := p (cons 1 0)

lemma ray (h : Regular p) (r : ℝ≥0) : p (cons r 0) = r * d p := by
  simpa only [← cons_smul, mul_one, smul_zero, d] using h.smul r (cons 1 0)

lemma slope (h : Regular p) (s : Scales) : Slope (fun r => p (cons r s)) (d p) where
  upper r t := by
    simpa only [← cons_add, add_zero, h.ray] using h.add (cons r s) (cons t 0)
  lower := by
    obtain ⟨c,hc⟩ := h.lower (cons 0 s)
    exact ⟨c,fun r => by simpa only [← cons_add, add_zero, zero_add, h.ray] using hc (cons r 0)⟩

/-- Remainder. -/
def q (p : Scales → ℝ) (s : Scales) := ⨅ r, p (cons r s) - r*d p

lemma q_le (h : Regular p) (s r) : q p s ≤ p (cons r s) - r*d p :=
  ciInf_le (h.slope s).bdd r

lemma tendsto_q (h : Regular p) (s) :
    Tendsto (fun r => p (cons r s) - r*d p) atTop (𝓝 (q p s)) :=
  (h.slope s).tends

lemma q_zero (h : Regular p) : q p 0 = 0 := by simp [q,h.ray]

lemma q_dep {n} (h : DependsOn p (Iio (n+1))) : DependsOn (q p) (Iio n) := by
  intro s t he
  unfold q
  refine iInf_congr fun r => congrArg (· - _) (h ?_)
  rintro (_|i) hi
  · rfl
  · exact he i (Nat.lt_of_succ_lt_succ hi)

lemma regular_q (h : Regular p) : Regular (q p) where
  short := by
    obtain ⟨n,hn⟩ := h.short
    exact ⟨n, q_dep (hn.mono (Iio_subset_Iio (Nat.le_succ _)))⟩
  add s t := by
    refine ge_of_tendsto ((h.tendsto_q s).add (h.tendsto_q t)) (.of_forall fun r => ?_)
    refine (h.q_le _ (r+r)).trans ?_
    rw [cons_add, sub_add_sub_comm, ← add_mul, NNReal.coe_add]
    exact sub_le_sub_right (h.add ..) _
  smul a s := by
    rcases eq_or_ne a 0 with rfl|ha
    · simp [h.q_zero]
    have u : Tendsto (a * ·) atTop atTop :=
      tendsto_id.const_mul_atTop (pos_of_ne_zero ha)
    refine tendsto_nhds_unique ((h.tendsto_q _).comp u)
      (((h.tendsto_q s).const_mul (a:ℝ)).congr ?_)
    intro r
    simp only [Function.comp_apply, cons_smul, h.smul, NNReal.coe_mul]
    ring
  lower y := by
    obtain ⟨c,hc⟩ := h.lower (cons 0 y)
    refine ⟨c, fun x => le_of_tendsto_of_tendsto' (h.tendsto_q x)
      ((h.tendsto_q _).add_const c) fun r => ?_⟩
    rw [sub_add_eq_add_sub]
    exact sub_le_sub_right (by simpa only [← cons_add,add_zero] using hc (cons r x)) _

lemma q_eq (h : Regular p) {b} (ha : AddFirst p (b+1)) {s} (hs : First b s) (r) :
    q p s = p (cons r s) - r*d p := by
  have he (t) : p (cons t s) - t*d p = p (cons 0 s) := by
    rw [sub_eq_iff_eq_add', ← h.ray,
        ← ha _ _ (cons_first (zero_first b) t) (cons_first hs 0),
        ← cons_add, add_zero, zero_add]
  simp [q,he]

lemma q_first (h : Regular p) {b} (ha : AddFirst p (b+1)) :
    AddFirst (q p) b := by
  intro x y hx hy
  rw [h.q_eq ha (hx.add hy) 0, h.q_eq ha hx 0, h.q_eq ha hy 0]
  simp only [NNReal.coe_zero, zero_mul, sub_zero]
  simpa only [← cons_add,zero_add] using ha _ _ (cons_first hx 0) (cons_first hy 0)

/-- Put the first term back into a linear correction. -/
def restore (p : Scales → ℝ) (m : Scales →ₗ[ℝ≥0] ℝ) : Scales →ₗ[ℝ≥0] ℝ where
  toFun s := s 0 * d p + m (drop 1 s)
  map_add' := by intros; simp; ring
  map_smul' a s := by
    change _ + m (a • drop 1 s) = _
    simp [NNReal.smul_def]; ring

lemma restore_cons (m) (r s) :
    restore p m (cons r s) = r*d p + m s := by simp [restore]

lemma step (h : Regular p) {m} (hm : Correction (q p) m) :
    Correction p (restore p m) where
  short :=
    Short.map₂ (show Short (fun s : Scales => s 0) from ⟨1, fun _ _ h => h 0 Nat.zero_lt_one⟩)
      (hm.short.dropped 1) (fun r a => r * d p + a)
  le s := by
    rw [← cons_drop s, restore_cons]
    exact le_sub_iff_add_le'.mp ((hm.le _).trans (h.q_le ..))
  exact_first b ha s hs := by
    cases b with
    | zero => rw [hs.zero,map_zero,h.zero]
    | succ b =>
      have ht : First b (drop 1 s) := First.drop_left (by rwa [Nat.add_comm])
      rw [← cons_drop s, restore_cons, hm.exact_first _ (h.q_first ha) ht,
        h.q_eq ha ht (s 0), add_sub_cancel]
  tends x y := by
    let g := fun s : Scales => q p (s-drop 1 x+drop 1 y) - m (s-drop 1 x+drop 1 y)
    have hg : Short g :=
      (h.regular_q.short.map₂ hm.short (· - ·)).shift _ _
    refine (lex_splice 1).combine (.of_forall fun t => ?_) ((hg.tendsto_drop 1).mpr (hm.tends ..))
    let j (s : Scales) := s 0 - x 0 + y 0
    have hj : Tendsto j stream atTop :=
      tendsto_atTop_mono (fun s => show s 0 - x 0 ≤ s 0 - x 0 + y 0 by simp)
        ((tends_shift (x 0)).comp (lex_atTop 0))
    let u := drop 1 t - drop 1 x + drop 1 y
    refine (((h.tendsto_q u).comp hj).sub_const (m u)).congr (fun s => ?_)
    have : splice 1 s t - x + y = cons (j s) u := by
      funext i; cases i
      · rfl
      · simp [splice,u,drop,add_comm]
    rw [this, restore_cons, ← sub_sub]
    rfl

/-- Strip all the scales. -/
theorem correction (h : Regular p) : ∃ m, Correction p m := by
  obtain ⟨n,hn⟩ := h.short
  induction n generalizing p with
  | zero =>
    have hp (s) : p s = 0 := (hn (x := s) (y := 0) (by simp)).trans h.zero
    exact ⟨0, ⟨0,fun _ _ _ => rfl⟩, by simp [hp],
      fun _ _ => by simp [hp],
      by simp [hp]⟩
  | succ _ ih =>
    obtain ⟨m,hm⟩ := ih h.regular_q (q_dep hn)
    exact ⟨_,h.step hm⟩

end Regular

/-! ## Consequences for through-costs -/

namespace Correction
variable {p : Scales → ℝ} {m : Scales →ₗ[ℝ≥0] ℝ}

lemma tends_zero (h : Correction p m) :
    Tendsto (fun s => p s - m s) stream (𝓝 0) := by simpa using h.tends 0 0

lemma tends_sub (h : Correction p m) (x) :
    Tendsto (fun s => p (s-x) - m (s-x)) stream (𝓝 0) := by simpa using h.tends x 0

end Correction

lemma Short.cancel {f : Scales → X} (h : Short f) (x y : Scales) :
    ∀ᶠ s in stream, f ((s-x)+y+x) = f (s+y) := by
  obtain ⟨n,h⟩ := h
  filter_upwards [(lex_clip n).eventually (part_large (clip_first n x))] with s hs
  refine h fun i hi => ?_
  have hi' := hs i
  rw [clip_eq x hi, clip_eq s hi] at hi'
  change s i - x i + y i + x i = _
  rw [add_right_comm, tsub_add_cancel_of_le hi']
  rfl

lemma Short.cancel' {f : Scales → X} (h : Short f) (x : Scales) :
    ∀ᶠ s in stream, f (x+(s-x)) = f s := by
  filter_upwards [h.cancel x 0] with s hs
  simpa [add_comm] using hs

namespace Correction
variable {p : Scales → ℝ} {m : Scales →ₗ[ℝ≥0] ℝ}

lemma increment (h : Correction p m) (x y) :
    Tendsto (fun s => p (s-x+y) - p s) stream (𝓝 (m y - m x)) := by
  have g := ((h.tends x y).sub h.tends_zero).add_const (m y - m x)
  rw [sub_zero, zero_add] at g
  refine g.congr' ?_
  filter_upwards [h.short.cancel' x] with s hs
  rw [map_add] at hs ⊢
  linarith

lemma unique (h : Correction p m) {m'} (h' : Correction p m') : m = m' := by
  ext x
  simpa using tendsto_nhds_unique (h.increment 0 x) (h'.increment 0 x)

/-- Infimum principle. If `f(s+t)` is bounded above by `f(s)+p(t)`, then
any limit of the remainder `f-m` is the infimum.
This is the correction argument used to prove stability under delays. -/
lemma minimal (h : Correction p m) {f : Scales → ℝ} (hf : Short f)
    (recn : ∀ x y, f (x+y) ≤ f x + p y)
    {a} (ha : Tendsto (fun s => f s - m s) stream (𝓝 a)) (x) :
    a ≤ f x - m x := by
  have g := (h.tends_sub x).const_add (f x - m x)
  rw [add_zero] at g
  refine le_of_tendsto_of_tendsto ha g ?_
  filter_upwards [hf.cancel' x, h.short.cancel' x] with s hs hs'
  rw [← hs, ← hs', map_add, sub_add_sub_comm]
  exact sub_le_sub_right (recn ..) _

end Correction
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Scales
