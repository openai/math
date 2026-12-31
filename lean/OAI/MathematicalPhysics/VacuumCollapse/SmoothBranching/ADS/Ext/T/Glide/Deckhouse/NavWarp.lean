module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse.NavLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav.Logbook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Chart costs and coherence

A local calculus for the maps in `Board`. We can pass back and forth
between the symbol and the raw representatives, including on an entire
disc. The width is for ShiftRate, convenient for keeping some coordinates
unbounded.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section

open Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open Quay Ultra ZoomCalc
open ZoomCalc.Cart (size)

variable [Zoom]

section

/-- An analytic-disc and increment bound on the symbol; tame modeling on
the entire disc. -/
structure Pass
  {A R : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  {B S : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]
  (w : ℝ) (f : A → B) (g : Hy (R → S)) (a : A) : Prop where
  nonneg : 0 ≤ w
  shift : ShiftRate w {a} f
  draws : ∀ y ∈ disc w a, DrawsAt f g y

namespace Pass
variable {A R : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
variable {B S : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]
variable {C T : Type}
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps C T] [RepsCart C T]

variable {w v : ℝ} {f f' : A → B} {g g' : Hy (R → S)} {a : A} {x : Hy R} {U : Set A}

lemma mono (h : Pass w f g a) (l : w ≤ v) : Pass v f g a :=
  ⟨h.nonneg.trans l, h.shift.mono l, fun _ hy => h.draws _ (disc_anti l hy)⟩

lemma hol (h : Pass w f g a) : Hol f (disc w a) := h.shift.hol a rfl

lemma models (h : Pass w f g a) : ModelsOn f g (disc w a) :=
  modelsOn_of_drawsAt h.draws

lemma tame (h : Pass w f g a) : TameZ g (disc w a) :=
  tameZ_of_drawsAt h.draws

lemma draw (h : Pass w f g a) : DrawsAt f g a := h.draws a mem_disc_self

lemma reads (h : Pass w f g a) (hx : Reads a x) : Reads (f a) (g x) :=
  h.draw.reads hx

lemma congr (h : Pass w f g a) (he : EqOn f f' (disc w a)) : Pass w f' g a := by
  refine ⟨h.nonneg, h.shift.congr (by rintro _ rfl; exact he), fun y hy =>
    (h.draws _ hy).congr ?_⟩
  have hn : NearZ y (disc w a) := ⟨w, by rw [disc_eq hy]⟩
  exact (mem_nhdsZ.mpr hn).mono fun _ hx => (he hx).symm

lemma raw (h : Pass w f g a)
    (he : ∀ y ∈ disc w a, ∀ x : Hy R, Reads y x → Ev (g' x = g x)) : Pass w f g' a :=
  ⟨h.nonneg, h.shift, fun y hy => (h.draws _ hy).congr_raw (he y hy)⟩

lemma ev_eq (h : Pass w f g a) (he : Ev (g' = g)) : Pass w f g' a :=
  h.raw fun _ _ _ _ => he.mono (fun h => by rw [h])

lemma shadow (h : Pass w f g a) (hf : f' = shadowExt g) : Pass w f' g a :=
  h.congr (by
    rw [hf]; intro y hy; exact (readExt_eq (h.models hy (.rep y))).symm)

lemma replace (h : Pass w f g a) (he : Ev (g' = g)) (hf : f' = shadowExt g') :
    Pass w f' g' a ∧ f' a = f a := by
  have k := h.ev_eq he
  exact ⟨k.shadow hf, by rw [hf]; exact readExt_eq (k.reads (.rep a))⟩

lemma gather (h : ∀ a ∈ U, Pass w f g a) : ShiftRate w U f where
  lifts := ⟨g, fun _ ha _ hx => (h _ ha).reads hx⟩
  hol _ ha := (h _ ha).hol
  diff _ ha := (h _ ha).shift.diff _ rfl

lemma of_shift (h : ShiftRate w U f) (hw : 0 ≤ w)
    (m : ModelsOn f g U) (t : TameZ g U) (hs : disc w a ⊆ U) : Pass w f g a :=
  ⟨hw, h.restrict (singleton_subset_iff.mpr (hs mem_disc_self)), fun y hy =>
    m.drawsAt t ⟨w, by rw [disc_eq hy]; exact hs⟩⟩

lemma price0 (h : Pass w f g a) (p : Price 0 (f a)) : ∀ y ∈ disc w a, Price 0 (f y) :=
  fun _ hy => by simpa only [sub_add_cancel] using (h.shift.diff a rfl _ hy).price.add p

lemma small [ArcTheory] (hw : 0 ≤ w) (d : ∀ y ∈ disc w a, DrawsAt f g y)
    (h : Hol f (disc w a)) (p : ∀ y ∈ disc w a, Price 0 (f y)) : Pass w f g a := by
  refine ⟨hw, ⟨⟨⟨g, ?_⟩, ?_⟩, ?_⟩, d⟩
  · rintro _ rfl _ hx; exact (d _ mem_disc_self).reads hx
  · rintro _ rfl; exact h
  rintro _ rfl y hy
  simpa using h.high_sub_disc p hy mem_disc_self (mem_disc.mp hy)

lemma of_rateZ [TransferTheory] [ArcTheory] (hw : 0 ≤ w)
    (h : ModelsOn f g (disc w a)) (t : RateZ g (disc w a) 0 w) : Pass w f g a :=
  .small hw (fun _ hy => h.drawsAt t.tame ⟨w, by rw [disc_eq hy]⟩) (h.hol_of_rate t)
    fun y hy => (h hy (.rep y)).price_norm_iff.mpr (t.value hy (.rep y))

lemma rateZ [TransferTheory] (h : Pass w f g a) (p : Price 0 (f a)) : RateZ g (disc w a) 0 w :=
  h.models.rate_of_hol h.tame h.hol (h.price0 p)

lemma comp [ArcTheory] {F : B → C} {G : Hy (S → T)}
    (k : Pass v F G (f a)) (h : Pass w f g a) :
    Pass (w+v) (fun x => F (f x)) (fun x => G (g x)) a :=
  ⟨add_nonneg h.nonneg k.nonneg, k.shift.comp h.shift (by rintro _ rfl; rfl) k.nonneg,
    fun _ hy => (k.draws _ (h.shift.mapsTo_disc rfl k.nonneg hy)).comp (h.draws _
      (disc_anti (le_add_of_nonneg_right k.nonneg) hy))⟩

lemma post [ArcTheory] {F : B → C} {G : Hy (S → T)}
    (h : Pass w f g a) (k : Pass 0 F G (f a)) :
    Pass w (fun x => F (f x)) (fun x => G (g x)) a := (k.comp h).mono (add_zero w).le

lemma via [ArcTheory] {F : B → C} {G : Hy (S → T)}
    (h : Pass w f g a) (k : Pass v F G (f a)) :
    Pass (w+v) (fun x => F (f x)) (fun x => G (g x)) a := k.comp h

lemma pre [ArcTheory] {F : B → C} {G : Hy (S → T)}
    (h : Pass 0 f g a) (k : Pass w F G (f a)) :
    Pass w (fun x => F (f x)) (fun x => G (g x)) a := (k.comp h).mono (zero_add w).le

lemma const (hw : 0 ≤ w) {b : B} {y : Hy S} (hb : Reads b y) :
    Pass w (fun _ => b) (fun _ => y) a := ⟨hw, .const _, fun _ _ => .const hb⟩

lemma id (a : A) (hw : 0 ≤ w) : Pass w (fun x => x) (fun x => x) a :=
  ⟨hw, .id hw, fun _ _ => .id⟩

lemma add (h : Pass w f g a) (h' : Pass w f' g' a) :
    Pass w (fun x => f x + f' x) (fun x => g x + g' x) a :=
  ⟨h.nonneg, h.shift.add h'.shift, fun _ hy => (h.draws _ hy).add (h'.draws _ hy)⟩

lemma sub (h : Pass w f g a) (h' : Pass w f' g' a) :
    Pass w (fun x => f x - f' x) (fun x => g x - g' x) a :=
  ⟨h.nonneg, h.shift.sub h'.shift, fun _ hy => (h.draws _ hy).sub (h'.draws _ hy)⟩

lemma neg (h : Pass w f g a) : Pass w (fun x => -f x) (fun x => -g x) a :=
  ⟨h.nonneg, h.shift.neg, fun _ hy => (h.draws _ hy).neg⟩

lemma pair {F : A → C} {G : Hy (R → T)} (h : Pass w f g a) (k : Pass w F G a) :
    Pass w (fun x => (f x, F x)) (fun x => (g x, G x)) a :=
  ⟨h.nonneg, h.shift.pair k.shift, fun _ hy => (h.draws _ hy).pair (k.draws _ hy)⟩

section
variable {F : A → B × C} {G : Hy (R → S × T)}

lemma fst (h : Pass w F G a) : Pass w (fun x => (F x).1) (fun x => (G x).1) a :=
  ⟨h.nonneg, h.shift.fst, fun _ hy => (h.draws _ hy).fst⟩

lemma snd (h : Pass w F G a) : Pass w (fun x => (F x).2) (fun x => (G x).2) a :=
  ⟨h.nonneg, h.shift.snd, fun _ hy => (h.draws _ hy).snd⟩
end

section
variable {n : ℕ} {F : A → KV n} {G : Hy (R → V n)}

lemma apply (h : Pass w F G a) (i) : Pass w (fun x => F x i) (fun x => G x i) a :=
  ⟨h.nonneg, h.shift.apply i, fun _ hy => (h.draws _ hy).apply i⟩

lemma pi [NeZero n] (h : ∀ i, Pass w (fun x => F x i) (fun x => G x i) a) : Pass w F G a :=
  ⟨(h 0).nonneg, .pi (fun i => (h i).shift), fun _ hy => .pi (fun i => (h i).draws _ hy)⟩
end

variable {c d e k : A → K} {u t s m : Hy (R → ℝ)}

lemma v2 (hc : Pass w c u a) (hd : Pass w d t a) :
    Pass w (fun x => vec2 (c x) (d x)) (fun x => vec2 (u x) (t x)) a := by
  apply pi; intro i; fin_cases i
  · exact hc
  · exact hd

lemma v3 (hc : Pass w c u a) (hd : Pass w d t a) (he : Pass w e s a) :
    Pass w (fun x => vec3 (c x) (d x) (e x)) (fun x => vec3 (u x) (t x) (s x)) a := by
  apply pi; intro i; fin_cases i
  · exact hc
  · exact hd
  · exact he

lemma v4 (hc : Pass w c u a) (hd : Pass w d t a) (he : Pass w e s a) (hk : Pass w k m a) :
    Pass w (fun x => vec4 (c x) (d x) (e x) (k x)) (fun x => vec4 (u x) (t x) (s x) (m x)) a := by
  apply pi; intro i; fin_cases i
  · exact hc
  · exact hd
  · exact he
  · exact hk

variable [ArcTheory]

lemma smul (h : Pass w c u a) (k : Pass w f g a) (hp : Price 0 (c a)) (kp : Price 0 (f a)) :
    Pass w (fun x => c x • f x) (fun x => u x • g x) a :=
  .small h.nonneg (fun _ hy => (h.draws _ hy).smul (k.draws _ hy)) (h.hol.smul k.hol) fun _ hy => by
    simpa using (h.price0 hp _ hy).smul (k.price0 kp _ hy)

lemma boost (h : Pass w f g a) {b : K} {t : Hy ℝ} (hv : 0 ≤ v) (hb : Reads b t) (hp : Price (-v) b) :
    Pass (w+v) (fun x => b • f x) (fun x => t • g x) a :=
  ⟨add_nonneg h.nonneg hv, h.shift.const_smul hp hv,
    fun _ hy => (DrawsAt.const hb).smul (h.draws _ (disc_anti (le_add_of_nonneg_right hv) hy))⟩

lemma scale (h : Pass w f g a) {b : K} {t : Hy ℝ} (hb : Reads b t) (hp : Price 0 b) :
    Pass w (fun x => b • f x) (fun x => t • g x) a :=
  (h.boost (le_refl 0) hb (by rwa [neg_zero])).mono (add_zero _).le

lemma cmul (h : Pass w c u a) {b : K} {t : Hy ℝ} (hb : Reads b t) (hp : Price 0 b) :
    Pass w (fun x => b * c x) (fun x => t * u x) a := h.scale hb hp

lemma mul (h : Pass w c u a) (k : Pass w d t a) (hp : Price 0 (c a)) (kp : Price 0 (d a)) :
    Pass w (fun x => c x * d x) (fun x => u x * t x) a :=
  h.smul k hp kp

end Pass

end

local notation "Z" => KV 2
local notation "π" => Real.pi

/-! ## Size and polar operations -/

lemma read_size {n} {x : KV n} {r : Hy (V n)} (hx : Reads x r) : Reads (size x) ‖r‖ :=
  Nav.Boxed.vec.size hx

section
variable {n : ℕ}

lemma size_pos (x : KV n) : 0 ≤ size x :=
  Reads.zero.le (read_size (.rep x)) (.of_forall (norm_nonneg _))

lemma entry (x : KV n) (i) : |x i| ≤ size x :=
  ((Reads.rep x).apply i).abs.le (read_size (.rep x)) (.of_forall (norm_le_pi_norm (rep x) i))

lemma size_bound [NeZero n] {x : KV n} {c} (h : ∀ i, |x i| ≤ c) : size x ≤ c := by
  unfold Cart.size
  exact Finset.sup'_le _ _ (by
    rintro (_|⟨i, ⟨⟩⟩) -
    · exact (abs_nonneg _).trans (h 0)
    exact h i)

lemma size_sub (x y : KV n) : size (x-y) ≤ size x + size y :=
  (read_size ((Reads.rep x).sub (.rep y))).le
    ((read_size (.rep x)).add (read_size (.rep y))) (.of_forall (norm_sub_le ..))

lemma size_add (x y : KV n) : size (x+y) ≤ size x + size y :=
  (read_size ((Reads.rep x).add (.rep y))).le
    ((read_size (.rep x)).add (read_size (.rep y))) (.of_forall (norm_add_le ..))

lemma size_rev (x y : KV n) : size (x-y) = size (y-x) :=
  (read_size ((Reads.rep x).sub (.rep y))).eq
    (read_size ((Reads.rep y).sub (.rep x))) (.of_forall (norm_sub_rev ..))

lemma size_scale (x : KV n) (b : K) : size (b • x) = |b| * size x :=
  (read_size ((Reads.rep b).smul (.rep x))).eq
    ((Reads.rep b).abs.mul (read_size (.rep x))) (.of_forall (norm_smul ..))

lemma size_tri (x y z : KV n) : size (x-z) ≤ size (x-y) + size (y-z) := by
  simpa using size_add (x-y) (y-z)

lemma size_eq {x y : KV n} (h : size (x-y) ≤ 0) : x = y := by
  ext i; exact sub_eq_zero.mp (abs_nonpos_iff.mp ((entry _ i).trans h))

end

def ray (r s : K) := (1+r) • circle s

lemma read_vec {a b : K} {x y : Hy ℝ} (ha : Reads a x) (hb : Reads b y) :
    Reads (vec2 a b) (vec2 x y) := by
  intro i; fin_cases i
  · exact ha
  exact hb

lemma read_circle {s : K} {t : Hy ℝ} (hs : Reads s t) : Reads (circle s) (wheel t) :=
  read_vec hs.cos hs.sin

lemma read_ray {r s : K} {q t : Hy ℝ} (hr : Reads r q) (hs : Reads s t) :
    Reads (ray r s) (spoke q t) :=
  (Reads.one.add hr).smul (read_circle hs)

lemma read_length {z : Z} {x : Hy (V 2)} (hz : Reads z x) : Reads (length2 z) (radius x) :=
  by
    unfold length2 radius dotProduct
    simp only [Fin.sum_univ_two]
    exact (((hz 0).mul (hz 0)).add ((hz 1).mul (hz 1))).sqrt

lemma circle_bound (s) : size (circle s) ≤ 1 :=
  (read_size (read_circle (.rep s))).le .one (.of_forall (wheel_le _))

lemma circle_lip (s t) : size (circle s - circle t) ≤ |s-t| :=
  (read_size ((read_circle (.rep s)).sub (read_circle (.rep t)))).le
    ((Reads.rep s).sub (.rep t)).abs (.of_forall (Lens.wheel_lip ..))

lemma size_length (z : Z) : size z ≤ length2 z :=
  (read_size (.rep z)).le (read_length (.rep z)) (.of_forall (norm_le_radius _))

lemma length_lip (z v : Z) : |length2 z - length2 v| ≤ 2 * size (z-v) :=
  ((read_length (.rep z)).sub (read_length (.rep v))).abs.le
    ((Reads.ofNat 2).mul (read_size ((Reads.rep z).sub (.rep v)))) (.of_forall (radius_lip ..))

lemma length_ray {r : K} (hr : 0 < 1+r) (s) : length2 (ray r s) = 1+r :=
  (read_length (read_ray (.rep r) (.rep s))).eq (Reads.one.add (.rep r))
    (((Reads.one.add (.rep r)).ev_pos hr).mono fun h => radius_spoke h.le _)

lemma ray_gap (r q s) : size (ray r s - ray q s) ≤ |r-q| := by
  rw [ray, ray, ← sub_smul, size_scale, add_sub_add_left_eq_sub]
  exact mul_le_of_le_one_right (abs_nonneg _) (circle_bound _)

lemma ray_lip {r : K} (hr : |1+r| ≤ 2) (q s t) :
    size (ray r s - ray q t) ≤ 2*|s-t| + |r-q| := by
  apply (size_tri _ (ray r t) _).trans (add_le_add _ (ray_gap ..))
  rw [ray, ray, ← smul_sub, size_scale]
  exact mul_le_mul hr (circle_lip ..) (size_pos _) (by norm_num)

lemma ray_exists (z : Z) : ∃ s, ray (length2 z - 1) s = z := by
  obtain ⟨t, h⟩ := ev_exists.mp (.of_forall (spoke_exists (rep z)))
  obtain ⟨s, hs⟩ := Nav.bounded_reads (A:=K) (x:=t) h.left
  exact ⟨s, (read_ray ((read_length (.rep z)).sub .one) hs).eq (.rep z) h.right⟩

lemma pi_large : 3 < K.pi := (Shadows.ofNat 3).lt .pi_const Real.pi_gt_three

lemma two_pi_ne : (2*K.pi) ≠ 0 := by linarith only [pi_large]

lemma circle_turn (s) {d} (h : Turn d) : circle (s+d) = circle s := by
  obtain ⟨n, hn⟩ := h
  have k := hn.mul ((Reads.ofNat 2).mul .pi_const)
  rw [div_mul_cancel₀ _ two_pi_ne] at k
  exact (read_circle ((Reads.rep s).add k)).eq (read_circle (.rep s))
    (.of_forall (by intro; simpa only [zsmul_eq_mul] using wheel_per.zsmul n (rep s)))

lemma ray_turn (r s) {d} (h : Turn d) : ray r (s+d) = ray r s := by
  rw [ray, ray, circle_turn s h]

omit [Zoom] in
private lemma real_wrap (s : ℝ) :
    ∃ t, |t| ≤ π ∧ ∃ n : ℤ, (s-t)/(2*π) = n := by
  obtain ⟨n, h⟩ := via_period s
  refine ⟨_, h, -n, ?_⟩
  rw [div_eq_iff Real.two_pi_pos.ne', zsmul_eq_mul, Int.cast_neg]; ring

lemma unwrap (s a : K) :
    ∃ t, Turn (s-t) ∧ circle t = circle s ∧ |t-a| ≤ 4*size (circle s-circle a) := by
  obtain ⟨x, h⟩ := ev_exists.mp (.of_forall (real_wrap (rep s-rep a)))
  obtain ⟨n, hn⟩ := ev_exists.mp h.right
  obtain ⟨u, hu⟩ := Nav.bounded_reads (A:=K) (x:=x) h.left
  let t := a+u
  have ht := (Reads.rep a).add hu
  have k : Turn (s-t) :=
    ⟨n, (((Reads.rep s).sub ht).div ((Reads.ofNat 2).mul .pi_const) two_pi_ne).congr
      (hn.mono fun h => by rwa [← sub_sub])⟩
  have e : circle t = circle s := by simpa using (circle_turn t k).symm
  refine ⟨t, k, e, ?_⟩
  rw [← e]
  exact (ht.sub (.rep a)).abs.le ((Reads.ofNat 4).mul
    (read_size ((read_circle ht).sub (read_circle (.rep a)))))
    (h.left.mono fun h => chord (by simpa))

lemma circle_equal (s t : K) : circle s = circle t ↔ Turn (s-t) := by
  refine ⟨fun e => ?_, fun k => by simpa using circle_turn t k⟩
  obtain ⟨v, k, _, h⟩ := unwrap s t
  rw [e, sub_self] at h
  have z : size (0 : Z) ≤ 0 := size_bound (by simp)
  have : v = t := sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [h, z]))
  rwa [← this]

/-- Cost for choosing a nearby branch from a perturbation of the ray. -/
lemma ray_close {a s r q : K} (hr : 0.99 ≤ 1+r) (hq : 0 < 1+q) :
    ∃ t, circle t = circle s ∧ |t-a| ≤ 12.2 * size (ray q s - ray r a) := by
  obtain ⟨t, _, e, h⟩ := unwrap s a
  refine ⟨t, e, ?_⟩
  have b := length_lip (ray q s) (ray r a)
  rw [length_ray hq, length_ray (by linarith), add_sub_add_left_eq_sub, abs_sub_comm] at b
  have c := size_tri (ray r s) (ray q s) (ray r a)
  have l : 0.99 * size (circle s-circle a) ≤ size (ray r s - ray r a) := by
    rw [ray, ray, ← smul_sub, size_scale]
    exact mul_le_mul_of_nonneg_right (hr.trans (le_abs_self _)) (size_pos _)
  linarith only [h, b, c, l, ray_gap r q s, size_pos (ray q s-ray r a)]

/-! ## Forward and backward directions at zero width -/

lemma pass_first {f : ℝ → ℝ} {F : K → K} [TransferTheory] [ArcTheory]
    (m : ∀ {a : K} {x : Hy ℝ}, Reads a x → Reads (F a) (f x)) (cd : ContDiff ℝ ∞ f)
    (h : ∀ (n : ℕ) x, |iteratedDeriv n f x| ≤ 1) (a : K) : Pass 0 F f a :=
  Pass.of_rateZ le_rfl (fun _ _ _ hx => m hx) fun _ _ x _ n =>
    ⟨.of_forall ((cd.of_le (show (n:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt), by
      simp only [mul_zero, sub_zero, stepR_zero]
      exact .of_abs_le (.of_forall (by
        intro; rw [abs_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, abs_one]; exact h n x))⟩

lemma pass_circle [TransferTheory] [ArcTheory] (a) : Pass 0 circle wheel a :=
  Pass.v2 (pass_first Reads.cos Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one a)
    (pass_first Reads.sin Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one a)

lemma smoothRate {f : V 2 → ℝ} {v} (hf : ContDiffAt ℝ ∞ f v) {z : Z} (h : Shadows z v) :
    RateZ f (disc 0 z) 0 0 := by
  intro y hy x hx n
  simp only [mul_zero, sub_zero, stepR_zero]
  have sh : Shadows y v := by simpa using (mem_disc.mp hy).shadows.add h
  exact allJetAt_iff.mp (AllJetAt.of_near hf (sh hx)) n

lemma limited_vec {n : ℕ} {x : KV n} {b} (hb : Limited b) (h : size x ≤ b) : Limited x :=
  limited_pi_iff.mpr fun _ => hb.of_abs_le ((entry _ _).trans (h.trans (le_abs_self _)))

lemma circle_price (s) : Price 0 (circle s) :=
  (limited_vec .one (circle_bound s)).price

lemma pass_length [TransferTheory] [ArcTheory] {z : Z} (h : 1/2 ≤ length2 z)
    (h' : length2 z ≤ 5) : Pass 0 length2 radius z := by
  obtain ⟨v, hv⟩ := limited_vec (Shadows.ofNat 5).limited ((size_length _).trans h')
  have hl : Shadows (length2 z) (radius v) := by
    unfold length2 radius dotProduct
    simp only [Fin.sum_univ_two]
    exact (((hv.apply 0).mul (hv.apply 0)).add ((hv.apply 1).mul (hv.apply 1))).sqrt
  have pos := (Shadows.one.div (.ofNat 2) (by norm_num)).le hl h
  have ne : v ⬝ᵥ v ≠ 0 := by intro e; rw [radius, e, Real.sqrt_zero] at pos; norm_num at pos
  refine Pass.of_rateZ le_rfl (fun _ _ _ hx => read_length hx) (smoothRate ?_ hv)
  unfold radius; refine ContDiffAt.sqrt (f:=fun z => z ⬝ᵥ z) ?_ ne
  unfold dotProduct; fun_prop

def unroll {R : Type} [Ring R] (w z : Fin 2 → R) :=
  vec2 (w 0*z 0 + w 1*z 1) (w 0*z 1 - w 1*z 0)

def angleR (z : V 2) := (sz z).arg
def angle : Z → K := shadowExt angleR

def yawR (a : ℝ) (z : V 2) := a + angleR (unroll (wheel a) z)
def yaw (a : K) (z : Z) := a + angle (unroll (circle a) z)

omit [Zoom] in
lemma angleR_spoke {r s} (hr : 0 < 1+r) (hs : |s| < π) : angleR (spoke r s) = s := by
  have e : sz (spoke r s) = (↑(1+r:ℝ):ℂ) * (Complex.cos s + Complex.sin s * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [sz, spoke, wheel, -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [angleR, e]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨(abs_lt.mp hs).1, (abs_lt.mp hs).2.le⟩

omit [Zoom] in
lemma angleR_cd {r s} (hr : 0 < 1+r) (hs : |s| < π) : ContDiffAt ℝ ∞ angleR (spoke r s) := by
  have slit : sz (spoke r s) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    constructor
    · exact (angleR_spoke hr hs).trans_lt (abs_lt.mp hs).2 |>.ne
    intro e
    have q := radius_spoke hr.le s
    rw [radius_eq, e, norm_zero] at q; exact hr.ne q
  have c : ContDiff ℝ ∞ sz := by
    rw [show sz = (fun z => (↑(z 0):ℂ) + ↑(z 1) * Complex.I) by
      funext z; apply Complex.ext <;> simp [sz]]
    change ContDiff ℝ ∞ (fun z : V 2 => Complex.ofRealCLM (z 0) + Complex.ofRealCLM (z 1) * Complex.I)
    fun_prop
  rw [show angleR = (fun z => (Complex.log (sz z)).im) by funext z; rw [angleR, Complex.log_im]]
  exact Complex.imCLM.contDiff.contDiffAt.comp _
    (((Complex.contDiffAt_log slit).restrict_scalars ℝ).comp _ c.contDiffAt)

lemma ray_price {r : K} (hr : 1/2 ≤ 1+r) (hr' : 1+r ≤ 5) (s) : Price 0 (ray r s) :=
  (limited_vec (Shadows.ofNat 5).limited ((size_length _).trans (by
    rw [length_ray (by linarith)]; exact hr'))).price

lemma unroll_ray (a r s) : unroll (circle a) (ray r s) = ray r (s-a) := by
  ext i; fin_cases i <;>
    simp [unroll, circle, ray, sub_eq_add_neg, K.sin_add, K.cos_add] <;> ring

variable [TransferTheory] [ArcTheory]

lemma pass_angle {r s : K} (hr : 1/2 ≤ 1+r) (hr' : 1+r ≤ 5) (hs : |s| ≤ 2) :
    Pass 0 angle angleR (ray r s) ∧ angle (ray r s) = s := by
  have r5 : |r| ≤ |(5:K)| := by rw [abs_le, abs_of_pos (by norm_num)]; constructor <;> linarith
  obtain ⟨q, hq⟩ := (Shadows.ofNat 5).limited.of_abs_le r5
  obtain ⟨t, ht⟩ := (Shadows.ofNat 2).limited.of_abs_le (hs.trans (le_abs_self _))
  have qpos := (Shadows.one.div (.ofNat 2) (by norm_num)).le (Shadows.one.add hq) hr
  have ts := ht.abs.le (.ofNat 2) hs
  have hv : Shadows (ray r s) (spoke q t) :=
    (Shadows.one.add hq).smul (Shadows.pi (by
      intro i; fin_cases i
      · exact ht.cos
      exact ht.sin))
  have rate := smoothRate (angleR_cd (by linarith only [qpos]) (by
    linarith only [ts, Real.pi_gt_three])) hv
  have p : Pass 0 angle angleR (ray r s) :=
    Pass.of_rateZ le_rfl (Nav.model_ext rate.tame) rate
  refine ⟨p, (p.reads (read_ray (.rep r) (.rep s))).eq (.rep s) ?_⟩
  filter_upwards [(Reads.one.add (.rep r)).ev_pos (by linarith only [hr]),
    (Reads.rep s).abs.ev_lt .pi_const (by linarith only [hs, pi_large])] with _ h₁ h₂ using
    angleR_spoke h₁ h₂

lemma yaw_eq {a r s : K} (hr : 1/2 ≤ 1+r) (hr' : 1+r ≤ 5) (hs : |s-a| ≤ 2) :
    yaw a (ray r s) = s := by rw [yaw, unroll_ray, (pass_angle hr hr' hs).2, add_sub_cancel]

lemma pass_yaw {a r s : K} (hr : 1/2 ≤ 1+r) (hr' : 1+r ≤ 5) (hs : |s-a| ≤ 2) :
    Pass 0 (uncurry yaw) (uncurry yawR) (a, ray r s) := by
  have I := Pass.id (a, ray r s) (le_refl 0)
  have C := I.fst.post (pass_circle a)
  have k (i j) := (C.apply i).mul (I.snd.apply j) ((circle_price a).apply _)
    ((ray_price hr hr' s).apply _)
  have u : Pass 0 (fun x => unroll (circle x.1) x.2) (fun x => unroll (wheel x.1) x.2)
      (a, ray r s) :=
    Pass.v2 ((k 0 0).add (k 1 1)) ((k 0 1).sub (k 1 0))
  have pv : Pass 0 angle angleR (unroll (circle a) (ray r s)) :=
    (unroll_ray ..).symm ▸ (pass_angle hr hr' hs).1
  exact I.fst.add (u.post pv)

end

/-!
# The lens in a zoom

The Lipschitz extension in `Lens` passes to symbols. Around every
image point in the annulus we can derive a Pass estimate by
zooming a local inverse. This doesn't require a smooth extension
beyond the annulus.

-/

open Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open Quay Ultra ZoomCalc
open ZoomCalc.Cart (size)

variable [Zoom]

local notation "Z" => KV 2
local notation "X" => KV 4

section
variable {n : ℕ} {x : KV n}

lemma price_size {w} : Price w x ↔ Price w (size x) := by
  rw [(Reads.rep x).price_norm_iff, (read_size (.rep x)).price_norm_iff]
  simp

end

structure Warp (σ w : ℝ) where
  y : K × K × K → Z
  raw : Hy (ℝ × ℝ × ℝ → V 2)
  positive : 0 < σ
  nonneg : 0 ≤ w
  family : Ev (Lens.Family σ raw)
  path (a) : |a.1| ≤ K.real σ → |a.2.1| ≤ K.real σ → Pass w y raw a

namespace Warp

variable {σ w : ℝ} (l : Warp σ w)

def function : Hy (ℝ × V 2 → V 2) := Lens.straighten σ l.raw
def map (p : K) (z : Z) : Z := shadowExt l.function (p, z)

local notation "S" => K.real σ

include l in
lemma pos : 0 < S := (Shadows.real σ).pos l.positive

variable {p q : K} {z v : Z} {r t : Hy ℝ} {x y' : Hy (V 2)}

private lemma fit (hp : |p| < S) (hr : Reads p r) :
    Ev (Lens.Fit σ (fun x => l.raw (r, x))) :=
  (l.family.and (hr.abs.ev_lt (.real σ) hp)).mono fun h => h.1.fit h.2.le

private lemma exists_read (hp : |p| < S) (hr : Reads p r) (hx : Reads z x) :
    ∃ k : Z, Reads k (l.function (r, x)) := by
  obtain ⟨k, hk⟩ := Nav.bounded_reads (A:=Z)
    ((l.fit hp hr).mono fun h => h.change_le x)
  exact ⟨_, hx.add hk⟩

private lemma bound_reads (hp : |p| < S) (hq : |q| < S)
    (hr : Reads p r) (hx : Reads z x) (ht : Reads q t) (hy : Reads v y')
    {k k' : Z} (hk : Reads k (l.function (r, x))) (hk' : Reads k' (l.function (t, y'))) :
    size ((k-z)-(k'-v)) ≤ |p-q| + 1/50000 * size (z-v) := by
  apply (read_size ((hk.sub hx).sub (hk'.sub hy))).le
    ((hr.sub ht).abs.add ((Reads.one.div (.ofNat 50000) (by norm_num)).mul
      (read_size (hx.sub hy))))
  filter_upwards [l.family, hr.abs.ev_lt (.real σ) hp, ht.abs.ev_lt (.real σ) hq] with i h hr ht
  unfold function Lens.straighten Lens.map
  simp only [add_sub_cancel_left]
  apply ((h.fit hr.le).compare (h.fit ht.le) (by positivity)
    (fun _ hx => h.varies hr.le ht.le hx) x y').trans
  linarith only [abs_nonneg (r-t)]

lemma reads (hp : |p| < S) (hr : Reads p r) (hx : Reads z x) :
    Reads (l.map p z) (l.function (r, x)) := by
  have h0 := Reads.rep (p, z)
  obtain ⟨k, hk⟩ := l.exists_read hp hr hx
  obtain ⟨k', hk'⟩ := l.exists_read hp h0.fst h0.snd
  have a := l.bound_reads hp hp hr hx h0.fst h0.snd hk hk'
  rw [sub_sub_sub_cancel_right, sub_self, sub_self, abs_zero, zero_add] at a
  have b : size (0:Z) ≤ 0 := size_bound (by simp)
  have c : k = k' := size_eq (by linarith only [a, b])
  rw [map, shadowExt, readExt_eq hk', ← c]
  exact hk

lemma bound (hp : |p| < S) (hq : |q| < S) (z v) :
    size ((l.map p z-z)-(l.map q v-v)) ≤ |p-q| + 1/50000 * size (z-v) :=
  l.bound_reads hp hq (.rep p) (.rep z) (.rep q) (.rep v)
    (l.reads hp (.rep p) (.rep z)) (l.reads hq (.rep q) (.rep v))

lemma error (hp : |p| < S) (z v) :
    size ((l.map p z-z)-(l.map p v-v)) ≤ 1/50000 * size (z-v) := by
  simpa using l.bound hp hp z v

lemma amplitude (hp : |p| < S) (z) : size (l.map p z-z) ≤ 1/1000000 := by
  apply (read_size ((l.reads hp (.rep p) (.rep z)).sub (.rep z))).le
    (Reads.one.div (.ofNat _) (by norm_num))
  filter_upwards [l.fit hp (.rep p)] with _ h
  unfold function Lens.straighten Lens.map
  rw [add_sub_cancel_left]; exact h.change_le _

lemma lip (hp : |p| < S) (z v) :
    size (l.map p z - l.map p v) ≤ 1.001 * size (z-v) := by
  have e := l.error hp z v
  rw [sub_sub_sub_comm] at e
  have a := size_add ((l.map p z-l.map p v) - (z-v)) (z-v)
  rw [sub_add_cancel] at a
  linarith only [e, a, size_pos (z-v)]

lemma inverse (hp : |p| < S) (z v) :
    size (z-v) ≤ 1.001 * size (l.map p z - l.map p v) := by
  have e := l.error hp z v
  rw [sub_sub_sub_comm] at e
  have a := size_sub (l.map p z-l.map p v) ((l.map p z-l.map p v) - (z-v))
  rw [sub_sub_cancel] at a
  linarith only [e, a, size_pos (z-v)]

lemma injective (hp : |p| < S) : Injective (l.map p) := by
  intro z v e
  apply size_eq
  have a := l.inverse hp z v
  rw [e, sub_self] at a
  linarith only [a, show size (0:Z) ≤ 0 from size_bound (by simp)]

lemma rev (hp : |p| < S) (z) : l.map p (revZ z) = revZ (l.map p z) := by
  have h := l.reads hp (.rep p) (.rep z)
  exact (l.reads hp (.rep p) (read_vec ((Reads.rep z).apply 0)
    ((Reads.rep z).apply 1).neg)).eq
    (read_vec (h.apply 0) (h.apply 1).neg) (.of_forall (Lens.map_rev _))

lemma forwards (hp : |p| < S) {b} (hb : |b| < S) (s) :
    l.map p (l.y (p, b, s)) = ray b s := by
  have h := (l.path (p, b, s) hp.le hb.le).reads ((Reads.rep p).pair
    ((Reads.rep b).pair (.rep s)))
  apply (l.reads hp (.rep p) h).eq (read_ray (.rep b) (.rep s))
  filter_upwards [l.fit hp (.rep p), (Reads.rep b).abs.ev_lt (.real σ) hb] with _ f hb
  exact f.maps_to hb.le

lemma backward (hp : |p| < S) {b s} (hb : |b| < S) (e : l.map p z = ray b s) :
    l.y (p, b, s) = z :=
  l.injective hp ((l.forwards hp hb s).trans e.symm)

lemma horizontal (hp : |p| < S) (hz : length2 (l.map p z) < 1+S) :
    ∃ s t, l.y (p, S, s) 0 ≤ z 0 ∧ z 0 ≤ l.y (p, S, t) 0 := by
  have a := (read_length (l.reads hp (.rep p) (.rep z))).ev_lt (Reads.one.add (.real σ)) hz
  obtain ⟨s, hs⟩ := ev_exists.mp (((l.fit hp (.rep p)).and a).mono
    fun h => h.1.horizontal h.2.le)
  obtain ⟨t, ht⟩ := ev_exists.mp hs
  obtain ⟨b, hb⟩ := Nav.bounded_reads (A:=K) (x:=s) ht.left
  obtain ⟨c, hc⟩ := Nav.bounded_reads (A:=K) (x:=t) ht.right.left
  have e := (abs_of_pos l.pos).le
  exact ⟨b, c, (((l.path (p, S, b) hp.le e).reads ((Reads.rep p).pair
    ((Reads.real σ).pair hb))).apply 0).le ((Reads.rep z).apply 0) ht.right.right.left,
    ((Reads.rep z).apply 0).le (((l.path (p, S, c) hp.le e).reads ((Reads.rep p).pair
      ((Reads.real σ).pair hc))).apply 0) ht.right.right.right⟩

lemma vertical (h : Ev (Lens.Round σ (fun x => l.raw (0, x))))
    (e : z 0 = v 0) (a : |z 1| ≤ |v 1|) {b} (hb : |b| < S)
    (hv : length2 (l.map 0 v) < 1+b) : length2 (l.map 0 z) ≤ 1+b := by
  have p : |(0:K)| < S := by simpa using l.pos
  rcases a.eq_or_lt with g|g
  · rcases abs_eq_abs.mp g with g'|g'
    · rw [show z = v by ext i; fin_cases i; exact e; exact g']
      exact hv.le
    · have r (x) : length2 (revZ x) = length2 x := by
        simp [length2, dotProduct, Fin.sum_univ_two, revZ]
      rw [show z = revZ v by ext i; fin_cases i; exact e; exact g', l.rev p, r]
      exact hv.le
  have hx : Reads z (vec2 (rep v 0) (rep z 1)) := by
    intro i; fin_cases i
    · change Reads (z 0) (rep v 0); rw [e]; exact (Reads.rep v).apply 0
    exact (Reads.rep z).apply 1
  have c := (hx.apply 1).abs.ev_lt ((Reads.rep v).apply 1).abs g
  apply (read_length (l.reads p .zero hx)).le (Reads.one.add (.rep b))
  filter_upwards [l.fit p .zero, h, (Reads.rep b).abs.ev_lt (.real σ) hb, c,
    (read_length (l.reads p .zero (.rep v))).ev_lt (Reads.one.add (.rep b)) hv]
    with _ f hr hb hg hv
  exact f.vertical (v:=rep v) hr hb.le rfl hg.le hv

lemma compare {w'} (l' : Warp σ w') (hp : |p| < S) {f}
    (h : ∀ b s, |b| ≤ S → Price f (l.y (p, b, s) - l'.y (p, b, s))) (z) :
    Price f (l.map p z - l'.map p z) := by
  have a := l.family.and (l'.family.and ((Reads.rep p).abs.ev_lt (.real σ) hp))
  obtain ⟨x, hx⟩ := ev_exists.mp (a.mono fun k => k.1.compare k.2.1 k.2.2.le (rep z))
  obtain ⟨b, hb⟩ := Nav.bounded_reads (A:=K) (x:=x.1) hx.left
  obtain ⟨s, hs⟩ := Nav.bounded_reads (A:=K) (x:=x.2) hx.right.left
  have hv := hb.abs.le (.real σ) hx.left
  have k := (Reads.rep p).pair (hb.pair hs)
  have d := read_size (((l.path (p, b, s) hp.le hv).reads k).sub
    ((l'.path (p, b, s) hp.le hv).reads k))
  have e := (read_size ((l.reads hp (.rep p) (.rep z)).sub (l'.reads hp (.rep p) (.rep z)))).le
    ((Reads.ofNat 2).mul d) hx.right.right
  rw [price_size]
  have c := price_size.mp (h b s hv)
  rw [two_mul] at e
  exact (c.add c).of_abs_le ((abs_of_nonneg (size_pos _)).le.trans (e.trans (le_abs_self _)))

private lemma high [TransferTheory] {a : Hy (ℝ × V 2)}
    (hp : |p| < S) (hz : |length2 (l.map p z)-1| < S) (ha : Reads (p, z) a) (n : ℕ) :
    ZoomAt thin n (stepR (-(2*w))) l.function a := by
  have hp' := ha.fst.abs.ev_lt (.real σ) hp
  have hz' := ((read_length (l.reads hp ha.fst ha.snd)).sub .one).abs.ev_lt (.real σ) hz
  have h := (l.family.and hp').and hz'
  obtain ⟨g, hg⟩ := ev_exists.mp (h.mono fun f => f.1.1.branch f.1.2 f.2)
  have small : Ev (‖a.2‖ ≤ 2) := h.mono fun f => by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    apply ((f.1.1.fit f.1.2.le).short _ i).le
    exact sub_le_iff_le_add'.mp (abs_lt.mp f.2).2.le
  obtain ⟨b, hb⟩ := Nav.bounded_reads (A:=K) (x:=(g a).1) (hg.mono fun h => h.r.le)
  obtain ⟨s, hs⟩ := Nav.bounded_reads (A:=K) (x:=(g a).2) (hg.mono fun h => h.s)
  obtain ⟨_, _, shb⟩ := hb.exists_shadow_mem isCompact_Icc (hg.mono fun h => abs_le.mp h.r.le)
  obtain ⟨_, _, shs⟩ := hs.exists_shadow_mem isCompact_Icc (hg.mono fun h => abs_le.mp h.s)
  have pt := l.path (p, b, s) hp.le (hb.abs.le (.real σ) (hg.mono fun h => h.r.le))
  have read := ha.fst.pair (hb.pair hs)
  have pz : Price 0 z :=
    (limited_vec (Shadows.ofNat 2).limited ((read_size ha.snd).le (.ofNat _) small)).price
  have val : Price 0 (l.y (p, b, s)) := by
    rwa [(pt.reads read).eq ha.snd (hg.mono fun h => sub_eq_zero.mp h.solves.self_of_nhds)]
  have pc := (shb.pair shs).price
  have pp := ((Shadows.real σ).limited.of_abs_le (hp.le.trans (le_abs_self _))).price
  have big : ZoomAt thin (n+1 : ℕ) (stepR (-(2*w))) l.raw (a.1, g a) :=
    Nav.rate_zoom l.nonneg (pt.rateZ val mem_disc_self read)
      (.trans (.of_le (.of_forall (norm_nonneg _)) (((l.family.and hp').and hg).mono fun f =>
        f.1.1.derivative f.1.2 f.2.r)) (.const 5)) _
  have ident : ZoomAt thin (n+1 : ℕ) (stepR (-(2*w))) id (a, g a) := .id (by
    simpa using (ha.pair (hb.pair hs)).price_norm_iff.mp ((pp.pair pz).pair pc))
  have res : ZoomAt thin (n+1 : ℕ) (stepR (-(2*w))) (Lens.residual l.raw) (a, g a) :=
    ((ident.fst.fst.prodMk ident.snd).comp_left big (.const _)).sub ident.fst.snd
  have pv : UnitOn thin (Lens.partialD l.raw a (g a)) :=
    ⟨hg.mono (·.pivot), .trans (.of_le (.of_forall (norm_nonneg _)) (hg.mono (·.norm))) (.const _)⟩
  have query := res.implicit_hyper (.of_forall (Nat.succ_pos n)) pv
    (hg.mono (·.cont)) (hg.mono (·.solves)) (.const _)
  have cz : ‖g a‖ ≲[thin] 1 := by simpa using (hb.pair hs).price_norm_iff.mp pc
  have hit : ZoomAt thin n (stepR (-(2*w))) g a := by
    simpa using (query.add (.const cz)).of_le (.of_forall (Nat.le_succ n))
  have cd : ContDiff ℝ n (uncurry spoke) := by
    have cw : ContDiff ℝ n wheel := contDiff_pi.mpr (by
      intro i; fin_cases i
      · exact Real.contDiff_cos
      exact Real.contDiff_sin)
    exact (contDiff_const.add contDiff_fst).smul (cw.comp contDiff_snd)
  exact (hit.comp_left (.of_near cd.contDiffAt
    ((shb.pair shs) (hb.pair hs))) (.const _)).congr (hg.mono (·.eqn))

lemma pass [TransferTheory] [ArcTheory]
    (hp : |p| ≤ S/2) (hz : |length2 (l.map p z)-1| ≤ S/2) :
    Pass (2*w) (uncurry l.map) l.function (p, z) := by
  have w2 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) l.nonneg
  have pos := l.pos
  have pos' : 0 < S/100 := by positivity
  have low : Low 0 (S/100) := ((Shadows.real σ).div (.ofNat 100) (by norm_num)).low (by
    have := l.positive; positivity)
  have hp' := hp.trans_lt (show S/2 < S by linarith only [pos])
  have step (x : K × Z) (hx : x ∈ disc (2*w) (p, z)) :
      |x.1| < S ∧ |length2 (uncurry l.map x)-1| < S := by
    rcases x with ⟨q, v⟩
    have h := mem_disc.mp (disc_anti w2 hx)
    have i : |q-p| < S/100 := (h.fst.abs_lt low).trans_eq (abs_of_pos pos')
    have j : size (v-z) < S/100 :=
      let ⟨r, a, b⟩ := h.snd
      lt_of_le_of_lt (le_abs_self _) ((((price_size.mp b).high a).abs_lt low).trans_eq
        (abs_of_pos pos'))
    have ql : |q| < S := by linarith only [hp, pos, i, abs_sub_abs_le_abs_sub q p]
    have b := l.bound ql hp' v z
    rw [sub_sub_sub_comm] at b
    have add := size_add ((l.map q v - l.map p z)-(v-z)) (v-z)
    rw [sub_add_cancel] at add
    refine ⟨ql, show |length2 (l.map q v)-1| < S from ?_⟩
    have c := abs_add_le (length2 (l.map q v)-length2 (l.map p z)) (length2 (l.map p z)-1)
    rw [sub_add_sub_cancel] at c
    linarith only [i, j, b, add, pos, c, hz, length_lip (l.map q v) (l.map p z)]
  exact Pass.of_rateZ w2 (fun _ hx _ hy => l.reads (step _ hx).1 hy.fst hy.snd)
    fun _ hx _ hy n => Nav.zoom_rate w2 n (l.high (step _ hx).1 (step _ hx).2 hy n)

end Warp

private lemma relax {z : Z} {x : Hy (V 2)} (hz : Reads z x) (h : size z ≤ 1/10^7) :
    Ev (‖x‖ ≤ 2/10^7) :=
  ((read_size hz).ev_lt ((Reads.ofNat 2).div ((Reads.ofNat 10).pow 7) (by norm_num))
    (h.trans_lt (by norm_num))).mono le_of_lt

/-! ## Install the two lenses in the setting of Quay -/

variable [Request] [Design] [Block] [Loop]

def orientation (l : Stage.Lane) : ℝ := if l = .main then -1 else 1

structure Pilot where
  u : Pin
  a : Belt
  b : Spine K
  w : ℝ
  rig : Rig u a b w
  r : Roll K
  raw : Hy (Roll ℝ)
  link : Quay.Link u r raw
  follows : Follows u a b r w

namespace Pilot

variable (c : Pilot)

local notation "P" => c.u.ref
local notation "W" => c.u.wide
local notation "O" => c.b.orient
local notation "σ" => rim c.u
local notation "S" => K.real σ

abbrev o := orientation c.a.lane

lemma positive : 0 < W := (Shadows.real _).pos c.rig.tiny.1

lemma tiny : W < 1 / (10^10) :=
  (Shadows.real _).lt (Shadows.one.div ((Shadows.ofNat 10).pow _) (by positivity)) c.rig.tiny.2

lemma span : S = 10*W :=
  (Reads.real _).eq ((Reads.ofNat 10).mul (.real _)) (.of_forall rfl)

lemma read_o : Reads O c.o := by
  rw [c.rig.orient]; unfold o orientation
  split
  · exact Reads.one.neg
  exact .one

lemma price_o : Price 0 O := by
  rcases c.rig.sizes.orient with e|e <;> rw [e]
  · exact .one
  exact Price.one.neg

lemma abs_o : |O| = 1 := by rcases c.rig.sizes.orient with e|e <;> simp [e]

lemma cost2 : 0 ≤ 2*c.w := mul_nonneg (by norm_num) c.rig.sizes.width

def Room (p n : K) : Prop := |p-P| ≤ 2*S ∧ |n| ≤ 2*S

lemma full {p n} (h : c.Room p n) : c.u.Room p n :=
  let a : 2*S < 100*W := by linarith only [c.span, c.positive]
  ⟨h.1.trans_lt a, h.2.trans_lt a⟩

lemma point (i) {p r} (hp : |p| ≤ S) (hr : |r| ≤ S) :
    c.Room (station P O i p r) (height O i p r) := by
  cases i
  · simp only [station, height, Room, sub_sub_cancel_left, abs_neg, abs_mul, c.abs_o, abs_zero]
    constructor <;> linarith only [hr, c.span, c.positive]
  simp only [station, height, Room, add_sub_cancel_left]
  have e := abs_add_le p (O*r)
  rw [abs_mul, c.abs_o] at e
  constructor <;> linarith only [hp, hr, c.span, c.positive, e]

variable [ArcTheory] {p n : K}

lemma page (f) (h : c.Room p n) (s) :
    Pass (2*c.w) (c.r.val f) (c.raw.val f) (vec3 p n s) := by
  apply Pass.of_shift ((c.follows.reg f).shift c.rig.sizes.width) c.cost2
    (c.link.val f) (c.link.tame f)
  intro x hx
  have diff := mem_disc.mp (disc_anti c.cost2 hx)
  have small (i) : |x i - vec3 p n s i| < W :=
    ((diff.apply i).abs_lt (ExactPrice.real c.rig.tiny.1.ne').low).trans_eq (abs_of_pos c.positive)
  have a : |x 0-p| < W := small 0
  have b : |x 1-n| < W := small 1
  constructor
  · apply (abs_sub_le (x 0) p P).trans_lt; linarith only [a, h.1, c.span, c.positive]
  linarith only [b, h.2, c.span, c.positive, abs_sub_abs_le_abs_sub (x 1) n]

lemma pos (h : c.Room p n) (s) :
    Pass (2*c.w) (fun x => c.r.pos x.1 x.2.1 x.2.2) (fun x => c.raw.pos x.1 x.2.1 x.2.2) (p, n, s) :=
  let I := Pass.id (p, n, s) le_rfl
  Pass.pi fun i => (Pass.v3 I.fst I.snd.fst I.snd.snd).pre (c.page (.pos i) h s)

lemma path (h : c.Room p n) (s) :
    Pass (2*c.w) (zAll c.r) (zAll c.raw) (p, n, s) :=
  Pass.v2 ((c.pos h s).apply 2) ((c.pos h s).apply 3)

lemma passLine (i) (a : K × K × K) (hp : |a.1| ≤ S) (hr : |a.2.1| ≤ S) :
    Pass (2*c.w) (line P O c.r i) (line c.u.P c.o c.raw i) a := by
  have I := Pass.id a le_rfl
  have R := I.snd.fst.cmul c.read_o c.price_o
  have C := Pass.const (a:=a) le_rfl (Reads.real c.u.P)
  have k := c.path (c.point i hp hr) a.2.2
  cases i
  · exact ((C.sub R).pair ((Pass.const le_rfl (.zero (A:=K))).pair I.snd.snd)).pre k
  exact ((C.add I.fst).pair ((I.fst.add R).pair I.snd.snd)).pre k

variable {s : K} {q j t : Hy ℝ}

lemma drawP (h : c.Room p n) (hn : Reads n j) (hs : Reads s t) :
    DrawsAt (c.r.z · n s) (c.raw.z · j t) p :=
  ((Pass.id p le_rfl).pair ((Pass.const le_rfl hn).pair (.const le_rfl hs)) |>.pre
    (c.path h s)).draw

lemma drawN (h : c.Room p n) (hp : Reads p q) (hs : Reads s t) :
    DrawsAt (c.r.z p · s) (c.raw.z q · t) n :=
  ((Pass.const le_rfl hp).pair ((Pass.id n le_rfl).pair (.const le_rfl hs)) |>.pre
    (c.path h s)).draw

lemma drawS (h : c.Room p n) (hp : Reads p q) (hn : Reads n j) (s) :
    DrawsAt (c.r.z p n) (c.raw.z q j) s :=
  ((Pass.const le_rfl hp).pair ((Pass.const le_rfl hn).pair (Pass.id s le_rfl)) |>.pre
    (c.path h s)).draw

omit [ArcTheory] in
lemma read_p (hp : Ev (|q-c.u.P| ≤ 2*σ)) : ∃ p, |p-P| ≤ 2*S ∧ Reads p q := by
  obtain ⟨p, h⟩ := Nav.bounded_reads (A:=K) (x:=q-c.u.P) hp
  refine ⟨p+P, ?_, by simpa [Pin.ref] using h.add (.real c.u.P)⟩
  rw [add_sub_cancel_right]
  exact h.abs.le ((Reads.ofNat 2).mul (.real σ)) hp

variable [TransferTheory]

lemma clear (hp : Ev (|q-c.u.P| ≤ 2*σ)) (hn : Ev (|j| ≤ 2*σ)) (hs : Ev (|t| ≤ Real.pi)) :
    Ev (Clear c.o c.raw q j t) := by
  obtain ⟨p, h, hp⟩ := c.read_p hp
  obtain ⟨n, hn'⟩ := Nav.bounded_reads (A:=K) (x:=j) hn
  obtain ⟨s, hs⟩ := Nav.bounded_reads (A:=K) (x:=t) hs
  have rm : c.Room p n := ⟨h, hn'.abs.le ((Reads.ofNat 2).mul (.real σ)) hn⟩
  have m := c.full rm
  have w := c.read_o.smul (read_circle hs)
  have u : Reads (tangent s) (edge t) := read_vec hs.sin.neg hs.cos
  have d := c.drawS rm hp hn' s
  filter_upwards [
    ((c.path rm s).draw.jet (hp.pair (hn'.pair hs)) 2).cd,
    relax ((d.reads hs).sub (read_circle hs)) (c.follows.pos s m),
    relax (((c.drawP rm hn' hs).reads_difZ hp .one).add w) (c.follows.posP s m),
    relax (((c.drawN rm hp hs).reads_difZ hn' .one).sub w) (c.follows.posN s m),
    relax ((d.reads_difZ hs .one).sub u) (c.follows.posT s m)]
    with i cd z a b e using ⟨by exact_mod_cast cd, z, a, b, e⟩

lemma convexity (l : c.a.lane ≠ .main) :
    Ev (∀ q t, |q-c.u.P| ≤ 2*σ → |t| ≤ Real.pi → Convexity c.raw q t) := by
  refine ev_forall.mpr fun q => ev_forall.mpr fun t =>
    ev_imp.mpr fun hp => ev_imp.mpr fun hs => ?_
  obtain ⟨p, h, hp⟩ := c.read_p hp
  obtain ⟨s, hs⟩ := Nav.bounded_reads (A:=K) (x:=t) hs
  have rm : c.Room p 0 := ⟨h, by rw [abs_zero]; linarith only [c.span, c.positive]⟩
  have d := c.drawS rm hp .zero s
  exact relax (((d.difZ .one).reads_difZ hs .one).add (read_circle hs))
    (c.follows.private_loop l s (c.full rm))

lemma fine : Ev (Fine c.u c.o c.raw) := by
  have e : Ev (∀ q j t, |q-c.u.P| ≤ 2*σ → |j| ≤ 2*σ → |t| ≤ Real.pi →
      Clear c.o c.raw q j t) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hp => ev_imp.mpr fun hn => ev_imp.mpr (c.clear hp hn)
  filter_upwards [c.link.symmetry, e] with i hy he
  refine ⟨c.rig.tiny, by unfold o orientation; split <;> simp, ?_, ?_, he _ _ _⟩
  · intro q j h s
    unfold Roll.z; congr 1
    exact funext fun k => (hy q j h).1 (.pos k) s
  intro q j h s
  unfold Roll.z
  rw [(hy q j h).2.pos]; rfl

def warp (i : Way) : Warp σ (2*c.w) where
  y := line P O c.r i
  raw := line c.u.P c.o c.raw i
  positive := mul_pos (by norm_num) c.rig.tiny.1
  nonneg := c.cost2
  family := c.fine.mono fun h => h.family i
  path := c.passLine i

lemma round (l : c.a.lane ≠ .main) :
    Ev (Lens.Round σ (fun x => (c.warp .plain).raw (0, x))) :=
  (c.fine.and (c.convexity l)).mono fun h => h.1.round h.2 0

end Pilot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse
