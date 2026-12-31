module

public import OAI.NumberTheory.Langlands.Tits.TitsDefs
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Activating lines (basic API)

Parameter increases towards cold. Squared-speed convention.
For sr-translation §29.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

/-- A midpoint-concave function bounded below at +∞ has no drop.
We also use this for other scalar tracks than distance. -/
lemma uphill {f : ℝ → ℝ}
    (h : ∀ s t, f s + f t ≤ 2 * f ((s + t) / 2))
    {c : ℝ} (lo : ∀ᶠ t in atTop, c ≤ f t) :
    Monotone f := by
  intro u v huv
  by_contra! huv'
  have d : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv (by rintro rfl; exact lt_irrefl _ huv'))
  obtain ⟨a, ha⟩ := eventually_atTop.1 lo
  have step (n : ℕ) : f (u + 2^n * (v - u)) ≤ f u - 2^n * (f u - f v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hh := h u (u + 2^n * 2 * (v - u))
      rw [show (u + (u + 2^n * 2 * (v - u))) / 2 = u + 2^n * (v - u) by ring] at hh
      linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (max ((a-u)/(v-u)) ((f u - c)/(f u - f v))) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ d] at h₁
  rw [div_lt_iff₀ (sub_pos.mpr huv')] at h₂
  linarith [ha (u + 2^n * (v - u)) (by linarith), step n]

variable {X : Type*} [MetricSpace X]

def Ruler (l : ℝ → X) (q : ℝ) : Prop :=
  ∀ s t, dist (l s) (l t) ^ 2 = (s - t)^2 * q

/-- Tracks close at cold infinity. -/
def Chills (l r : ℝ → X) : Prop :=
  Tendsto (fun t => dist (l t) (r t)) atTop (𝓝 0)

/-- Line faces hot end. -/
def Faces (l : ℝ → X) (h : Tits X) : Prop :=
  ∀ ⦃s t⦄, s ≤ t → h.ray (l t) (t - s) = l s

variable {l r : ℝ → X} {q : ℝ} {h : Tits X}

lemma Ruler.mid [CAT0 X] (L : Ruler l q) (s t) :
    l ((s + t) / 2) = interp (l s) (l t) (1/2) := by
  apply eq_interp (by norm_num) (by norm_num) <;>
    apply le_of_sq_le_sq _ (by positivity) <;>
    rw [mul_pow, L, L] <;> exact le_of_eq (by ring)

lemma Faces.ruler (L : Faces l h) : Ruler l (dist h 0 ^ 2) := by
  intro s t
  wlog hs : s ≤ t generalizing s t
  · rw [dist_comm, this t s (le_of_not_ge hs)]; ring
  have d := sub_nonneg.mpr hs
  have := h.dist_ray (l t) d le_rfl
  rw [L hs, h.ray_zero, sub_zero, abs_of_nonneg d] at this
  rw [this]; ring

lemma Faces.shift (L : Faces l h) (u : ℝ) : Faces (fun s => l (s+u)) h := by
  intro s t he
  simpa only [add_sub_add_right_eq_sub] using L (add_le_add_left he u)

lemma Chills.symm (h : Chills l r) : Chills r l := by
  simpa only [Chills, dist_comm] using h

lemma Chills.trans {u} (h : Chills l r) (k : Chills r u) : Chills l u := by
  have := Tendsto.add h k
  rw [zero_add] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
    (fun _ => dist_nonneg) (fun _ => dist_triangle ..)

lemma Chills.shift (h : Chills l r) (u : ℝ) :
    Chills (fun s => l (s+u)) (fun s => r (s+u)) :=
  Tendsto.comp h (tendsto_atTop_add_const_right atTop u tendsto_id)

lemma Faces.monotone (L : Faces l h) (R : Faces r h) :
    Monotone fun t => dist (l t) (r t) := by
  intro s t he
  simpa only [L he, R he] using h.ray_dist_le (l t) (r t) (t-s)

lemma Faces.unique (L : Faces l h) (R : Faces r h) (e : Chills l r) : l = r := by
  funext s
  exact dist_le_zero.mp (ge_of_tendsto e ((eventually_ge_atTop s).mono fun _ h => L.monotone R h))

lemma Faces.constant [CAT0 X] (L : Faces l h) (R : Faces r h)
    {c} (e : Tendsto (fun t => dist (l t) (r t)) atTop (𝓝 c)) (s) :
    dist (l s) (r s) = c := by
  have upper (s) : dist (l s) (r s) ≤ c :=
    ge_of_tendsto e ((eventually_ge_atTop s).mono fun _ h => L.monotone R h)
  have lo : Monotone fun t => -dist (l t) (r t) := by
    apply uphill _ (Eventually.of_forall (fun t => neg_le_neg (upper t)))
    intro u v
    rw [L.ruler.mid, R.ruler.mid]
    linarith [dist_interp_interp_le (l u) (l v) (r u) (r v) (t := 1/2)
      (by norm_num) (by norm_num)]
  exact le_antisymm (upper s) (le_of_tendsto e ((eventually_ge_atTop s).mono
    fun _ ht => neg_le_neg_iff.mp (lo ht)))

lemma Faces.separation [CAT0 X] (L : Faces l h) (R : Faces r h)
    {l' r'} (hl : Chills l l') (hr : Chills r r') {q}
    (e : ∀ t, dist (l' t) (r' t) ^ 2 = q) (s) :
    dist (l s) (r s) ^ 2 = q := by
  let c := dist (l' 0) (r' 0)
  have eq (t) : dist (l' t) (r' t) = c :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((e t).trans (e 0).symm)
  have up := (Tendsto.add (Tendsto.add hl (tendsto_const_nhds (x := c))) hr)
  rw [zero_add, add_zero] at up
  have lo := (Tendsto.sub (Tendsto.sub (tendsto_const_nhds (x := c)) hl) hr)
  rw [sub_zero, sub_zero] at lo
  suffices dist (l s) (r s) = c from this ▸ e 0
  apply L.constant R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo up (fun t => ?_) (fun t => ?_)
  · dsimp only
    rw [← eq t, sub_le_iff_le_add, sub_le_iff_le_add, add_comm _ (dist (l t) _),
        dist_comm (l t) (l' t)]
    exact (dist_triangle ..).trans (add_le_add le_rfl (dist_triangle ..))
  · dsimp only
    rw [← eq t, dist_comm (r t)]
    exact (dist_triangle ..).trans (add_le_add (dist_triangle ..) le_rfl)

end OAI.NumberTheory.Langlands.BlochKato.SR
