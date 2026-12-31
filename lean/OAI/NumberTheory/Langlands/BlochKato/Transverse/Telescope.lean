module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stripe
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Trail

/-!
# Row telescope

A section x, subobject k with finite loss. An enlargement orbit Y
rolling from k (zero loss allowed at start). Relate loss of x
against Y(t) to loss of vertical stripes in x against k.

Proof looks at remaining loss above a cut a only. To reach t
from t-sδ we pay for the first stripe of height δ; vertical
translation pushes old solution above. For the first stripe
use horizontal translation, paying one rectangle and one fixed
stripe loss against k. Thus a one-step recurrence with a sharp
second coefficient bound.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {p : Nat.Primes} {s r : ℝ}
variable {x k : F} {g : Gap F}

namespace Film

variable {a b t : ℝ}

lemma stripe_le (ha : 0 ≤ a) : stripe g p x k a b ≤ g x k :=
  g.mono (F.monoCut_le p le_rfl ha x) le_sup_right

/-- Horizontal translation. -/
lemma slide (f : Film g p x r) (hab : a ≤ b) (ht : 0 ≤ t) {y}
    (h : g (F.monoCut p t 0 k) y = 0) :
    stripe g p x y a b ≤ e+ (r*t*(b-a)) + stripe g p x k a b := by
  let X v := F.monoCut p 0 v x
  let C := F.monoCut p t 0
  change g (X a) (X b ⊔ y) ≤ _
  rw [g.split' (show C (X a) ≤ X a from F.monoCut_le p ht le_rfl _)]
  apply add_le_add
  · rw [sup_left_comm]
    refine f.stripe_upper hab ht (g.zero ?_)
    unfold X C
    rw [← F.monoCut_add,add_zero,zero_add]
    exact le_sup_left
  · conv_rhs => rw [stripe,← f.cut t 0,OrderIso.map_sup]
    exact g.anti_right_zero (g.sup_zero.mpr
      ⟨g.zero ((F.monoCut_le p ht le_rfl _).trans le_sup_left),
       g.zero_trans h (g.zero le_sup_right)⟩)

variable {Y : ℝ → F} {δ : ℝ}

/-- Vertical translation for tail. -/
lemma step (f : Film g p x r) (hY : F.Rolls p s Y) (hδ : 0 ≤ δ) :
    g (F.monoCut p 0 (a+δ) x) (Y t) ≤ g (F.monoCut p 0 a x) (Y (t-s*δ)) := by
  conv_rhs => rw [← f.cut 0 δ, ← F.monoCut_add, add_zero, add_comm δ]
  exact g.anti_right (by simpa using hY.step (t-s*δ) le_rfl hδ)

/-- Scalar recurrence. -/
private lemma recurrence (hs : 0 < s) (hd : 0 < δ) (hr : 0 ≤ r) {m v} (hm : 0 ≤ m) (hv : 0 ≤ v)
    (D : ℝ → ℝ≥0∞)
    (lo : ∀ {t}, t ≤ 0 → D t ≤ e+ v)
    (up : ∀ {t}, 0 ≤ t → D t ≤ e+ (r*t*δ) + e+ m + D (t-s*δ)) :
    ∃ c ≥ 0, ∀ t, 0 ≤ t →
      D t ≤ e+ (r*t^2/(2*s) + t/s*(m/δ + r*s*δ/2) + c) := by
  let w := m/δ + r*s*δ/2
  have hw : 0 ≤ w := by unfold w; positivity
  let c := δ*w + v
  let bound (t : ℝ) := r*t^2/(2*s) + t/s*w + c
  have b {t} (ht : -(s*δ) ≤ t) : v ≤ bound t := by
    unfold bound c
    rw [add_assoc, ← add_assoc (t/s*w), ← add_mul]
    refine le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (mul_nonneg ?_ hw))
    rwa [← neg_le_iff_add_nonneg', neg_le, le_div_iff₀ hs, neg_mul, mul_comm]
  have h (t : ℝ) : -(s*δ) ≤ t → D t ≤ e+ (bound t) := by
    induction t using step_induction 0 (mul_pos hs hd) with
    | base t ht => exact fun ht' => (lo ht).trans (ENNReal.ofReal_le_ofReal (b ht'))
    | step t ht ih =>
      intro _
      have ht' : -(s*δ) ≤ t-s*δ := by simpa using ht.le
      refine (up ht.le).trans ((add_le_add le_rfl (ih ht')).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) hm,
        ← ENNReal.ofReal_add (by positivity) (hv.trans (b ht'))]
      congr 1
      unfold bound w; field_simp; ring
  exact ⟨c,add_nonneg (by positivity) hv,fun t ht =>
    h t ((neg_nonpos.mpr (by positivity)).trans ht)⟩

/-- **Telescope.** A trail majorant with coefficient from a single stripe. -/
lemma telescope (f : Film g p x r) (hs : 0 < s) (hY : F.Rolls p s Y)
    (hk : g k (Y 0) = 0) (fin : g x k ≠ ⊤) (ha : 0 ≤ a) (hd : 0 < δ) :
    ∃ u, Trail s u r
      ((stripe g p x k a (a+δ)).toReal/δ + r*s*(a+(a+δ))/2) ∧
      (fun t => g x (Y t)) ≤ᶠ[atTop] u := by
  let D t := g (F.monoCut p 0 a x) (Y t)
  let v := (g x k).toReal
  let m := (stripe g p x k a (a+δ)).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have ev : e+ v = g x k := ENNReal.ofReal_toReal fin
  have em : e+ m = stripe g p x k a (a+δ) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top fin (stripe_le ha))
  have lo {t} (ht : t ≤ 0) : D t ≤ e+ v := by
    rw [ev]
    exact g.mono_zero (g.zero (F.monoCut_le p le_rfl ha x))
      (g.zero_trans hk (g.zero (hY.anti ht)))
  have burn {t} (ht : 0 ≤ t) : g (F.monoCut p t 0 k) (Y t) = 0 :=
    g.zero_trans ((f.cut t 0 _ _).trans hk)
      (g.zero (by simpa using hY.step 0 ht (show 0 ≤ (0:ℝ) from le_rfl)))
  have up {t} (ht : 0 ≤ t) : D t ≤ e+ (r*t*δ) + e+ m + D (t-s*δ) := by
    have hab := le_add_of_nonneg_right (a := a) hd.le
    unfold D
    rw [em, g.split' (F.monoCut_anti p le_rfl hab x)]
    have h := f.slide hab ht (burn ht)
    rw [add_sub_cancel_left] at h
    exact add_le_add h (f.step hY hd.le)
  have hr := f.nonneg
  obtain ⟨c,hc,bound⟩ := recurrence hs hd hr hm hv D lo up
  let d := m/δ + r*s*δ/2
  have j := Trail.polynomial hs hr (show 0 ≤ d from by unfold d; positivity) hc
  refine ⟨_,(((Trail.line hs (show 0 ≤ r*a*s from by positivity)).add
    (Trail.const fin)).add j).cast (by simp) ?_,?_⟩
  · unfold d m; ring
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [stripe_tail g p x _ ha,show t/s*(r*a*s) = r*t*(a-0) by field_simp; ring]
  exact add_le_add ((f.slide ha ht (burn ht)).trans (add_le_add le_rfl (stripe_le le_rfl)))
    (bound t ht)

lemma stripe_minimum (f : Film g p x r) (hs : 0 < s) (hY : F.Rolls p s Y)
    (hk : g k (Y 0) = 0) (fin : g x k ≠ ⊤) {d}
    (trail : Trail s (fun t => g x (Y t)) r d) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b-a) * (d - r * (s*(a+b)) / 2) ≤ (stripe g p x k a b).toReal := by
  rcases hab.eq_or_lt with rfl|h
  · rw [sub_self, zero_mul]; exact ENNReal.toReal_nonneg
  obtain ⟨u,w,h'⟩ := f.telescope hs hY hk fin ha (sub_pos.mpr h)
  have := Trail.mono hs trail w h'
  rw [add_sub_cancel,mul_assoc] at this
  rwa [mul_comm, ← le_div_iff₀ (sub_pos.mpr h), sub_le_iff_le_add]

end Film
end OAI.NumberTheory.Langlands.BlochKato.Transverse
