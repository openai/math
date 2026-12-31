module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntDispatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Trail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Weight for Haar moment

Convert the folded angular singularity off the small collar to
a density against probability Haar, using the off-diagonal entry
of the mixing matrix.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Pack ZoomCalc

variable [Zoom]

/-- Weight as a function of J = |b|² for the off-diagonal entry b. -/
def weight (s J : K) : K :=
  K.smoothTransition (1/2 + (1-2*J)) *
  (1 - K.smoothTransition (2-J/((1-J)*s^2))) /
  (2*J*(1-J))

theorem wideCut_eq (s θ : K) :
    wideCut s θ = K.sin θ / 2 * weight s (K.sin (θ/2)^2) := by
  have eh : θ/2 + θ/2 = θ := by ring
  have es : K.sin θ ^ 2 = 4 * K.sin (θ/2)^2 * K.cos (θ/2)^2 := by
    nth_rw 1 [← eh]
    rw [K.sin_add]
    ring
  have d : 1 - K.sin (θ/2)^2 = K.cos (θ/2)^2 := by
    linear_combination -K.sin_sq_add_cos_sq (θ/2)
  have c : K.cos θ = 1 - 2*K.sin (θ/2)^2 := by
    nth_rw 1 [← eh]
    rw [K.cos_add]
    linear_combination -d
  have e : 2*K.sin (θ/2)^2 * K.cos (θ/2)^2 = K.sin θ ^ 2 / 2 := by
    rw [es]
    ring
  rw [wideCut, mixCut, iris, c, weight, d, div_pow, div_pow, div_div, e]
  suffices ∀ a b x : K, a / x * b = x / 2 * (a*b / (x^2 / 2)) from this ..
  intro a b x
  obtain rfl|h := eq_or_ne x 0
  · simp
  · field_simp

variable {s J : K}

private theorem outside (h : 1-J < 1/4) :
    K.smoothTransition (1/2 + (1-2*J)) = 0 :=
  K.smoothTransition.zero_of_nonpos (by linarith)

private theorem collar (hs : 0 < s) (hi : 1/4 ≤ 1-J) (lo : J < s^2/4) :
    K.smoothTransition (2-J/((1-J)*s^2)) = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_comm, div_le_iff₀ (mul_pos (by linarith) (by positivity))]
  linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg s)]

theorem weight_ne (hs : 0 < s) (h : weight s J ≠ 0) :
    1/4 ≤ 1-J ∧ s^2/4 ≤ J := by
  obtain out|hi := lt_or_ge (1-J) (1/4)
  · exact (h (by rw [weight, outside out, zero_mul, zero_div])).elim
  obtain lo|le := lt_or_ge J (s^2/4)
  · simp [weight, collar hs hi lo] at h
  · exact ⟨hi,le⟩

theorem lifts_weight (hs : 0 < s) : Lifts (weight s) := by
  have f : LiftsOn (fun J : K =>
      K.smoothTransition (1/2 + (1-2*J)) *
      (1 - K.smoothTransition (2-J/(max (1-J) (1/4)*s^2))) /
      (2*max J (s^2/4)*max (1-J) (1/4))) Set.univ := by
    have z : LiftsOn (fun J : K => max (1-J) (1/4)) Set.univ :=
      ((LiftsOn.const _).sub .id).max (.const _)
    refine LiftsOn.div (LiftsOn.mul (.smoothTransition (.add (.const _)
      (.sub (.const _) (.mul (.const _) .id)))) (.sub (.const _) (.smoothTransition
      (.sub (.const _) (.div .id (z.mul (.const _)) ?_)))))
      (.mul (.mul (.const _) (.max .id (.const _))) z) ?_ <;>
      intro J _ <;> positivity
  refine f.congr ?_
  intro J _
  dsimp only [weight]
  obtain out|hi := lt_or_ge (1-J) (1/4)
  · rw [outside out, zero_mul, zero_div, zero_mul, zero_div]
  rw [max_eq_left hi]
  obtain lo|le := lt_or_ge J (s^2/4)
  · rw [collar hs hi lo, sub_self, mul_zero, zero_div, zero_div]
  rw [max_eq_left le]

theorem lifts_wideCut (hs : 0 < s) : Lifts (wideCut s) := by
  simp only [funext (wideCut_eq s)]
  exact (LiftsOn.id.sin.div (.const _) (fun _ _ => two_ne_zero)).mul ((lifts_weight hs).comp
    ((LiftsOn.id.div (.const _) (fun _ _ => two_ne_zero)).sin.pow _) (Set.mapsTo_univ _ _))

theorem price_weight_mul (hs : 0 < s) : Price 0 (weight s J * J) := by
  obtain h|h := eq_or_ne (weight s J) 0
  · rw [h, zero_mul]
    exact Price.zero
  obtain ⟨hi, lo⟩ := weight_ne hs h
  have hb : Low 0 (1-J) := by zprice +sign [hi]
  unfold weight
  zprice [hb, Price.smoothTransition (1/2 + (1-2*J)), Price.smoothTransition (2-J/((1-J)*s^2))]

private theorem arc_iris [ElemTheory] {f : K → K} {p : ℝ}
    (h : Arc f) (hp : ∀ t ∈ delta, ExactPrice p (f t)) (hn : ∀ t ∈ delta, 0 ≤ f t) :
    Arc fun t => K.smoothTransition (2-f t) := by
  obtain lt|ge := lt_or_ge p 0
  · refine (Arc.const 0).congr fun t ht => (K.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr (by zprice +sign [hp t ht, lt, hn t ht]))).symm
  · refine ((Arc.const _).sub h).smoothTransition fun t ht => ?_
    zprice [ge, hp _ zero_mem_delta, hp t ht]

/-- The weight stays smooth along an arc if active at a center and
the off-diagonal scale is stable. -/
theorem arc_weight [ElemTheory] [ArcTheory] (hs : 0 < s) {f : K → K}
    (h : Arc f) (hf : ∀ t ∈ delta, f t ∈ Set.Icc (0:K) 1)
    {c : K} (hc : c ∈ delta) (ne : weight s (f c) ≠ 0)
    (stable : ∀ l, ExactPrice l (f c) → ∀ t ∈ delta, High l (f t - f c)) :
    Arc fun t => weight s (f t) := by
  obtain ⟨hi, lo⟩ := weight_ne hs ne
  have nz : 0 < f c := lt_of_lt_of_le (by positivity) lo
  obtain ⟨p, hp⟩ := exists_exact nz.ne'
  obtain ⟨k, hk⟩ := exists_exact hs.ne'
  have pay t (ht : t ∈ delta) : Price 0 (f t) := Price.one.of_le (hf t ht).1 (hf t ht).2
  have nn : 0 ≤ p := by zprice [hp, pay c hc]
  have ex t (ht : t ∈ delta) : ExactPrice p (f t) := by zprice [stable p hp t ht, hp]
  have d t (ht : t ∈ delta) : ExactPrice 0 (1-f t) := by
    have eq : 1-f t = 1-f c - (f t - f c) := by ring
    rw [eq]
    zprice +sign [stable p hp t ht, nn, pay c hc, hi]
  have u : Arc fun t => K.smoothTransition (1/2 + (1 - 2*f t)) := by
    refine ((Arc.const _).add ((Arc.const _).sub ((Arc.const _).mul h))).smoothTransition
      (fun t ht => ?_)
    zprice [pay t ht, pay _ zero_mem_delta]
  have v : Arc fun t => K.smoothTransition (2 - f t / ((1-f t)*s^2)) := by
    have y (t) (ht : t ∈ delta) : ExactPrice (2*k) ((1-f t)*s^2) := by zprice [d t ht, hk]
    refine arc_iris (p := p-2*k) (h.div (((Arc.const _).sub h).mul (Arc.const _))
      (fun t ht => (y t ht).price) (y _ zero_mem_delta).low)
      (fun t ht => by zprice [ex t ht, y t ht]) ?_
    exact fun t ht => div_nonneg (hf t ht).1 (mul_nonneg (sub_nonneg.mpr (hf t ht).2) (sq_nonneg _))
  have w t (ht : t ∈ delta) : ExactPrice p (2*f t*(1-f t)) := by zprice [ex t ht, d t ht]
  exact (u.mul ((Arc.const _).sub v)).div (((Arc.const _).mul h).mul ((Arc.const _).sub h))
    (fun t ht => (w t ht).price) (w _ zero_mem_delta).low

/-! ### One angular integral

At a singularity of order 2 at one angle, capped at value d^(-2r),
the integral pays only d^(-r). Here d is the zoom scale. We can argue
directly in prices: partition into finitely many annuli for each ε
and close.
-/

private theorem uIcc_mul {x y m : K} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hy : y ∈ Set.uIcc (m*x) x) : |m*x| ≤ |y| ∧ |y| ≤ |x| := by
  obtain h|h := le_total 0 x
  · rw [Set.uIcc_of_le (mul_le_of_le_one_left h hm')] at hy
    have z := mul_nonneg hm h
    rw [abs_of_nonneg h, abs_of_nonneg z, abs_of_nonneg (z.trans hy.1)]
    exact hy
  · rw [Set.uIcc_of_ge (by nlinarith : x ≤ m*x)] at hy
    have z := mul_nonpos_of_nonneg_of_nonpos hm h
    rw [abs_of_nonpos h, abs_of_nonpos z, abs_of_nonpos (hy.2.trans z)]
    exact ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩

section
variable [GenericTheory] [IntegrationTheory]

private theorem price_radial {p r : ℝ} {f : K → KC} (hl : Lifts f)
    (base : ∀ x, Price (p-2*r) (f x))
    (cost : ∀ x, |x| ≤ K.pi → ∀ t, Low t x → Price (p-2*t) (f x))
    {x : K} (hx : ExactPrice 0 x) (hx' : |x| ≤ K.pi) :
    Price (p-r) (integralZ (boxZ 0 x) f) := by
  apply Price.close
  intro q hq
  let ε := p-r-q
  have hp : 0 < ε := sub_pos.mpr hq
  have m := mon_pos ε
  have m' : mon ε ≤ 1 := by zprice +sign [hp]
  suffices ∀ n : ℕ, ∀ t : ℝ, r ≤ t + n*ε → ∀ z : K, ExactPrice t z → |z| ≤ K.pi →
      Price q (integralZ (boxZ 0 z) f) by
    obtain ⟨n, hn⟩ := Archimedean.arch r hp
    rw [nsmul_eq_mul] at hn
    exact this n 0 (by linarith) x hx hx'
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t top z ez hz
    obtain ge|lt := le_or_gt r (t+ε)
    · refine (price_integralZ_finite (p := t) ?_ (hl.mono (Set.subset_univ _))
        (fun x _ => base x)).mono (by dsimp [ε] at ge; linarith)
      simpa [boxZ_mass_k] using ez.price
    obtain _|n := n
    · simp at top
      linarith
    have ez' : ExactPrice (t+ε) (mon ε*z) := by zprice [ez]
    rw [← boxZ_add_k (b := mon ε*z) (hl.mono (Set.subset_univ _))]
    refine (ih n n.lt_succ_self (t+ε) ?_ _ ez' ?_).add ?_
    · push_cast at top
      linarith
    · rw [abs_mul, abs_of_pos m]
      exact (mul_le_of_le_one_left (abs_nonneg z) m').trans hz
    · refine (price_integralZ_finite (p := t) (q := p-2*(t+ε)) ?_
        (hl.mono (Set.subset_univ _)) ?_).mono (by dsimp [ε] at lt ⊢; linarith)
      · rw [boxZ_mass_k]
        zprice [hp, ez]
      rw [boxZ_set_k]
      intro y hy
      obtain ⟨lo, hi⟩ := uIcc_mul m.le m' hy
      exact cost y (hi.trans hz) _ (by zprice +sign [ez', lo])
theorem price_pole {p r : ℝ} {f : K → KC} (hl : Lifts f) (per : PeriodicAngle f) (c : K)
    (base : ∀ x, Price (p-2*r) (f x))
    (cost : ∀ x t, Low t (KC.phase x - KC.phase c) → Price (p-2*t) (f x)) :
    Price (p-r) (integralZ circleZ f) := by
  let g x := f (c+x)
  have gl : Lifts g := hl.comp ((LiftsOn.const _).add .id) (Set.mapsTo_univ _ _)
  have u := boxZ_turn (-K.pi) (per.translate' c) gl
  rw [show -K.pi + 2*K.pi = K.pi by ring, circleZ_translate' _ per hl] at u
  have bound (x : K) (ex : ExactPrice 0 x) (hx : |x| ≤ K.pi) :
      Price (p-r) (integralZ (boxZ 0 x) g) := by
    refine price_radial gl (fun _ => base _) ?_ ex hx
    intro y hy t lt
    apply cost
    intro hi
    rw [← high_wrapAngle_sub_iff, add_sub_cancel_left] at hi
    have e := abs_wrapAngle_eq hy
    zprice [hi, lt, e]
  have paid : Price (p-r) ((2*K.pi) • integralZ circleZ f) := by
    have e := boxZ_add_k (a := 0) (b := -K.pi) (c := K.pi) (gl.mono (Set.subset_univ _))
    rw [← u, eq_sub_iff_add_eq'.mpr e]
    exact (bound _ (by zprice []) (abs_of_pos K.pi_pos).le).sub
      (bound _ (by zprice []) (by rw [abs_neg, abs_of_pos K.pi_pos]))
  zprice [paid]

end

/-! ## Tracking the collinear centers

All four center positions on one complex line. Their coefficients on
it (ignoring a common factor) are `Stack.coeff`, with two-slot
lengths `Stack.mass`.

In the Haar integral a rotation matches the pairs approximately. If
its off-diagonal entry is small, then up to a diagonal rotation the
coefficients nearly agree; this forces both an energy and a phase
relation.

We also track the centers as the frequencies vary. A canonical
alignment matrix (used for the change of Haar variables) has off-diagonal
entry equal to `Stack.slip` divided by the product of the two masses.
When the through energies nearly match and phase mismatch is small,
`Stack.slip` has a correspondingly small variation (`Tracked.trail_slip`).
-/

open scoped ComplexConjugate

abbrev Phases := Fin 4 → K

def twist (θ : Phases) : KC :=
  KC.phase (θ 1) * conj (KC.phase (θ 2)) - conj (KC.phase (θ 0)) * KC.phase (θ 3)

variable {r m p : ℝ}

namespace Stack

def coeff (q : Stack) (θ : Phases) (i : Fin 4) : KC :=
  ((q.f i).sqrt : KC) * KC.phase (θ i)

def mass (q : Stack) (i j : Fin 4) : K :=
  (q.f i + q.f j).sqrt

def slip (q : Stack) (θ : Phases) : KC :=
  q.coeff θ 1 * conj (q.coeff θ 2) - conj (q.coeff θ 0) * q.coeff θ 3

namespace Mild

variable {q : Stack} (h : q.Mild m)
include h

theorem freq (i) : Freq m (q.f i) :=
  (h i).1.freq

theorem nonneg : 0 ≤ m := by
  zprice [(h.freq 0).price, (h.freq 0).low]

theorem freq_add (i j) : Freq m (q.f i + q.f j) :=
  ⟨add_pos (h.freq i).pos (h.freq j).pos, (h.freq i).price.add (h.freq j).price,
   by zprice +sign [(h.freq i).pos, (h.freq i).low, (h.freq j).pos]⟩

theorem mass (i j) : Freq m (q.mass i j) := by
  rw [Stack.mass]
  obtain ⟨p,hp,lo⟩ := h.freq_add i j
  exact ⟨K.sqrt_pos.mpr p, by zprice [hp, h.nonneg], by zprice +sign [p, lo, h.nonneg]⟩

theorem price_coeff (θ i) : Price (-m) (q.coeff θ i) := by
  rw [coeff]
  zprice [(h.freq i).price, h.nonneg]

theorem norm_coeff (θ i) : (q.coeff θ i).normSq = q.f i := by
  rw [coeff, KC.normSq_mul, KC.normSq_phase, mul_one, KC.normSq_ofK, K.sq_sqrt (h.freq i).pos.le]

omit h in
private theorem norm_sub {x y : KC} (hx : Price (-m) x) (hy : Price (-m) y)
    (e : Price p (x-y)) : Price (p-m) (x.normSq - y.normSq) := by
  have z : ((x.normSq - y.normSq : K) : KC) = (x-y)*conj x + y*conj (x-y) := by
    rw [KC.ofK_sub, ← KC.mul_conj, ← KC.mul_conj, map_sub]
    ring
  zprice [z, hx, hy, e]

private theorem diagonal {a : KC} {θ : Phases} {i j : Fin 4} (ha : Price 0 a)
    (diag : Price p (a.normSq-1)) (e : Price p (q.coeff θ i - a * q.coeff θ j)) :
    Price (p-m) (q.f i - q.f j) ∧
    Price (p-3*m) (KC.phase (θ i) - a * KC.phase (θ j)) := by
  have ff : Price (p-m) (q.f i - q.f j) := by
    have z := norm_sub (h.price_coeff θ i) (by zprice [ha, h.price_coeff θ j]) e
    rw [KC.normSq_mul, h.norm_coeff, h.norm_coeff] at z
    rw [show q.f i - q.f j = (q.f i-a.normSq*q.f j) + (a.normSq-1)*q.f j by ring]
    zprice [z, diag, (h.freq j).price]
  refine ⟨ff, ?_⟩
  have lo : Low m (q.f i).sqrt := by zprice +sign [(h.freq i).low, (h.freq i).pos, h.nonneg]
  have ss : Price (p-2*m) ((q.f j).sqrt - (q.f i).sqrt) := by
    have z : ((q.f j).sqrt - (q.f i).sqrt) * ((q.f j).sqrt + (q.f i).sqrt) =
        -(q.f i - q.f j) := by
      linear_combination K.sq_sqrt (h.freq j).pos.le - K.sq_sqrt (h.freq i).pos.le
    zprice +sign [z, lo, ff]
  have z : ((q.f i).sqrt : KC) * (KC.phase (θ i) - a * KC.phase (θ j)) =
      (q.coeff θ i - a * q.coeff θ j) +
      (((q.f j).sqrt - (q.f i).sqrt : K) : KC) * a * KC.phase (θ j) := by
    rw [coeff, coeff, KC.ofK_sub]
    ring
  zprice [e, ha, lo, ss, z, h.nonneg]

theorem near_diagonal {a : KC} {θ : Phases} (ha : Price 0 a)
    (diag : Price p (a.normSq-1))
    (e : Price p (q.coeff θ 0 - a * q.coeff θ 2))
    (f : Price p (q.coeff θ 1 - conj a * q.coeff θ 3)) :
    Price (p-m) q.gap ∧ Price (p-3*m) (twist θ) := by
  obtain ⟨g,x⟩ := h.diagonal ha diag e
  obtain ⟨_,y⟩ := h.diagonal (by zprice [ha]) (by simpa using diag) f
  refine ⟨g, ?_⟩
  rw [show twist θ =
      (KC.phase (θ 1) - conj a * KC.phase (θ 3)) * conj (KC.phase (θ 2)) -
      conj (KC.phase (θ 0) - a * KC.phase (θ 2)) * KC.phase (θ 3) by
    rw [twist, map_sub, map_mul]
    ring]
  zprice [x,y]

end Mild
end Stack

namespace Tracked

variable {q : K → Stack} (h : Tracked r m q)
include h

theorem nonneg : 0 ≤ m := (h.mild 0 zero_mem_delta).nonneg

theorem trail_f (i) :
    Trail (10^8*m) (-m) (fun t => (q t).f i) where
  arc := (h.post i).arc.2.2
  price t ht := ((h.mild t ht).freq i).price
  move t ht := ((h.post i).freq t ht).mono (by linarith [h.nonneg])

theorem trail_total :
    Trail (10^8*m) (r-m) (fun t => (q t).total) := by
  refine .mk' (((h.trail_f _).arc.add (h.trail_f _).arc).sub
    ((h.trail_f _).arc.add (h.trail_f _).arc)) h.total (by linarith [h.nonneg]) ?_
  exact fun t ht => (h.totalChange t ht).mono (by linarith [h.nonneg])

private theorem trail_gap (le : p ≤ r) {t} (ht : t ∈ delta) (pg : Price p (q t).gap) :
    Trail (10^8*m) (p-2*m) (fun t => (q t).gap) := by
  have raw : Trail (10^8*m) (-m) (fun t => (q t).gap) :=
    (h.trail_f _).sub (h.trail_f _)
  rcases h.gap with lo | ⟨e, he, v⟩
  · have v := raw.move ht
    exact raw.mono (by zprice [h.nonneg, v, pg, lo])
  · have hp : p ≤ e := by zprice [he, le, h.nonneg, v t ht, pg]
    refine .mk' raw.arc ?_ (by linarith [h.nonneg])
      (fun u hu => (v u hu).mono (by linarith [h.nonneg]))
    zprice [pg, v t ht, hp, h.nonneg]

variable [ElemTheory]

private theorem trail_rad (i) :
    Trail (10^8*m) (-2*m) (fun t => (q t).f i |>.sqrt) := by
  obtain ⟨pos, _, lo⟩ := (h.mild 0 zero_mem_delta).freq i
  exact ((h.trail_f _).sqrt pos lo (by linarith [h.nonneg])).mono (by linarith [h.nonneg])

theorem trail_coeff (θ i) :
    Trail (10^8*m) (-2*m) (fun t => (q t).coeff θ i) :=
  ((h.trail_rad i).ofK.mul (.const (p := 0) (by zprice []))).mono (by linarith)

theorem trail_mass (i j) :
    Trail (10^8*m) (-2*m) (fun t => (q t).mass i j) := by
  obtain ⟨pos, _, lo⟩ := (h.mild 0 zero_mem_delta).freq_add i j
  exact (((h.trail_f _).add (h.trail_f _)).sqrt pos lo (by linarith [h.nonneg])).mono
    (by linarith [h.nonneg])

variable [ArcTheory]

omit h [ElemTheory] in
private theorem trail_rootdiff {f g : K → K}
    (hf : ∀ t ∈ delta, Freq m (f t)) (hg : ∀ t ∈ delta, Freq m (g t))
    (df : Trail (10^8*m) (-2*m) (fun t => (f t).sqrt))
    (dg : Trail (10^8*m) (-2*m) (fun t => (g t).sqrt))
    (diff : Trail (10^8*m) p (fun t => f t - g t)) :
    Trail (10^8*m) (p-4*m) (fun t => (f t).sqrt - (g t).sqrt) := by
  obtain ⟨pos, pay, lo⟩ := hf _ zero_mem_delta
  have nn : 0 ≤ m := by zprice [pay, lo]
  have low : Low m ((f 0).sqrt + (g 0).sqrt) := by zprice +sign [lo, pos, nn]
  refine ((diff.div (df.add dg) low (by linarith)).mono (by linarith)).congr ?_
  intro t ht
  rw [div_eq_iff]
  · linear_combination -K.sq_sqrt (hf t ht).pos.le + K.sq_sqrt (hg t ht).pos.le
  · exact (add_pos (K.sqrt_pos.mpr (hf t ht).pos) (K.sqrt_pos.mpr (hg t ht).pos)).ne'

theorem trail_mass_diff :
    Trail (10^8*m) (r-5*m) (fun t => (q t).mass 0 1 - (q t).mass 2 3) :=
  (trail_rootdiff (fun t ht => (h.mild t ht).freq_add 0 1)
    (fun t ht => (h.mild t ht).freq_add 2 3)
    (h.trail_mass _ _) (h.trail_mass _ _) h.trail_total).mono (by linarith)

theorem trail_slip {θ} (le : p ≤ r) {t} (ht : t ∈ delta) (pg : Price p (q t).gap)
    (pt : Price p (twist θ)) :
    Trail (10^8*m) (p-8*m) (fun t => (q t).slip θ) := by
  have tr {i j} (dif : Trail (10^8*m) (p-2*m) (fun t => (q t).f i - (q t).f j)) :=
    trail_rootdiff (fun t ht => (h.mild t ht).freq i) (fun t ht => (h.mild t ht).freq j)
      (h.trail_rad i) (h.trail_rad j) dif
  have tg := h.trail_gap le ht pg
  have d : Trail (10^8*m) (p-2*m) (fun t => (q t).f 1 - (q t).f 3) :=
    ((h.trail_total.mono (by linarith [h.nonneg])).sub tg).congr (by
      intro u _; unfold Stack.total Stack.gap; ring)
  have d1 := (tr (i := 0) (j := 2) tg).mul (h.trail_rad 3)
  have d2 := (tr d).mul (h.trail_rad 2)
  have phase : Price 0 (KC.phase (θ 1) * conj (KC.phase (θ 2))) := by zprice []
  refine ((((d2.sub d1).ofK.mul (.const phase)).mono (by linarith)).add
    ((((h.trail_rad 0).mul (h.trail_rad 3)).ofK.mul (.const pt)).mono
      (by linarith [h.nonneg]))).congr ?_
  intro u _
  simp only [Stack.slip, Stack.coeff, twist, KC.ofK_mul, KC.ofK_sub, map_mul, KC.conj_ofK]
  ring

end Tracked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt
