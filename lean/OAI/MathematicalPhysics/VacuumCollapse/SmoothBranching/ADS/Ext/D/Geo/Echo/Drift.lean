module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Ride
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Changing the integration variable and inverting the depth gap

Provides the motion tools promised in `Flow`. After an elementary
substitution lemma, we prove

* `mobile` by translation invariance and the pointwise arc test
  under an integral; and `rides`, exploiting also chord germ estimates;
* `radial` by inverting on a transverse port and using depth gap,
  with the Jacobian;
* `boost`, for which we don't reparametrize, but may need a translation:
  we track a moving root of child depth whenever some weighted depth
  comes excessively close to zero. See "Boosting" below.

Everything is at an observation pose in K as in `Core`. The result
is `drift`.

At the end we also prove the slide theory (`load`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open Set ZoomCalc

variable [Zoom]

/-! ## Substitution on a covering interval

Formulated to accommodate either orientation; no global requirements
on the map. Used for changing between angular and other gaps on
a local portion containing the integration.
-/

private theorem chain {F : K → K} {G : K → KC} {x y : K} {z : KC}
    (h : HasDifZ F x 1 y) (g : HasDifZ G (F x) 1 z) : HasDifZ (G ∘ F) x 1 (y • z) := by
  have e : LimZ (puncturedZ (0 : K)) (fun t => F (x + t • 1) - F x) 0 := by
    simpa only [sub_self] using h.limZ_value.sub (.const (F x))
  rw [hasDifZ_iff_limZ]
  apply (h.limZ.smul (g.limZ_slopeZ.comp e.tendsto)).congr
  filter_upwards with t
  rw [Function.comp_apply, smul_eq_mul, mul_smul, smul_slopeZ,
    smul_eq_mul (_ - _), mul_one, add_sub_cancel]
  rfl

section
variable [IntegrationTheory]

public theorem cover {g : K → KC} {a b : K} (l : Lifts g) (h : a ≤ b)
    (s : ∀ y, g y ≠ 0 → y ∈ uIcc a b) :
    integralZ (boxZ a b) g = integralZ volumeZ g := by
  symm
  apply volumeZ_eq_boxZ l
  · exact fun _ => h
  · rwa [boxZ_set_k]

private theorem cover_sign {g : K → KC} {a b η : K} (l : Lifts g)
    (s : ∀ y, g y ≠ 0 → y ∈ uIcc a b) (one : η = 1 ∨ η = -1) (h : 0 ≤ η * (b-a)) :
    η • integralZ (boxZ a b) g = integralZ volumeZ g := by
  rcases one with rfl|rfl
  · rw [one_smul]
    exact cover l (by simpa using h) s
  · have h' : b ≤ a := by simpa using h
    rw [uIcc_comm] at s
    rw [boxZ_symm_k (l.mono (subset_univ (uIcc b a))), neg_smul, one_smul, neg_neg,
      cover l h' s]

public theorem substitute {f g : K → KC} {a b η : K} {p : K → K}
    (hab : a ≤ b) (one : η = 1 ∨ η = -1)
    (lf : Lifts f) (lg : Lifts g) (lp : LiftsOn p (Icc a b))
    (sf : ∀ x, f x ≠ 0 → x ∈ Icc a b) (sg : ∀ x, g x ≠ 0 → x ∈ uIcc (p a) (p b))
    (h : 0 ≤ η * (p b - p a))
    (pull : ∀ x ∈ Icc a b, ∃ y, HasDifZ p x 1 y ∧ f x = (η*y) • g (p x)) :
    integralZ volumeZ f = integralZ volumeZ g := by
  rw [← uIcc_of_le hab] at lp sf pull
  let P (x) := integralZ (boxZ 0 x) g
  have hP : Lifts P :=
    liftsOn_boxZ (.const _) .id (lg.comp (.snd .id) (mapsTo_univ ..))
  have l := (LiftsOn.const η).smul (hP.comp lp (mapsTo_univ ..))
  rw [← cover lf hab sf, integralZ_eq_sub l (lf.mono (subset_univ _)) ?_]
  · rw [← smul_sub, ← cover_sign lg sg one h]
    congr 1
    exact sub_eq_iff_eq_add'.mpr (boxZ_add_k (lg.mono (subset_univ _))).symm
  · intro x hx
    obtain ⟨y, dy, e⟩ := pull x (uIoo_subset_uIcc_self hx)
    rw [e, mul_smul]
    exact (chain dy (hasDifZ_primitive lg (subset_univ _) (by exact .univ))).const_smul _

/-- Scalar secants, in either orientation. -/
public theorem secant {p v : K → K} {s : Set K}
    (l : LiftsOn p s) (d : ∀ x ∈ s, HasDifZ p x 1 (v x))
    {a b : K} (h : uIcc a b ⊆ s) : ∃ x ∈ s, p b - p a = v x * (b-a) := by
  have lt {a b} (e : a < b) (hs : uIcc a b ⊆ s) :
      ∃ x ∈ s, p b - p a = v x * (b-a) := by
    rw [uIcc_of_le e.le] at hs
    obtain ⟨x,hx,j⟩ := mean_valueZ e (l.mono hs) (fun x hx => d x (hs (Ioo_subset_Icc_self hx)))
    exact ⟨x, hs (Ioo_subset_Icc_self hx), j⟩
  rcases lt_trichotomy a b with e | rfl | e
  · exact lt e h
  · exact ⟨a, h left_mem_uIcc, by simp⟩
  · rw [uIcc_comm] at h
    obtain ⟨x,hx,j⟩ := lt e h
    exact ⟨x,hx, by rw [← neg_sub, j, ← mul_neg, neg_sub]⟩

end

/-! ## Moving the observation

Under a small analytic translation the integrand is still
integrable (liftable and bounded support). Its integral still
gives the move output. To see that it's analytic in the observation
we need only check each translated integrand sample; if that gap has
nonzero weight somewhere, use the input test at that gap.
-/

variable {B : Type} {m : Ping} {p : Stool}
variable {chart : K4 → K4} {ζ H ℓ : ℝ} {D : K} {leg check : K4 → K4 → Prop} {E : Move B}

theorem Ping.Spec.mobile [IntegrationTheory] (z : m.Spec chart p ζ H leg E) :
    m.Mobile chart p ζ H E where
  arc_shift_mul {a s f} b c ha hm hs hsh hf test := by
    let F t h := c t * m.integrand chart (f t) (a t) (h + s t)
    have integrable (t) (ht : t ∈ delta) : IntegrableZ (F t) volumeZ := by
      apply integrableZ_volumeZ.mpr
      constructor
      · exact (LiftsOn.const _).mul ((z.integrand_lifts (hm ht) (hf t ht)).comp
          (.add .id (.const _)) (mapsTo_univ ..))
      · obtain ⟨q,hq⟩ := z.integrand_boundSupport (hm ht) (f t)
        refine ⟨min q (H+ζ), fun h hn => ?_⟩
        rw [← add_sub_cancel_right h (s t)]
        exact ((hq _ (right_ne_zero_of_mul hn)).mono (min_le_left ..)).sub
          ((hsh t ht).price.mono (min_le_right ..))
    have samples (h) : Arc (fun t => F t h) := by
      by_cases e : ∃ t ∈ delta, m.weight (a t) (h + s t) ≠ 0
      · have w : Arc (fun t => m.weight (a t) (h + s t)) :=
          z.weight_hol h (ha.pair ((Arc.const h).add hs))
            fun t ht => ⟨hm ht, add_mem_disc (hsh t ht)⟩
        exact (w.mul (test h e)).congr fun _ _ => mul_left_comm ..
      · push Not at e
        exact (Arc.const 0).congr fun t ht => by simp [F, integrand, e t ht]
    apply (arc_integralZ (fun h _ => samples h) integrable).congr
    intro t ht
    have hi := integrableZ_volumeZ.mpr
      ⟨z.integrand_lifts (hm ht) (hf t ht), z.integrand_boundSupport (hm ht) _⟩
    dsimp only
    rw [z.eq _ (hf t ht) (hm ht), ← volumeZ_translate (s t) hi]
    exact (map_integralZ _ _ (LinearMap.mul K KC (c t))).symm

theorem Ping.Short.rides [IntegrationTheory] [ArcTheory]
    (s : m.Short chart p ζ H ℓ D leg check E) (rates : Rates p ζ ℓ) (w : m.Awake p) :
    m.RidesWell chart p ζ H ℓ E := by
  have r := s.ride w
  have g := r.flight rates
  refine
    { hol := g.hol_velocity
      velocity_price := fun ha => g.velocity ha
      velocity_x := fun ha => g.velocity_x (rates.chord ha)
      transverse := fun ha hx hh => g.velocity_x_exact (rates.chord ha) Price.zero
        (r.transverse ha hx) (by rwa [mem_disc, sub_zero])
      step := fun ha hh hq hk =>
        ⟨g.step (rates.wide ha) hh hq hk, g.step_x (rates.chord ha) hh hq hk⟩
      variation := fun ha ha' hx hy hq hh =>
        ⟨g.variation (rates.wide ha) (rates.wide ha') hx hy hq hh,
         g.variation_x (rates.chord ha) (rates.chord ha') hx hy hq hh⟩
      output := ?_ }
  -- Riding in the same chord and compensating in the integration.
  intro b a f q ha hf hq hy hx u hu mpu
  have le : ℓ ≤ q := rates.s₀.trans hy
  have high {t} (ht : t ∈ delta) : High q (u t) := by simpa [mem_disc] using mpu ht
  have hp {t} (ht : t ∈ delta) : Price ℓ (u t) := (high ht).price.mono le
  have hm : MapsTo (fun t => m.child a (u t)) delta p.rows := by
    intro t ht
    refine Stool.keep ha ?_ ?_
    · have e := g.step_x (rates.chord ha) Price.zero le (mpu ht)
      rw [r.start ha] at e
      exact e.mono hx
    · dsimp only
      rw [r.y ha (hp ht), add_sub_cancel_left]
      exact (high ht).mono hy
  have au := g.hol_fix (rates.wide ha) Price.zero hu (fun t ht => disc_anti le (mpu ht))
  refine s.mobile.arc_shift (fun _ => b) au hm hu.neg
    (fun _ ht => ((high ht).mono hq).neg) (fun _ _ => hf) ?_
  rintro k ⟨t, ht, hk⟩
  have wk := (s.exact_price (hm ht) hk).price.mono s.le_gap
  have pk : Price ℓ k := by simpa using wk.add (hp ht)
  apply (Arc.const (f (chart (m.child a k)))).congr
  intro v hv
  dsimp only
  rw [r.flow ha (hp hv) (hm hv) (pk.add (hp hv).neg), add_left_comm, add_neg_cancel, add_zero]

/-! ## Transverse port

On one gap disc at chord width ℓ, if the depth velocity
has exact price ℓ somewhere, we can reparametrize by depth gap.
We do this on all observation rows in the pose, with a fixed
reference velocity. Besides analytic inversion we need the
liftability, for use inside integrals. We use `WeakDisc`
(the residual estimates won't require closing up the wide
disc into an internal domain).
-/

namespace Ping

def gapX (m : Ping) (a : K4) (h : K) := m.child a h 2 - a 2

abbrev vx (m : Ping) (a : K4) (h : K) := m.velocity a h 2

/-- Reference gap h and transverse velocity v. -/
structure Port (m : Ping) (p : Stool) (ζ ℓ : ℝ) (h v : K) : Prop extends
    Flight m.child p ζ ℓ where
  child_lifts : LiftsOn (Function.uncurry m.child) (p.rows ×ˢ univ)
  center : Price ℓ h
  first : ExactPrice ℓ v
  seed : ∃ a ∈ p.rows, m.vx a h = v

/-- Range domain for the inverse. -/
def inlet (m : Ping) (p : Stool) (ℓ : ℝ) (h : K) : Set (K4 × K) :=
  {x | x.1 ∈ p.rows ∧ High (2*ℓ) (x.2 - m.gapX x.1 h)}

def push (m : Ping) (v : K) (a : K4) (q k : K) :=
  k - (m.gapX a k - q) / v

def solve (m : Ping) (ℓ : ℝ) (h v : K) (a : K4) (q : K) : K :=
  fixedZ (m.push v a q) (disc ℓ h)

namespace Port

variable {h v k k' q : K} {a : K4} (f : m.Port p ζ ℓ h v)
include f

theorem broad : p.rows ×ˢ disc ℓ h ⊆ (p.dress ζ ζ).rows ×ˢ disc ζ 0 :=
  fun _ hx => ⟨f.wide hx.1, f.mem (price_of_mem f.center hx.2)⟩

theorem hol_gapX : Hol (Function.uncurry m.gapX) (p.rows ×ˢ disc ℓ h) :=
  ((f.hol.mono f.broad).apply 2).sub ((Hol.id.fst).apply 2)

theorem lifts_gapX : LiftsOn (Function.uncurry m.gapX) (p.rows ×ˢ univ) :=
  (f.child_lifts.apply 2).sub (LiftsOn.id.fst.apply 2)

variable [ArcTheory]

theorem hol_vx : Hol (Function.uncurry m.vx) (p.rows ×ˢ disc ℓ h) :=
  (f.hol_velocity.mono f.broad).apply 2

omit [ArcTheory] in
theorem lifts_vx [TransferTheory] [FilterTheory] :
    LiftsOn (Function.uncurry m.vx) (p.rows ×ˢ disc ℓ h) := by
  have l := (f.child_lifts.mono (prod_mono Subset.rfl (subset_univ _))).difZ_const_dir
    (f.hol.mono f.broad) (Stool.wide_rows.prod (.disc ..)) (0,1)
  refine ((l.congr ?_ : LiftsOn (Function.uncurry m.velocity) _).apply 2)
  intro x hx
  dsimp only [Function.uncurry, Ping.velocity]
  apply difZ_congr_line
  filter_upwards with t
  simp [Function.uncurry]

theorem dif (ha : a ∈ p.rows) (hk : k ∈ disc ℓ h) : HasDifZ (m.gapX a) k 1 (m.vx a k) := by
  have g : HolAt (m.child a) k := ⟨_, (f.hol_fix (f.wide ha) f.center).center hk⟩
  simpa only [sub_zero] using! ((g.hasDifZ 1).apply 2).sub (.const (a 2))

/-- Uniform leading price. -/
theorem steady (ha : a ∈ p.rows) (hk : k ∈ disc ℓ h) : High ℓ (m.vx a k - v) := by
  refine High.sub_trans (f.velocity_x_high (f.chord ha) f.center le_rfl hk) ?_
  have hol : Hol (fun a => m.vx a h) (p.dress (2*ℓ) ℓ).rows :=
    (f.hol_velocity.comp (Hol.id.pair (.const h))
      (fun _ ha => ⟨f.expand ha, f.mem f.center⟩)).apply 2
  obtain ⟨b,hb,e⟩ := f.seed
  rw [← e]
  have r := high_sub_rows (q := 0) hol (fun _ ha => f.velocity_x ha f.center)
    (f.chord hb) (f.chord ha) (by simpa using Stool.high_x (f.chord ha) (f.chord hb))
    (by simpa using Stool.high_y (f.chord ha) (f.chord hb))
  rw [add_zero] at r
  exact r

theorem price_vx (ha : a ∈ p.rows) (hk : k ∈ disc ℓ h) : ExactPrice ℓ (m.vx a k) := by
  simpa using f.first.add (f.steady ha hk)

variable [IntegrationTheory]

theorem sec (ha : a ∈ p.rows) (hk : k ∈ disc ℓ h) (hk' : k' ∈ disc ℓ h) :
    ∃ x ∈ disc ℓ h, m.gapX a k' - m.gapX a k = m.vx a x * (k' - k) := by
  apply secant (f.lifts_gapX.comp ((LiftsOn.const a).pair .id)
    (fun _ _ => ⟨ha,trivial⟩)) (fun _ hx => f.dif ha hx)
  rw [mem_disc] at hk hk'
  intro y hy
  exact mem_disc.mpr (((hk'.sub_trans hk.sub_symm).of_abs_le
    (abs_sub_left_of_mem_uIcc hy)).sub_trans hk)

variable [GenericTheory]

theorem weak_disc (hi : (a,q) ∈ m.inlet p ℓ h) :
    WeakDisc ℓ (m.push v a q) h := by
  apply WeakDisc.of_real (d := 1/2)
  · unfold push
    simp only [div_eq_mul_inv]
    exact LiftsOn.id.sub (((f.lifts_gapX.comp ((LiftsOn.const a).pair .id)
      (fun _ _ => ⟨hi.1,trivial⟩)).sub (.const _)).mul (.const _))
  · intro x hx y hy
    obtain ⟨z,hz,e⟩ := f.sec hi.1 hy hx
    have r : High 0 ((v - m.vx a z) / v) := by
      simpa using (f.steady hi.1 hz).sub_symm.div f.first.2
    have d : m.push v a q x - m.push v a q y =
        ((v - m.vx a z) / v) * (x-y) := by
      have n := f.first.ne_zero
      unfold push
      rw [sub_sub_sub_comm, ← sub_div, sub_sub_sub_cancel_right, e]
      field_simp
    rw [d, Cart.size_k, Cart.size_k, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have low := (ExactPrice.real (by norm_num : (1:ℝ)/2 ≠ 0)).low
    have lt := r.abs_lt low
    rw [abs_of_pos (show 0 < K.real ((1:ℝ)/2) by rw [map_div₀, map_one, map_ofNat]; norm_num)] at lt
    exact lt.le
  · norm_num
  · norm_num
  · rw [mem_disc, push, sub_sub_cancel_left]
    exact ((hi.2.sub_symm.div f.first.2).mono (by linarith only)).neg

theorem solve_mem (hi : (a,q) ∈ m.inlet p ℓ h) :
    m.solve ℓ h v a q ∈ disc ℓ h :=
  (f.weak_disc hi).mem

theorem gap_solve (hi : (a,q) ∈ m.inlet p ℓ h) :
    m.gapX a (m.solve ℓ h v a q) = q := by
  let k := m.solve ℓ h v a q
  have e : m.push v a q k = k := (f.weak_disc hi).fixed
  rwa [push, sub_eq_self, div_eq_zero_iff, or_iff_left f.first.ne_zero, sub_eq_zero] at e

theorem hol_solve : Hol (Function.uncurry (m.solve ℓ h v)) (m.inlet p ℓ h) := by
  refine WeakDisc.hol_fixedZ (f := fun x : K4 × K => m.push v x.1 x.2)
    (fun _ hi => f.weak_disc hi) (.const _) ?_
  unfold Function.uncurry push
  simp only [div_eq_mul_inv]
  exact Hol.id.snd.sub (((f.hol_gapX.comp (Hol.id.fst.fst.pair Hol.id.snd)
    (fun _ hi => ⟨hi.1.1, hi.2⟩)).sub Hol.id.fst.snd).mul (.const _))

theorem lifts_solve : LiftsOn (Function.uncurry (m.solve ℓ h v)) (m.inlet p ℓ h) := by
  refine WeakDisc.lifts_fixedZ (f := fun x : K4 × K => m.push v x.1 x.2)
    (fun _ hi => f.weak_disc hi) (.const _) ?_
  unfold Function.uncurry push
  simp only [div_eq_mul_inv]
  exact LiftsOn.id.snd.sub (((f.lifts_gapX.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
    (fun _ hi => ⟨hi.1.1, trivial⟩)).sub LiftsOn.id.fst.snd).mul (.const _))

/-- Inverse residual test, exact factorization by an intermediate
depth velocity. -/
theorem error_identity (hi : (a,q) ∈ m.inlet p ℓ h) (hk : k ∈ disc ℓ h) :
    ∃ c : K, ExactPrice ℓ c ∧
      m.solve ℓ h v a q - k = (q - m.gapX a k) / c := by
  obtain ⟨x,hx,e⟩ := f.sec hi.1 hk (f.solve_mem hi)
  have pr := f.price_vx hi.1 hx
  rw [f.gap_solve hi, mul_comm] at e
  exact ⟨_, pr, (eq_div_iff pr.ne_zero).mpr e.symm⟩

theorem error_high (hi : (a,q) ∈ m.inlet p ℓ h) (hk : k ∈ disc ℓ h) {r}
    (e : High r (q - m.gapX a k)) :
    High (r-ℓ) (m.solve ℓ h v a q - k) := by
  obtain ⟨_,u,w⟩ := f.error_identity hi hk
  rw [w]
  exact e.div u.2

end Port
end Ping

/-! ## Passing to radial gaps

Use only when H > ℓ, in a pose at small depth,
so we're transverse for all the relevant gaps, using one port at
the zero gap. Extend the new variable by clamping to endpoints
which already yield zero.
-/

@[expose] public def clip (a b x : K) := min b (max a x)
public theorem clip_mem {a b x : K} (h : a ≤ b) : clip a b x ∈ Icc a b :=
  ⟨le_min h (le_max_left ..), min_le_left ..⟩
public theorem clip_eq {a b x : K} (h : x ∈ Icc a b) : clip a b x = x := by
  rw [clip, max_eq_right h.1, min_eq_right h.2]
public theorem clip_interior {a b x : K} (h : clip a b x ∈ Ioo a b) : clip a b x = x := by
  unfold clip at *
  rcases le_total b (max a x) with i | i
  · rw [min_eq_left i] at h
    exact (lt_irrefl _ h.2).elim
  rw [min_eq_right i] at *
  rcases le_total a x with i | i
  · exact max_eq_right i
  · rw [max_eq_left i] at h
    exact (lt_irrefl _ h.1).elim
public theorem lifts_clip (a b : K) : Lifts (clip a b) :=
  (LiftsOn.const _).min ((LiftsOn.const _).max .id)

namespace Ping

structure Front (m : Ping) (chart : K4 → K4) (p : Stool) (ζ H ℓ : ℝ)
    (leg check : K4 → K4 → Prop) (E : Move B) where
  v : K
  η : K
  sign : η = 1 ∨ η = -1
  pos : 0 < η * v
  port : m.Port p ζ ℓ 0 v
  awake : m.Awake p
  spec : m.Spec chart p ζ H leg E
  ride : m.Ride p ζ ℓ check
  r : ℝ
  lo : 2*ℓ < r
  hi : r < H+ℓ

namespace Front
variable (d : m.Front chart p ζ H ℓ leg check E)

def gate := clip (-mon d.r) (mon d.r)

def angle (a : K4) (q : K) := m.solve ℓ 0 d.v a (d.gate q)

def new : Ping where
  child a q := m.child a (d.angle a q)
  weight a q := (d.η / m.vx a (d.angle a q)) • m.weight a (d.angle a q)

include d
theorem lt : ℓ < H := by linarith only [d.lo, d.hi]

variable {a b : K4} {q q' k : K}

theorem zero (ha : a ∈ p.rows) : m.gapX a 0 = 0 := by
  rw [gapX, d.ride.start ha, sub_self]

theorem inlet (ha : a ∈ p.rows) : (a,d.gate q) ∈ m.inlet p ℓ 0 := by
  have j := clip_mem (x := q) (neg_le_self (mon_pos d.r).le)
  refine ⟨ha, ?_⟩
  rw [d.zero ha, sub_zero]
  exact (Price.of_mon (abs_le.mpr j)).high d.lo

theorem link (w : d.new.weight a q ≠ 0) : m.weight a (d.angle a q) ≠ 0 := by
  intro h
  apply w
  change _ • m.weight a (d.angle a q) = _
  rw [h, smul_zero]

theorem ungate (hq : Price (H+ℓ) q) : d.gate q = q :=
  clip_eq (abs_le.mp (hq.high d.hi).abs_lt_mon.le)

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem angle_mem (ha : a ∈ p.rows) : d.angle a q ∈ disc ℓ 0 :=
  d.port.solve_mem (d.inlet ha)

theorem gap_angle (ha : a ∈ p.rows) : m.gapX a (d.angle a q) = d.gate q :=
  d.port.gap_solve (d.inlet ha)

theorem factor (ha : a ∈ p.rows) :
    ∃ c : K, ExactPrice ℓ c ∧ d.gate q = c * d.angle a q := by
  obtain ⟨x,hx,e⟩ := d.port.sec ha mem_disc_self (d.angle_mem (q := q) ha)
  rw [d.zero ha, d.gap_angle ha, sub_zero, sub_zero] at e
  exact ⟨_, d.port.price_vx ha hx, e⟩

theorem price_angle (ha : a ∈ p.rows) (hq : Price (H+ℓ) q) :
    Price H (d.angle a q) := by
  obtain ⟨c,hc,e⟩ := d.factor (q := q) ha
  have h : Price (H+ℓ) (c * d.angle a q) := by rwa [← e, d.ungate hq]
  simpa [mul_div_cancel_left₀ _ hc.ne_zero] using h.div hc.2

theorem exact_price (ha : a ∈ p.rows) (w : d.new.weight a q ≠ 0) :
    ExactPrice (H+ℓ) q := by
  obtain ⟨c,hc,e⟩ := d.factor (q := q) ha
  have p : ExactPrice (H+ℓ) (d.gate q) := by
    rw [e, add_comm]
    exact hc.mul (d.spec.exact_price ha (d.link w))
  have j : d.gate q = q :=
    clip_interior (abs_lt.mp (p.1.high d.hi).abs_lt_mon)
  rwa [j] at p

theorem price_near (n : d.new.Near p ζ (H+ℓ) q) :
    Price (H+ℓ) q := by
  obtain ⟨a,ha,t,ht,w⟩ := n
  exact price_of_mem (d.exact_price ha w).1
    ((mem_disc.mp ht).sub_symm.mono (le_add_of_nonneg_right d.port.nonneg))

theorem variation (ha : a ∈ p.rows) (hb : b ∈ p.rows)
    (hq : Price (H+ℓ) q) (hq' : Price (H+ℓ) q') {z}
    (hx : High (2*ℓ+z) (b 2 - a 2)) (hy : High (ℓ+z) (b 3 - a 3))
    (h : High (H+ℓ+z) (q'-q)) : High (H+z) (d.angle b q' - d.angle a q) := by
  rw [show H+z = H+ℓ+z-ℓ by ring]
  refine d.port.error_high (d.inlet hb) (d.angle_mem ha) ?_
  have e : High (H+ℓ+z) (m.gapX b (d.angle a q) - m.gapX a (d.angle a q)) :=
    d.port.variation_depth (d.port.chord ha) (d.port.chord hb) hx hy d.lt.le
      (d.price_angle ha hq)
  rw [d.gap_angle ha, d.ungate hq] at e
  rw [d.ungate hq']
  exact h.sub_trans e.sub_symm

theorem moves (ha : a ∈ p.rows) (hb : b ∈ p.rows) (n : d.new.Near p ζ (H+ℓ) q)
    (hq : q' ∈ disc (H+ℓ+ζ) q) : d.angle b q' ∈ disc (H+ζ) (d.angle a q) :=
  d.variation ha hb (d.price_near n) (d.price_near (n.around hq))
    ((Stool.high_x hb ha).mono d.port.r)
    ((Stool.high_y hb ha).mono d.port.s) hq

theorem near (ha : a ∈ p.rows) (n : d.new.Near p ζ (H+ℓ) q) :
    m.Near p ζ H (d.angle a q) := by
  obtain ⟨b,hb,t,ht,w⟩ := n
  exact ⟨b,hb,_,d.moves ha hb ⟨b,hb,t,ht,w⟩ ht,d.link w⟩

theorem hol_angle (n : d.new.Near p ζ (H+ℓ) q) :
    Hol (Function.uncurry d.angle) (p.rows ×ˢ disc (H+ℓ+ζ) q) := by
  have h : Hol (fun x : K4 × K => d.gate x.2) (p.rows ×ˢ disc (H+ℓ+ζ) q) :=
    Hol.id.snd.congr fun x hx => (d.ungate (d.price_near (n.around hx.2))).symm
  have hh := d.port.hol_solve.comp (Hol.id.fst.pair h) (fun _ hx => d.inlet hx.1)
  exact hh

theorem lifts_angle : LiftsOn (Function.uncurry d.angle) (p.rows ×ˢ univ) :=
  d.port.lifts_solve.comp (LiftsOn.id.fst.pair
    ((lifts_clip ..).comp LiftsOn.id.snd (mapsTo_univ ..)))
    (fun _ hx => d.inlet hx.1)

theorem axial (ha : a ∈ p.rows) (hx : a 2 = b 2) (hy : a 3 = b 3) (q) :
    d.new.weight a q = d.new.weight b q ∧ d.new.child a q - a = d.new.child b q - b := by
  have hb : b ∈ p.rows := by rwa [Stool.mem_rows, ← hx, ← hy]
  have e : m.gapX a = m.gapX b :=
    funext fun k => congrFun (d.spec.drift_eq ha hx hy k) 2
  have z : d.angle a q = d.angle b q := by unfold angle solve push; rw [e]
  have s : m.vx a (d.angle b q) = m.vx b (d.angle b q) := by
    have hm := d.angle_mem (q := q) hb
    rw [← (d.port.dif ha hm).difZ, ← (d.port.dif hb hm).difZ, e]
  constructor
  · dsimp only [new]
    rw [z, s, d.spec.root_eq ha hx hy]
  · dsimp only [new]
    rw [z]
    exact d.spec.drift_eq ha hx hy _

theorem lifts_child : LiftsOn (Function.uncurry d.new.child) (p.rows ×ˢ univ) :=
  d.spec.child_lifts.comp (LiftsOn.id.fst.pair d.lifts_angle) (fun _ h => ⟨h.1,trivial⟩)

theorem lifts_pos : LiftsOn (chart ∘ Function.uncurry d.new.child) (p.rows ×ˢ univ) :=
  (d.spec.pos_lifts d.awake).comp (LiftsOn.id.fst.pair d.lifts_angle) (fun _ h => ⟨h.1,trivial⟩)

theorem lifts_weight [TransferTheory] [FilterTheory] :
    LiftsOn (Function.uncurry d.new.weight) (p.rows ×ˢ univ) := by
  have a := LiftsOn.id.fst.pair d.lifts_angle
  have v := d.port.lifts_vx.comp a (fun _ h => ⟨h.1,d.angle_mem h.1⟩)
  have m := d.spec.weight_lifts.comp a (fun _ h => ⟨h.1,trivial⟩)
  have t := ((LiftsOn.const d.η).div v fun _ h =>
    (d.port.price_vx h.1 (d.angle_mem h.1)).ne_zero).smul m
  exact t

theorem hol_weight (q) :
    Hol (Function.uncurry d.new.weight) (p.rows ×ˢ disc (H+ℓ+ζ) q) := by
  by_cases n : d.new.Near p ζ (H+ℓ) q
  · have a := Hol.id.fst.pair (d.hol_angle n)
    have v := d.port.hol_vx.comp a (fun _ h => ⟨h.1,d.angle_mem h.1⟩)
    have w := (d.spec.weight_hol _).comp a
      (fun _ h => ⟨h.1, d.moves Stool.center_mem h.1 n h.2⟩)
    have t := ((Hol.const d.η).div v fun _ h => d.port.price_vx h.1 (d.angle_mem h.1)).smul w
    exact t
  · refine (Hol.const 0).congr fun x hx => Eq.symm ?_
    by_contra e
    exact n ⟨x.1,hx.1,x.2,hx.2,e⟩

/-! ### Radial substitution -/

theorem pull (ha : a ∈ p.rows) (hk : k ∈ disc ℓ 0) (f) :
    m.integrand chart f a k =
      (d.η * m.vx a k) • d.new.integrand chart f a (m.gapX a k) := by
  by_cases p : Price (H+ℓ) (m.gapX a k)
  · have e : d.angle a (m.gapX a k) = k := by
      obtain ⟨_,_,i⟩ := d.port.error_identity (d.inlet (q := m.gapX a k) ha) hk
      change d.angle .. - _ = _ at i
      rwa [d.ungate p, sub_self, zero_div, sub_eq_zero] at i
    have nz := (d.port.price_vx ha hk).ne_zero
    have one : (d.η * m.vx a k) * (d.η / m.vx a k) = 1 := by
      rcases d.sign with h|h <;> simp [h, nz, neg_div]
    dsimp only [integrand, new]
    rw [e, smul_mul_assoc, smul_smul, one, one_smul]
  · have h1 : m.weight a k = 0 := by
      by_contra w
      exact p (d.port.x (d.port.chord ha) d.lt.le (d.spec.exact_price ha w).1)
    have h2 : d.new.weight a (m.gapX a k) = 0 := by
      by_contra w
      exact p (d.exact_price ha w).1
    rw [integrand, integrand, h1, h2, zero_mul, zero_mul, smul_zero]

omit [GenericTheory] in
theorem oriented (ha : a ∈ p.rows)
    {t} (hk : k ∈ disc ℓ 0) (ht : t ∈ disc ℓ 0) (le : k ≤ t) :
    0 ≤ d.η * (m.gapX a t - m.gapX a k) := by
  obtain ⟨x,hx,e⟩ := d.port.sec ha hk ht
  rw [e, ← mul_assoc]
  apply mul_nonneg _ (sub_nonneg.mpr le)
  have u := (d.port.steady ha hx).abs_lt d.port.first.2
  have p := d.pos
  rcases d.sign with i | i <;> rw [i] at p ⊢
  · rw [abs_of_pos (by linarith only [p] : 0 < d.v)] at u
    linarith only [(abs_lt.mp u).1]
  · rw [abs_of_neg (by linarith only [p] : d.v < 0)] at u
    linarith only [(abs_lt.mp u).2]

variable [TransferTheory] [FilterTheory]

theorem integral (ha : a ∈ p.rows) {f} (lf : Lifts f) :
    integralZ volumeZ (m.integrand chart f a) =
      integralZ volumeZ (d.new.integrand chart f a) := by
  have ln : Lifts (d.new.integrand chart f a) :=
    (d.lifts_weight.comp ((LiftsOn.const a).pair .id) (fun _ _ => ⟨ha,trivial⟩)).mul
      (lf.comp (d.lifts_pos.comp ((LiftsOn.const a).pair .id) (fun _ _ => ⟨ha,trivial⟩))
        (mapsTo_univ ..))
  have lx : Lifts (m.gapX a) :=
    d.port.lifts_gapX.comp ((LiftsOn.const a).pair .id) (fun _ _ => ⟨ha,trivial⟩)
  obtain ⟨t,lt,gt⟩ := exists_between d.lt
  have order := neg_le_self (mon_pos t).le
  have mem : Icc (-mon t) (mon t) ⊆ disc ℓ 0 := by
    intro k hk
    rw [mem_disc, sub_zero]
    exact (Price.of_mon (abs_le.mpr hk)).high lt
  have low := mem (left_mem_Icc.mpr order)
  have upp := mem (right_mem_Icc.mpr order)
  refine substitute order d.sign (d.spec.integrand_lifts ha lf) ln
    (lx.mono (subset_univ _)) ?_ ?_ (d.oriented ha low upp order)
    (fun k hk => ⟨_, d.port.dif ha (mem hk), d.pull ha (mem hk) f⟩)
  · intro k h
    exact abs_le.mp (((d.spec.exact_price ha (left_ne_zero_of_mul h)).1.high gt).abs_lt_mon.le)
  · intro q h
    have w := left_ne_zero_of_mul h
    have price := (d.exact_price ha w).1
    have cover := abs_le.mp (((d.price_angle ha price).high gt).abs_lt_mon.le)
    have lo := d.oriented ha low (mem cover) cover.1
    have hi := d.oriented ha (mem cover) upp cover.2
    rw [d.gap_angle ha, d.ungate price] at lo hi
    rw [mem_uIcc]
    rcases d.sign with e | e <;> simp [e] at lo hi
    · exact Or.inl ⟨lo,hi⟩
    · exact Or.inr ⟨hi,lo⟩

theorem spec_new : d.new.Spec chart p ζ (H+ℓ) leg E where
  eq i _ _ lf ha := (d.spec.eq i lf ha).trans (d.integral ha lf)
  root_eq ha hx hy := funext fun q => (d.axial ha hx hy q).1
  drift_eq ha hx hy q := (d.axial ha hx hy q).2
  weight_lifts := d.lifts_weight
  child_lifts := d.lifts_child
  pos_lifts _ := d.lifts_pos
  exact_price := d.exact_price
  legal ha w := d.spec.legal ha (d.link w)
  weight_hol := d.hol_weight
  child_hol n := by
    have i := d.port.hol.comp (Hol.id.fst.pair (d.hol_angle n))
      (fun _ h => d.port.broad ⟨h.1, d.angle_mem h.1⟩)
    exact i

theorem radial : m.Radial chart p ζ H ℓ leg E d.new d.angle where
  spec := d.spec_new
  link _ := d.link
  child _ _ := rfl
  near := d.near
  x ha n := by
    rw [← sub_eq_iff_eq_add']
    exact (d.gap_angle ha).trans (d.ungate (d.price_near n))
  y ha n := d.ride.y ha ((d.price_angle ha (d.price_near n)).mono d.lt.le)
  hol := d.hol_angle
  variation ha hb n hq := d.variation ha hb (d.price_near n) (d.price_near (n.around hq))

end Front

theorem Short.radial [ArcTheory] [IntegrationTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] (s : m.Short chart p ζ H ℓ D leg check E)
    (rates : Rates p ζ ℓ) (hx : High (2*ℓ) p.x) (lt : ℓ < H) :
    ∃ n angle, m.Radial chart p ζ H ℓ leg E n angle := by
  by_cases w : m.Awake p
  · have r := s.ride w
    let v := m.vx p.center 0
    have i : m.Port p ζ ℓ 0 v := {
      toFlight := r.flight rates
      child_lifts := s.child_lifts
      center := Price.zero
      first := r.transverse Stool.center_mem hx
      seed := ⟨_, Stool.center_mem, rfl⟩ }
    obtain ⟨η,sg,hη⟩ : ∃ η, (η = 1 ∨ η = -1) ∧ 0 < η * v := by
      rcases lt_or_gt_of_ne i.first.ne_zero with h|h
      · exact ⟨-1, .inr rfl, by simpa⟩
      · exact ⟨1, .inl rfl, by simpa⟩
    obtain ⟨t,lo,hi⟩ := exists_between (show 2*ℓ < H+ℓ by linarith only [lt])
    let d : m.Front chart p ζ H ℓ leg check E := ⟨v,η,sg,hη,i,w,s.toSpec,r,t,lo,hi⟩
    exact ⟨_,_,d.radial⟩
  · have g : asleep.Spec chart p ζ (H+ℓ) leg E := spec_asleep fun b f lf a ha =>
      s.toSpec.eq_zero b ha lf (fun h e => (w (awake ha e)).elim)
    have show_empty {q} (n : asleep.Near p ζ (H+ℓ) q) := not_awake_asleep n.awake
    exact ⟨asleep, fun _ _ => 0, {
      spec := g
      link := fun _ h => (h rfl).elim
      child := fun _ n => (show_empty n).elim
      near := fun _ n => (show_empty n).elim
      x := fun _ n => (show_empty n).elim
      y := fun _ n => (show_empty n).elim
      hol := fun n => (show_empty n).elim
      variation := fun _ _ n => (show_empty n).elim }⟩

end Ping

/-! ## Boosting

At a weighted sample, compare the price Y of the child's floored
absolute depth W + |x| with the gap-depth price H+ℓ:

* If Y ≤ H+ℓ, fixed-gap variation is enough (also allows shifting
  gap at extra cost b).
* If Y > H+ℓ, we're crossing a zero from negative observation.
  Invert in the transverse port there: find the gap giving zero
  depth, and prescribe gap shift to follow that root. This **one**
  shift works throughout the integral. Indeed in the rare case
  Y > H+ℓ we're always in the same gap disc by `Short.cross`;
  the desired variation cost b+Y follows by keeping the gap offset
  from the root fixed.

Throughout we discuss a boost arc of observation points.
-/

namespace Ping

section

variable {x x' W : K} {d : ℝ}

private theorem keep (e : ExactPrice d (W+|x|)) (i : High d (x'-x)) :
    ExactPrice d (W+|x'|) := by
  have h := e.add (i.of_abs_le (abs_abs_sub_abs_le_abs_sub ..))
  rwa [add_assoc, add_sub_cancel] at h

private theorem depth (h : Price d (W+|x|)) (w : 0 < W) : Price d x :=
  h.of_abs_le ((le_add_of_nonneg_left w.le).trans (le_abs_self _))

end

variable {W : K} {b q : ℝ} {a : K → K4}
  (s : m.Short chart p ζ H ℓ D leg check E) (r : Rates p ζ ℓ)
  (w : 0 < W) (B₀ : 0 ≤ b) (Q : ℓ ≤ q)
  (A : Boost W b q a) (M : MapsTo a delta p.rows)
  {t u h k : K}

section
include A

private theorem dy (ht : t ∈ delta) (hu : u ∈ delta) :
    High (b+q) (a t 3 - a u 3) :=
  (A.y _ ht).sub_trans (A.y _ hu).sub_symm

include w B₀ in
private theorem dx {Y} {z} (hz : z ∈ delta) (e : Price Y (W+|a z 2|))
    (ht : t ∈ delta) (hu : u ∈ delta) : High (b+Y) (a t 2 - a u 2) := by
  obtain ⟨d, p⟩ := exists_exact (show W + |a 0 2| ≠ 0 from
    (add_pos_of_pos_of_nonneg w (abs_nonneg _)).ne')
  have i {t} (ht : t ∈ delta) : High (b+d) (a t 2 - a 0 2) := by
    simpa [p.ne_zero] using (A.x _ ht).mul_price p.1
  have le := e.le (keep p ((i hz).mono (le_add_of_nonneg_left B₀))).low
  exact ((i ht).sub_trans (i hu).sub_symm).mono (by gcongr)

include s r w B₀ Q M
variable [ArcTheory]

private theorem to_depth {Y} (hY : Y ≤ H+ℓ)
    (ht : t ∈ delta) (wt : m.weight (a t) h ≠ 0)
    (e : Price Y (W+|m.child (a t) h 2|)) (hu : u ∈ delta)
    (dk : High (b+H) (k-h)) :
    High (b+Y) (m.child (a u) k 2 - m.child (a t) h 2) := by
  have P := (s.exact_price (M ht) wt).1
  have F := (s.ride (awake (M ht) wt)).flight r
  have i := r.chord (M ht)
  have j := r.chord (M hu)
  have p : Price Y (W+|a t 2|) := by
    have g := ((F.x i s.le_gap P).mono hY).of_abs_le (abs_abs_sub_abs_le_abs_sub ..)
    simpa [← sub_add] using e.sub g
  have f := F.variation_x i j (dx w B₀ A ht p hu ht) (dy A hu ht) s.le_gap P
  have g := F.step_x j (P.mono s.le_gap)
    (s.le_gap.trans (le_add_of_nonneg_left B₀)) dk
  apply (g.mono (by linarith only [hY])).sub_trans
  exact f.mono (le_min le_rfl (by linarith only [Q,hY]))

end
/-- Increments at fixed gap offset: their variation costs
an extra b if the observation and the gap have that extra width. -/
private theorem Port.offset [ArcTheory]
    {h v} (f : m.Port p ζ ℓ h v)
    {o o'} (i : o ∈ p.rows) (j : o' ∈ p.rows)
    {k k'} (l : k ∈ disc ℓ h) (n : k' ∈ disc ℓ h)
    (ix : High (2*ℓ+b) (o' 2 - o 2)) (iy : High (ℓ+b) (o' 3 - o 3))
    (ik : High (ℓ+b) (k'-k))
    (zi : m.child o k 2 = 0) (zj : m.child o' k' 2 = 0)
    {d} {r} (dr : High ℓ d) (P : Price (r-ℓ) d) :
    High (b+r) (m.child o' (k'+d) 2 - m.child o (k+d) 2) := by
  let Z (o) (k) := m.child o (k+d) 2 - m.child o k 2
  have bound {o} {k} (i : o ∈ (p.dress (2*ℓ) ℓ).rows) (l : k ∈ disc ℓ h) :
      Price r (Z o k) := by
    simpa using f.step_x_price (q := r-ℓ) i (price_of_mem f.center l) (add_mem_disc dr)
      (by simpa using P)
  have g := f.hol_fix (f.wide j) f.center
  have g1 : Hol (Z o') (disc ℓ h) :=
    ((g.comp (Hol.id.add (.const d))
      (fun _ l => disc_subset l (add_mem_disc dr))).apply 2).sub (g.apply 2)
  have g2 : Hol (fun o => Z o k) (p.dress (2*ℓ) ℓ).rows :=
    (((f.hol_rows (price_of_mem (price_of_mem f.center l) (add_mem_disc dr))).apply 2).sub
      ((f.hol_rows (price_of_mem f.center l)).apply 2)).mono f.expand
  have e := g1.high_sub_disc (fun _ => bound (f.chord j)) n l ik
  rw [show r + (ℓ+b) - ℓ = r+b by ring] at e
  have e2 := e.sub_trans (high_sub_rows g2 (fun _ hx => bound hx l)
    (f.chord i) (f.chord j) ix iy)
  rw [add_comm]
  simpa [Z, zi, zj] using e2

/-- A translation of integration gap suited to all children. -/
private structure Shift (m : Ping) (W : K) (b q H ℓ : ℝ) (a : K → K4) (s : K → K) :
    Prop where
  arc : Arc s
  small {t : K} : t ∈ delta → High (b+H) (s t)
  y {t : K} : t ∈ delta → High (b+q) (s t)
  key {t h : K} : t ∈ delta → m.weight (a t) (h+s t) ≠ 0 →
    ∀ {d}, H+ℓ < d → Price d (W+|m.child (a t) (h+s t) 2|) →
    ∀ {u}, u ∈ delta →
      High (b+d) (m.child (a u) (h+s u) 2 - m.child (a t) (h+s t) 2)

include s r w B₀ Q A M
variable [ArcTheory] [IntegrationTheory]

private theorem choose_shift [GenericTheory] (hd : 0 < D) (pd : ExactPrice (2*ℓ) D)
    (nn : H < q → ∀ z ∈ p.rows, ∀ h, m.weight z h ≠ 0 → 0 ≤ z 2) :
    ∃ σ, Shift m W b q H ℓ a σ := by
  by_cases c : ∃ z ∈ delta, ∃ h, m.weight (a z) h ≠ 0 ∧
    High (H+ℓ) (W+|m.child (a z) h 2|)
  swap
  · exact ⟨fun _ => 0, .mk (.const _) (fun _ => .zero) (fun _ => .zero)
      (fun ht wt _ lt pr => (c ⟨_,ht,_,wt,pr.high lt⟩).elim)⟩
  obtain ⟨z,hz,h,wz,g⟩ := c
  have deep : High (H+ℓ) (m.child (a z) h 2) :=
    g.of_abs_le ((le_add_of_nonneg_left w.le).trans (le_abs_self _))
  have le : 2*ℓ ≤ H+ℓ := by linarith only [s.le_gap]
  have thin := deep.mono le
  have cent := (s.exact_price (M hz) wz).price
  have qh : q ≤ H := by
    by_contra! lt
    have n := nn lt _ (M hz) _ wz
    have small : ExactPrice 0 (1e-8:K) := by
      rw [show (1e-8:K) = K.real 1e-8 by norm_num; rw [map_ofNat, one_div]]
      exact ExactPrice.real (by norm_num)
    have low := small.mul pd
    rw [zero_add] at low
    have e := thin.abs_lt low.2
    rw [abs_of_pos (mul_pos (by norm_num) hd)] at e
    obtain ⟨up,fee⟩ := s.gap (M hz) wz (.inr (abs_lt.mp e).2.le)
    have e := deep.abs_lt fee.2
    rw [abs_of_pos (sub_pos.mpr up)] at e
    exact (abs_lt.mp e).2.not_ge (sub_le_self _ n)

  have f : m.Port p ζ ℓ h (m.vx (a z) h) := {
    toFlight := (s.ride (awake (M hz) wz)).flight r
    center := cent.mono s.le_gap
    child_lifts := s.child_lifts
    first := s.slope (M hz) wz thin
    seed := ⟨_, M hz,rfl⟩ }
  let R (t) := m.solve ℓ h (m.vx (a z) h) (a t) (-a t 2)
  have gap (t k) : -a t 2 - m.gapX (a t) k = -m.child (a t) k 2 := by
    unfold gapX
    abel
  have hi {t} (ht : t ∈ delta) : (a t, -a t 2) ∈ m.inlet p ℓ h := by
    have v := to_depth s r w B₀ Q A M le_rfl hz wz g.price ht (k := h) (by simp)
    have d := v.mono (le.trans (le_add_of_nonneg_left B₀))
    refine ⟨M ht, ?_⟩
    rw [gap]
    simpa using (d.add thin).neg
  have eq {t} (ht : t ∈ delta) : m.child (a t) (R t) 2 = 0 := by
    have e := f.gap_solve (hi ht)
    rw [gapX, sub_eq_iff_eq_add, neg_add_cancel] at e
    exact e
  have P : Price H (R z) := by
    have err : High (H+ℓ) (-a z 2 - m.gapX (a z) h) := by
      simpa only [gap] using deep.neg
    have v := f.error_high (hi hz) mem_disc_self err
    rw [add_sub_cancel_right] at v
    exact price_of_mem cent v
  have dep : Price (H+ℓ) (W+|a z 2|) := by
    have l := f.x (r.chord (M hz)) s.le_gap P
    rw [eq hz, zero_sub] at l
    have wp := g.price.of_le w.le (le_add_of_nonneg_right (abs_nonneg _))
    simpa using wp.add l.abs
  have dv {t} (ht : t ∈ delta) : High (b+H) (R t - R z) := by
    have e := f.variation_x (r.chord (M hz)) (r.chord (M ht))
      (dx w B₀ A hz dep ht hz) (dy A ht hz) s.le_gap P
    rw [eq hz, sub_zero] at e
    refine (f.error_high (hi ht) (f.solve_mem (hi hz))
      (r := min (b+(H+ℓ)) (b+q+H)) ?_).mono ?_
    · rw [gap]
      exact e.neg
    · rw [le_sub_iff_add_le]
      exact le_min (by rw [add_assoc]) (by linarith only [Q])
  have Ra := f.hol_solve (A.arc.pair (A.arc.apply 2).neg) (fun _ => hi)
  change Arc R at Ra
  refine ⟨_, ⟨Ra.sub (.const (R z)), dv, fun ht => (dv ht).mono (by gcongr), ?_⟩⟩
  intro t k ht wt Y hY p u hu
  have tk (v) : k + (R v - R z) = R v + (k - R z) := by abel
  rw [tk] at wt p
  rw [tk, tk]
  have y := depth p w
  have Yl := le.trans_lt hY
  have mem {v} (hv : v ∈ delta) : R v ∈ disc ℓ h := f.solve_mem (hi hv)
  have cross := s.cross (M ht) wt (y.high Yl) (M hz) wz thin
  have err : Price (Y-ℓ) (k - R z) := by
    obtain ⟨c,pr,e⟩ := f.error_identity (hi ht) cross
    change R t - _ = _ at e
    rw [sub_add_cancel_left, gap] at e
    exact price_neg_iff.mp (e.symm ▸ y.neg.div pr.2)
  apply f.offset (M ht) (M hu) (mem ht) (mem hu) _ _ _ (eq ht) (eq hu)
    (err.high (by linarith only [Yl])) err
  · exact (dx w B₀ A hz dep hu ht).mono (by linarith only [le])
  · exact (dy A hu ht).mono (by linarith only [Q])
  · exact ((dv hu).sub_trans (dv ht).sub_symm).mono (by linarith only [s.le_gap])

omit [IntegrationTheory] in
private theorem boost_shift {σ} (c : Shift m W b q H ℓ a σ)
    (ht : t ∈ delta) (wt : m.weight (a t) (h+σ t) ≠ 0) :
    Boost W b q (fun u => m.child (a u) (h+σ u)) := by
  have g := s.ride (awake (M ht) wt)
  have f := g.flight r
  have rot {u t} (hu : u ∈ delta) (ht : t ∈ delta) :
      High (b+H) ((h+σ u)-(h+σ t)) := by
    rw [add_sub_add_left_eq_sub]
    exact (c.small hu).sub (c.small ht)
  have price {u} (hu : u ∈ delta) : Price H (h+σ u) :=
    price_of_mem (s.exact_price (M ht) wt).1 ((rot hu ht).mono (le_add_of_nonneg_left B₀))
  have wide {u} (hu : u ∈ delta) := (price hu).mono s.le_gap
  have dz := zero_mem_delta
  refine ⟨?_, ?_, ?_, ?_⟩
  · have j := f.hol (A.arc.pair ((Arc.const h).add c.arc))
      (fun _ hu => ⟨r.wide (M hu), r.mem (wide hu)⟩)
    exact j
  · intro u hu
    have j := f.step (r.wide (M hu)) (wide dz)
      (s.le_gap.trans (le_add_of_nonneg_left B₀)) (rot hu dz)
    have l := f.variation (r.wide (M dz)) (r.wide (M hu)) ((A.high _ hu).apply 2)
      ((A.high _ hu).apply 3) s.le_gap (price dz)
    rw [min_self, sub_sub_sub_comm] at l
    apply (j.mono (le_add_of_nonneg_right (r.pos.le.trans s.le_gap))).sub_trans
    have low : b ≤ b+H-ζ := by linarith only [r.lt, s.le_gap]
    simpa using (l.mono low).add (A.high _ hu)
  · intro u hu
    rw [g.y (M hu) (wide hu), g.y (M dz) (wide dz), add_sub_add_comm, add_sub_add_left_eq_sub]
    exact (A.y _ hu).add ((c.y hu).sub (c.y dz))
  · intro u hu
    obtain ⟨d, pd⟩ := exists_exact
      (add_pos_of_pos_of_nonneg w (abs_nonneg (m.child (a t) (h+σ t) 2))).ne'
    have keepX {u} (hu : u ∈ delta) :
        High (b+d) (m.child (a u) (h+σ u) 2 - m.child (a t) (h+σ t) 2) := by
      rcases le_or_gt d (H+ℓ) with l | l
      · exact to_depth s r w B₀ Q A M l ht wt pd.1 hu (rot hu ht)
      · exact c.key ht wt l pd.1 hu
    have k := keep pd ((keepX dz).mono (le_add_of_nonneg_left B₀))
    simpa using ((keepX hu).sub_trans (keepX dz).sub_symm).div k.2

end Ping

end

section
open ZoomCalc

public theorem drift [ArcTheory] [IntegrationTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] : FlowTheory where
  mobile s := s.mobile
  rides := Ping.Short.rides
  radial := Ping.Short.radial
  boost s r hd pd w b q nn A M := by
    have p := r.nonneg.trans b
    obtain ⟨σ,c⟩ := Ping.choose_shift s r w p q A M hd pd nn
    refine ⟨σ, c.arc, fun _ ht => (c.small ht).mono (by linarith only [b]), ?_⟩
    rintro h ⟨_,ht,wt⟩
    exact Ping.boost_shift s r w p q A M c ht wt

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.Echo.drift

/-! ## Proof of SlideTheory

Pull back the slope integral along a local sector.
-/

section

open Set ZoomCalc ChirpPair DSL

variable [Zoom]

section
variable [ChartTheory]

theorem dark (r : Ruling) (m : DSL.Move) {x} (h : r.chart.pad x ≤ 0)
    (f) : m.op r f x = 0 := by
  have hz : flare m.root (r.chart.pad x) = 0 :=
    not_ne_iff.mp fun hn => h.not_gt (Visible.pos ⟨_, hn⟩)
  rw [DSL.Move.op, Chart.push, hz, zero_mul]

theorem made {β ρ : Type} [Finite ρ] {p : Palette β ρ} {w η c}
    (h : p.Quality w η c) (i v) : Made (p.rule i v) := by
  have g : Lifts (fun a : Coord K => (v,a)) := LiftsOn.pair (.const v) .id
  exact {
    chart := (h.chart i).legal v
    warp := (h.warp i).legal v
    pos := g.post (h.chart i).pos.lifts
    light := g.post (h.chart i).light.lifts
    aff := g.post (h.warp i).aff.lifts
    g := g.post (h.warp i).g.lifts
    guard
      | .plus => g.post (h.warp i).plus.lifts
      | .minus => g.post (h.warp i).minus.lifts
    move_pos := h.vision.move_pos
  }

end

namespace Slide

/-- All hypotheses, with scale price t. -/
structure Run {B : Type} (d : Slide) (chart : K4 → K4) (r : B → Ruling) (p : Stool)
    (m : DSL.Move) (b L ζ t : ℝ) (leg : K4 → K4 → Prop) : Prop extends
    d.Good chart r p m.side b L ζ leg where
  mades (i) : Made (r i)
  law : m.Legal b
  band : 0 ≤ b
  cost : b ≤ ζ
  scale : ExactPrice t m.scale

def read (d : Slide) (m : DSL.Move) (a : K4) (h : K) :=
  m.scale⁻¹ • (d.sig a h - d.sig a 0)

def cargo (d : Slide) (m : DSL.Move) (a : K4) (h : K) :=
  (d.orient.sign * d.jac a h) •
    (flare m.root (d.light a 0) *
     (m.kernel (d.read m a h) * (flare m.child (d.light a h) * flare m.guard (d.guard a h))))

/-- Weight is cargo clipped to the zone. -/
def ping (d : Slide) (m : DSL.Move) : Ping where
  child := d.kid
  weight a h := d.cargo m a (clip d.lo d.hi h)

theorem weight {d : Slide} {m : DSL.Move} {a : K4} {h : K} (hh : h ∈ d.zone) :
    (d.ping m).weight a h = d.cargo m a h :=
  congrArg (d.cargo m a) (clip_eq hh)

namespace Run

variable {B : Type} {d : Slide} {chart : K4 → K4} {r : B → Ruling} {p : Stool}
  {m : DSL.Move} {b L ζ t : ℝ} {leg} (g : d.Run chart r p m b L ζ t leg)
  {a a' : K4} {h k : K}

include g

theorem le : d.lo ≤ d.hi :=
  g.ruled.zero.1.trans g.ruled.zero.2

theorem roomier : p.rows ⊆ room p b :=
  Stool.subset_dress (sub_le_self _ g.band) (sub_le_self _ g.band)

theorem hol_sig (ha : a ∈ room p b) (hh : h ∈ d.zone) : HolAt (d.sig a) h :=
  ⟨_, (g.ruled.hol hh).comp ((Hol.const a).pair .id) fun _ hk => ⟨ha,hk⟩⟩

theorem lifts_sig (ha : a ∈ room p b) : LiftsOn (d.sig a) d.zone :=
  g.ruled.lifts.comp ((LiftsOn.const a).pair .id) fun _ hk => ⟨ha,hk⟩

theorem dif [ArcTheory] (ha : a ∈ room p b) (hh : h ∈ d.zone) :
    HasDifZ (d.slope a) h 1 (d.jac a h) :=
  (g.hol_sig ha hh).fst.hasDifZ 1

section
variable [ArcTheory] [IntegrationTheory]

theorem sec (ha : a ∈ room p b) (hh : h ∈ d.zone) (hk : k ∈ d.zone) :
    ∃ s ∈ d.zone, d.slope a k - d.slope a h = d.jac a s * (k-h) :=
  secant (g.lifts_sig ha).fst (fun _ => g.dif ha) (uIcc_subset_Icc hh hk)

/-! ### Support and exact gaps -/

theorem ann (ha : a ∈ p.rows) (hh : h ∈ d.zone) (hn : m.kernel (d.read m a h) ≠ 0) :
    0 < m.side.sign * d.orient.sign * h ∧ ExactPrice (L+t) h := by
  obtain ⟨s, hs, e⟩ := g.sec (g.roomier ha) g.ruled.zero hh
  rw [sub_zero] at e
  have w : (d.read m a h).1 = m.scale⁻¹ * (d.jac a s * h) := by rw [← e]; rfl
  have lo := g.law.kernel.separation hn
  constructor
  · have hh' : 0 < m.side.sign * (d.read m a h).1 := (by norm_num : (0 : K) < 1/2).trans_le lo
    rw [w] at hh'
    apply (mul_pos_iff_of_pos_left
      (mul_pos (inv_pos.mpr g.law.scale) (g.ruled.positive ha hs))).mp
    convert hh' using 1
    rcases (abs_eq (by norm_num)).mp d.orient.abs_sign with pos|neg
    · rw [pos]; ring
    · rw [neg]; ring
  · have pe : ExactPrice 0 (d.read m a h).1 := by
      constructor
      · have p2 : Price 0 (2 : K) := by rw [← one_add_one_eq_two]; exact Price.one.add .one
        exact p2.of_abs_le ((g.law.disk.support hn).trans (le_abs_self _))
      · have ph : ExactPrice 0 (1/2 : K) := by
          simpa [← one_add_one_eq_two] using ExactPrice.real (show (1/2 : ℝ) ≠ 0 by norm_num)
        apply ph.low.of_abs_le
        rw [abs_of_pos (by norm_num : (0:K) < 1/2)]
        simpa [abs_mul, m.side.abs_sign] using lo.trans (le_abs_self _)
    have q := g.scale.inv.mul (g.ruled.exact ha hs)
    rw [← mul_assoc] at w
    rw [← (div_eq_iff q.ne_zero).mpr (w.trans (mul_comm ..))]
    convert pe.div q using 1
    ring

variable [ChartTheory]

theorem support (ha : a ∈ p.rows) (hw : (d.ping m).weight a h ≠ 0) :
    d.Active m.side a h ∧ ExactPrice (gapCost L m) h ∧ gapCost L m = L+t := by
  let k := clip d.lo d.hi h
  have hk : k ∈ d.zone := clip_mem g.le
  change d.cargo m a k ≠ 0 at hw
  simp only [cargo, smul_ne_zero_iff, mul_ne_zero_iff] at hw
  obtain ⟨-, root, ker, child, gd⟩ := hw
  obtain ⟨sign, exact⟩ := g.ann ha hk ker
  have act : d.Active m.side a k := ⟨hk, Visible.pos ⟨_, root⟩, Visible.pos ⟨_, child⟩,
    sign, Visible.pos ⟨_, gd⟩⟩
  have zone := (g.hol ha act exact).1
  let x := L+t+ζ+1
  have hi := (ExactPrice.mon x).high_iff.mpr (lt_add_one (L+t+ζ))
  have pos := mon_pos x
  have lo := zone (show k - mon x ∈ _ from mem_disc.mpr (by simpa using hi.neg))
  have up := zone (show k + mon x ∈ _ from mem_disc.mpr (by simpa using hi))
  have e : k = h := clip_interior (show k ∈ Ioo _ _ from
    ⟨lo.1.trans_lt (by simpa using pos), lt_of_lt_of_le (by simpa using pos) up.2⟩)
  have eg : gapCost L m = L+t := by
    have s : ∃ t, ExactPrice t m.scale := ⟨_, g.scale⟩
    rw [gapCost, dite_eq_left s, s.choose_spec.uniq g.scale]
    exact max_eq_right (exact.price_iff.mp (g.price ha act))
  rw [← e, eg]
  exact ⟨act, exact, rfl⟩

end

theorem lifts_weight [ChartTheory] :
    LiftsOn (Function.uncurry (d.ping m).weight) (p.rows ×ˢ univ) := by
  let s := p.rows ×ˢ d.zone
  have sig : LiftsOn (Function.uncurry d.sig) s :=
    g.ruled.lifts.mono (prod_mono g.roomier Subset.rfl)
  have root : MapsTo (fun a => (a.1, (0:K))) s s := fun _ ha => ⟨ha.1, g.ruled.zero⟩
  have lf : LiftsOn (fun a => (a.1, (0:K))) s := LiftsOn.id.fst.pair (.const 0)
  have r : LiftsOn (Function.uncurry (d.read m)) s :=
    (LiftsOn.const m.scale⁻¹).smul (sig.sub (sig.comp lf root))
  have j : LiftsOn (fun a => d.cargo m a.1 a.2) s :=
    ((LiftsOn.const d.orient.sign).mul g.ruled.jac_lifts).smul
      (((g.light_lifts.comp lf root).post (flare_uniform m.root).lifts).mul
        ((r.post g.law.disk.uniform.lifts).mul
          ((g.light_lifts.post (flare_uniform m.child).lifts).mul
            (g.guard_lifts.post (flare_uniform m.guard).lifts))))
  suffices ∀ f : K4 → K → KC, LiftsOn (fun a => f a.1 a.2) s →
      LiftsOn (Function.uncurry (fun a h => f a (clip d.lo d.hi h))) (p.rows ×ˢ univ)
    from this (d.cargo m) j
  intro f l
  exact l.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.post (lifts_clip d.lo d.hi)))
    (fun _ ha => ⟨ha.1, clip_mem g.le⟩)

theorem axial (ha : a ∈ p.rows) (hx : a 2 = a' 2) (hy : a 3 = a' 3) :
    (d.ping m).weight a = (d.ping m).weight a' := by
  funext h
  have sig := g.ruled.axial ha hx hy
  have sl : d.slope a = d.slope a' := by funext u; rw [slope,slope,sig]
  have hz : clip d.lo d.hi h ∈ d.zone := clip_mem g.le
  obtain ⟨l,w⟩ := g.markers_eq ha hx hy hz
  simp only [ping, cargo, read, jac, sl, sig, l, w, (g.markers_eq ha hx hy g.ruled.zero).1]

/-! ### Width of kernel

The normalized signature difference at a gap of price L+t will have
price zero even on the expanded pose rows. Cauchy gives the row
variation needed to compose with a band-b kernel.
-/

variable [ArcTheory] [IntegrationTheory]

theorem read_sec (ha : a ∈ room p b) (hh : h ∈ d.zone) (hk : k ∈ d.zone) :
    ∃ c : K × K, Price (-(L+t)) c ∧
      d.read m a k - d.read m a h = (k-h) • c := by
  let v x := difZ (d.sig a) x 1
  have dif : ∀ x ∈ d.zone, HasDifZ (d.sig a) x 1 (v x) :=
    fun x hx => (g.hol_sig ha hx).hasDifZ 1
  obtain ⟨u,hu,e⟩ := secant (g.lifts_sig ha).fst
    (v := fun x => (v x).1) (fun x hx => (dif x hx).fst) (uIcc_subset_Icc hh hk)
  obtain ⟨w,hw,f⟩ := secant (g.lifts_sig ha).snd
    (v := fun x => (v x).2) (fun x hx => (dif x hx).snd) (uIcc_subset_Icc hh hk)
  refine ⟨m.scale⁻¹ • ((v u).1,(v w).2), ?_, ?_⟩
  · rw [neg_add_rev]
    exact g.scale.inv.price.smul
      ((g.ruled.rate ha hu).fst.pair (g.ruled.rate ha hw).snd)
  · rw [read, read, ← smul_sub, sub_sub_sub_cancel_right, smul_comm (k-h)]
    apply congrArg
    exact Prod.ext (e.trans (mul_comm ..)) (f.trans (mul_comm ..))

theorem read_row (ha : a ∈ p.rows) (ha' : a' ∈ p.rows)
    (hh : h ∈ d.zone) (ph : Price (L+t) h) :
    High b (d.read m a' h - d.read m a h) := by
  rw [← zero_add b]
  have hol (x) (hx : x ∈ d.zone) : Hol (fun a => d.sig a x) (room p b) :=
    (g.ruled.hol hx).comp (Hol.id.pair (.const x)) fun _ ha => ⟨ha, mem_disc_self⟩
  have read : Hol (fun a => d.read m a h) (room p b) :=
    (Hol.const _).smul ((hol h hh).sub (hol 0 g.ruled.zero))
  apply high_sub_rows read _ (g.roomier ha) (g.roomier ha')
  · change High (p.r-b+b) _
    simpa using Stool.high_x ha' ha
  · change High (p.s-b+b) _
    simpa using Stool.high_y ha' ha
  · intro x hx
    obtain ⟨c,pc,e⟩ := g.read_sec hx g.ruled.zero hh
    have z : d.read m x 0 = 0 := by simp [Slide.read]
    rw [z, sub_zero, sub_zero] at e
    rw [e]
    simpa using ph.smul pc

variable [ChartTheory]

theorem hol_ker (ha : a ∈ p.rows) (hw : (d.ping m).weight a h ≠ 0) :
    Hol (m.kernel ∘ Function.uncurry (d.read m))
      (p.rows ×ˢ disc (gapCost L m + ζ) h) := by
  obtain ⟨act, exact, ec⟩ := g.support ha hw
  apply (g.law.disk.uniform.hol (d.read m a h)).comp
  · exact (Hol.const _).smul
      (((g.ruled.hol act.zone).mono (prod_mono g.roomier
        (disc_anti (by gcongr; exact le_gapCost ..)))).sub
      ((g.ruled.hol g.ruled.zero).comp (Hol.id.fst.pair (.const 0))
        (fun _ hx => ⟨g.roomier hx.1, mem_disc_self⟩)))
  · rintro ⟨a',k⟩ ⟨ha',hk⟩
    apply mem_disc.mpr
    obtain ⟨c,pc,e⟩ := g.read_sec (g.roomier ha') act.zone ((g.hol ha act exact).1 hk)
    rw [ec] at exact hk
    refine High.sub_trans ?_ (g.read_row ha ha' act.zone exact.price)
    change High b (d.read m a' k - _)
    rw [e]
    exact ((mem_disc.mp hk).smul_price pc).mono (by linarith [g.cost])

omit g [IntegrationTheory] in
theorem hol_flare {X : Type} [Arcs X] {s : Set X} {f : X → K}
    (n : ℕ) (h : Hol f s) (p : MapsTo f s (Icc 0 1)) :
    Hol (flare n ∘ f) s := by
  intro γ a m
  have c := h a m
  apply (flare_uniform n).hol (f (γ 0)) c
  intro t ht
  apply mem_disc.mpr
  refine c.high_sub ?_ ht zero_mem_delta
  intro t ht
  obtain ⟨l,r⟩ := p (m ht)
  apply Price.one.of_abs_le
  simpa [abs_of_nonneg l]

theorem hol_weight_near (ha : a ∈ p.rows) (hw : (d.ping m).weight a h ≠ 0) :
    Hol (Function.uncurry (d.ping m).weight) (p.rows ×ˢ disc (gapCost L m+ζ) h) := by
  let s := p.rows ×ˢ disc (gapCost L m+ζ) h
  obtain ⟨act, exact, -⟩ := g.support ha hw
  obtain ⟨z,l,r,-⟩ := g.hol ha act exact
  have slope : Hol (Function.uncurry d.slope) s :=
    ((g.ruled.hol act.zone).mono (prod_mono g.roomier
      (disc_anti (by gcongr; exact le_gapCost ..)))).fst
  have J : Hol (Function.uncurry d.jac) s := by
    refine (slope.hol_difZ_const (Stool.wide_rows.prod (.disc ..)) (0,1)).congr ?_
    rintro ⟨a,k⟩ -
    apply difZ_congr_line
    filter_upwards with t
    simp
  have root := hol_flare m.root g.root_hol fun _ hx => g.light hx g.ruled.zero
  have child := hol_flare m.child l fun _ hx => g.light hx.1 (z hx.2)
  have gd := hol_flare m.guard r fun _ hx => g.guard hx.1 (z hx.2)
  have cargo : Hol (Function.uncurry (d.cargo m)) s :=
    ((Hol.const _).mul J).smul
      ((root.comp Hol.id.fst (fun _ hx => hx.1)).mul
        ((g.hol_ker ha hw).mul (child.mul gd)))
  exact cargo.congr fun _ hx => (weight (z hx.2)).symm

/-! ### Change of variables along the zone -/

end Run

def old (r : Ruling) (m : DSL.Move) (ℓ : Launch K) (x pad : K) (f : K4 → KC) (y : K) :=
  flare m.root pad *
    (kernel (fun s => r.warp.g (ℓ,s)) m.kernel m.scale x y *
      (r.weight m.side m.child m.guard (ℓ,y) * f (r.chart.pos (r.warp.unbend (ℓ,y)))))

theorem op_old {r : Ruling} (h : Made r) (m : DSL.Move) (ℓ : Launch K) (x : K)
    (light : 0 < r.chart.light (r.warp.unbend (ℓ,x))) (f) :
    m.op r f (r.chart.pos (r.warp.unbend (ℓ,x))) =
      ∫ᶻ y, old r m ℓ x (r.chart.light (r.warp.unbend (ℓ,x))) f y := by
  have bend : r.warp.bend (r.warp.unbend (ℓ,x)) = (ℓ,x) :=
    Prod.ext rfl (h.warp.slope_aff ℓ x)
  rw [h.move_pos light, DSL.Move.onChart, bend, DSL.Move.slope, edge]
  suffices ∀ p (w : K → KC), flare m.root p * (∫ᶻ y, w y) = ∫ᶻ y, flare m.root p * w y from
    this _ _
  intro p w
  have eq (k : K) (x : KC) : (k : KC) * x = k • x := (Algebra.smul_def ..).symm
  simp only [flare, eq, integralZ_smul]

theorem old_lifts [ChartTheory] {r : Ruling} (h : Made r) {m : DSL.Move} {b}
    (hm : m.Legal b) (ℓ : Launch K) (x pad) {f} (hf : Lifts f) :
    Lifts (old r m ℓ x pad f) := by
  have yy : Lifts (fun y : K => (ℓ,y)) := LiftsOn.pair (.const _) .id
  have unbend : Lifts (fun y => r.warp.unbend (ℓ,y)) :=
    LiftsOn.pair (.const _) (yy.post h.aff)
  have w : Lifts (fun y => r.weight m.side m.child m.guard (ℓ,y)) :=
    ((unbend.post h.light).post (flare_uniform _).lifts).mul
      ((yy.post (h.guard m.side)).post (flare_uniform _).lifts)
  have s : Lifts (ChirpPair.sig (fun y => r.warp.g (ℓ,y))) :=
    LiftsOn.pair .id (yy.post h.g)
  have k : Lifts (gap (fun y => r.warp.g (ℓ,y)) m.scale x) :=
    (LiftsOn.const _).smul (s.sub (.const _))
  exact (LiftsOn.const _).mul
    ((k.post hm.disk.uniform.lifts).mul (w.mul ((unbend.post h.pos).post hf)))

theorem Anchor.pull [ChartTheory] {d : Slide} {chart} {m : DSL.Move} {r a ℓ}
    (c : d.Anchor chart m.side r a ℓ) (z : 0 ∈ d.zone) (root : 0 < d.light a 0)
    {h} (hh : h ∈ d.zone) (f) :
    (d.ping m).integrand chart f a h = (d.orient.sign * d.jac a h) •
      old r m ℓ (d.slope a 0) (d.light a 0) f (d.slope a h) := by
  rw [Ping.integrand, weight hh, cargo, smul_mul_assoc, old,
    Ruling.weight, c.light hh]
  by_cases hz : flare m.child (d.light a h) = 0
  · simp only [hz, zero_mul, mul_zero]
  have pos := Visible.pos ⟨_, hz⟩
  rw [c.guard hh pos, c.pos hh pos, kernel, gap,
    ChirpPair.sig, ChirpPair.sig, c.g hh pos, c.g z root,
    mul_assoc (flare m.root _), mul_assoc (m.kernel (d.read m a h))]
  rfl

namespace Run

variable [ArcTheory] [IntegrationTheory] [ChartTheory]
variable {B : Type} {d : Slide} {chart : K4 → K4} {r : B → Ruling} {p : Stool}
  {m : DSL.Move} {b L ζ t : ℝ} {leg} (g : d.Run chart r p m b L ζ t leg)

include g

theorem op (i) {f} (hf : Lifts f) {a} (ha : a ∈ p.rows) :
    m.op (r i) f (chart a) = ∫ᶻ h, (d.ping m).integrand chart f a h := by
  by_cases root : 0 < d.light a 0
  swap
  · rw [dark _ _ (by rwa [g.pad i ha, ← not_lt])]
    have eq : (d.ping m).integrand chart f a = fun _ => 0 := by
      funext h
      have w : (d.ping m).weight a h = 0 :=
        not_ne_iff.mp fun hn => root (g.support ha hn).1.root
      rw [Ping.integrand, w, zero_mul]
    rw [eq, integralZ_zero]
  obtain ⟨ℓ, c⟩ := g.anchor i ha root
  have o := op_old (g.mades i) m ℓ (d.slope a 0) (by rwa [c.light g.ruled.zero]) f
  rw [c.obs, c.light g.ruled.zero] at o
  rw [o]
  symm
  refine substitute g.le ((abs_eq (by norm_num)).mp d.orient.abs_sign)
    ?_ (old_lifts (g.mades i) g.law _ _ _ hf)
    (p := d.slope a) (g.lifts_sig (g.roomier ha)).fst ?_ ?_ ?_ (fun h hh =>
      ⟨_, g.dif (g.roomier ha) hh, c.pull g.ruled.zero root hh f⟩)
  · suffices ∀ m : Ping, LiftsOn (Function.uncurry m.weight) (p.rows ×ˢ univ) →
        LiftsOn (chart ∘ Function.uncurry m.child) (p.rows ×ˢ univ) →
        Lifts (m.integrand chart f a)
      from this _ g.lifts_weight g.pos_lifts
    exact fun _ lw lp => (lw.mul (lp.post hf)).comp
      ((LiftsOn.const a).pair .id) fun _ _ => ⟨ha,trivial⟩
  · intro x hx
    rw [Ping.integrand, mul_ne_zero_iff] at hx
    exact (g.support ha hx.1).1.zone
  · intro x hx
    simp only [old, Ruling.weight, mul_ne_zero_iff] at hx
    exact c.outside (Visible.pos ⟨_, hx.2.2.1.1⟩)
  · obtain ⟨s,hs,e⟩ := g.sec (g.roomier ha) ⟨le_rfl,g.le⟩ ⟨g.le,le_rfl⟩
    rw [e, ← mul_assoc]
    exact mul_nonneg (g.ruled.positive ha hs).le (sub_nonneg.mpr g.le)

theorem spec : (d.ping m).Spec chart p ζ (gapCost L m) leg (rideOp r m) where
  eq i _ _ hf ha := g.op i hf ha
  root_eq := g.axial
  drift_eq := g.kid_eq
  weight_lifts := g.lifts_weight
  child_lifts := g.kid_lifts
  pos_lifts _ := g.pos_lifts
  exact_price ha hw := (g.support ha hw).2.1
  legal ha hw := g.legal ha (g.support ha hw).1
  weight_hol h := by
    by_cases n : (d.ping m).Near p ζ (gapCost L m) h
    · obtain ⟨a,ha,k,hk,hw⟩ := n
      rw [← disc_eq hk]
      exact g.hol_weight_near ha hw
    apply (Hol.const 0).congr
    rintro ⟨a,k⟩ ⟨ha,hk⟩
    exact (not_ne_iff.mp fun hn => n ⟨a,ha,k,hk,hn⟩).symm
  child_hol n := by
    obtain ⟨a,ha,k,hk,hw⟩ := n
    obtain ⟨act, exact, -⟩ := g.support ha hw
    rw [← disc_eq hk]
    exact (g.hol ha act exact).2.2.2

end Run
end Slide

omit [Zoom] in
public theorem load [ArcTheory] [IntegrationTheory] [ChartTheory] : SlideTheory where
  palette := made
  yield gd h mk b c := by
    obtain ⟨t,e⟩ := exists_exact mk.scale.ne'
    have g := Slide.Run.mk gd h mk b c e
    exact ⟨_, g.spec, rfl, fun ha hw => (g.support ha hw).1⟩
  dark := dark

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.Echo.load

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo
