module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.PulseProps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Towards Scri: ray estimates and affine frame change

First half of the cap-interior step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Scri

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-!
# Cap-interior radial trajectories

We work on one cap given the adiabatic strip and matching traces in `Caps.ScriAPI`.
This file sets up the K-rays in that strip; they can be flowed backwards indefinitely,
and enter the middle, expanding part (cf. CLK S8a).
-/

/-- Interior problem data (with expansion parameters chosen). -/
structure Data where
  W : Strip
  J : Cut
  n : ℕ
  a : ℝ
  L : ℝ
  T : ℝ
  X : ℝ → ℝ
  low : ℝ
  high : ℝ
  c : ℝ
  M : ℝ
  hn : 10 ≤ n
  strip : W.Good (n + 40) a (J.s L)
  early : W.Early (J.s L) low high c M
  cut : J.Good W (n + 40) a L
  trace : J.Trace W.p (n + 40) L T X

/-! ## Scalar barriers -/

lemma fence {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hb : 0 ≤ f b)
    (h : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ (f t = 0 → d < 0)) : 0 < f a := by
  choose! d hd hs using h
  by_contra! ha
  have bound : ∀ ⦃t⦄, t ∈ Icc a b → f t ≤ 0 :=
    image_le_of_deriv_right_lt_deriv_boundary' (B := fun _ => 0) (B' := fun _ => 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      ha continuousOn_const (fun _ _ => hasDerivWithinAt_const ..)
      (fun t ht => hs t (Ico_subset_Icc_self ht))
  have he := right_mem_Icc.mpr hab.le
  apply (hs b he (le_antisymm (bound he) hb)).not_ge
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (hd b he)).mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [Icc_mem_nhdsLT hab] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr ((bound ht).trans hb)) (sub_nonpos.mpr ht.2)

lemma cross {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) : f a ≤ f b := by
  choose! d hd hs using h
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hs t (interior_subset ht))
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma cross_nonpos {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ d ≤ 0) : f b ≤ f a := by
  refine neg_le_neg_iff.mp (cross (f := fun t => -f t) hab ?_)
  intro t ht
  obtain ⟨d, hd, hs⟩ := h t ht
  exact ⟨_, hd.neg, neg_nonneg.mpr hs⟩

lemma enter {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in atBot, ∃ d, HasDerivAt f d t ∧ (f t ≤ 0 → d ≤ -c)) :
    ∀ᶠ t in atBot, 0 < f t := by
  obtain ⟨s, h⟩ := eventually_atBot.mp h
  have : ∃ t ≤ s, 0 ≤ f t := by
    by_contra! e
    obtain ⟨t, ts, ht⟩ := ((eventually_le_atBot s).and
      ((tendsto_id.atBot_mul_const hc).eventually
        (eventually_lt_atBot (f s + s * c)))).exists
    have l := cross_nonpos (f := fun t => f t + t * c) ts (by
      intro u hu
      obtain ⟨d, d', dh⟩ := h u hu.2
      exact ⟨_, d'.add ((hasDerivAt_id' _).mul_const c),
        by linarith [dh (e u hu.2).le]⟩)
    change t * c < _ at ht
    linarith [e t ts]
  obtain ⟨t, ht, ht'⟩ := this
  filter_upwards [eventually_lt_atBot t] with a ha
  apply fence ha ht'
  intro u hu
  obtain ⟨d, d', dh⟩ := h u (hu.2.trans ht)
  exact ⟨d, d', fun e => lt_of_le_of_lt (dh e.le) (neg_lt_zero.mpr hc)⟩

namespace Data

variable (p : Data)

abbrev N := p.n + 40
abbrev S := p.J.s p.L

/-- Physical pulse, in ν=0 normalization. -/
def pulse := p.W.p.physical

lemma N0 : p.N ≠ 0 := Nat.succ_ne_zero _

lemma N' : (p.N : ℕ∞ω) ≠ 0 := by exact_mod_cast p.N0

/-- Region of physical regularity and positivity. -/
structure Site (t : ℝ × ℝ) : Prop extends Physical p.pulse p.N t, p.pulse.Positive t

def U := interior {t | p.Site t}

lemma site {z} (hz : z ∈ p.U) : p.Site z := interior_subset hz

lemma mem {z} (hz : p.W.covers p.a z) : z ∈ p.U := by
  rw [U, mem_interior_iff_mem_nhds]
  filter_upwards [p.strip.solves hz] with t ht
  rcases ht with ⟨r, s, w⟩
  exact ⟨⟨r.physical, s.physical (r.toBaseRegular.mono (by omega)),
    w.physical.R_pos.ne'⟩, w.physical⟩

/-- Evolution along K-rays. -/
abbrev K := ode p.U p.pulse.q

lemma good : p.K.Good :=
  ode_good isOpen_interior fun _ hz => OdeAt.of_contDiffAt
    ((p.site hz).cd_q.of_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p.N0))

variable {s t y : ℝ}

lemma cd_K (h : p.K.Lives s y t) :
    ContDiffAt ℝ p.N p.K.flowMap (s, y, t) :=
  p.good.contDiffAt_flowMap h (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p.N0) (by simp)
    fun _ hu => (p.site (p.good.finish (p.good.uIcc_life h hu))).cd_q

lemma edge' (t) : HasDerivAt p.W.edge (deriv p.W.edge t) t :=
  (p.strip.cd_edge.contDiffAt.differentiableAt p.N').hasDerivAt

/-- Lower barrier for a ray from y. -/
def floor (y : ℝ) := min p.W.left y

lemma side (hz : p.W.covers p.a (s, y)) (ha : 0 < p.a) : p.floor y = p.W.left :=
  min_eq_left (hz.2 ha)

/-- In the flat core q points strictly toward the left. -/
lemma core_sign (ha : p.a = 0) (hy : y ≤ p.W.left) : p.pulse.q (s, y) ≤ -1 := by
  change p.W.p.q _ ≤ _
  rw [(p.strip.core ha s y hy).q_eq]
  change - (y ^ 2 + 2 * y) / 2 ≤ _
  rw [p.strip.left_past ha] at hy
  nlinarith

lemma inside_strict (hz : p.W.covers p.a (s, y)) (ht : t < s) (h : p.K.Lives s y t) :
    p.K.flow s y t ∈ Ioo (p.floor y) (p.W.edge t) := by
  have hd := fun u (hu : u ∈ Icc t s) =>
    p.good.hasDerivAt (p.good.uIcc_life h (by rwa [uIcc_of_ge ht.le]))
  constructor
  · exact sub_pos.mp (fence (f := fun u => p.K.flow s y u - p.floor y) ht
      (by rw [Evolution.flow_self]; exact sub_nonneg.mpr (min_le_right ..))
      fun u hu => ⟨_, (hd u hu).sub_const _, fun he => by
        rw [sub_eq_zero.mp he]
        rcases p.cut.nonneg.eq_or_lt with ha | ha
        · exact lt_of_le_of_lt (p.core_sign ha.symm (min_le_left ..)) (by norm_num)
        · rw [p.side hz ha]; exact p.strip.left_sign _⟩)
  · exact sub_pos.mp (fence (f := fun u => p.W.edge u - p.K.flow s y u) ht
      (by rw [Evolution.flow_self]; exact sub_nonneg.mpr hz.1)
      fun u hu => ⟨_, (p.edge' _).sub (hd u hu), fun he => by
        rw [← sub_eq_zero.mp he]; exact sub_neg.mpr (p.strip.edge_sign _)⟩)

lemma inside (hz : p.W.covers p.a (s, y)) (ht : t ≤ s) (h : p.K.Lives s y t) :
    p.K.flow s y t ∈ Icc (p.floor y) (p.W.edge t) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [Evolution.flow_self]; exact ⟨min_le_right .., hz.1⟩
  exact Ioo_subset_Icc_self (p.inside_strict hz ht h)

/-- Every K-ray launched from the strip lives for all earlier times. -/
lemma lives (hz : p.W.covers p.a (s, y)) (ht : t ≤ s) : p.K.Lives s y t := by
  let V := {z : ℝ × ℝ | z.1 ∈ Icc t s ∧ z.2 ∈ Icc (p.floor y) (p.W.edge z.1)}
  have hV : IsCompact V := by
    obtain ⟨B, hB⟩ := p.strip.bounded
    exact ((isCompact_Icc (a := t) (b := s)).prod
      (isCompact_Icc (a := p.floor y) (b := B))).of_isClosed_subset
        ((isClosed_Icc.preimage continuous_fst).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le continuous_snd (p.strip.cd_edge.continuous.comp continuous_fst))))
        fun z h => ⟨h.1, h.2.1, h.2.2.trans (hB _).le⟩
  exact p.good.subset_life_of_isCompact_graph isPreconnected_Icc (right_mem_Icc.mpr ht)
    (p.mem hz) hV
    (fun z h => p.mem ⟨h.2.2, fun ha => (p.side hz ha).ge.trans h.2.1⟩)
    (fun u hu h => ⟨hu, p.inside hz hu.2 h⟩)
    (left_mem_Icc.mpr ht)

lemma stays (hz : p.W.covers p.a (s, y)) (ht : t ≤ s) :
    p.W.covers p.a (t, p.K.flow s y t) :=
  have h := p.inside hz ht (p.lives hz ht)
  ⟨h.2, fun ha => (p.side hz ha).ge.trans h.1⟩

structure Ray (y : ℝ → ℝ) (s : ℝ) : Prop where
  covers : p.W.covers p.a (s, y s)
  dy : HasDerivAt y (p.pulse.q (s, y s)) s

lemma ray (hz : p.W.covers p.a (s, y)) (ht : t ≤ s) : p.Ray (p.K.flow s y) t :=
  ⟨p.stays hz ht, p.good.hasDerivAt (p.lives hz ht)⟩

/-- Middle expanding interval. -/
abbrev mid := Icc p.low p.high

/-- Bounded part of an early slice. -/
abbrev sectionY (s) := Icc p.W.left (p.W.edge s)

abbrev b := p.W.edge p.S

lemma high_lt (hs : s ≤ p.S) : p.high < p.W.edge s := by
  obtain ⟨_, h, e⟩ := p.early.buffer
  exact h.trans_le (e _ hs)

lemma mid_sub (hs : s ≤ p.S) : p.mid ⊆ p.sectionY s :=
  Icc_subset_Icc p.early.left_lt.le (p.high_lt hs).le

lemma left_right : p.W.left < p.b := p.strip.width _

lemma cover (hy : y ∈ p.sectionY s) : p.W.covers p.a (s, y) :=
  ⟨hy.2, fun _ => hy.1⟩

/-- In the past only, one may be left of the bounded segment. -/
lemma past (hy : p.W.covers p.a (s, y)) (hl : y < p.W.left) : p.a = 0 :=
  (p.cut.nonneg.eq_of_not_lt (fun ha => hl.not_ge (hy.2 ha))).symm

lemma enters {y : ℝ → ℝ} (h : ∀ᶠ s in atBot, p.Ray y s) : ∀ᶠ s in atBot, y s ∈ p.mid := by
  have h₁ : ∀ᶠ s in atBot, 0 < y s - p.low := by
    apply enter (lt_min p.early.rate zero_lt_one)
    filter_upwards [h, eventually_le_atBot p.S] with s hy hs
    refine ⟨_, hy.dy.sub_const _, fun hl => ?_⟩
    rcases lt_or_ge (y s) p.W.left with hl' | hl'
    · exact (p.core_sign (p.past hy.covers hl') hl'.le).trans (neg_le_neg (min_le_right ..))
    exact (p.early.low_sign hs ⟨hl', sub_nonpos.mp hl⟩).trans (neg_le_neg (min_le_left ..))
  have h₂ : ∀ᶠ s in atBot, 0 < -(y s - p.high) := by
    apply enter p.early.rate
    filter_upwards [h, eventually_le_atBot p.S] with s hy hs
    exact ⟨_, (hy.dy.sub_const _).neg, fun hl => neg_le_neg
      (p.early.high_sign hs ⟨sub_nonneg.mp (neg_nonpos.mp hl), hy.covers.1⟩)⟩
  filter_upwards [h₁, h₂] with s l r
  exact ⟨(sub_pos.mp l).le, (sub_neg.mp (neg_pos.mp r)).le⟩

/-! ## Divider -/

/-- K-ray chosen for joining to the stationary exterior. -/
def y₀ := p.K.flow p.S p.b

lemma cover_b : p.W.covers p.a (p.S, p.b) := p.cover (right_mem_Icc.mpr p.left_right.le)

lemma ray₀ (hs : s ≤ p.S) : p.Ray p.y₀ s := p.ray p.cover_b hs

lemma y₀_start : p.y₀ p.S = p.b := p.K.flow_self ..

lemma y₀_interior (hs : s < p.S) : p.y₀ s ∈ Ioo p.W.left (p.W.edge s) := by
  have h := p.inside_strict p.cover_b hs (p.lives p.cover_b hs.le)
  rw [floor, min_eq_left p.left_right.le] at h
  exact h

lemma y₀_mem (hs : s ≤ p.S) : p.y₀ s ∈ p.sectionY s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [p.y₀_start]; exact right_mem_Icc.mpr p.left_right.le
  exact Ioo_subset_Icc_self (p.y₀_interior hs)

/-- Early enough that the divider stays in the middle. -/
structure Early (s : ℝ) : Prop where
  le : s ≤ p.S
  mem : p.y₀ s ∈ p.mid

lemma early_ray : ∀ᶠ s in atBot, p.Early s :=
  have h := eventually_le_atBot p.S
  (h.and (p.enters (h.mono fun _ => p.ray₀))).mono fun _ hh => ⟨hh.1, hh.2⟩

lemma y₀_cd (hs : s ≤ p.S) : ContDiffAt ℝ p.N p.y₀ s :=
  (p.cd_K (p.lives p.cover_b hs)).comp (f := fun t => (p.S, p.b, t)) s
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

lemma y₀_germ (hs : s ≤ p.S) :
    ∀ᶠ t in 𝓝 s, HasDerivAt p.y₀ (p.pulse.q (t, p.y₀ t)) t ∧ (t, p.y₀ t) ∈ p.U :=
  have h : ∀ᶠ t in 𝓝 s, p.K.Lives p.S p.b t :=
    (p.good.isOpen_life _ _).mem_nhds (p.lives p.cover_b hs)
  h.mono fun _ ht => ⟨p.good.hasDerivAt ht, p.good.finish ht⟩

/-! ## Gas rays -/

/-- Populated physical momentum `z`. -/
structure Hit (s y z : ℝ) : Prop where
  pos : 0 ≤ z
  ne : p.pulse.gas ((s, y), z ^ 2) ≠ 0

variable {z : ℝ}

lemma hit_raw (h : p.Hit s y z) : p.W.p.gas ((s, y), z ^ 2) ≠ 0 :=
  (right_ne_zero_of_mul (a := exp (-s)) h.ne)

lemma hit_pos (h : p.Hit s y z) (hy : (s, y) ∈ p.U) : 0 < z := by
  obtain ⟨_, sup⟩ := (p.site hy).support
  have hz := (sup.self_of_nhds _ h.ne).1
  exact lt_of_le_of_ne h.pos (by rintro rfl; simp at hz)

lemma hit_of_not_dark (hy : (s, y) ∈ p.U) (h : ¬Dark p.pulse (s, y)) :
    ∃ z, p.Hit s y z := by
  obtain ⟨_, sup⟩ := (p.site hy).support
  obtain ⟨u, hu⟩ := not_forall.mp h
  exact ⟨√u, sqrt_nonneg _, by rwa [sq_sqrt (sup.self_of_nhds _ hu).1.le]⟩

lemma hit_mem (h : p.Hit s y z) (hs : s ≤ p.S) (hy : p.W.covers p.a (s, y)) :
    y ∈ p.mid := by
  refine p.early.gas hs ⟨?_, hy.1⟩ (p.hit_raw h)
  by_contra! e
  exact p.hit_raw h ((p.strip.core (p.past hy e) s y e.le).gas_eq _)

lemma hit_bound (h : p.Hit s y z) (hs : s ≤ p.S) (hy : p.W.covers p.a (s, y)) :
    z ≤ √p.M :=
  le_sqrt_of_sq_le
    ((p.early.bounds hs (p.mid_sub hs (p.hit_mem h hs hy))).2.2.2.2.2.2 _ (p.hit_raw h)).2.le

def velocity (t : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.pulse.q (t.1, t.2.1) + t.2.2 ^ 2 / 2, -p.pulse.k (t.1, t.2.1) * t.2.2)

/-- The ray equations, including radial rays at z=0. -/
structure Travel (y z : ℝ → ℝ) (s : ℝ) : Prop where
  dy : HasDerivAt y (p.pulse.q (s, y s) + z s ^ 2 / 2) s
  dz : HasDerivAt z (-p.pulse.k (s, y s) * z s) s

lemma travel_ray {y : ℝ → ℝ} (h : p.Ray y s) : p.Travel y (fun _ => 0) s :=
  ⟨by simpa using h.dy, by rw [mul_zero]; exact hasDerivAt_const ..⟩

lemma travel_const {y z : ℝ → ℝ} (h : p.Travel y z s) (hy : (s, y s) ∈ p.U) :
    HasDerivAt (fun t => z t ^ 2 * p.pulse.gas ((t, y t), z t ^ 2)) 0 s := by
  have a := p.site hy
  have dz : HasDerivAt (fun t => z t ^ 2) (-2 * p.pulse.k (s, y s) * z s ^ 2) s :=
    (h.dz.pow 2).congr_deriv (by ring)
  have dg := ((a.cd_gas _).differentiableAt p.N').hasFDerivAt.comp_hasDerivAt s
    (f := fun t => ((t, y t), z t ^ 2))
    (((hasDerivAt_id' s).prodMk h.dy).prodMk dz)
  rw [a.transport] at dg
  exact (dz.mul dg).congr_deriv (by simp only [Function.comp_apply]; ring)

lemma hit_along {y z : ℝ → ℝ} (hs : p.Hit s (y s) (z s))
    (h : ∀ t' ∈ uIcc s t, p.Travel y z t' ∧ (t', y t') ∈ p.U) : p.Hit t (y t) (z t) := by
  have zs := p.hit_pos hs (h _ left_mem_uIcc).2
  have ne (t') (ht : t' ∈ uIcc s t) : z t' ^ 2 * p.pulse.gas ((t', y t'), z t' ^ 2) ≠ 0 := by
    rw [same_of_deriv_zero (f := fun t => z t ^ 2 * p.pulse.gas ((t, y t), z t ^ 2)) (a := s)
      (fun u hu => (h u (uIcc_subset_uIcc_left ht hu)).elim (p.travel_const))]
    exact mul_ne_zero (pow_ne_zero _ zs.ne') hs.ne
  refine ⟨?_, right_ne_zero_of_mul (ne t right_mem_uIcc)⟩
  by_contra! e
  obtain ⟨u, hu, he⟩ := intermediate_value_uIcc
    (fun u hu => (h u hu).1.dz.continuousAt.continuousWithinAt) (show 0 ∈ uIcc _ _ from
      mem_uIcc.mpr (Or.inr ⟨e.le, zs.le⟩))
  exact ne u hu (by rw [he]; simp)

lemma mid_open (hs : s ≤ p.S) (hy : y ∈ p.mid) : y ∈ Ioo p.W.left (p.W.edge s) :=
  ⟨p.early.left_lt.trans_le hy.1, hy.2.trans_lt (p.high_lt hs)⟩

/-- Trace a populated momentum to the reference section. -/
lemma hit_track (hs : s ≤ p.S) (hy : p.W.covers p.a (s, y)) (hit : p.Hit s y z) :
    ∃ Y Z : ℝ → ℝ, Y s = y ∧ Z s = z ∧ ∀ t ∈ Icc s p.S,
      p.Travel Y Z t ∧ Y t ∈ p.mid ∧ p.Hit t (Y t) (Z t) := by
  let D := {v : ℝ × ℝ × ℝ | (v.1, v.2.1) ∈ p.U ∧ v.2.1 ∈ Ioo p.W.left (p.W.edge v.1)}
  let e := ode D p.velocity
  have he : e.Good := by
    apply ode_good
    · exact (isOpen_interior.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
        ((isOpen_lt continuous_const continuous_snd.fst).inter
          (isOpen_lt continuous_snd.fst (p.strip.cd_edge.continuous.comp continuous_fst)))
    intro v hv
    apply OdeAt.of_contDiffAt
    refine ContDiffAt.of_le (n := p.N) ?_ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr p.N0)
    have h := p.site hv.1
    have h₁ := h.cd_q
    have h₂ := h.cd_k
    unfold velocity
    fun_prop
  let Y t := (e.flow s (y, z) t).1
  let Z t := (e.flow s (y, z) t).2
  have ey : Y s = y := by simp [Y, Evolution.flow_self]
  have ez : Z s = z := by simp [Z, Evolution.flow_self]
  have travel (t) (ht : e.Lives s (y, z) t) : p.Travel Y Z t :=
    ⟨(he.hasDerivAt ht).fst, (he.hasDerivAt ht).snd⟩
  have stay (t) (ht : e.Lives s (y, z) t) (h : t ≤ p.S) :
      Y t ∈ p.mid ∧ p.Hit t (Y t) (Z t) := by
    have k : p.Hit t (Y t) (Z t) :=
      p.hit_along (s := s) (by rwa [ey, ez]) fun u hu =>
        have l := he.uIcc_life ht hu
        ⟨travel u l, (he.finish l).1⟩
    exact ⟨p.hit_mem k h (p.cover (Ioo_subset_Icc_self (he.finish ht).2)), k⟩
  refine ⟨Y, Z, ey, ez, fun t ht => ?_⟩
  have alive : Icc s p.S ⊆ e.life s (y, z) := by
    refine he.subset_life_of_isCompact_graph
      (K := Icc s p.S ×ˢ p.mid ×ˢ Icc 0 (√p.M)) isPreconnected_Icc
      (left_mem_Icc.mpr hs) ⟨p.mem hy, p.mid_open hs (p.hit_mem hit hs hy)⟩
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) ?_ ?_
    · exact fun _ h => ⟨p.mem (p.cover (p.mid_sub h.1.2 h.2.1)), p.mid_open h.1.2 h.2.1⟩
    · intro u hu l
      obtain ⟨m, k⟩ := stay u l hu.2
      exact ⟨hu, m, k.pos, p.hit_bound k hu.2 (p.cover (p.mid_sub hu.2 m))⟩
  exact ⟨travel t (alive ht), stay t (alive ht) ht.2⟩

lemma cover_between {r v : ℝ} (h : p.W.covers p.a (s, y)) (k : p.W.covers p.a (s, v))
    (hr : r ∈ Icc y v) : p.W.covers p.a (s, r) :=
  ⟨hr.2.trans k.1, fun ha => (h.2 ha).trans hr.1⟩

lemma mean {f f' : ℝ → ℝ} (h : s ≤ t)
    (hd : ∀ v ∈ Icc s t, HasDerivAt f (f' v) v) :
    ∃ v ∈ Icc s t, f t - f s = f' v * (t - s) := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨_, left_mem_Icc.mpr le_rfl, by simp⟩
  obtain ⟨v, hv, e⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  exact ⟨v, Ioo_subset_Icc_self hv, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp e).symm⟩

lemma q_mean {v : ℝ} (h : p.W.covers p.a (s, y)) (k : p.W.covers p.a (s, v)) (l : y ≤ v) :
    ∃ u ∈ Icc y v, p.pulse.q (s, v) - p.pulse.q (s, y) = -p.pulse.k (s, u) * (v - y) :=
  mean (f := fun u => p.pulse.q (s, u)) (f' := fun u => -p.pulse.k (s, u)) l fun _ hu =>
    have a := p.site (p.mem (p.cover_between h k hu))
    (hasDerivAt_dv (a.cd_q.differentiableAt p.N')).congr_deriv a.dy_q

/-- A coarse gap on finite intervals. -/
def gap (s : ℝ) := exp ((p.M + 1) * (s - p.S)) * (p.b - p.high)

lemma gap_pos (s) : 0 < p.gap s := mul_pos (exp_pos _) (sub_pos.mpr (p.high_lt le_rfl))

lemma gap_deriv (s) : HasDerivAt p.gap (p.gap s * (p.M + 1)) s :=
  ((((hasDerivAt_id' s).sub_const _).const_mul (p.M + 1)).exp.mul_const (p.b - p.high)).congr_deriv
    (by unfold gap; ring)

lemma hit_gap (hs : s ≤ p.S) (hy : p.W.covers p.a (s, y)) (hit : p.Hit s y z) :
    p.gap s ≤ p.y₀ s - y := by
  obtain ⟨Y, Z, rfl, rfl, h⟩ := p.hit_track hs hy hit
  have start : 0 ≤ p.y₀ p.S - Y p.S - p.gap p.S := by
    have := (h _ (right_mem_Icc.mpr hs)).2.1.2
    rw [p.y₀_start, gap]
    simp [this]
  apply sub_nonneg.mp
  rcases hs.eq_or_lt with rfl | hs
  · exact start
  refine (fence (f := fun t => p.y₀ t - Y t - p.gap t) hs start ?_).le
  intro t ht
  obtain ⟨d, m, _⟩ := h t ht
  refine ⟨_, ((p.ray₀ ht.2).dy.sub d.dy).sub (p.gap_deriv _), fun he => ?_⟩
  have y := p.mid_sub ht.2 m
  have y₀ := p.y₀_mem ht.2
  rw [sub_eq_zero] at he
  obtain ⟨u, hu, e⟩ := p.q_mean (p.cover y) (p.cover y₀)
    (sub_nonneg.mp ((p.gap_pos _).le.trans he.ge))
  rw [he] at e
  have bound : -p.pulse.k (t, u) ≤ p.M :=
    (neg_le_abs _).trans (p.early.bounds ht.2 ⟨y.1.trans hu.1, hu.2.trans y₀.2⟩).2.1
  linarith [sq_nonneg (Z t), mul_le_mul_of_nonneg_right bound (p.gap_pos t).le, p.gap_pos t]

lemma divider_dark (hs : s ≤ p.S) :
    ∀ᶠ t in 𝓝 (s, p.y₀ s), Dark p.pulse t := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [p.y₀_start]
    exact p.early.endpoint.mono fun _ h u => by
      simp [pulse, Pulse.physical, h]
  have y₀ := p.y₀_interior hs
  have c₁ : ContinuousAt (fun v : ℝ × ℝ => p.y₀ v.1 - v.2) (s, p.y₀ s) :=
    ((p.y₀_cd hs.le).continuousAt.comp (x := (s, p.y₀ s)) (f := Prod.fst) continuousAt_fst).sub
      continuousAt_snd
  have c₂ : ContinuousAt (fun v : ℝ × ℝ => p.gap v.1) (s, p.y₀ s) :=
    (p.gap_deriv s).continuousAt.comp (x := (s, p.y₀ s)) (f := Prod.fst) continuousAt_fst
  filter_upwards [c₁.eventually_lt c₂ (by simpa using p.gap_pos s),
    continuousAt_fst.eventually (gt_mem_nhds hs),
    continuousAt_snd.eventually (lt_mem_nhds y₀.1),
    continuousAt_snd.eventually_lt
      (p.strip.cd_edge.continuous.comp continuous_fst).continuousAt y₀.2] with ⟨t, y⟩ e ht yl yu
  change t < p.S at ht
  have c := p.cover (s := t) (y := y) ⟨yl.le, yu.le⟩
  by_contra h
  obtain ⟨z, hz⟩ := p.hit_of_not_dark (p.mem c) h
  exact e.not_ge (p.hit_gap ht.le c hz)

/-! ## Affine parameter on the divider -/

def pt (s : ℝ) := (s, p.y₀ s)

lemma pt_U (hs : s ≤ p.S) : p.pt s ∈ p.U := p.mem (p.ray₀ hs).covers

lemma pt_cd (hs : s ≤ p.S) : ContDiffAt ℝ p.N p.pt s :=
  contDiffAt_id.prodMk (p.y₀_cd hs)

/-- Affine parameter chosen to equal reciprocal physical radius on this ray. -/
def x := p.pulse.R ∘ p.pt

/-- Its rate of change. -/
def w (s) := p.pulse.P (p.pt s) * p.x s

def mass := schwarzMass p.pulse (p.pt p.S)

lemma mass_constant (hs : s ≤ p.S) : schwarzMass p.pulse (p.pt s) = p.mass := by
  refine same_of_deriv_zero (a := p.S) (b := s) (f := schwarzMass p.pulse ∘ p.pt) ?_
  rw [uIcc_of_ge hs]
  intro t ht
  have a := (p.site (p.pt_U ht.2)).toPhysical
  exact ((a.cd_mass.differentiableAt p.N').hasFDerivAt.comp_hasDerivAt t
    ((p.pt_cd ht.2).differentiableAt p.N').hasDerivAt).congr_deriv (by
      rw [a.dm_zero p.N0 (p.divider_dark ht.2).self_of_nhds]; rfl)

lemma x_cd (hs : s ≤ p.S) : ContDiffAt ℝ p.N p.x s :=
  (p.site (p.pt_U hs)).cd_R.comp _ (p.pt_cd hs)

lemma x_pos (hs : s ≤ p.S) : 0 < p.x s := (p.site (p.pt_U hs)).R_pos

lemma w_pos (hs : s ≤ p.S) : 0 < p.w s :=
  mul_pos (p.site (p.pt_U hs)).P_pos (p.x_pos hs)

lemma w_cd (hs : s ≤ p.S) : ContDiffAt ℝ p.N p.w s :=
  ((p.site (p.pt_U hs)).cd_P.comp _ (p.pt_cd hs)).mul (p.x_cd hs)

lemma x'_germ (hs : s ≤ p.S) : ∀ᶠ t in 𝓝 s, HasDerivAt p.x (p.w t) t := by
  filter_upwards [p.y₀_germ hs] with t ht
  have a : p.Site (p.pt t) := p.site ht.2
  have hd : HasDerivAt p.pt (1, p.pulse.q (p.pt t)) t :=
    (hasDerivAt_id' t).prodMk ht.1
  exact ((a.cd_R.differentiableAt p.N').hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
    (a.K_R.trans (by rw [sub_zero]; rfl))

lemma x' (hs : s ≤ p.S) : HasDerivAt p.x (p.w s) s :=
  (p.x'_germ hs).self_of_nhds

lemma w' (hs : s ≤ p.S) : HasDerivAt p.w (-p.pulse.k (p.pt s) * p.w s) s := by
  have a := p.site (p.pt_U hs)
  have dark : Dark p.pulse (p.pt s) := (p.divider_dark hs).self_of_nhds
  have hd : HasDerivAt p.pt (1, p.pulse.q (p.pt s)) s :=
    (hasDerivAt_id' s).prodMk (p.ray₀ hs).dy
  have h := ((a.cd_P.differentiableAt p.N').hasFDerivAt.comp_hasDerivAt s hd).congr_deriv a.K_P
  exact (h.mul (p.x' hs)).congr_deriv (by rw [dark.U, Function.comp_apply, w]; ring)

lemma anchor (hs : s ≤ p.S) :
    p.w s * p.pulse.l (p.pt s) = (1 - 2 * p.mass * p.x s) * p.x s / 2 := by
  have h := (p.site (p.pt_U hs)).toPhysical.mass_eq
  rw [Pulse.A, p.mass_constant hs] at h
  change _ = 1 - 2 * p.mass * p.x s at h
  rw [w, ← h]
  ring

lemma x_zero : Tendsto p.x atBot (𝓝 0) := by
  have h := tendsto_exp_atBot.mul_const p.M
  rw [zero_mul] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact (eventually_le_atBot _).mono fun _ hs => (p.x_pos hs).le
  · exact (eventually_le_atBot _).mono fun s hs => mul_le_mul_of_nonneg_left
      (p.early.bounds hs (p.y₀_mem hs)).2.2.2.1.2 (exp_pos s).le

lemma w_zero : Tendsto p.w atBot (𝓝 0) := by
  have h := p.x_zero.const_mul p.M
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact (eventually_le_atBot _).mono fun _ hs => (p.w_pos hs).le
  · exact (eventually_le_atBot _).mono fun _ hs => mul_le_mul_of_nonneg_right
      (p.early.bounds hs (p.y₀_mem hs)).2.2.2.2.2.1.2 (p.x_pos hs).le

end Data
/-!
# Backward contraction and the affine scale

Compare CLK S8c, bounds in the new variables. Follow a radial ray or a populated
ray to the left of the divider. Write `r` for separation in y; `w` for affine rate.
We use the same characteristic equations as in S8c; for convenience implement the
integrable-error estimates by monotone quantities.

* In the expanding strip, (V=r+D z) satisfies (V'≥c V/2) and
  (V' + k₀ V ≥ -C V²). Hence (V exp(B V) / w) is nondecreasing.
* Also (r'+k₀r ≤ C r²), hence (r/(1+B r)/w) is nonincreasing;
  this only needs the divider to be in the expanding strip.

Thus gas has uniformly bounded affine coordinates and a uniform vacuum gap;
each K-ray has bounded affine coordinate; and sufficiently far-left K-rays
stay far to the left. We also set up the change of parameter based on the trace.
-/

namespace Data
open scoped RealArith
variable (p : Data) {s t y : ℝ}

def lip := p.M + 1

def B := 2 * p.lip / p.c

def D := 1 + √p.M / p.c

lemma lip_big : 1 ≤ p.lip := by unfold lip; rarith [p.early.big]

lemma lip_pos : 0 < p.lip := zero_lt_one.trans_le p.lip_big

lemma B_pos : 0 < p.B := div_pos (by rarith [p.lip_pos]) p.early.rate

lemma Bc : p.B * p.c = 2 * p.lip := div_mul_cancel₀ _ p.early.rate.ne'

lemma D_big : 1 ≤ p.D := le_add_of_nonneg_right (div_nonneg (sqrt_nonneg _) p.early.rate.le)

lemma D_pos : 0 < p.D := zero_lt_one.trans_le p.D_big

lemma Dc : √p.M ≤ p.D * p.c := by
  rw [D, add_mul, div_mul_cancel₀ _ p.early.rate.ne']
  rarith [p.early.rate]

lemma dy_k_bound (hs : s ≤ p.S) (hy : p.W.covers p.a (s, y)) :
    |Pulse.dy p.pulse.k (s, y)| ≤ p.lip := by
  rcases le_or_gt p.W.left y with h | h
  · exact (p.early.bounds hs ⟨h, hy.1⟩).2.2.1.trans (by unfold lip; rarith)
  have hk : HasDerivAt (fun t => p.pulse.k (s, t)) 1 y :=
    ((hasDerivAt_id' y).add_const 1).congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds h] with t ht
      exact (p.strip.core (p.past hy h) s t ht.le).k_eq)
  have a := p.site (p.mem hy)
  have e : Pulse.dy p.pulse.k (s, y) = 1 :=
    (hasDerivAt_dv (a.cd_k.differentiableAt p.N')).unique hk
  rw [e, abs_one]
  exact p.lip_big

def k₀ (s : ℝ) := p.pulse.k (p.pt s)

def r (s y : ℝ) := p.y₀ s - y

lemma k_bound (hs : s ≤ p.S) (hy : p.W.covers p.a (s, y)) (h : 0 ≤ p.r s y) :
    |p.k₀ s - p.pulse.k (s, y)| ≤ p.lip * p.r s y := by
  have c := fun v hu => p.cover_between hy (p.ray₀ hs).covers (r := v) hu
  obtain ⟨u, hu, e⟩ := mean (f := fun u => p.pulse.k (s, u))
    (f' := fun u => Pulse.dy p.pulse.k (s, u)) (sub_nonneg.mp h) (fun v hv =>
      hasDerivAt_dv ((p.site (p.mem (c v hv))).cd_k.differentiableAt p.N'))
  change p.k₀ s - _ = _ * p.r s y at e
  rw [e, abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_right (p.dy_k_bound hs (c u hu)) h

lemma expansion (hs : s ≤ p.S) (hy : y ∈ p.mid) : p.c ≤ -p.pulse.k (s, y) :=
  (neg_neg p.c).ge.trans (neg_le_neg (p.early.expansion hs hy))

lemma k₀_bound (hs : p.Early s) : p.c ≤ -p.k₀ s := p.expansion hs.le hs.mem

/-- Separation derivative. -/
lemma r' {Y Z : ℝ → ℝ} (hs : p.Early s) (ht : p.Travel Y Z s)
    (hy : p.W.covers p.a (s, Y s)) (h : 0 ≤ p.r s (Y s)) :
    ∃ k, HasDerivAt (fun s => p.r s (Y s)) (-k * p.r s (Y s) - Z s ^ 2 / 2) s ∧
      |p.k₀ s - k| ≤ p.lip * p.r s (Y s) ∧ (Y s ∈ p.mid → p.c ≤ -k) := by
  have h₀ := p.ray₀ hs.le
  obtain ⟨u, hu, e⟩ := p.q_mean hy h₀.covers (sub_nonneg.mp h)
  refine ⟨p.pulse.k (s, u),
    (h₀.dy.sub ht.dy).congr_deriv (by rw [← sub_sub, e]; rfl),
    ?_, fun hy => p.expansion hs.le ⟨hy.1.trans hu.1, hu.2.trans hs.mem.2⟩⟩
  exact (p.k_bound hs.le (p.cover_between hy h₀.covers hu) (sub_nonneg.mpr hu.2)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hu.1 _) p.lip_pos.le)

/-! ## Lower estimate -/

def lower (s y : ℝ) := p.r s y / ((1 + p.B * p.r s y) * p.w s)

lemma lower' {Y Z : ℝ → ℝ} (hs : p.Early s) (ht : p.Travel Y Z s)
    (hy : p.W.covers p.a (s, Y s)) (h : 0 ≤ p.r s (Y s)) :
    ∃ d, HasDerivAt (fun s => p.lower s (Y s)) d s ∧ d ≤ 0 := by
  obtain ⟨k, dr, hk, _⟩ := p.r' hs ht hy h
  have hw : HasDerivAt p.w (-p.k₀ s * p.w s) s := p.w' hs.le
  have w := p.w_pos hs.le
  refine ⟨_, dr.div (((dr.const_mul p.B).const_add 1).mul hw)
    (mul_pos (by have := p.B_pos; positivity) w).ne', ?_⟩
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have b : p.lip ≤ p.B * -p.k₀ s := by
    rarith [p.Bc, p.B_pos * p.k₀_bound hs, p.lip_pos]
  rarith [(abs_le.mp hk).2 * h * w, b * h * h * w, sq_nonneg (Z s) * w]

lemma lower_le (hs : s ≤ p.S) (h : 0 ≤ p.r s y) : p.lower s y ≤ p.r s y / p.w s :=
  div_le_div_of_nonneg_left h (p.w_pos hs) (by rarith [p.B_pos * h * p.w_pos hs])

lemma le_lower {c : ℝ} (hs : s ≤ p.S) (h : c ≤ p.r s y) (hc : 0 ≤ c) :
    c / ((1 + p.B * c) * p.w s) ≤ p.lower s y := by
  have := p.B_pos
  have w := p.w_pos hs
  have := hc.trans h
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rarith [h * w])

/-! ## Upper estimate -/

def V (s y z : ℝ) := p.r s y + p.D * z

def upper (s y z : ℝ) := p.V s y z * exp (p.B * p.V s y z) / p.w s

lemma V_nonneg {z : ℝ} (h : 0 ≤ p.r s y) (hz : 0 ≤ z) : 0 ≤ p.V s y z :=
  add_nonneg h (mul_nonneg p.D_pos.le hz)

lemma V' {Y Z : ℝ → ℝ} (hs : p.Early s) (ht : p.Travel Y Z s)
    (hy : Y s ∈ p.mid) (h : 0 ≤ p.r s (Y s)) (hz : Z s ∈ Icc 0 (√p.M)) :
    ∃ d, HasDerivAt (fun s => p.V s (Y s) (Z s)) d s ∧
      p.c * p.V s (Y s) (Z s) / 2 ≤ d ∧
      -p.lip * p.V s (Y s) (Z s) ^ 2 ≤ d + p.k₀ s * p.V s (Y s) (Z s) := by
  have c := p.cover (p.mid_sub hs.le hy)
  obtain ⟨k, dr, hk, b⟩ := p.r' hs ht c h
  refine ⟨_, dr.add (ht.dz.const_mul p.D), ?_, ?_⟩
  · unfold V
    rarith [b hy * h, p.early.rate * h, p.expansion hs.le hy * p.D_pos * hz.1,
      hz.2.trans p.Dc * hz.1]
  · have hD : 1 ≤ p.lip * p.D * p.D :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le p.lip_big p.D_big) p.D_big
    unfold V
    rarith [(abs_le.mp hk).1 * h, (abs_le.mp (p.k_bound hs.le c h)).1 * p.D_pos * hz.1,
      p.lip_pos * p.D_pos * h * hz.1, hD * sq_nonneg (Z s), sq_nonneg (Z s)]

lemma upper' {Y Z : ℝ → ℝ} (hs : p.Early s) (ht : p.Travel Y Z s)
    (hy : Y s ∈ p.mid) (h : 0 ≤ p.r s (Y s)) (hz : Z s ∈ Icc 0 (√p.M)) :
    ∃ d, HasDerivAt (fun s => p.upper s (Y s) (Z s)) d s ∧ 0 ≤ d := by
  obtain ⟨d, hd, e, f⟩ := p.V' hs ht hy h hz
  let v := p.V s (Y s) (Z s)
  have g : 0 ≤ d + p.B * v * d + p.k₀ s * v := by
    unfold v
    rarith [f, p.B_pos * p.V_nonneg h hz.1 * e, p.Bc * ((p.V s (Y s) (Z s)) ^ 2)]
  have hw : HasDerivAt p.w (-p.k₀ s * p.w s) s := p.w' hs.le
  have w := p.w_pos hs.le
  refine ⟨_, (hd.mul (hd.const_mul p.B).exp).div hw w.ne', div_nonneg ?_ (sq_nonneg _)⟩
  dsimp [v] at g
  rw [Pi.mul_apply]
  rarith [g * w * exp_pos (p.B * p.V s (Y s) (Z s))]

lemma le_upper {z : ℝ} (hs : s ≤ p.S) (h : 0 ≤ p.r s y) (hz : 0 ≤ z) :
    (p.r s y + z) / p.w s ≤ p.upper s y z := by
  have hv := p.V_nonneg h hz
  exact div_le_div_of_nonneg_right
    (le_trans (b := p.V s y z) (by unfold V; rarith [p.D_big * hz])
      (le_mul_of_one_le_right hv (one_le_exp (mul_nonneg p.B_pos.le hv))))
    (p.w_pos hs).le

/-! ## Bounds in affine coordinates -/

def eta (s y : ℝ) := (y - p.y₀ s) / p.w s

lemma eta_eq (s y) : p.eta s y = -(p.r s y / p.w s) := by unfold eta r; ring

structure Window (δ C : ℝ) : Prop where
  pos : 0 < δ
  width : δ < C
  holds : ∀ᶠ s in atBot, ∀ y z, p.W.covers p.a (s, y) → p.Hit s y z →
    p.eta s y ∈ Icc (-C) (-δ) ∧ z / p.w s ≤ C

/-- Gas support stays compact in affine coordinates, with gap from the divider. -/
lemma window : ∃ δ C, p.Window δ C := by
  obtain ⟨t, ht⟩ := eventually_atBot.mp p.early_ray
  have ht' := (ht t le_rfl).le
  let δ := p.gap t / ((1 + p.B * p.gap t) * p.w t)
  have hδ : 0 < δ := by
    have := p.w_pos ht'
    have := p.B_pos
    have := p.gap_pos t
    unfold δ; positivity
  let F (u : ℝ × ℝ) := p.upper t u.1 u.2
  have c : Continuous F := by
    unfold F upper V r
    exact Continuous.div_const (by fun_prop) _
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := p.low) (b := p.high)).prod
    (isCompact_Icc (a := 0) (b := √p.M))).bddAbove_image c.continuousOn
  obtain ⟨C, hC⟩ := exists_gt (max M δ)
  obtain ⟨hCM, hCδ⟩ := max_lt_iff.mp hC
  refine ⟨δ, C, hδ, hCδ, ?_⟩
  filter_upwards [eventually_le_atBot t] with s hs y z hy hz
  have hs' := (ht s hs).le
  obtain ⟨Y, Z, rfl, rfl, h⟩ := p.hit_track hs' hy hz
  have h' : ∀ u ∈ Icc s t, p.Travel Y Z u ∧ p.W.covers p.a (u, Y u) ∧
      Y u ∈ p.mid ∧ p.gap u ≤ p.r u (Y u) ∧ 0 ≤ p.r u (Y u) ∧
      Z u ∈ Icc 0 (√p.M) := by
    intro u hu
    have hu' := (ht u hu.2).le
    obtain ⟨d, m, k⟩ := h u ⟨hu.1, hu'⟩
    have c := p.cover (p.mid_sub hu' m)
    have g := p.hit_gap hu' c k
    exact ⟨d, c, m, g, (p.gap_pos u).le.trans g, k.pos, p.hit_bound k hu' c⟩
  have r₀ := (h' s (left_mem_Icc.mpr hs)).2.2.2.2.1
  obtain ⟨_, _, m, g, _, b⟩ := h' t (right_mem_Icc.mpr hs)
  have l : δ ≤ p.r s (Y s) / p.w s := calc
    _ ≤ p.lower t (Y t) := p.le_lower ht' g (p.gap_pos t).le
    _ ≤ p.lower s (Y s) := cross_nonpos hs (by
      intro u hu
      obtain ⟨d, c, _, _, r, _⟩ := h' u hu
      exact p.lower' (ht u hu.2) d c r)
    _ ≤ _ := p.lower_le hs' r₀
  have u : (p.r s (Y s) + Z s) / p.w s ≤ C := calc
    _ ≤ p.upper s (Y s) (Z s) := p.le_upper hs' r₀ hz.pos
    _ ≤ p.upper t (Y t) (Z t) := cross hs (by
      intro u hu
      obtain ⟨d, _, m, _, r, b⟩ := h' u hu
      exact p.upper' (ht u hu.2) d m r b)
    _ ≤ M := hM ⟨(Y t, Z t), ⟨m, b⟩, rfl⟩
    _ ≤ C := hCM.le
  rw [p.eta_eq]
  rw [add_div] at u
  exact ⟨⟨neg_le_neg (by linarith [div_nonneg hz.pos (p.w_pos hs').le]), neg_le_neg l⟩,
    by linarith⟩

/-- Each K-ray on the left stays bounded in affine coordinates. -/
lemma ray_bound {Y : ℝ → ℝ} (h : ∀ᶠ s in atBot, p.Ray Y s ∧ Y s ≤ p.y₀ s) :
    ∃ B : ℝ, ∀ᶠ s in atBot, -B ≤ p.eta s (Y s) := by
  obtain ⟨t, ht⟩ := eventually_atBot.mp (p.early_ray.and
    (h.and (p.enters (h.mono fun _ hu => hu.1))))
  refine ⟨p.upper t (Y t) 0, ?_⟩
  filter_upwards [eventually_le_atBot t] with s hs
  rw [p.eta_eq, neg_le_neg_iff]
  calc
    _ ≤ p.upper s (Y s) 0 := by
      simpa using p.le_upper (ht s hs).1.le (sub_nonneg.mpr (ht s hs).2.1.2)
        (le_refl (0 : ℝ))
    _ ≤ _ := cross (f := fun s => p.upper s (Y s) 0) hs (by
      intro u hu
      obtain ⟨e, ⟨r, l⟩, m⟩ := ht u hu.2
      exact p.upper' e (p.travel_ray r) m (sub_nonneg.mpr l) ⟨le_rfl, sqrt_nonneg _⟩)

/-- A ray starting far to the left at a sufficiently early time stays far left
in the affine coordinate through any earlier time. -/
lemma ray_far (A : ℝ) :
    ∀ᶠ t in atBot, ∀ (Y : ℝ → ℝ) (s : ℝ), s ≤ t →
      (∀ u ∈ Icc s t, p.Ray Y u ∧ Y u ≤ p.y₀ u) →
      1 ≤ p.r t (Y t) → p.eta s (Y s) < -A := by
  obtain ⟨v, hv⟩ := eventually_atBot.mp p.early_ray
  have sm : ∀ᶠ t in atBot, A * ((1 + p.B * 1) * p.w t) < 1 :=
    ((p.w_zero.const_mul _).const_mul _).eventually (gt_mem_nhds (by simp))
  filter_upwards [eventually_le_atBot v, sm] with t ht hA Y s hs h r
  rw [p.eta_eq, neg_lt_neg_iff]
  calc
    A < 1 / ((1 + p.B * 1) * p.w t) := (lt_div_iff₀ (by
        have := p.B_pos
        have := p.w_pos (hv t ht).le
        positivity)).mpr hA
    _ ≤ p.lower t (Y t) := p.le_lower (hv t ht).le r zero_le_one
    _ ≤ p.lower s (Y s) := cross_nonpos hs (by
      intro u hu
      obtain ⟨d, l⟩ := h u hu
      exact p.lower' (hv u (hu.2.trans ht)) (p.travel_ray d)
        d.covers (sub_nonneg.mpr l))
    _ ≤ _ := p.lower_le (hv s (hs.trans ht)).le
      (sub_nonneg.mpr (h s (left_mem_Icc.mpr hs)).2)

end Data

/-! ## Parameter based on the trace -/

/-- A smooth decreasing coordinate germ. -/
structure Down (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop where
  cd : ContDiffAt ℝ n f x
  neg : deriv f x < 0

namespace Down
variable {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}

lemma cont (h : Down n f x) : ContinuousAt f x := h.cd.continuousAt

lemma derivAt (h : Down n f x) : HasDerivAt f (deriv f x) x :=
  (differentiableAt_of_deriv_ne_zero h.neg.ne).hasDerivAt

lemma eventually (h : Down n f x) (hn : n ≠ 0) : ∀ᶠ y in 𝓝 x, Down n f y := by
  have c : ContinuousAt (deriv f) x :=
    (h.cd.continuousAt_fderiv (by exact_mod_cast hn)).clm_apply continuousAt_const
  filter_upwards [h.cd.eventually (by simp), c.eventually (gt_mem_nhds h.neg)]
    with y hy hy' using ⟨hy, hy'⟩

lemma congr (h : Down n f x) (e : g =ᶠ[𝓝 x] f) : Down n g x :=
  ⟨h.cd.congr_of_eventuallyEq e, e.deriv_eq.trans_lt h.neg⟩

lemma anti {I : Set ℝ} (hI : Convex ℝ I) (h : ∀ x ∈ I, Down n f x) : StrictAntiOn f I :=
  strictAntiOn_of_deriv_neg hI (fun x hx => (h x hx).cont.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).neg)

lemma local_anti (h : Down n f x) (hn : n ≠ 0) :
    ∃ I ∈ 𝓝 x, StrictAntiOn f I := by
  obtain ⟨a, b, hx, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.eventually hn)
  exact ⟨_, isOpen_Ioo.mem_nhds hx, anti (convex_Ioo a b) (fun _ hy => hab hy)⟩

end Down

namespace Data
variable (p : Data) {u v s t : ℝ}

lemma Nfin : (p.N : ℕ∞ω) ≠ ∞ := by generalize p.N = n; simp

lemma L_pos : 0 < p.L := lt_of_le_of_lt p.cut.nonneg p.cut.gap

lemma L_mem : p.L ∈ Icc p.a p.L := right_mem_Icc.mpr p.cut.gap.le

lemma endpoint : p.J.coords p.L = p.pt p.S := by
  ext
  · rfl
  · exact p.cut.edge.trans p.y₀_start.symm

lemma down_cut (hv : v ∈ Icc p.a p.L) : Down p.N p.J.s v :=
  ⟨p.cut.cd_s hv, p.cut.neg hv⟩

lemma down_X (hv : v ∈ Icc p.L p.T) : Down p.N p.X v :=
  ⟨p.trace.cd hv, p.trace.neg hv⟩

lemma anti_X : StrictAntiOn p.X (Icc p.L p.T) :=
  Down.anti (convex_Icc ..) (fun _ => p.down_X)

lemma X_pos (hv : v ∈ Ico p.L p.T) : 0 < p.X v :=
  p.trace.at_T ▸ p.anti_X (Ico_subset_Icc_self hv) ⟨p.trace.gap.le, le_rfl⟩ hv.2

lemma trace_L : p.X p.L = p.x p.S := by rw [p.trace.at_L, p.endpoint]; rfl

lemma lapse_dv {t : ℝ × ℝ} (ht : t ∈ p.U) (d : Dark p.pulse t) :
    DifferentiableAt ℝ (fun v => p.pulse.l v * p.pulse.R v) t ∧
      dv (fun v => p.pulse.l v * p.pulse.R v) t = 0 := by
  have a := p.site ht
  have l := a.cd_l.differentiableAt p.N'
  have r := a.cd_R.differentiableAt p.N'
  refine ⟨l.mul r, (hasDerivAt_dv (l.mul r)).unique
    (((hasDerivAt_dv l).mul (hasDerivAt_dv r)).congr_deriv ?_)⟩
  change Pulse.dy p.pulse.l t * p.pulse.R t + p.pulse.l t * Pulse.dy p.pulse.R t = _
  rw [a.dy_l, a.dy_R, d.D]
  ring

lemma lapse_independent :
    ∀ᶠ t in 𝓝 (p.pt p.S), p.pulse.l t * p.pulse.R t =
      p.pulse.l (t.1, p.y₀ p.S) * p.pulse.R (t.1, p.y₀ p.S) := by
  refine independent (f := fun t => p.pulse.l t * p.pulse.R t) ?_
  filter_upwards [p.divider_dark le_rfl, isOpen_interior.mem_nhds (p.pt_U le_rfl)]
    with t d ht
  exact p.lapse_dv ht d

/-- Compatibility of the cut coordinate and the parameter determined by X,
using vacuum constancy of mass and radial independence of l R. -/
lemma trace_cut : p.X =ᶠ[𝓝 p.L] p.x ∘ p.J.s := by
  have ds := p.down_cut p.L_mem
  have cJ : ContDiffAt ℝ p.N p.J.coords p.L :=
    ds.cd.prodMk (p.cut.cd_y p.L_mem p.L_pos)
  have tJ : Tendsto p.J.coords (𝓝 p.L) (𝓝 (p.pt p.S)) :=
    p.endpoint ▸ cJ.continuousAt
  have tP : Tendsto (p.pt ∘ p.J.s) (𝓝 p.L) (𝓝 (p.pt p.S)) :=
    (p.pt_cd le_rfl).continuousAt.tendsto.comp ds.cont
  have reg : ∀ᶠ t in 𝓝 (p.pt p.S),
      p.Site t ∧ schwarzMass p.pulse t = p.mass := by
    have sites : ∀ᶠ t in 𝓝 (p.pt p.S), p.Site t := by
      filter_upwards [isOpen_interior.mem_nhds (p.pt_U le_rfl)] with t ht using p.site ht
    exact sites.and (constant_mass p.N0
      ((sites.mono fun _ h => h.toPhysical).and (p.divider_dark le_rfl)))
  let k (v) := deriv p.J.s v / (p.pulse.l (p.J.coords v) * p.pulse.R (p.J.coords v))
  refine radius_unique_germ (k := k) (m := fun _ => p.mass) p.trace_L ?_
  filter_upwards [ds.eventually p.N0, cJ.eventually p.Nfin,
    tJ.eventually reg, tP.eventually reg,
    tJ.eventually p.lapse_independent, tP.eventually p.lapse_independent,
    (p.down_X ⟨le_rfl, p.trace.gap.le⟩).eventually p.N0,
    ds.cont.eventually (p.x'_germ le_rfl), p.trace.compat]
    with v d c ⟨r, m⟩ ⟨r₁, m₁⟩ e e₁ dX dx eX
  have cd : ContinuousAt (deriv p.J.s) v :=
    (d.cd.continuousAt_fderiv p.N').clm_apply continuousAt_const
  refine ⟨cd.div (((r.cd_l.mul r.cd_R).comp _ c).continuousAt)
    (mul_ne_zero r.l_pos.ne' r.R_pos.ne'), continuousAt_const,
    dX.derivAt.congr_deriv ?_, (dx.comp v d.derivAt).congr_deriv ?_⟩
  · rw [eX, ← m]
    unfold k pulse
    ring
  · have a : 1 - 2 * p.mass * (p.x ∘ p.J.s) v = p.pulse.A ((p.pt ∘ p.J.s) v) := by
      rw [r₁.toPhysical.mass_eq, m₁]; rfl
    rw [a, Pulse.A]
    unfold k
    rw [e.trans e₁.symm]
    change p.pulse.P _ * p.pulse.R ((p.pt ∘ p.J.s) v) * _ =
      _ * p.pulse.R ((p.pt ∘ p.J.s) v) ^ 2 / 2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_div]
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero r₁.l_pos.ne' r₁.R_pos.ne') two_ne_zero)).mpr
    simp only [Function.comp_apply]
    ring

/-- Inverse affine parameter. -/
def time := Function.invFunOn p.x (Iic p.S)

lemma mono_x : StrictMonoOn p.x (Iic p.S) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) (fun _ h => (p.x_cd h).continuousAt.continuousWithinAt)
    (fun s h => by
      have hs := interior_subset h
      rw [(p.x' hs).deriv]
      exact p.w_pos hs)

lemma time_x (hs : s ≤ p.S) : p.time (p.x s) = s :=
  p.mono_x.injOn.leftInvOn_invFunOn hs

lemma x_time (ht : t ∈ Ioo 0 (p.x p.S)) : p.time t < p.S ∧ p.x (p.time t) = t := by
  obtain ⟨r, hr, h⟩ := ((eventually_le_atBot p.S).and
    (p.x_zero.eventually (gt_mem_nhds ht.1))).exists
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc hr
    (fun _ h => (p.x_cd h.2).continuousAt.continuousWithinAt)
    (show t ∈ Icc (p.x r) (p.x p.S) from ⟨le_of_lt h, ht.2.le⟩)
  subst t
  rw [p.time_x hs.2]
  exact ⟨hs.2.lt_of_ne (fun e => ht.2.ne (congrArg _ e)), rfl⟩

lemma time_cd (ht : t ∈ Ioo 0 (p.x p.S)) : ContDiffAt ℝ p.N p.time t := by
  obtain ⟨h, e⟩ := p.x_time ht
  obtain ⟨g, c, l, r⟩ := exists_inverse (p.x_cd h.le) p.N0
    (by rw [(p.x' h.le).deriv]; exact (p.w_pos h.le).ne')
  have h' := (l.self_of_nhds).trans_lt h
  rw [e] at c r h'
  refine c.congr_of_eventuallyEq ?_
  filter_upwards [r, c.continuousAt.eventually (gt_mem_nhds h')] with u he hu
  exact (congrArg p.time he.symm).trans (p.time_x (le_of_lt hu))

lemma time' (ht : t ∈ Ioo 0 (p.x p.S)) : HasDerivAt p.time (p.w (p.time t))⁻¹ t := by
  have h := (p.x_time ht).1.le
  exact HasDerivAt.of_local_left_inverse (p.time_cd ht).continuousAt (p.x' h) (p.w_pos h).ne'
    (by filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using (p.x_time hu).2)

lemma time_zero : Tendsto p.time (𝓝[>] 0) atBot := by
  apply tendsto_atBot.2
  intro a
  filter_upwards [Ioo_mem_nhdsGT (p.x_pos le_rfl),
    Ioo_mem_nhdsGT (p.x_pos (min_le_right a _))] with t ht ht'
  apply le_trans _ (min_le_left _ p.S)
  apply (p.mono_x.le_iff_le (p.x_time ht).1.le (min_le_right a p.S)).mp
  rw [(p.x_time ht).2]
  exact ht'.2.le

/-- Adiabatic time as a function of the v-label. -/
def σ (v : ℝ) := if v ≤ p.L then p.J.s v else p.time (p.X v)

lemma σ_cut (hv : v ≤ p.L) : p.σ =ᶠ[𝓝 v] p.J.s := by
  rcases hv.eq_or_lt with rfl | hv
  · obtain ⟨I, hI, h⟩ := (p.down_cut p.L_mem).local_anti p.N0
    filter_upwards [p.trace_cut, hI] with v e hv
    unfold σ
    split
    · rfl
    · rename_i l
      rw [e]
      exact p.time_x (h (mem_of_mem_nhds hI) hv (not_le.mp l)).le
  · filter_upwards [ge_mem_nhds hv] with v hv
    exact ite_eq_left hv

lemma σ_L : p.σ p.L = p.S := ite_eq_left le_rfl

lemma σ_time (hv : p.L ≤ v) : p.σ v = p.time (p.X v) := by
  rcases hv.eq_or_lt with e | hv
  · rw [← e, p.σ_L, p.trace_L, p.time_x le_rfl]
  exact ite_eq_right hv.not_ge

lemma X_mem (hv : v ∈ Ioo p.L p.T) : p.X v ∈ Ioo 0 (p.x p.S) :=
  ⟨p.X_pos (Ioo_subset_Ico_self hv), (p.anti_X ⟨le_rfl, p.trace.gap.le⟩
    (Ioo_subset_Icc_self hv) hv.1).trans_eq p.trace_L⟩

lemma σ_down (hv : v ∈ Ico p.a p.T) : Down p.N p.σ v := by
  rcases le_or_gt v p.L with h | h
  · exact (p.down_cut ⟨hv.1, h⟩).congr (p.σ_cut h)
  have d := p.down_X ⟨h.le, hv.2.le⟩
  have t := p.X_mem ⟨h, hv.2⟩
  refine Down.congr (f := p.time ∘ p.X) ⟨(p.time_cd t).comp _ d.cd, ?_⟩ ?_
  · rw [((p.time' t).comp _ d.derivAt).deriv]
    exact mul_neg_of_pos_of_neg (inv_pos_of_pos (p.w_pos (p.x_time t).1.le)) d.neg
  · filter_upwards [le_mem_nhds h] with v hv using p.σ_time hv

lemma σ_anti : StrictAntiOn p.σ (Ico p.a p.T) :=
  Down.anti (convex_Ico ..) (fun _ => p.σ_down)

lemma σ_x (hv : v ∈ Ico p.L p.T) : p.X =ᶠ[𝓝 v] p.x ∘ p.σ := by
  rcases hv.1.eq_or_lt with e | h
  · subst v
    filter_upwards [p.trace_cut, p.σ_cut le_rfl] with v e e'
    rwa [Function.comp_apply, e']
  · filter_upwards [Ioo_mem_nhds h hv.2] with v hv
    rw [Function.comp_apply, p.σ_time hv.1.le, (p.x_time (p.X_mem hv)).2]

lemma X_T : Tendsto p.X (𝓝[<] p.T) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · rw [← p.trace.at_T]
    exact (p.down_X ⟨p.trace.gap.le, le_rfl⟩).cont.continuousWithinAt
  · filter_upwards [Ico_mem_nhdsLT p.trace.gap] with v hv using p.X_pos hv

lemma σ_T : Tendsto p.σ (𝓝[<] p.T) atBot :=
  (p.time_zero.comp p.X_T).congr' (by
    filter_upwards [Ico_mem_nhdsLT p.trace.gap] with v hv using (p.σ_time hv.1).symm)

lemma σ_surj (hv : v ∈ Ico p.a p.T) :
    Iic (p.σ v) ⊆ p.σ '' Ico v p.T := by
  intro s hs
  obtain ⟨b, hb, h⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT hv.2)).and
    (p.σ_T.eventually (eventually_le_atBot s))).exists
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc' hb.1
    (fun _ hu => (p.σ_down ⟨hv.1.trans hu.1, hu.2.trans_lt hb.2⟩).cont.continuousWithinAt)
    (show s ∈ Icc (p.σ b) (p.σ v) from ⟨h, hs⟩)
  exact ⟨u, ⟨hu.1, hu.2.trans_lt hb.2⟩, e⟩

end Data

/-!
# Passing to affine coordinates on the positive side

Around the divider, as in CLK S8c. Coordinates x (reciprocal radius on divider),
η (transverse displacement in affine units), and transformed momentum
Z = z/w. Here are the transformed radial equations (including transport),
support and estimates needed as input to the continuation problem.
-/

namespace Data

variable (p : Data)

def speed (x : ℝ) := p.w (p.time x)

/-- Back to the strip. -/
def old (t : ℝ × ℝ) :=
  (p.time t.1, p.y₀ (p.time t.1) + p.speed t.1 * t.2)

def oldGas (t : (ℝ × ℝ) × ℝ) := (p.old t.1, p.speed t.1.1 ^ 2 * t.2)

/-- Transformed fields. -/
def bar : Pulse where
  R := p.pulse.R ∘ p.old
  q t := (p.pulse.q (p.old t) - p.pulse.q (p.pt (p.time t.1)) +
    p.k₀ (p.time t.1) * p.speed t.1 * t.2) / p.speed t.1 ^ 2
  k t := (p.pulse.k (p.old t) - p.k₀ (p.time t.1)) / p.speed t.1
  l t := p.speed t.1 * p.pulse.l (p.old t)
  P t := p.pulse.P (p.old t) / p.speed t.1
  gas t := p.speed t.1.1 ^ 2 * p.pulse.gas (p.oldGas t)

abbrev rangeX := Ioo 0 (p.x p.S)

variable {x' : ℝ} {t : ℝ × ℝ}

lemma speed_pos (h : x' ∈ p.rangeX) : 0 < p.speed x' :=
  p.w_pos (p.x_time h).1.le

lemma speed_cd (h : x' ∈ p.rangeX) : ContDiffAt ℝ p.N p.speed x' :=
  (p.w_cd (p.x_time h).1.le).comp _ (p.time_cd h)

lemma speed' (h : x' ∈ p.rangeX) :
    HasDerivAt p.speed (-p.k₀ (p.time x')) x' := by
  have l := (p.x_time h).1.le
  exact ((p.w' l).comp _ (p.time' h)).congr_deriv
    (mul_inv_cancel_right₀ (p.w_pos l).ne' _)

lemma old_cd (h : t.1 ∈ p.rangeX) : ContDiffAt ℝ p.N p.old t :=
  have c := (p.time_cd h).comp (f := Prod.fst) t contDiffAt_fst
  c.prodMk (((p.y₀_cd (p.x_time h).1.le).comp (f := p.time ∘ Prod.fst) t c).add
    (((p.speed_cd h).comp (f := Prod.fst) t contDiffAt_fst).mul contDiffAt_snd))

lemma bar_support (h : t.1 ∈ p.rangeX) (m : p.old t ∈ p.U) :
    ∃ Z, ∀ᶠ v in 𝓝 t, p.bar.Support Z v := by
  obtain ⟨z, hz⟩ := (p.site m).support
  obtain ⟨l, l0, lt⟩ := exists_between (pow_pos (p.speed_pos h) 2)
  refine ⟨z / l, ?_⟩
  filter_upwards [(p.old_cd h).continuousAt.eventually hz,
    continuousAt_fst.eventually (((p.speed_cd h).continuousAt.pow 2).eventually
      (lt_mem_nhds lt))] with v sup lt u n
  obtain ⟨pos, b⟩ := sup _ (right_ne_zero_of_mul n)
  have pu := pos_of_mul_pos_right pos (sq_nonneg _)
  exact ⟨pu, (lt_div_iff₀ l0).mpr (by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_right lt pu).trans b)⟩

lemma bar_regular (h : t.1 ∈ p.rangeX) (m : p.old t ∈ p.U) :
    p.bar.Regular p.N t := by
  have a := p.site m
  have b := p.site (p.pt_U (p.x_time h).1.le)
  have o := p.old_cd h
  have w := (p.speed_cd h).comp (f := Prod.fst) t contDiffAt_fst
  have n := (p.speed_pos h).ne'
  have c : ContDiffAt ℝ p.N (fun t => p.pt (p.time t.1)) t :=
    ((p.pt_cd (p.x_time h).1.le).comp _ (p.time_cd h)).comp
      (f := Prod.fst) t contDiffAt_fst
  have k := b.cd_k.comp (f := fun t : ℝ × ℝ => p.pt (p.time t.1)) t c
  refine {
    cd_R := a.cd_R.comp _ o
    cd_q := (((a.cd_q.comp _ o).sub (b.cd_q.comp (f := fun t : ℝ × ℝ => p.pt (p.time t.1)) t c)).add
      ((k.mul w).mul contDiffAt_snd)).div (w.pow 2) (pow_ne_zero _ n)
    cd_k := ((a.cd_k.comp _ o).sub k).div w n
    cd_l := w.mul (a.cd_l.comp _ o)
    cd_P := (a.cd_P.comp _ o).div w n
    support := p.bar_support h m
    cd_gas := ?_}
  intro u
  have s := (w.pow 2).comp (f := Prod.fst) (t, u) contDiffAt_fst
  have g : ContDiffAt ℝ p.N p.oldGas (t, u) :=
    (o.comp (f := Prod.fst) (t, u) contDiffAt_fst).prodMk (s.mul contDiffAt_snd)
  exact s.mul ((a.cd_gas _).comp (f := p.oldGas) (t, u) g)

lemma bar_f (h : t.1 ∈ p.rangeX) (z : ℝ) :
    p.bar.f t z = p.pulse.f (p.old t) (p.speed t.1 * z) := by
  rw [Pulse.f, Pulse.f]
  split
  · rw [ite_eq_left (mul_pos (p.speed_pos h) ‹_›), mul_pow]
    unfold bar oldGas
    ring
  · exact (ite_eq_right (not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos (p.speed_pos h).le (not_lt.mp ‹_›)))).symm

/-! ## Moments -/

open MeasureTheory in
lemma bar_μ (h : t.1 ∈ p.rangeX) (n : ℕ) :
    (p.speed t.1 ^ 2) ^ n * p.bar.μ n t = p.speed t.1 ^ 2 * p.pulse.μ n (p.old t) := by
  let b := p.speed t.1 ^ 2
  have bp : 0 < b := pow_pos (p.speed_pos h) 2
  let f u := u ^ n * p.pulse.gas (p.old t, u) ^ 2
  have e : (fun u => b ^ n * (u ^ n * p.bar.gas (t, u) ^ 2)) =
      fun u => b ^ 2 * f (b * u) := by
    ext u
    dsimp [bar, oldGas, f, b]
    rw [mul_pow (p.speed t.1 ^ 2) u n]
    ring
  change b ^ n * ((∫ u, u ^ n * p.bar.gas (t, u) ^ 2) / 2) = b * ((∫ u, f u) / 2)
  rw [← mul_div_assoc, ← integral_const_mul, e, integral_const_mul,
    Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos]
  · field_simp
  · positivity

lemma bar_C (h : t.1 ∈ p.rangeX) : p.bar.C t = p.pulse.C (p.old t) :=
  have e : p.bar.μ 1 t = p.pulse.μ 1 (p.old t) :=
    mul_left_cancel₀ (pow_ne_zero 2 (p.speed_pos h).ne') (by simpa using p.bar_μ h 1)
  by rw [Pulse.C, Pulse.C, e]; rfl

lemma bar_D (h : t.1 ∈ p.rangeX) :
    p.bar.D t = p.speed t.1 ^ 2 * p.pulse.D (p.old t) := by
  have e := p.bar_μ h 0
  rw [pow_zero, one_mul] at e
  rw [Pulse.D, Pulse.D, e, mul_left_comm]
  rfl

lemma bar_A (h : t.1 ∈ p.rangeX) : p.bar.A t = p.pulse.A (p.old t) := by
  have := p.speed_pos h
  simp only [Pulse.A, bar]
  field_simp

/-! ## Radial derivatives -/

lemma radial {f : ℝ × ℝ → ℝ} (d : DifferentiableAt ℝ f (p.old t)) :
    HasDerivAt (fun y => f (p.old (t.1, y)))
      (p.speed t.1 * Pulse.dy f (p.old t)) t.2 := by
  have dw : HasDerivAt (fun y => p.y₀ (p.time t.1) + p.speed t.1 * y)
      (p.speed t.1) t.2 := by
    simpa using ((hasDerivAt_id' t.2).const_mul (p.speed t.1)).const_add (p.y₀ (p.time t.1))
  exact ((hasDerivAt_dv d).comp t.2 dw).congr_deriv (mul_comm ..)

lemma bar_dy_k (h : t.1 ∈ p.rangeX) (m : p.old t ∈ p.U) :
    Pulse.dy p.bar.k t = Pulse.dy p.pulse.k (p.old t) := by
  have r := p.radial ((p.site m).cd_k.differentiableAt p.N')
  refine (hasDerivAt_dv ((p.bar_regular h m).cd_k.differentiableAt p.N')).unique
    (((r.sub_const (p.k₀ (p.time t.1))).div_const (p.speed t.1)).congr_deriv ?_)
  have := p.speed_pos h
  field_simp

/-! ## Ray derivatives and transport -/

/-- Under the inverse map, derivative along transformed ray (with parameter s). -/
lemma path_old {γ : ℝ → ℝ × ℝ} {s u : ℝ}
    (h : (γ s).1 ∈ p.rangeX)
    (d : HasDerivAt γ ((p.speed (γ s).1), p.speed (γ s).1 * (p.bar.q (γ s) + u / 2)) s) :
    HasDerivAt (fun s => p.old (γ s))
      (1, p.pulse.q (p.old (γ s)) + p.speed (γ s).1 ^ 2 * u / 2) s := by
  have dx : HasDerivAt (fun s => (γ s).1) (p.speed (γ s).1) s := d.fst
  have dy : HasDerivAt (fun s => (γ s).2)
      (p.speed (γ s).1 * (p.bar.q (γ s) + u / 2)) s := d.snd
  have pos := p.speed_pos h
  have dt : HasDerivAt (fun s => p.time (γ s).1) 1 s :=
    ((p.time' h).comp s dx).congr_deriv (inv_mul_cancel₀ pos.ne')
  refine dt.prodMk ?_
  have d₀ := (p.ray₀ (p.x_time h).1.le).dy.comp s dt
  refine (d₀.add (((p.speed' h).comp s dx).mul dy)).congr_deriv ?_
  simp only [bar, pt, Function.comp_apply]
  field_simp
  ring

def vector (t : ℝ × ℝ) (u : ℝ) := (((1 : ℝ), p.bar.q t + u / 2), -2 * p.bar.k t * u)

lemma path_gas {γ : ℝ → (ℝ × ℝ) × ℝ} {s : ℝ}
    (h : (γ s).1.1 ∈ p.rangeX) (m : p.old (γ s).1 ∈ p.U)
    (d : HasDerivAt γ (p.speed (γ s).1.1 • p.vector (γ s).1 (γ s).2) s) :
    HasDerivAt (fun s => p.bar.gas (γ s))
      (p.speed (γ s).1.1 * ((0 + 2 * p.bar.k (γ s).1) * p.bar.gas (γ s))) s := by
  let t := (γ s).1
  let u := (γ s).2
  let w := p.speed t.1
  have pos : 0 < w := p.speed_pos h
  have dt : HasDerivAt (fun s => (γ s).1) (w, w * (p.bar.q t + u / 2)) s :=
    HasDerivAt.congr_deriv (f' := (w * 1, w * (p.bar.q t + u / 2))) d.fst (Prod.ext (mul_one _) rfl)
  have du : HasDerivAt (fun s => (γ s).2) (w * (-2 * p.bar.k t * u)) s := d.snd
  have dw := ((p.speed' h).comp s dt.fst).pow 2
  have k : w * p.bar.k t = p.pulse.k (p.old t) - p.k₀ (p.time t.1) :=
    mul_div_cancel₀ _ pos.ne'
  have dc : HasDerivAt (fun s => p.oldGas (γ s))
      ((1, p.pulse.q (p.old t) + w ^ 2 * u / 2), -2 * p.pulse.k (p.old t) * (w ^ 2 * u)) s := by
    refine (p.path_old h dt).prodMk ((dw.mul du).congr_deriv ?_)
    rw [← sub_add_cancel (p.pulse.k (p.old t)) (p.k₀ (p.time t.1)), ← k]
    simp only [Pi.pow_apply, Function.comp_apply, w, t, u]
    ring
  have a := p.site m
  have dg := (((a.cd_gas (w ^ 2 * u)).differentiableAt p.N').hasFDerivAt.comp_hasDerivAt s
    (f := fun s => p.oldGas (γ s)) dc).congr_deriv (a.transport (w ^ 2 * u))
  refine (dw.mul dg).congr_deriv ?_
  let g := p.pulse.gas (p.oldGas (γ s))
  change _ * w ^ (2 - 1) * (-p.k₀ (p.time t.1) * w) * g +
    w ^ 2 * ((0 + 2 * p.pulse.k (p.old t)) * g) = w * ((0 + 2 * p.bar.k t) * (w ^ 2 * g))
  rw [← sub_add_cancel (p.pulse.k (p.old t)) (p.k₀ (p.time t.1)), ← k]
  ring

lemma transport (h : t.1 ∈ p.rangeX) (m : p.old t ∈ p.U) (u : ℝ) :
    fderiv ℝ p.bar.gas (t, u) (p.vector t u) = (0 + 2 * p.bar.k t) * p.bar.gas (t, u) := by
  let v := p.speed t.1 • p.vector t u
  let γ (s : ℝ) := (t, u) + s • v
  have e : γ 0 = (t, u) := by simp [γ]
  have d : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (t, u)
  have k := p.path_gas (γ := γ) (s := 0) (by simpa only [e]) (by simpa only [e])
    (by rw [e]; exact d)
  have c : DifferentiableAt ℝ p.bar.gas (γ 0) :=
    e.symm ▸ ((p.bar_regular h m).cd_gas u).differentiableAt p.N'
  have l := (c.hasFDerivAt.comp_hasDerivAt 0 d).unique k
  rw [e] at l
  unfold v at l
  rw [map_smul, smul_eq_mul] at l
  exact mul_left_cancel₀ (p.speed_pos h).ne' l

/-! ## Transformed pulse -/

lemma bar_along (h : t.1 ∈ p.rangeX) (m : p.old t ∈ p.U) : p.bar.Along 0 t := by
  have a := p.site m
  have b := p.bar_regular h m
  have w := p.speed_pos h
  refine ⟨⟨?_, p.transport h m⟩, ?_, ?_, ?_, ?_⟩
  · have d := p.radial (a.cd_q.differentiableAt p.N')
    refine (hasDerivAt_dv (b.cd_q.differentiableAt p.N')).unique
      ((((d.sub_const (p.pulse.q (p.pt (p.time t.1)))).add
        ((hasDerivAt_id' t.2).const_mul (p.k₀ (p.time t.1) * p.speed t.1))).div_const
        (p.speed t.1 ^ 2)).congr_deriv ?_)
    rw [a.dy_q]
    simp only [bar]
    field_simp
    ring
  · rw [p.bar_dy_k h m, a.dy_k, p.bar_A h, p.bar_C h]
  · refine (hasDerivAt_dv (b.cd_R.differentiableAt p.N')).unique
      ((p.radial (a.cd_R.differentiableAt p.N')).congr_deriv ?_)
    rw [a.dy_R]
    simp only [bar, Function.comp_apply]; ring
  · refine (hasDerivAt_dv (b.cd_l.differentiableAt p.N')).unique
      (((p.radial (a.cd_l.differentiableAt p.N')).const_mul (p.speed t.1)).congr_deriv ?_)
    rw [a.dy_l, p.bar_D h]
    simp only [bar]; ring
  · refine (hasDerivAt_dv (b.cd_P.differentiableAt p.N')).unique
      (((p.radial (a.cd_P.differentiableAt p.N')).div_const (p.speed t.1)).congr_deriv ?_)
    rw [a.dy_P, p.bar_A h, p.bar_C h, mul_div_cancel_left₀ _ w.ne']

lemma bar_center (h : x' ∈ p.rangeX) :
    p.bar.R (x', 0) = x' ∧ p.bar.l (x', 0) = (1 - 2 * p.mass * x') * x' / 2 ∧
    p.bar.P (x', 0) = 1 / x' ∧ p.bar.q (x', 0) = 0 ∧ p.bar.k (x', 0) = 0 := by
  obtain ⟨l, e⟩ := p.x_time h
  have m : p.old (x', 0) = p.pt (p.time x') := by simp [old, pt]
  have w := p.speed_pos h
  simp only [bar, Function.comp_apply, m]
  exact ⟨e, (p.anchor l.le).trans (by rw [e]), (div_eq_div_iff w.ne' h.1.ne').mpr (by
    rw [speed, Data.w, e, one_mul]), by simp, by simp [k₀]⟩

lemma eta_old (h : t.1 ∈ p.rangeX) : p.eta (p.old t).1 (p.old t).2 = t.2 := by
  simp only [eta, old]
  rw [add_sub_cancel_left]
  exact mul_div_cancel_left₀ _ (p.speed_pos h).ne'

lemma bar_gas_bound {δ C : ℝ} (h : t.1 ∈ p.rangeX)
    (m : p.W.covers p.a (p.old t))
    (bound : ∀ z, p.Hit (p.old t).1 (p.old t).2 z →
      p.eta (p.old t).1 (p.old t).2 ∈ Icc (-C) (-δ) ∧ z / p.w (p.old t).1 ≤ C)
    (u : ℝ) (n : p.bar.gas (t, u) ≠ 0) :
    t.2 ∈ Icc (-C) (-δ) ∧ u ∈ Ioc 0 (C ^ 2) := by
  obtain ⟨_, sup⟩ := (p.bar_regular h (p.mem m)).support
  have pos := (sup.self_of_nhds _ n).1
  have w := p.speed_pos h
  have hit : p.Hit (p.old t).1 (p.old t).2 (p.speed t.1 * √u) :=
    ⟨mul_nonneg w.le (sqrt_nonneg _), by
      rw [mul_pow, sq_sqrt pos.le]
      exact right_ne_zero_of_mul n⟩
  obtain ⟨l, b⟩ := bound _ hit
  change _ / p.speed t.1 ≤ C at b
  rw [mul_div_cancel_left₀ _ w.ne'] at b
  exact ⟨(p.eta_old h) ▸ l, pos,
    (sq_sqrt pos.le).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) b _)⟩

/-- Estimates for the compact problem, positive side. -/
structure Safe (δ C : ℝ) (t : ℝ × ℝ) : Prop where
  x : t.1 ∈ p.rangeX
  old : p.old t ∈ p.U
  bound : |Pulse.dy p.bar.k t| ≤ p.lip
  gas : ∀ u, p.bar.gas (t, u) ≠ 0 → t.2 ∈ Icc (-C) (-δ) ∧ u ∈ Ioc 0 (C ^ 2)

lemma safe {δ C : ℝ} (win : p.Window δ C) (L : ℝ) :
    ∀ᶠ x in 𝓝[>] 0, ∀ y ∈ Icc (-L) L, p.Safe δ C (x, y) := by
  have l : Tendsto (fun x => p.speed x * L) (𝓝[>] 0) (𝓝 0) := by
    have := (p.w_zero.comp p.time_zero).mul_const L
    rw [zero_mul] at this
    exact this
  obtain ⟨upper,gt,low⟩ := p.early.buffer
  filter_upwards [Ioo_mem_nhdsGT (p.x_pos le_rfl), p.time_zero.eventually p.early_ray,
    l.eventually (gt_mem_nhds (sub_pos.mpr p.early.left_lt)),
    l.eventually (gt_mem_nhds (sub_pos.mpr gt)),
    p.time_zero.eventually win.holds] with x h e lo hi g y hy
  have w := (p.speed_pos h).le
  have m : p.W.covers p.a (p.old (x, y)) := by
    simp only [old]
    change p.speed x * L < _ at lo hi
    refine p.cover ⟨?_, ?_⟩
    · linarith [e.mem.1, mul_le_mul_of_nonneg_left hy.1 w]
    · apply le_trans _ (low _ e.le)
      linarith [e.mem.2, mul_le_mul_of_nonneg_left hy.2 w]
  refine ⟨h, p.mem m, ?_, p.bar_gas_bound h m (fun z => g _ z m)⟩
  rw [p.bar_dy_k h (p.mem m)]
  exact p.dy_k_bound e.le m

end Data

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Scri
