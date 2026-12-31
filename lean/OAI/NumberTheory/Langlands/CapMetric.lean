module

public import OAI.NumberTheory.Langlands.EntropyGeoMetric
public import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Metric properties of displacement, emissions and caps

Convexity, continuity and cone homogeneity. Warming the source or
cooling the target cannot increase displacement. See Paper 7
`Wv:gates:caps`. No `Control` hypothesis.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Langlands

open Langlands.Lab _root_.Filter Topology

variable {K : LabelKit} {G : Geo K} {A D : Lab K} {B : ALab K}

lemma abs_displacement_sub_le (g : Gate A A) (x y : State G A) :
    |displacement g x - displacement g y| ≤ 2 * dist x y := by
  unfold displacement
  rw [two_mul]
  simpa only [Real.dist_eq, dist_push] using dist_dist_dist_le (push g x) x (push g y) y

lemma abs_disp_sub_le (B : ALab K) (f : Map A B.lab)
    (x : State G A) (y : State G B.lab) (u : State G A) (v : State G B.lab) :
    |disp B f x y - disp B f u v| ≤ 2 * (dist x u + dist y v) :=
  (abs_displacement_sub_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (dist_tens_le ..) (by norm_num))

section Continuity

variable {ι : Type*} {L : Filter ι}
variable {x : ι → State G A} {a : State G A}
variable {y : ι → State G B.lab} {b : State G B.lab}

lemma _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.disp (hx : Tendsto x L (𝓝 a)) (B : ALab K)
    (f : Map A B.lab) {y : ι → State G B.lab} {b : State G B.lab}
    (hy : Tendsto y L (𝓝 b)) :
    Tendsto (fun i => disp B f (x i) (y i)) L (𝓝 (disp B f a b)) :=
  ((hx.tens hy).pushState _).dist (hx.tens hy)

@[fun_prop]
lemma _root_.OAI.NumberTheory.Langlands.Continuous.disp [TopologicalSpace ι] (hx : Continuous x) (B : ALab K)
    (f : Map A B.lab) {y : ι → State G B.lab} (hy : Continuous y) :
    Continuous (fun i => disp B f (x i) (y i)) :=
  ((hx.tens hy).pushState _).dist (hx.tens hy)

variable [L.NeBot] {f : Map A B.lab} {s : Shift A B}
variable {l u : ι → ℝ} {l' u' : ℝ}

lemma Carries.of_tendsto {e : Gate A D} {z : ι → State G D} {d : State G D}
    (hx : Tendsto x L (𝓝 a)) (hz : Tendsto z L (𝓝 d))
    (h : ∀ᶠ i in L, Carries e (x i) (z i)) :
    Carries e a d :=
  tendsto_nhds_unique_of_eventuallyEq (hx.pushState e) hz h

lemma Emit.of_tendsto (hx : Tendsto x L (𝓝 a)) (hy : Tendsto y L (𝓝 b))
    (h : ∀ᶠ i in L, Emit B f (x i) (y i)) :
    Emit B f a b :=
  Carries.of_tendsto (hx.tens hy) (hx.tens hy) h

lemma Low.of_tendsto (hx : Tendsto x L (𝓝 a)) (hl : Tendsto l L (𝓝 l'))
    (h : ∀ᶠ i in L, Low B f (x i) (l i)) :
    Low B f a l' :=
  Emit.of_tendsto hx (hl.anchor _ _) h

lemma High.of_tendsto (hx : Tendsto x L (𝓝 a)) (hu : Tendsto u L (𝓝 u'))
    (h : ∀ᶠ i in L, High s (x i) (u i)) :
    High s a u' :=
  Carries.of_tendsto ((hu.anchor _ _).tens hx) ((hu.anchor _ _).tens hx) h

lemma Caps.of_tendsto (hy : Tendsto y L (𝓝 b))
    (hl : Tendsto l L (𝓝 l')) (hu : Tendsto u L (𝓝 u'))
    (h : ∀ᶠ i in L, Caps B (y i) (l i) (u i)) :
    Caps B b l' u' :=
  ⟨le_of_tendsto_of_tendsto hl hu (h.mono fun _ hi => hi.le),
   Low.of_tendsto hy hl (h.mono fun _ hi => hi.low),
   High.of_tendsto hy hu (h.mono fun _ hi => hi.high)⟩

lemma IsEven.of_tendsto (hy : Tendsto y L (𝓝 b))
    (h : ∀ᶠ i in L, IsEven B (y i)) :
    IsEven B b :=
  Carries.of_tendsto hy hy h

end Continuity

section Convexity

variable {t : ℝ}

lemma displacement_interp_le (g : Gate A A) (x x' : State G A) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    displacement g (interp x x' t) ≤ (1-t)*displacement g x + t*displacement g x' := by
  rw [displacement, push_interp]
  exact dist_interp_interp_le _ _ _ _ ht ht'

lemma disp_interp_le (B : ALab K) (f : Map A B.lab)
    (x : State G A) (y : State G B.lab) (x' : State G A) (y' : State G B.lab)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    disp B f (interp x x' t) (interp y y' t) ≤ (1-t)*disp B f x y + t*disp B f x' y' := by
  rw [disp, ← interp_tens]
  exact displacement_interp_le _ _ _ ht ht'

variable {x x' : State G A} {y y' : State G B.lab}
variable {f : Map A B.lab} {s : Shift A B} {l l' u u' : ℝ}

lemma Carries.interp {e : Gate A D} {z z' : State G D}
    (h : Carries e x z) (h' : Carries e x' z') (t : ℝ) :
    Carries e (interp x x' t) (interp z z' t) := by
  rw [Carries, push_interp, h.eq, h'.eq]

lemma Emit.interp (h : Emit B f x y) (h' : Emit B f x' y') (t : ℝ) :
    Emit B f (interp x x' t) (interp y y' t) := by
  rw [Emit, ← interp_tens]
  exact h.carries.interp h'.carries t

lemma Low.mix (h : Low B f x l) (h' : Low B f x' l') (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Low B f (interp x x' t) ((1-t)*l + t*l') := by
  rw [Low, ← interp_anchor _ _ _ _ ht ht']
  exact h.emit.interp h'.emit t

lemma High.mix (h : High s x u) (h' : High s x' u') (ht : 0 ≤ t) (ht' : t ≤ 1) :
    High s (interp x x' t) ((1-t)*u + t*u') := by
  rw [High, ← interp_anchor _ _ _ _ ht ht', ← interp_tens]
  exact h.carries.interp h'.carries t

lemma Caps.mix (h : Caps B y l u) (h' : Caps B y' l' u') (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Caps B (interp y y' t) ((1-t)*l + t*l') ((1-t)*u + t*u') :=
  ⟨add_le_add (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left h'.le ht),
    h.low.mix h'.low ht ht', h.high.mix h'.high ht ht'⟩

lemma Low.interp (h : Low B f x l) (h' : Low B f x' l) (t : ℝ) :
    Low B f (interp x x' t) l := by
  have := h.emit.interp h'.emit t
  rw [interp_self] at this
  exact this

lemma High.interp (h : High s x u) (h' : High s x' u) (t : ℝ) :
    High s (interp x x' t) u := by
  have := h.carries.interp h'.carries t
  rw [interp_tens, interp_self] at this
  exact this

lemma Caps.interp (h : Caps B y l u) (h' : Caps B y' l u) (t : ℝ) :
    Caps B (interp y y' t) l u :=
  ⟨h.le, h.low.interp h'.low t, h.high.interp h'.high t⟩

lemma Capped.interp (h : Capped B y) (h' : Capped B y') (t : ℝ) :
    Capped B (interp y y' t) := by
  obtain ⟨l,u,h⟩ := h
  obtain ⟨l',u',h'⟩ := h'
  exact ((h.mono (min_le_left l l') (le_max_left u u')).interp
    (h'.mono (min_le_right ..) (le_max_right ..)) t).capped

lemma IsEven.interp (h : IsEven B y) (h' : IsEven B y') (t : ℝ) :
    IsEven B (interp y y' t) :=
  h.carries.interp h'.carries t

end Convexity

section Cone

variable [IsCone G] {t : ℝ}

lemma displacement_dilate (g : Gate A A) (x : State G A) (ht : 0 ≤ t) :
    displacement g (dilate t x) = t * displacement g x := by
  rw [displacement, push_dilate, dist_dilate _ _ ht, displacement]

lemma displacement_coneAdd_le (g : Gate A A) (x x' : State G A) :
    displacement g (coneAdd x x') ≤ displacement g x + displacement g x' := by
  rw [coneAdd, displacement_dilate _ _ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (displacement_interp_le _ _ _ (by norm_num) (by norm_num))
    (by norm_num)).trans_eq ?_
  ring

lemma disp_dilate (B : ALab K) (f : Map A B.lab)
    (x : State G A) (y : State G B.lab) (ht : 0 ≤ t) :
    disp B f (dilate t x) (dilate t y) = t * disp B f x y := by
  rw [disp, ← dilate_tens, displacement_dilate _ _ ht, disp]

lemma disp_coneAdd_le (B : ALab K) (f : Map A B.lab)
    (x : State G A) (y : State G B.lab) (x' : State G A) (y' : State G B.lab) :
    disp B f (coneAdd x x') (coneAdd y y') ≤ disp B f x y + disp B f x' y' := by
  rw [disp, ← coneAdd_tens]
  exact displacement_coneAdd_le ..

variable {x x' : State G A} {y y' : State G B.lab}
variable {f : Map A B.lab} {s : Shift A B} {l l' u u' : ℝ}

lemma Carries.dilate {e : Gate A D} {z : State G D} (h : Carries e x z) (t : ℝ) :
    Carries e (dilate t x) (dilate t z) := by
  rw [Carries, push_dilate, h.eq]

lemma Carries.coneAdd {e : Gate A D} {z z' : State G D}
    (h : Carries e x z) (h' : Carries e x' z') :
    Carries e (coneAdd x x') (coneAdd z z') :=
  (h.interp h' _).dilate _

lemma Emit.dilate (h : Emit B f x y) (t : ℝ) :
    Emit B f (dilate t x) (dilate t y) := by
  rw [Emit, ← dilate_tens]
  exact h.carries.dilate t

lemma Emit.coneAdd (h : Emit B f x y) (h' : Emit B f x' y') :
    Emit B f (coneAdd x x') (coneAdd y y') :=
  (h.interp h' _).dilate _

lemma Low.dilate (h : Low B f x l) (ht : 0 ≤ t) :
    Low B f (dilate t x) (t*l) := by
  rw [Low, ← dilate_anchor _ _ _ ht]
  exact h.emit.dilate t

lemma High.dilate (h : High s x u) (ht : 0 ≤ t) :
    High s (dilate t x) (t*u) := by
  rw [High, ← dilate_anchor _ _ _ ht, ← dilate_tens]
  exact h.carries.dilate t

lemma Low.coneAdd (h : Low B f x l) (h' : Low B f x' l') :
    Low B f (coneAdd x x') (l+l') := by
  rw [Low, ← warm_anchor, ← coneAdd_anchor]
  exact h.emit.coneAdd h'.emit

lemma High.coneAdd (h : High s x u) (h' : High s x' u') :
    High s (coneAdd x x') (u+u') := by
  rw [High, ← warm_anchor, ← coneAdd_anchor, ← coneAdd_tens]
  exact h.carries.coneAdd h'.carries

lemma Caps.dilate (h : Caps B y l u) (ht : 0 ≤ t) :
    Caps B (dilate t y) (t*l) (t*u) :=
  ⟨mul_le_mul_of_nonneg_left h.le ht, h.low.dilate ht, h.high.dilate ht⟩

lemma Caps.coneAdd (h : Caps B y l u) (h' : Caps B y' l' u') :
    Caps B (coneAdd y y') (l+l') (u+u') :=
  ⟨add_le_add h.le h'.le, h.low.coneAdd h'.low, h.high.coneAdd h'.high⟩

lemma Capped.dilate (h : Capped B y) (t : ℝ) : Capped B (dilate t y) := by
  obtain ⟨_,_,h⟩ := h
  rw [← dilate_clamp]
  exact (h.dilate (le_max_right ..)).capped

lemma Capped.coneAdd (h : Capped B y) (h' : Capped B y') : Capped B (coneAdd y y') :=
  (h.interp h' _).dilate _

lemma IsEven.dilate (h : IsEven B y) (t : ℝ) : IsEven B (dilate t y) :=
  h.carries.dilate t

lemma IsEven.coneAdd (h : IsEven B y) (h' : IsEven B y') : IsEven B (coneAdd y y') :=
  h.carries.coneAdd h'.carries

end Cone

section Monotonicity

lemma tendsto_interp_anchor (x : State G A) (a : ℝ) :
    Tendsto (fun r => interp x (anchor G A (a/r)) r) (𝓝[>] (0:ℝ)) (𝓝 (warm x a)) := by
  have h : Tendsto (fun r => interp x 0 r) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    rw [show 𝓝 x = 𝓝 (interp x 0 0) by rw [interp_zero]]
    exact tendsto_const_nhds.interp tendsto_const_nhds nhdsWithin_le_nhds
  refine (h.warm (t := a) tendsto_const_nhds).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with r hr
  simpa only [warm_zero, zero_warm, mul_zero, zero_add, mul_div_cancel₀ _ hr.1.ne'] using
    (interp_warm x 0 0 (a/r) hr.1.le hr.2).symm

/-- A convex continuous test on pairs, vanishing on pairs of anchors
with ordered temperatures. Warming at any ordered rates does not
increase the test. -/
lemma warm_pair_le (F : State G A → State G D → ℝ) (hc : Continuous (Function.uncurry F))
    (h : ∀ x y x' y' (t : ℝ), 0 ≤ t → t ≤ 1 →
      F (interp x x' t) (interp y y' t) ≤ (1-t)*F x y + t*F x' y')
    (ha : ∀ a b, b ≤ a → F (anchor G A a) (anchor G D b) = 0)
    (x : State G A) (y : State G D) {s t : ℝ} (ht : t ≤ s) :
    F (warm x s) (warm y t) ≤ F x y := by
  have hr : Tendsto (fun r => (1-r)*F x y) (𝓝[>] (0:ℝ)) (𝓝 (F x y)) := by
    have hid : Tendsto (fun r => r) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [sub_zero, one_mul] using (hid.const_sub 1).mul_const (F x y)
  refine le_of_tendsto_of_tendsto ((hc.tendsto _).comp
    ((tendsto_interp_anchor x s).prodMk_nhds (tendsto_interp_anchor y t))) hr ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with r hr
  refine (h x y (anchor G A (s/r)) (anchor G D (t/r)) r hr.1.le hr.2).trans_eq ?_
  rw [ha _ _ (div_le_div_of_nonneg_right ht hr.1.le), mul_zero, add_zero]

lemma disp_warm_le (B : ALab K) (f : Map A B.lab)
    (x : State G A) (y : State G B.lab) {s t : ℝ} (ht : t ≤ s) :
    disp B f (warm x s) (warm y t) ≤ disp B f x y :=
  warm_pair_le (disp B f) (continuous_fst.disp B f continuous_snd)
    (fun _ _ _ _ _ => disp_interp_le _ _ _ _ _ _)
    (fun _ _ h => (emit_anchor _ _ _ h).disp_zero) x y ht

lemma Emit.mono {f : Map A B.lab} {x : State G A} {y : State G B.lab}
    (h : Emit B f x y) {s t : ℝ} (ht : t ≤ s) :
    Emit B f (EN.warm x s) (EN.warm y t) := by
  rw [← disp_eq_zero]
  exact le_antisymm ((disp_warm_le _ _ _ _ ht).trans_eq h.disp_zero) (disp_nonneg ..)

end Monotonicity

end OAI.NumberTheory.Langlands.EN
