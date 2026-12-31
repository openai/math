module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.SensorFold
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorConnect
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Affine presentations of panels

At each price there is a presentation of a triple by interpolating
placements and scores (up to interchangeability). Then squared
distance respects convexity across such triples.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Panel

open Bose Tensor _root_.Filter

variable {K : Type} [Field K] {T : Thermal K} {A : Lab finiteKit}

structure Affine (a b : ℝ) (x₁ x₂ x : Panel T A) : Prop where
  fund : x.fund = a * x₁.fund + b * x₂.fund
  blend (i : Index) (w : T.Sample i) :
    ∃ z₁ z₂ z,
      Same (T.p i w) (x₁.draw i.b (T.tag i w)) z₁ ∧
      Same (T.p i w) (x₂.draw i.b (T.tag i w)) z₂ ∧
      Same (T.p i w) (x.draw i.b (T.tag i w)) z ∧
      Sheet.Blend a b z₁ z₂ z

namespace Affine

variable {a b : ℝ} {x₁ x₂ x y₁ y₂ y : Panel T A}

lemma refl (hab : a + b = 1) (x : Panel T A) : Affine a b x x x :=
  ⟨by rw [← add_mul, hab, one_mul],
    fun _ _ => ⟨_,_,_,.refl _,.refl _,.refl _,.refl hab _⟩⟩

variable [SheetAPI] (fx : Affine a b x₁ x₂ x) (fy : Affine a b y₁ y₂ y)
  (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)

include fx fy ha hb hab

lemma bill (J i w) :
    x.bill y J i w ≤ (a:EReal) * x₁.bill y₁ J i w + (b:EReal) * x₂.bill y₂ J i w := by
  let := Fintype.ofFinite A
  obtain ⟨_,_,_,hx₁,hx₂,hx,bx⟩ := fx.blend i w
  obtain ⟨_,_,_,hy₁,hy₂,hy,by'⟩ := fy.blend i w
  have hp := T.law i w
  have hs := T.side i w
  rw [bill_eq, bill_eq, bill_eq, cost_connect_same hp hs _ hx hy,
    cost_connect_same hp hs _ hx₁ hy₁, cost_connect_same hp hs _ hx₂ hy₂]
  exact cost_connect_blend hp hs ha hb hab _ bx by'

lemma net (J i w) :
    x.net y J i w ≤ (a:EReal) * x₁.net y₁ J i w + (b:EReal) * x₂.net y₂ J i w := by
  have ha' : 0 ≤ (a:EReal) := by exact_mod_cast ha
  have hb' : 0 ≤ (b:EReal) := by exact_mod_cast hb
  simp only [Panel.net, sub_eq_add_neg]
  rw [EReal.left_distrib_of_nonneg_of_ne_top ha' (by simp),
    EReal.left_distrib_of_nonneg_of_ne_top hb' (by simp),
    add_add_add_comm]
  refine add_le_add (fx.bill fy ha hb hab J i w) ?_
  rw [fx.fund, fy.fund]
  apply le_of_eq
  simp only [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  linear_combination i.s * J * logCard A * hab

lemma dist [SensorAPI] {M : Model T}
    (hx : x.Valid M) (hy : y.Valid M)
    (hx₁ : x₁.Valid M) (hy₁ : y₁.Valid M) (hx₂ : x₂.Valid M) (hy₂ : y₂.Valid M) :
    dist (x.pt M) (y.pt M) ^ 2 ≤
      a * dist (x₁.pt M) (y₁.pt M) ^ 2 + b * dist (x₂.pt M) (y₂.pt M) ^ 2 := by
  refine (M.sensorLaw.convex (D := 0) hx hy hx₁ hy₁ hx₂ hy₂ ha hb hab ?_).trans_eq (add_zero _)
  intro ε hε
  filter_upwards [eventually_ge_atTop 0] with J hJ
  refine Eventually.of_forall fun i w => (fx.net fy ha hb hab J i w).trans ?_
  apply le_add_of_nonneg_right
  have := i.s_pos
  exact_mod_cast (show 0 ≤ (0+ε)/(2*i.s*J) by positivity)

end Affine
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Panel
end

/-!
# Straightening criterion for the fold

The two split halves are segments. A convexity inequality across
them suffices to give a segment as a whole: test squared distance to
the first endpoint, near the fold. Send the displacement to zero
and use CAT.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Topology _root_.Filter

lemma straighten {X : Type*} [MetricSpace X] [CAT0 X]
    (m p q : X) (he : dist m q = dist m p)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      2 * dist m p ^ 2 ≤ dist (interp m p t) p ^ 2 + dist (interp m q t) p ^ 2) :
    interp p q (1/2) = m := by
  have bd : (4 - 2 * 0) * dist m p ^ 2 ≤ dist p q ^ 2 := by
    have tend : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine le_of_tendsto ((tendsto_const_nhds.sub (tend.const_mul 2)).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (zero_lt_one' ℝ))] with t (ht : 0 < t) (ht' : t ≤ 1)
    have lo := h t ht.le ht'
    rw [dist_interp_right _ _ ht.le ht'] at lo
    have hi := dist_interp_sq_le m q p ht.le ht'
    rw [he, dist_comm q p] at hi
    apply le_of_mul_le_mul_left _ ht
    linear_combination lo + hi
  have hi := dist_interp_sq_le p q m (t := 1/2) (by norm_num) (by norm_num)
  rw [dist_comm p m, dist_comm q m, he] at hi
  exact dist_eq_zero.mp (by nlinarith)

namespace WeightMonodromy.Thread

open Bose MT Analysis.Langlands.Square EN _root_.MeasureTheory

variable {K : Type} {G : Geo finiteKit}

namespace Input

variable [Field K] [PictureAPI] {T : Thermal K} (C : Input T G)
  (X : Lab finiteKit) {y : T.Tag → X → K}
  {q} (hy : T.Slot q y) {a} {f : ℂ → ℝ} (hf : Band a (q*a) f)

include hy hf

lemma film_shadow :
    C.Film (C.ray X 0 (shadow f) y) (fun t => T.sensorOne X (Body.square t) f y) :=
  C.pictureLaw.film X hy (p := 0) (.const _)
    ((eventually_ge_atTop 0).mono (fun t ht i hi => by simp [Body.square_apply _ ht,D_dir hi]))
    (fun _ => ⟨a,hf⟩) (fun _ => .rfl)

lemma metric_shadow [SensorAPI] {g} (hg : Band a (q*a) g) :
    dist (C.ray X 0 (shadow f) y) (C.ray X 0 (shadow g) y) ^ 2 =
      (∫ v, (f v - g v)^2 ∂slice) / area := by
  apply tendsto_nhds_unique (C.pictureLaw.film_metric
    (C.film_shadow X hy hf) (C.film_shadow X hy hg))
  simp_rw [C.M.sensorLaw.metricOne X hy _ _ hf hg]
  simp [excessEnergy]

end Input

namespace Fold

variable [NormedField K]
variable {T : Thermal K} {X : Lab finiteKit} {A : ALab finiteKit}
  (F : Fold T X A) (C : Input T G)

def arm (t : ℝ) : State G (X.prod A.lab) :=
  C.ray X 0 (shadow (F.lo t)) F.y ⊗ₑ C.ray A.lab 0 (shadow (F.hi t)) F.z

variable [PictureAPI] {s t : ℝ}

lemma film (ht : |t| ≤ 1) :
    C.Film (F.arm C t) (fun n => F.split (Body.square n) t) :=
  C.pictureLaw.film_prod
    (C.film_shadow X F.hy (F.lo_band ht))
    (C.film_shadow _ F.hz (F.hi_band ht))

variable [SensorAPI]

private lemma metric (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    dist (F.arm C s) (F.arm C t) ^ 2 =
      (t-s)^2 * (2 * ((∫ v, F.half v ^ 2 ∂slice) / area)) := by
  rw [arm, arm, dist_tens_sq, C.metric_shadow _ F.hy (F.lo_band hs) (F.lo_band ht),
    C.metric_shadow _ F.hz (F.hi_band hs) (F.hi_band ht)]
  have hl (v) : (F.lo s v - F.lo t v)^2 = (t-s)^2 * F.half v ^ 2 := by rw [lo, lo]; ring
  have hh (v) : (F.hi s v - F.hi t v)^2 = (t-s)^2 * F.half v ^ 2 := by
    rw [hi, hi, ← hl]; ring
  simp_rw [hl, hh, integral_const_mul]
  ring

lemma arm_eq (ht : 0 ≤ t) (ht' : t ≤ 1) :
    F.arm C t = interp (F.arm C 0) (F.arm C 1) t := by
  have ha : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
  have h0 : |(0:ℝ)| ≤ 1 := by norm_num
  have h1 : |(1:ℝ)| ≤ 1 := by norm_num
  refine eq_interp ht ht' ?_ ?_
  · apply le_of_sq_le_sq _ (mul_nonneg ht dist_nonneg)
    rw [metric F C ha h0, mul_pow, metric F C h0 h1]
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr ht') dist_nonneg)
    rw [metric F C ha h1, mul_pow, metric F C h0 h1]
    exact le_of_eq (by ring)

lemma midpoint_of_test
    (he : push F.gate.symm (F.arm C 0) = F.arm C 0)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      2 * dist (F.arm C 0) (F.arm C 1) ^ 2 ≤
      dist (F.arm C t) (F.arm C 1) ^ 2 +
      dist (push F.gate.symm (F.arm C t)) (F.arm C 1) ^ 2) :
    interp (F.arm C 1) (push F.gate.symm (F.arm C 1)) (1/2) = F.arm C 0 := by
  apply straighten
  · nth_rw 1 [← he]
    exact dist_push ..
  · intro t ht ht'
    simpa only [F.arm_eq C ht ht', push_interp, he] using h t ht ht'

end Fold

namespace Input

variable [Tensor.SheetAPI] [SensorAPI] [PictureAPI]
  [Field K] {T : Thermal K} {C : Input T G}
  {A : Lab finiteKit} {p q m y : State G A}
  {F H R S : ℝ → Panel T A}

lemma Film.mid_test (hp : C.Film p F) (hq : C.Film q H) (hm : C.Film m R)
    (ha : ∀ t, Panel.Affine (1/2) (1/2) (F t) (H t) (R t))
    (hy : C.Film y S) :
    2 * dist m y ^ 2 ≤ dist p y ^ 2 + dist q y ^ 2 := by
  apply le_of_tendsto_of_tendsto ((C.pictureLaw.film_metric hm hy).const_mul 2)
    ((C.pictureLaw.film_metric hp hy).add (C.pictureLaw.film_metric hq hy))
  filter_upwards [hp, hq, hm, hy] with t hp hq hm hy
  have e : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have a : (0:ℝ) ≤ 1/2 := by norm_num
  have h := (ha t).dist (.refl e (S t)) a a e hm.1 hy.1 hp.1 hy.1 hq.1 hy.1
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ area_pos.le
  linear_combination 2*h
end Input

namespace Fold

variable [NormedField K]
variable {T : Thermal K} {X : Lab finiteKit} {A : ALab finiteKit}
  (F : Fold T X A) [ReadAPI] [ChordAPI] [BetaAPI]

lemma split_affine {t : ℝ} (ht : |t| ≤ 1) (ht0 : 0 ≤ t) (B : Body) :
    Panel.Affine (1/2) (1/2) (F.split B t) ((F.split B t).gate F.gate.symm) (F.split B 0) where
  fund := by
    rw [Panel.gate]
    dsimp only
    rw [F.fund B (by norm_num : |(0:ℝ)| ≤ 1), F.fund B ht]
    ring
  blend i w := by
    obtain ⟨_,_,_,p,q,m,h⟩ := F.blend B i w ht
    have law := fun s : Back Space K (X.prod A.lab → K) =>
      ReadAPI.law (T.law i w) (T.side i w) i.b_pos s
    exact ⟨_,_,_,
      (F.split_pos B i w ht ht0).same p law (fun _ => Iff.rfl),
      (F.split_neg B i w ht ht0).same q law (fun _ => Iff.rfl),
      (F.split_pos B i w (by norm_num) le_rfl).same m law (fun _ => Iff.rfl),
      h⟩

variable [Tensor.SheetAPI] [SensorAPI] [PictureAPI] (C : Input T G)

/-- Proof the bend is genuine: use the unsplit affine presentations
for tests across the two segments. -/
theorem midpoint :
    interp (F.arm C 1) (push F.gate.symm (F.arm C 1)) (1/2) = F.arm C 0 := by
  have mid := F.film C (t := 0) (by norm_num)
  apply midpoint_of_test
  · have gated := C.pictureLaw.film_gate mid F.gate.symm
    have h := mid.mid_test gated mid (fun _ => F.split_affine (by norm_num) le_rfl _) gated
    rw [dist_self] at h
    symm
    exact dist_eq_zero.mp (by nlinarith)
  · intro t ht ht'
    have ha : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
    have f := F.film C ha
    exact f.mid_test (C.pictureLaw.film_gate f _) mid (fun _ => F.split_affine ha ht _)
      (F.film C (by norm_num))

end Fold
end WeightMonodromy.Thread
end OAI.NumberTheory.Langlands
