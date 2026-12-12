import OAI.Geometry.ExoticSphere.Western.RoundedCaps
import OAI.Geometry.ExoticSphere.Western.TorusShear

/-!
Concatenating short angular arcs joins paired caps into an embedded hoop.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.ThroughLinks.CrossingChart
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Skein.FramedCurve
open Manifold.Surface (smoothCircle)

open Manifold.PlanarIsotopy (spin_add spin_sub spin_ne)

variable {x y : ℝ}

lemma eq_of_spin (E : spin x = spin y) (h : |x-y| < 1) : x = y := by
  obtain ⟨l, r⟩ := abs_lt.mp h
  rcases lt_trichotomy x y with lt|rfl|gt
  · exact (spin_ne lt (by linarith) E).elim
  · rfl
  · exact (spin_ne gt (by linarith) E.symm).elim

lemma arg_of_spin {a r} (hne : r ≠ 0)
    (E : spin (a+r*x) = spin (a+r*y))
    (h : |r| * |x-y| < 1) : x = y := by
  have H := eq_of_spin E (by rwa [add_sub_add_left_eq_sub, ← mul_sub, abs_mul])
  exact mul_left_cancel₀ hne (add_left_cancel H)

def arc (z e : ℝ) (p : ℝ → Torus) (t : ℝ) : NodeCoordinates := (p t, capHeight z e t)

def trim (z e : ℝ) (p : ℝ → Torus) (w : ℝ) := arc z e p ∘ widthParam w

variable {z e w t : ℝ} {p : ℝ → Torus}

lemma trim_gap (he : Sign e) (hw : stepRadius ≤ w) (ht : t ∈ seg) :
    |(trim z e p w t).2 - z| ≤ w := by
  change |capHeight z e (widthParam w t)-z| ≤ w
  rw [capHeight_gap he, roundedAbs_le hw]
  exact (widthParam_le w ht).trans_eq (abs_of_pos (stepRadius_pos.trans_le hw))

lemma trim_lt (he : Sign e) (hw : stepRadius ≤ w) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |(trim z e p w t).2 - z| < w := by
  have pos := stepRadius_pos.trans_le hw
  change |capHeight z e (widthParam w t)-z| < w
  rw [capHeight_gap he, roundedAbs_lt hw]
  exact (widthParam_lt pos.ne' ht).trans_le (abs_of_pos pos).le

lemma trim_image (he : Sign e) (hw : stepRadius ≤ w) (q : NodeCoordinates) :
    q ∈ trim z e p w '' seg ↔ q.1 ∈ capSlices z e p q.2 ∧ |q.2-z| ≤ w := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨widthParam w t, rfl, rfl⟩, trim_gap he hw ht⟩
  · rcases q with ⟨u, s⟩
    change u ∈ capSlices z e p s ∧ |s-z| ≤ w → _
    rintro ⟨⟨t, rfl, rfl⟩, k⟩
    rw [capHeight_gap he, roundedAbs_le hw] at k
    obtain ⟨v, hv, rfl⟩ :=
      widthParam_surj (stepRadius_pos.trans_le hw).ne' (k.trans (le_abs_self w))
    exact ⟨v, hv, rfl⟩

lemma angularChange_trim {angle : NodeCoordinates → Circle} {r} (f : ℝ → ℝ) (hf : Continuous f)
    (k : ∀ t s, angle (p t, s) = spin (f t))
    (hr : f w - f (-w) = r) :
    AngularChange (angle ∘ trim z e p w) r :=
  ⟨f ∘ widthParam w, (hf.comp (widthParam_continuous w)).continuousOn, fun _ _ => (k ..).symm,
    by rwa [comp_apply,comp_apply,widthParam_zero,widthParam_one]⟩

/-- Data for one arch. -/
structure AngularArc (angle : NodeCoordinates → Circle) (p : ℝ → Torus)
    (a b : Torus) (r d : ℝ) : Prop where
  smoothAt (t : ℝ) : SmoothAt R (smoothCircle.prod smoothCircle) p t
  deep : stepRadius ≤ d
  tails : Tails p d a b
  ne : r ≠ 0
  short : |r| < 1
  phase : ∃ c, ∀ t s, angle (p t, s) = spin (c + r * smoothStep t)

namespace AngularArc
variable {angle : NodeCoordinates → Circle} {a b : Torus} {r d : ℝ}

lemma rev (h : AngularArc angle p a b r d) :
    AngularArc angle (fun t => p (-t)) b a (-r) d where
  smoothAt _ := (h.smoothAt _).comp smoothAt_id.neg
  deep := h.deep
  tails := h.tails.rev
  ne := neg_ne_zero.mpr h.ne
  short := by simpa using h.short
  phase := by
    obtain ⟨c, k⟩ := h.phase
    refine ⟨c+r, fun t s => ?_⟩
    rw [k, smoothStep_neg]
    congr 1
    ring

lemma arc_smoothAt (h : AngularArc angle p a b r d) (z e t) :
    SmoothAt R node (arc z e p) t :=
  (h.smoothAt t).pair (capHeight_smoothAt ..)

lemma arc_inj (h : AngularArc angle p a b r d) (he : Sign e) (z) :
    Injective (projection angle ∘ arc z e p) := by
  intro t u eq
  change (angle (p t, capHeight z e t), capHeight z e t) =
    (angle (p u, capHeight z e u), capHeight z e u) at eq
  obtain ⟨c, k⟩ := h.phase
  rw [k, k, Prod.mk.injEq] at eq
  refine smoothStep_monotoneTransition.pair_inj he (arg_of_spin h.ne eq.1 ?_) eq.2
  apply lt_of_le_of_lt _ h.short
  apply mul_le_of_le_one_right (abs_nonneg _)
  obtain ⟨l₁, r₁⟩ := smoothStep_seg t
  obtain ⟨l₂, r₂⟩ := smoothStep_seg u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma arc_imm (h : AngularArc angle p a b r d) (he : Sign e) (z) (t : ℝ) :
    ImmersionAt R ThroughLinks.Cylinder (projection angle ∘ arc z e p) t := by
  obtain ⟨c, k⟩ := h.phase
  have m (x) : ImmersionAt R smoothCircle (fun x : ℝ => spin (c + r*x)) x :=
    (spin_here _).immersionAt.comp (imm_affine _ h.ne _)
  rw [show projection angle ∘ arc z e p =
    fun t => (spin (c + r * smoothStep t), capHeight z e t) from
      funext fun t => Prod.ext (k ..) rfl]
  have hsmooth := ((m _).smoothAt.comp (smoothStep_smoothAt t)).pair (capHeight_smoothAt z e t)
  rcases lt_or_ge |t| stepRadius with lt|ge
  · exact ImmersionAt.of_comp (g := Prod.fst) ((m _).comp (smoothStep_monotoneTransition.imm lt))
      hsmooth smoothAt_fst
  · exact ImmersionAt.of_comp (g := Prod.snd) (capHeight_imm he z ge) hsmooth smoothAt_snd

lemma width_pos (h : AngularArc angle p a b r d) (hw : d < w) : 0 < w :=
  (stepRadius_pos.trans_le h.deep).trans hw

lemma trim_smoothAt (h : AngularArc angle p a b r d) (hw : d < w) (z e t) :
    SmoothAt R node (trim z e p w) t :=
  (h.arc_smoothAt ..).comp (widthParam_imm (h.width_pos hw).ne' _).smoothAt

lemma trim_inj (h : AngularArc angle p a b r d) (hw : d < w) (he : Sign e) (z) :
    Injective (projection angle ∘ trim z e p w) :=
  (h.arc_inj he z).comp (widthParam_inj (h.width_pos hw).ne')

lemma trim_imm (h : AngularArc angle p a b r d) (hw : d < w) (he : Sign e) (z t) :
    ImmersionAt R ThroughLinks.Cylinder (projection angle ∘ trim z e p w) t :=
  (h.arc_imm he z _).comp (widthParam_imm (h.width_pos hw).ne' _)

lemma angularChange (h : AngularArc angle p a b r d) (hw : d < w) (z e) :
    AngularChange (angle ∘ trim z e p w) r := by
  obtain ⟨c, k⟩ := h.phase
  refine angularChange_trim (fun t => c + r * smoothStep t)
    (continuous_const.add (continuous_const.mul smoothStep_smooth.continuous)) k ?_
  rw [smoothStep_right (h.deep.trans hw.le), smoothStep_left (neg_le_neg (h.deep.trans hw.le))]
  ring

lemma trim_left (h : AngularArc angle p a b r d) (hw : d < w) (z e) :
    trim z e p w =ᶠ[𝓝 0] fun t => (a, z + e*w - e*(2*w)*t) := by
  filter_upwards [(widthParam_continuous w).continuousAt.eventually (eventually_lt_nhds
    (show widthParam w 0 < -d by rw [widthParam_zero]; exact neg_lt_neg hw))] with t ht
  rw [trim, comp_apply, arc, capHeight, roundedAbs_left (ht.le.trans (neg_le_neg h.deep)),
      h.tails.left _ ht.le]
  congr 1
  unfold widthParam
  ring

lemma trim_right (h : AngularArc angle p a b r d) (hw : d < w) (z e) :
    trim z e p w =ᶠ[𝓝 1] fun t => (b, z + e*w - e*(2*w)*(1-t)) := by
  filter_upwards [(widthParam_continuous w).continuousAt.eventually (eventually_gt_nhds
    (show d < widthParam w 1 by rwa [widthParam_one]))] with t ht
  rw [trim, comp_apply, arc, capHeight, roundedAbs_right (h.deep.trans ht.le),
      h.tails.right _ ht.le]
  congr 1
  unfold widthParam
  ring

end AngularArc

variable {c : Bool} {angle : NodeCoordinates → Circle} {d r : ℝ}

structure CapLayer (b : CappedSide c e angle) (T : HeightSlices) (z : ℝ) : Prop where
  span : ∀ y ∈ trace T, e*z < e*y.2
  trace : b.trace = trace T ∩ slab

def unionSlices (A B : HeightSlices) : HeightSlices := fun s => A s ∪ B s

lemma trace_merge (A B) : trace (unionSlices A B) = trace A ∪ trace B := rfl

variable {T B : HeightSlices} {P : CappedSide c (-1) yProj} {Q : CappedSide c 1 angle}

lemma CapLayer.empty_left {s} (h : CapLayer P T z) (hs : z ≤ s) : T s = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have l := h.span (x, s) hx
  dsimp at l
  linarith

lemma CapLayer.lower (h : CapLayer P T z) (y) (hy : y ∈ P.trace) : y.2 < z := by
  rw [h.trace] at hy
  linarith [h.span y hy.1]

lemma CapLayer.upper (h : CapLayer Q B z) (y) (hy : y ∈ Q.trace) : z < y.2 := by
  rw [h.trace] at hy
  linarith [h.span y hy.1]

def CapLayer.split (h : CapLayer P T z) (k : CapLayer Q B z) (hz : |z| ≤ 1/2) :
    SplitView c angle (CrossingChart.trace (unionSlices T B)) where
  lowerSide := P
  upperSide := Q
  level := z
  bound := hz
  lower := h.lower
  upper := k.upper
  window y hy := by rw [h.trace,k.trace,trace_merge]; simp [hy]

lemma capSlices_advance (he : Sign e) {s : ℝ} {y} (hy : y ∈ capSlices z e p s) :
    e*z < e*s := by
  rcases he with rfl|rfl
  · simpa using capSlices_plus hy
  · simpa using capSlices_minus hy

lemma AngularArc.capLayer (h : AngularArc angle p p₀ (p₁ c) r d)
    (he : Sign e) (hz : |z| < 1) (hw : d < w) (endpt : z + e*w = e) :
    ∃ b : CappedSide c e angle, CapLayer b (capSlices z e p) z ∧ b.extra = ∅ ∧
      AngularChange (angle ∘ b.cap.arc) r ∧ b.cap.arc = trim z e p w := by
  obtain ⟨zl, zu⟩ := abs_lt.mp hz
  have wp := mul_pos two_pos (h.width_pos hw)
  have dw := h.deep.trans hw.le
  let a : Cap c e angle := {
    arc := trim z e p w
    smooth := fun _ _ => h.trim_smoothAt hw ..
    left := ⟨_, wp, by simpa only [endpt] using h.trim_left hw z e⟩
    right := ⟨_, wp, by simpa only [endpt] using h.trim_right hw z e⟩
    inside := by
      intro t ht
      obtain ⟨l, u⟩ := abs_lt.mp (trim_lt (z := z) (p := p) he dw ht)
      have k := (trim_image he dw (trim z e p w t)).mp
        ⟨t, Ioo_subset_Icc_self ht, rfl⟩
      have v := capSlices_advance he k.1
      rcases he with rfl|rfl <;> constructor <;> linarith
    simple := ⟨fun _ _ => h.trim_imm hw he _ _, (h.trim_inj hw he z).injOn⟩
    short := ⟨r, h.short, h.angularChange hw z e⟩
  }
  let b : CappedSide c e angle := ⟨a,∅, .inl rfl, fun _ hx => hx.elim⟩
  refine ⟨b, ⟨fun _ hx => capSlices_advance he hx, ?_⟩, rfl, h.angularChange hw z e, rfl⟩
  change trim z e p w '' seg ∪ ∅ = _
  rw [union_empty]
  ext y
  rw [trim_image he dw, abs_le]
  apply and_congr_right
  intro hy
  have v := capSlices_advance he hy
  rcases he with rfl|rfl <;> constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith

lemma AngularArc.capLayer_rev (h : AngularArc angle p (p₁ c) p₀ r d)
    (he : Sign e) (hz : |z| < 1) (hw : d < w) (endpt : z + e*w = e) :
    ∃ b : CappedSide c e angle, CapLayer b (capSlices z e p) z ∧ b.extra = ∅ ∧
      AngularChange (angle ∘ b.cap.arc) (-r) := by
  obtain ⟨b, D, E, t, _⟩ := h.rev.capLayer he hz hw endpt
  rw [capSlices_rev] at D
  exact ⟨b, D, E, t⟩

structure IntermediateCircle (angle : NodeCoordinates → Circle) (T : HeightSlices) (l u : ℝ) :
    Prop where
  lt : l < u
  span : ∀ y ∈ trace T, y.2 ∈ Ioo l u
  exists_circle : ∃ a : ProjectedCircle angle, a.arc '' seg = trace T

lemma CapLayer.extend {z' l u} {b : CappedSide c e angle} (h : CapLayer b T z) (he : b.extra = ∅)
    (k : IntermediateCircle angle B l u) (place : (e = 1 ∧ z = u ∧ z' = l) ∨
        (e = -1 ∧ z = l ∧ z' = u)) :
    ∃ b' : CappedSide c e angle, CapLayer b' (unionSlices T B) z' ∧ b'.cap = b.cap := by
  obtain ⟨a, E⟩ := k.exists_circle
  let b' : CappedSide c e angle := {
    cap := b.cap
    extra := CrossingChart.trace B
    state := Or.inr ⟨a, E.symm⟩
    separate := by
      intro y hy t ht
      obtain ⟨lo, hi⟩ := k.span y hy
      have H : b.cap.arc t ∈ b.trace := Or.inl ⟨t, ht, rfl⟩
      rw [h.trace] at H
      have := h.span _ H.1
      rcases place with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> linarith
  }
  refine ⟨b', ⟨?_, ?_⟩, rfl⟩
  · rw [trace_merge]
    rintro y (hy|hy)
    · have := h.span y hy
      rcases place with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> linarith [k.lt]
    · obtain ⟨lo, hi⟩ := k.span y hy
      rcases place with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> linarith
  · have sub : CrossingChart.trace B ⊆ slab :=
      E ▸ a.inside.image_subset.trans core_slab
    rw [trace_merge, union_inter_distrib_right, ← h.trace,
      CappedSide.trace, CappedSide.trace, he, union_empty, inter_eq_left.mpr sub]

/-! ## Concatenation -/

section
variable {X Y : Type} {f g : ℝ → X}

def concat (f g : ℝ → X) (t : ℝ) := if t ≤ 1/2 then f (2*t) else g (2*t-1)

lemma post_concat (a : X → Y) :
    a ∘ concat f g = concat (a ∘ f) (a ∘ g) := by
  funext t
  rw [comp_apply, concat, concat]
  split <;> rfl

lemma concat_left (ht : t ≤ 1/2) : concat f g t = f (2*t) := ite_eq_left ht

lemma concat_right (h : f 1 = g 0) (ht : 1/2 ≤ t) : concat f g t = g (2*t-1) := by
  rcases ht.eq_or_lt with rfl|lt
  · rw [concat_left le_rfl, show (2 : ℝ)*(1/2) = 1 by norm_num, sub_self, h]
  exact ite_eq_right lt.not_ge

lemma concat_zero : concat f g 0 = f 0 := by rw [concat_left (by norm_num), mul_zero]

lemma concat_one : concat f g 1 = g 1 := by norm_num [concat]

lemma segL (h : t ∈ seg) (ht : t ≤ 1/2) : 2*t ∈ seg :=
  ⟨by linarith [h.1], by linarith⟩

lemma segR (h : t ∈ seg) (ht : 1/2 ≤ t) : 2*t-1 ∈ seg :=
  ⟨by linarith, by linarith [h.2]⟩

lemma concat_image (h : f 1 = g 0) :
    concat f g '' seg = f '' seg ∪ g '' seg := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    rcases le_total t (1/2) with l|r
    · exact Or.inl ⟨_, segL ht l, (concat_left l).symm⟩
    · exact Or.inr ⟨_, segR ht r, (concat_right h r).symm⟩
  · rintro _ (⟨t,⟨l,r⟩,rfl⟩|⟨t,⟨l,r⟩,rfl⟩)
    · refine ⟨t/2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [concat_left (by linarith), show 2*(t/2) = t by ring]
    · refine ⟨(t+1)/2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [concat_right h (by linarith), show 2*((t+1)/2)-1 = t by ring]

lemma concat_inj (h : f 1 = g 0) (hf : Injective f) (hg : Injective g)
    (sep : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ seg, f t ≠ g u) :
    InjOn (concat f g) (Ioc 0 1) := by
  rintro t ⟨t₀, t₁⟩ u ⟨u₀, u₁⟩ k
  rcases lt_or_ge t (1/2) with l|r <;> rcases lt_or_ge u (1/2) with l'|r'
  · rw [concat_left l.le, concat_left l'.le] at k
    linarith [hf k]
  · rw [concat_left l.le, concat_right h r'] at k
    exact (sep _ ⟨by linarith, by linarith⟩ _ (segR ⟨u₀.le, u₁⟩ r') k).elim
  · rw [concat_right h r, concat_left l'.le] at k
    exact (sep _ ⟨by linarith, by linarith⟩ _ (segR ⟨t₀.le, t₁⟩ r) k.symm).elim
  · rw [concat_right h r, concat_right h r'] at k
    linarith [hg k]

def SmoothJoin (f g : ℝ → X) := g =ᶠ[𝓝 0] fun t => f (t+1)

lemma SmoothJoin.eq (h : SmoothJoin f g) : f 1 = g 0 := by
  unfold SmoothJoin at h
  simpa using h.eq_of_nhds.symm

lemma SmoothJoin.post (h : SmoothJoin f g) (a : X → Y) : SmoothJoin (a ∘ f) (a ∘ g) :=
  EventuallyEq.fun_comp h a

lemma SmoothJoin.germ (h : SmoothJoin f g) (t : ℝ) :
    ((fun x => f (2*x)) =ᶠ[𝓝 t] concat f g) ∨
    ((fun x => g (2*x-1)) =ᶠ[𝓝 t] concat f g) := by
  rcases lt_trichotomy t (1/2) with l|rfl|r
  · exact Or.inl ((eventually_lt_nhds l).mono fun _ l' => (concat_left l'.le).symm)
  · left
    have k : Tendsto (fun x : ℝ => 2*x-1) (𝓝 (1/2)) (𝓝 0) := by
      rw [show (0 : ℝ) = 2*(1/2)-1 by norm_num]
      exact ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
    filter_upwards [k.eventually h] with x hx
    rw [concat]
    split
    · rfl
    · simpa using hx.symm
  · exact Or.inr ((eventually_gt_nhds r).mono fun _ r' => (concat_right h.eq r'.le).symm)

lemma concat_seam (h : SmoothJoin g f) :
    concat f g =ᶠ[𝓝 0] fun t => concat f g (t+1) := by
  have k : Tendsto (fun x : ℝ => 2*x) (𝓝 0) (𝓝 0) := by
    simpa using! ((continuous_const (y := (2 : ℝ))).mul continuous_id).continuousAt
      (x := (0 : ℝ)) |>.tendsto
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ)/2 < 0 by norm_num)
    (show (0:ℝ)<1/2 by norm_num), k.eventually h] with t ht eq
  rw [concat_left ht.2.le, concat, ite_eq_right (by linarith [ht.1]),
    show 2*(t+1)-1 = 2*t+1 by ring]
  exact eq

end

lemma imm_double (t : ℝ) : ImmersionAt R R (fun x : ℝ => 2*x) t :=
  imm_of_deriv (by fun_prop) (by simp)

lemma imm_double_sub_one (t : ℝ) : ImmersionAt R R (fun x : ℝ => 2*x-1) t :=
  imm_of_deriv (by fun_prop) (by simp)

variable {n : ℕ} {M : OpenManifold n}

lemma SmoothJoin.smoothAt {f g : ℝ → M.X} (h : SmoothJoin f g)
    (hf : ∀ t, SmoothAt R M f t) (hg : ∀ t, SmoothAt R M g t) (t) :
    SmoothAt R M (concat f g) t := by
  rcases h.germ t with l|r
  · exact ((hf _).comp (imm_double _).smoothAt).congr l
  · exact ((hg _).comp (imm_double_sub_one _).smoothAt).congr r

lemma SmoothJoin.imm {f g : ℝ → M.X} (h : SmoothJoin f g)
    (hf : ∀ t, ImmersionAt R M f t) (hg : ∀ t, ImmersionAt R M g t) (t) :
    ImmersionAt R M (concat f g) t := by
  rcases h.germ t with l|r
  · exact ((hf _).comp (imm_double _)).congr l
  · exact ((hg _).comp (imm_double_sub_one _)).congr r

lemma concat_continuous {f g : ℝ → ℝ} (h : f 1 = g 0)
    (hf : ContinuousOn f seg) (hg : ContinuousOn g seg) :
    ContinuousOn (concat f g) seg := by
  have L : ContinuousOn (concat f g) (seg ∩ Iic (1/2)) :=
    ((hf.comp (by fun_prop) (fun _ ht => segL ht.1 ht.2))).congr
      (fun _ ht => concat_left ht.2)
  have R : ContinuousOn (concat f g) (seg ∩ Ici (1/2)) :=
    ((hg.comp (by fun_prop) (fun _ ht => segR ht.1 ht.2))).congr
      (fun _ ht => concat_right h ht.2)
  apply (L.union_of_isClosed R (isClosed_Icc.inter isClosed_Iic)
    (isClosed_Icc.inter isClosed_Ici)).mono
  intro t ht
  rcases le_total t (1/2) with l|r
  · exact Or.inl ⟨ht, l⟩
  · exact Or.inr ⟨ht, r⟩

lemma angularChange_concat {f g : ℝ → Circle} {s} (h : f 1 = g 0)
    (hf : AngularChange f r) (hg : AngularChange g s) :
    AngularChange (concat f g) (r+s) := by
  obtain ⟨a, ca, ea, rfl⟩ := hf
  obtain ⟨b, cb, eb, rfl⟩ := hg
  let b' t := b t + (a 1 - b 0)
  have eb' : EqOn (spin ∘ b') g seg := by
    have k : spin (a 1) = spin (b 0) :=
      (ea seg_one).trans (h.trans (eb seg_zero).symm)
    intro t ht
    dsimp [b']
    rw [spin_add, spin_sub, k, div_self', mul_one]
    exact eb ht
  have h' : a 1 = b' 0 := by unfold b'; ring
  refine ⟨concat a b', concat_continuous h' ca (cb.add continuousOn_const), ?_, ?_⟩
  · intro t ht
    rcases le_total t (1/2) with l|r
    · rw [comp_apply, concat_left l, concat_left l]
      exact ea (segL ht l)
    · rw [comp_apply, concat_right h' r, concat_right h r]
      exact eb' (segR ht r)
  · rw [concat_one, concat_zero]
    unfold b'
    ring

variable {a b : Torus} {q : ℝ → Torus} {s l u m : ℝ}

lemma AngularArc.smoothJoin (hp : AngularArc angle p a b r d) (hq : AngularArc angle q b a s d)
    {f : ℝ} (hf : e + f = 0)
    (hw : d < w) (meet : l + e*w = u + f*w) :
    SmoothJoin (trim l e p w) (trim u f q w) := by
  have k : Tendsto (fun x : ℝ => x+1) (𝓝 0) (𝓝 1) := by
    simpa using! (continuous_id.add (continuous_const (y := (1 : ℝ)))).continuousAt
      (x := (0 : ℝ)) |>.tendsto
  unfold SmoothJoin
  filter_upwards [k.eventually (hp.trim_right hw l e), hq.trim_left hw u f] with t H K
  rw [K, H, meet, show e = -f by linarith]
  congr 1
  ring

def pairedCaps (l m u : ℝ) (p q : ℝ → Torus) : HeightSlices :=
  spliceAt m (capSlices l 1 p) (capSlices u (-1) q)

lemma pairedCaps_span (hl : l < m) (hu : m < u) (y) (hy : y ∈ trace (pairedCaps l m u p q)) :
    y.2 ∈ Ioo l u := by
  change y.1 ∈ pairedCaps l m u p q y.2 at hy
  unfold pairedCaps spliceAt at hy
  split at hy
  case isTrue h => exact ⟨capSlices_plus hy,h.trans_lt hu⟩
  case isFalse h => exact ⟨hl.trans (not_le.mp h),capSlices_minus hy⟩

lemma pairedCaps_trace (hw : stepRadius ≤ w) (hl : l+w = m) (hu : u-w = m)
    (meet : capSlices l 1 p m = capSlices u (-1) q m) :
    trace (pairedCaps l m u p q) = trim l 1 p w '' seg ∪ trim u (-1) q w '' seg := by
  ext y
  rw [mem_union, trim_image sign_one hw, trim_image sign_neg_one hw, abs_le, abs_le]
  have wp := stepRadius_pos.trans_le hw
  change y.1 ∈ pairedCaps l m u p q y.2 ↔ _
  rw [pairedCaps, spliceAt]
  split
  case isTrue h =>
    constructor
    · intro a'
      have := capSlices_plus a'
      exact Or.inl ⟨a', by linarith, by linarith⟩
    rintro (⟨a',_⟩|⟨b',c',_⟩)
    · exact a'
    have e : y.2 = m := by linarith
    rwa [e, meet, ← e]
  case isFalse h =>
    constructor
    · intro b'
      have := capSlices_minus b'
      exact Or.inr ⟨b', by linarith, by linarith⟩
    rintro (⟨_,_,c'⟩|⟨b',_⟩)
    · exact (h (by linarith)).elim
    exact b'

lemma AngularArc.intermediateCircle (hp : AngularArc angle p a b r d)
    (hq : AngularArc angle q b a s d)
    (hw : d < w) (hl : l+w = m) (hu : u-w = m) (h₁ : -1 ≤ l) (h₂ : u ≤ 1)
    (total : r+s = 1) :
    IntermediateCircle angle (pairedCaps l m u p q) l u := by
  have meet : capSlices l 1 p m = capSlices u (-1) q m := by
    rw [capSlices_tail sign_one hp.deep hp.tails (by linarith),
        capSlices_tail sign_neg_one hq.deep hq.tails (by linarith), pair_comm]
  have wp := hp.width_pos hw
  have dw := hp.deep.trans hw.le
  let f := trim l 1 p w
  let g := trim u (-1) q w
  have k : SmoothJoin f g := hp.smoothJoin hq (by norm_num) hw (by linarith)
  have k' : SmoothJoin g f := hq.smoothJoin hp (by norm_num) hw (by linarith)
  have trace : concat f g '' seg = trace (pairedCaps l m u p q) :=
    (concat_image k.eq).trans (pairedCaps_trace dw hl hu meet).symm
  have span := pairedCaps_span (p := p) (q := q)
    (show l < m by linarith) (show m < u by linarith)
  let hoop : ProjectedCircle angle := {
    arc := concat f g
    smooth := fun _ _ => k.smoothAt (hp.trim_smoothAt hw _ _) (hq.trim_smoothAt hw _ _) _
    seam := concat_seam k'
    inside := by
      rw [mapsTo_iff_image_subset, trace]
      exact fun y hy => ⟨h₁.trans_lt (span y hy).1, (span y hy).2.trans_le h₂⟩
    projection_immersed := by
      rw [post_concat]
      exact fun _ _ => (k.post _).imm (hp.trim_imm hw sign_one _) (hq.trim_imm hw sign_neg_one _) _
    inj := by
      rw [post_concat]
      refine concat_inj (k.post _).eq (hp.trim_inj hw sign_one _) (hq.trim_inj hw sign_neg_one _) ?_
      intro i hi j hj E
      have lo : |(f i).2-l| < w := trim_lt sign_one dw hi
      have hi : |(g j).2-u| ≤ w := trim_gap sign_neg_one dw hj
      have eq : (f i).2 = (g j).2 := by have := congrArg Prod.snd E; exact this
      linarith [(abs_lt.mp lo).2, (abs_le.mp hi).1]
    angularChange := by
      rw [post_concat]
      exact total ▸ angularChange_concat (k.post _).eq (hp.angularChange hw _ _) (hq.angularChange hw _ _)
  }
  exact ⟨by linarith, span, hoop, trace⟩

end Western.ThroughLinks.CrossingChart

end

end OAI.Geometry.ExoticSphere
