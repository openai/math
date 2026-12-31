module

public import OAI.NumberTheory.Langlands.BlochKato.CoreAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.MeasAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunFlag
public import OAI.NumberTheory.Langlands.FlagScore
public import OAI.NumberTheory.Langlands.BlochKato.Gauge.Reads.GaugeTop

/-!
# Weighted gauge readings

A weight that integrates gauge readings of all scalars can also integrate
all distances between model points, hence interactions with model points.
The latter integrals on scores are Lipschitz; the lemma `Jpt_point` also displays
them as responses. Includes scope measurability for
gauges and rays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section _root_.MeasureTheory _root_.Filter TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable {Ω : Type} [MeasurableSpace Ω]

/-- Interaction at a gauge model point. -/
abbrev Gauge.Jpt (g : Gauge F) (x : Score2 F.Generic) (M) :=
  g.scope.J x (g.scope.pt M)

namespace Radar

open Analysis.Langlands

/-- Integrability test on scalars. -/
structure Weighs (g : Ω → Gauge F) (μ : Measure Ω) (k : Ω → ℝ) : Prop where
  meas : AEMeasurable k μ
  int (d) : Integrable (fun z => k z * (g z).val d) μ

variable {R : Radar F}

theorem Core.rel_rt (h : R.Core) : Weighs R.rel (kappa G) Age.rt where
  meas := Age.continuous_rt.measurable.aemeasurable
  int d := (B.age d).regular.integrable.congr (by
    filter_upwards [h.rel_val d] with z e
    rw [e]; rfl)

theorem Core.rel_weights (h : R.Core) (i : Bool) :
    Weighs R.rel (kappa G) (fun z => if i then Age.u z else 1) := by
  constructor
  · cases i
    · exact aemeasurable_const
    · exact Age.continuous_u.measurable.aemeasurable
  · intro d
    have : Integrable (fun z => (if i then Age.u z else 1) * B.age d z) (kappa G) := by
      cases i
      · simpa using (B.age d).integrable
      · exact (B.age d).integrable_u
    exact this.congr (by
      filter_upwards [h.rel_val d] with z e
      rw [e])

theorem Core.axis_weights (h : R.Core) (i) {p} (hp : p ∈ B.good) :
    Weighs (R.axis i p) (phaseMeasure G p) (fun _ => 1) where
  meas := aemeasurable_const
  int d := ((B.depth p (B.side i d)).integrable (B.m_le p)).congr (by
    filter_upwards [h.axis_val i hp d] with z e
    rw [one_mul, e])

theorem Core.recorded_ray (h : R.Core) {p} (hp : p ∈ B.good) {s} (hs : 0 < s) :
    Scope.Recorded (R.ray p s) (legMeasure G p) where
  valid := h.ray_valid hp hs
  sees _ _ := rfl
  good _ _ := rfl
  meas x hx := by
    cases isEmpty_or_nonempty (PhasePair G p) with
    | inl h => exact aemeasurable_const (b := (0 : ℝ)) |>.congr (Eventually.of_forall isEmptyElim)
    | inr h' => exact h.ray_meas hp hs (hx (Classical.choice h'))
  split := ⟨_,aemeasurable_const (b:=0), Set.univ, by simp, by intros; exact ⟨rfl,rfl,rfl⟩⟩

variable {μ : Measure Ω} {g : Ω → Gauge F} {k : Ω → ℝ}

theorem Weighs.mul_bdd (w : Weighs g μ k) {l : Ω → ℝ} (hl : AEMeasurable l μ)
    {c : ℝ} (hb : ∀ᵐ z ∂μ, |l z| ≤ c) : Weighs g μ (fun z => k z * l z) where
  meas := w.meas.mul hl
  int d := ((w.int d).mul_bdd hl.aestronglyMeasurable hb).congr
    (Eventually.of_forall fun _ => mul_right_comm ..)

end Radar

theorem lip_integral_of_dist_bound {μ : Measure Ω} {T : Type*} [PseudoMetricSpace T] {f : T → Ω → ℝ}
    {b : Ω → ℝ} (hi : ∀ x, Integrable (f x) μ) (hb : Integrable b μ)
    (h : ∀ x y, ∀ᵐ z ∂μ, |f x z - f y z| ≤ b z * dist x y) :
    LipschitzWith (∫ z, b z ∂μ).toNNReal (fun x => ∫ z, f x z ∂μ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm_sub, ← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_of_norm_le (hb.mul_const _) (h x y)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg

variable [F.Sound] [Fam.OrdinaryAPI]

namespace Radar

variable {R : Radar F} {i : Bool} {μ : Measure Ω} {g : Ω → Gauge F} {k : Ω → ℝ}

theorem GaugeLaws.recorded (h : R.GaugeLaws i μ g) :
    Scope.Recorded (fun z => (g z).scope) μ where
  valid z := (h.reads z).valid
  sees _ _ := rfl
  good _ _ := rfl
  meas x _ := h.meas x
  split := by
    obtain ⟨u,t,ht,hut⟩ := h.unit
    refine ⟨t,ht.aemeasurable,_, hut, ?_⟩
    intro z hz y hy e
    have he : (g z).unit = (g y).unit := hz.trans ((congrArg u e).trans hy.symm)
    simp [Gauge.scope,Fam.totalScope,Fam.ordinary,he]

variable [Fam.BasicAPI] [Fam.PaintAPI] [Scope.RoomAPI] [Scope.MeasAPI]

namespace Weighs

theorem integrable_dist (w : Weighs g μ k) (h : R.GaugeLaws i μ g) (M N : F.Model) :
    Integrable (fun z => |k z| * dist ((g z).scope.pt M) ((g z).scope.pt N)) μ := by
  obtain ⟨a,-,la,-⟩ := (M ⊓ N).bounds
  obtain ⟨b,-,-,ub⟩ := (M ⊔ N).bounds
  refine (w.int ((-(a:B.D)) - (b:B.D))).norm.mono'
    (w.meas.norm.mul (h.recorded.obs.dist_pt M N)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  have pt (d) : (g z).scope.pt (F.line d) = shift ((g z).scope.pt F.free) ((g z).val d) := by
    have e : F.line d = twist d F.free := by rw [Fam.free, F.basic.twist_line, add_zero]
    rw [e]
    exact F.pf.global_twist (h.reads z) F.free d
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_nonneg dist_nonneg, abs_mul, map_sub]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have v := (h.reads z).valid
  have m : Monotone (g z).scope.pt := fun _ _ => v.pt_mono trivial trivial
  apply (BTMetric.dist_le_of_mem_Icc
    ⟨m (la.trans inf_le_left), m (le_sup_left.trans ub)⟩
    ⟨m (la.trans inf_le_right), m (le_sup_right.trans ub)⟩).trans
  rw [pt, pt, BTMetric.dist_shift_shift_self, v.fm.mass, Real.sqrt_one, one_mul]

theorem integrable_norm (w : Weighs g μ k) (h : R.GaugeLaws i μ g) (M : F.Model) :
    Integrable (fun z => |k z| * dist ((g z).scope.pt M) 0) μ :=
  (w.integrable_dist h M F.free).congr
    (Eventually.of_forall fun z => by simp only [(h.reads z).pt_free])

variable [Scope.SunAPI]

theorem integrable_Jpt (w : Weighs g μ k) (h : R.GaugeLaws i μ g) (x) (M : F.Model) :
    Integrable (fun z => k z * (g z).Jpt x M) μ := by
  refine ((w.integrable_norm h M).const_mul (dist x 0)).mono'
    (w.meas.mul (h.recorded.obs.J_pt x M)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_left_comm (dist x 0)]
  exact mul_le_mul_of_nonneg_left ((h.reads z).valid.sf.abs_J ..) (abs_nonneg _)

theorem lip_Jpt (w : Weighs g μ k) (h : R.GaugeLaws i μ g) (M : F.Model) :
    LipschitzWith (∫ z, |k z| * dist ((g z).scope.pt M) 0 ∂μ).toNNReal
      (fun x => ∫ z, k z * (g z).Jpt x M ∂μ) := by
  refine lip_integral_of_dist_bound (fun x => w.integrable_Jpt h x M)
    (w.integrable_norm h M) fun x y => Eventually.of_forall fun z => ?_
  rw [← mul_sub, abs_mul, mul_assoc, mul_comm _ (dist x y)]
  exact mul_le_mul_of_nonneg_left ((h.reads z).valid.sf.abs_J_left ..) (abs_nonneg _)

theorem Jpt_point (w : Weighs g μ k) (h : R.GaugeLaws i μ g) (M : F.Model)
    {n} (C : FlagChain F.Generic n) {s} (hs : Antitone s) :
    (∫ z, k z * (g z).Jpt (C.point s) M ∂μ) =
      ∑ i, s i * ((∫ z, k z * (g z).J (C.hi i) M ∂μ) -
        (∫ z, k z * (g z).J (C.lo i) M ∂μ)) := by
  have j x : Integrable (fun z => k z * (g z).J x M) μ := w.integrable_Jpt h _ _
  simp_rw [← integral_sub (j _) (j _), ← integral_const_mul]
  rw [← integral_finsetSum]
  · congr 1
    funext z
    unfold Gauge.Jpt Gauge.J
    rw [(h.reads z).valid.J_point C hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, mul_sub (k z)]
  exact fun _ _ => ((j _).sub (j _)).const_mul _

end Weighs
end Radar

end OAI.NumberTheory.Langlands.BlochKato
