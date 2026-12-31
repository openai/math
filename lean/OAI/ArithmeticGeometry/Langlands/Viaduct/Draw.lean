module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Film
public import OAI.NumberTheory.Langlands.UFrame.Spot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sigma
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse

/-!
# Frame spots and return germs

Draw calculation. Each spot (positive-mass point of the limiting
experiment, in the sense of closed supports) gives a return germ
at the specified time.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter _root_.MeasureTheory ArithmeticIntersections
open scoped Topology ENNReal

namespace Band

variable (I : Band) (n : ℕ) (B : Base)

private theorem weight_apply (E : Set (PPoint B.P)) :
    I.weight n B E =
      ∑ p ∈ I.win n, ENNReal.ofReal (deltaPrime p) * pLaw B.P p (Sigma.mk p ⁻¹' E) := by
  rw [weight, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Measure.smul_apply, (embedding_sigmaMk p).map_apply, smul_eq_mul]

theorem draw_le (E : Set (PPoint B.P)) :
    I.draw n B E ≤ ENNReal.ofReal ((I.mass n)⁻¹) * pBeta B.P E := by
  rw [draw, Measure.smul_apply, smul_eq_mul, weight_apply, pBeta_apply]
  exact mul_le_mul_right (ENNReal.sum_le_tsum _) _

theorem ae_draw : ∀ᵐ q ∂(I.draw n B), q.1 ∈ I.win n := by
  rw [ae_iff, draw, Measure.smul_apply, weight_apply]
  rw [Finset.sum_eq_zero, smul_zero]
  intro p hp
  simp [hp]

theorem mass_nn : 0 ≤ I.mass n :=
  Finset.sum_nonneg fun _ _ => (deltaPrime_positive _).le

private theorem weight_univ : I.weight n B Set.univ = ENNReal.ofReal (I.mass n) := by
  rw [weight_apply, mass, ENNReal.ofReal_sum_of_nonneg (fun _ _ => (deltaPrime_positive _).le)]
  simp

private theorem draw_univ : I.draw n B Set.univ =
    ENNReal.ofReal ((I.mass n)⁻¹ * I.mass n) := by
  rw [draw, Measure.smul_apply, weight_univ, smul_eq_mul, ENNReal.ofReal_mul' (I.mass_nn n)]

theorem draw_prob (h : 0 < I.mass n) : IsProbabilityMeasure (I.draw n B) :=
  ⟨by rw [draw_univ, inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]⟩

theorem draw_le_one : I.draw n B Set.univ ≤ 1 := by
  rcases (I.mass_nn n).eq_or_lt with h | h
  · simp [draw_univ, ← h]
  · exact (I.draw_prob _ _ h).measure_univ.le

instance : IsFiniteMeasure (I.draw n B) :=
  ⟨(I.draw_le_one ..).trans_lt ENNReal.one_lt_top⟩

theorem integral_draw {f : PPoint B.P → ℝ}
    (hf : Measurable f) (C : ℝ) (hb : ∀ q, ‖f q‖ ≤ C) :
    (∫ q, f q ∂(I.draw n B)) = (I.mass n)⁻¹ *
      ∑ p ∈ I.win n, deltaPrime p * ∫ e, f ⟨p, e⟩ ∂(pLaw B.P p) := by
  rw [draw, weight, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (I.mass_nn n)), smul_eq_mul,
    integral_finsetSum_measure]
  · congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (deltaPrime_positive p).le,
      smul_eq_mul, (embedding_sigmaMk p).integral_map]
  · exact fun p _ => (Integrable.of_bound hf.aestronglyMeasurable C
      (.of_forall hb)).smul_measure ENNReal.ofReal_ne_top

end Band

namespace FrameNo

abbrev k (i : FrameNo) : ℕ := i.1

abbrev j (i : FrameNo) : ℕ := i.2.1

abbrev n (i : FrameNo) : ℕ := i.2.2

end FrameNo

namespace Camera

variable (c : Camera) (B : Base)

theorem frame_n : Tendsto FrameNo.n c.frame.f c.U.f :=
  (c.V.prodSnd c.U).tendsto.comp (c.W.prodSnd _).tendsto

theorem frame_j : Tendsto FrameNo.j c.frame.f c.V.f :=
  (c.V.prodFst c.U).tendsto.comp (c.W.prodSnd _).tendsto

theorem frame_k : Tendsto FrameNo.k c.frame.f atTop :=
  (c.W.prodFst _).tendsto.mono_right c.thin

theorem of_inner {E : Type} [TopologicalSpace E] {f : FrameNo → E} {x : E}
    (h : ∀ k j, Tendsto (fun n => f (k,j,n)) c.U.f (𝓝 x)) :
    Tendsto f c.frame.f (𝓝 x) :=
  fun _ hs => eventually_frame.mpr (.of_forall fun k => .of_forall fun j => h k j hs)

abbrev Spot := c.frame.Spot (c.draw B)

theorem thick : c.frame.Thick (c.draw B) := by
  refine ⟨1, .of_forall fun i => ?_⟩
  rw [ENNReal.coe_one]
  exact Band.draw_le_one ..

instance (i) : IsFiniteMeasure (c.draw B i) := by unfold Camera.draw; infer_instance

variable [BandKit]

theorem draw_prob : ∀ᶠ i in c.frame.f, IsProbabilityMeasure (c.draw B i) := by
  apply eventually_frame.mpr
  exact .of_forall fun _ => .of_forall fun j => ((BandKit.tendsto_mass (c.band j)).mono_left
    c.center |>.eventually (lt_mem_nhds (Band.length_pos _))).mono fun _ => Band.draw_prob _ _ _

end Camera

/-- Frame with draw. -/
abbrev Scene (B : Base) := Σ _i : FrameNo, PPoint B.P

abbrev Scene.n {B : Base} (z : Scene B) := z.1.n

def Scene.index {B : Base} (z : Scene B) : PIndex B.P := (z.1.n, z.2)

namespace Camera.Spot

open MeasureTheory.Langlands

variable {c : Camera} {B : Base} (w : c.Spot B)

theorem along : Tendsto Scene.n w.f c.U.f := c.frame_n.comp w.fst

instance : w.u.CI :=
  ⟨Scene.n, w.along.mono_right c.center⟩

theorem tendsto_time :
    Tendsto (fun z : Scene B => pTime z.index) w.f (𝓝 c.s) := by
  have h : ∀ᶠ z : Scene B in w.f,
      pTime z.index ∈ Set.Icc (c.band z.1.j).lo (c.band z.1.j).hi := by
    refine w.of_ae (.of_forall fun i => ?_)
    exact ((c.band i.j).ae_draw i.n B).mono fun q hq => Band.sub _ ((Band.mem_win _).mp hq)
  have j := c.frame_j.comp w.fst
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (c.lo.comp j) (c.hi.comp j)
    (h.mono fun _ hz => hz.1) (h.mono fun _ hz => hz.2)

variable [BandKit]

/-- A spot gives a germ at the specified time. Null tails for `pBeta`
are null for draw at each fixed band; therefore null on the full frame.
-/
def germ : ReturnGerm B.P where
  ultra := w.u.ultra.map Scene.index
  tendsto_atTop :=
    tendsto_map'_iff.mpr (tendsto_natCast_atTop_atTop.comp (w.along.mono_right c.center))
  time := c.s
  tendsto_time := tendsto_map'_iff.mpr w.tendsto_time
  good := by
    have e : (w.u.ultra.map Scene.index).map Prod.fst =
        c.U.ultra.map (Nat.cast : ℕ → ℝ) := by
      rw [Ultrafilter.map_map]
      exact (Ultrafilter.map_map _ Scene.n (Nat.cast : ℕ → ℝ)).symm.trans
        (congrArg _ (Ultrafilter.coe_le_coe.mp w.along))
    rw [e]
    intro s hs
    have t := tendsto_map'_iff.mp ((inMeasureFilter.eventually_iff (p := (· ∈ s))).mp hs)
    change ∀ᶠ z : Scene B in w.f, z.index ∈ s
    apply w.le_tail
    apply UFrame.eventually_tail.mpr
    apply c.of_inner
    intro k j
    have m := ENNReal.tendsto_ofReal (((BandKit.tendsto_mass (c.band j)).mono_left c.center).inv₀
      (c.band j).length_pos.ne')
    have l := ENNReal.Tendsto.mul m (.inr ENNReal.zero_ne_top) t (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at l
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun _ => zero_le) (fun _ => Band.draw_le ..)

theorem tendsto_germ : Tendsto Scene.index w.f w.germ.filter := le_rfl

theorem time : w.germ.time = c.s := rfl

end Camera.Spot

end OAI.ArithmeticGeometry.Langlands.Viaduct
