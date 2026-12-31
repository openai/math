module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
public import OAI.Analysis.VectorCalculus.DifferentialOperators
public import OAI.Analysis.IncompressibleFlow.Vorticity.Statements
public import OAI.Analysis.AsymptoticField.Growth
import OAI.Analysis.Fourier.RectangularTorus.Definition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Elementary packet lemmas

In particular, algebra with the pointwise sup norm (`size` on bounded inputs,
or `SupLe` for an estimate including boundedness).
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace VorticityPreparation.LocalizedVorticity

open Set
open scoped FastNormed FastVector

/-! ## Fields -/

section

variable {f g h : VF} {A B : ℝ} {ι : Type*} {s : Finset ι}

theorem size_nonneg (f : VF) : 0 ≤ size f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

namespace SupLe

theorem nonneg (hf : SupLe f A) : 0 ≤ A :=
  (norm_nonneg _).trans (hf 0)

theorem mono (hf : SupLe f A) (hle : A ≤ B) : SupLe f B :=
  fun x => (hf x).trans hle

theorem size_le (hf : SupLe f A) : size f ≤ A :=
  ciSup_le hf

theorem tight (hf : SupLe f A) : SupLe f (size f) :=
  le_ciSup ⟨A, forall_mem_range.mpr hf⟩

theorem zero : SupLe 0 0 := by intro x; simp

theorem neg (hf : SupLe f A) : SupLe (-f) A := fun x => by
  rw [Pi.neg_apply, norm_neg]
  exact hf x

theorem add (hf : SupLe f A) (hg : SupLe g B) : SupLe (f + g) (A + B) :=
  fun x => (norm_add_le _ _).trans (add_le_add (hf x) (hg x))

theorem sub (hf : SupLe f A) (hg : SupLe g B) : SupLe (f - g) (A + B) :=
  fun x => (norm_sub_le _ _).trans (add_le_add (hf x) (hg x))

theorem smul (hf : SupLe f A) (c : ℂ) : SupLe (c • f) (‖c‖ * A) := fun x => by
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)

theorem sum {f : ι → VF} {C : ι → ℝ} (hf : ∀ i ∈ s, SupLe (f i) (C i)) :
    SupLe (∑ i ∈ s, f i) (∑ i ∈ s, C i) := fun x => by
  rw [Finset.sum_apply]
  exact norm_sum_le_of_le _ fun i hi => hf i hi x

theorem symm (hf : SupLe (f - g) A) : SupLe (g - f) A := by
  simpa only [neg_sub] using hf.neg

theorem trans (hf : SupLe (f - g) A) (hg : SupLe (g - h) B) : SupLe (f - h) (A + B) := by
  simpa only [sub_add_sub_cancel] using hf.add hg

end SupLe

namespace Sol

theorem cont (hf : Sol f) : Continuous f := hf.smooth.continuous

theorem diff (hf : Sol f) : Differentiable ℝ f :=
  hf.smooth.differentiable (by simp)

theorem zero : Sol 0 := ⟨contDiff_const, coordDivergence_op.zero⟩

theorem neg (hf : Sol f) : Sol (-f) :=
  ⟨hf.smooth.neg, by rw [coordDivergence_op.neg_pi, hf.div, neg_zero]⟩

theorem add (hf : Sol f) (hg : Sol g) : Sol (f + g) :=
  ⟨hf.smooth.add hg.smooth, funext fun x => by
    rw [coordDivergence_op.add_pi (hf.diff x) (hg.diff x), hf.div, hg.div]
    simp⟩

theorem sub (hf : Sol f) (hg : Sol g) : Sol (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem smul (hf : Sol f) (c : ℂ) : Sol (c • f) :=
  ⟨contDiff_const.smul hf.smooth, by rw [coordDivergence_op.const_smul_pi, hf.div, smul_zero]⟩

theorem sum {f : ι → VF} (hf : ∀ i ∈ s, Sol (f i)) : Sol (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

theorem comp_add_left (hf : Sol f) (b : R3) : Sol (fun x => f (b + x)) :=
  ⟨hf.smooth.comp (contDiff_const.add contDiff_id), funext fun x => by
    rw [coordDivergence_op.comp_add_left, hf.div]; rfl⟩

theorem comp_add_right (hf : Sol f) (b : R3) : Sol (fun x => f (x + b)) :=
  ⟨hf.smooth.comp (contDiff_id.add contDiff_const), funext fun x => by
    rw [coordDivergence_op.comp_add_right, hf.div]; rfl⟩

theorem comp_smul (hf : Sol f) (c : ℝ) : Sol (fun x => f (c • x)) :=
  ⟨hf.smooth.comp (contDiff_id.const_smul c), funext fun x => by
    rw [coordDivergence_op.comp_smul, hf.div, Pi.zero_apply, smul_zero]; rfl⟩

theorem shift (hf : Sol f) (d : R3) : Sol (shift d f) := by
  unfold LocalizedVorticity.shift
  simp only [sub_eq_add_neg]
  exact hf.comp_add_right _

end Sol

namespace WellField
open scoped ContDiff
variable {L : ℝ}

theorem perX (h : WellField L f) : SpatiallyPeriodic ∞ L f := ⟨h.smooth, h.per⟩

theorem of_perX (h : SpatiallyPeriodic ∞ L f) (hs : coordDivergence f = 0) : WellField L f :=
  ⟨⟨h.smooth, hs⟩, h.per⟩

theorem zero : WellField L 0 := ⟨Sol.zero, IsPer.zero⟩

theorem add (hf : WellField L f) (hg : WellField L g) : WellField L (f + g) :=
  ⟨hf.toSol.add hg.toSol, hf.per.add hg.per⟩

theorem sub (hf : WellField L f) (hg : WellField L g) : WellField L (f - g) :=
  ⟨hf.toSol.sub hg.toSol, hf.per.sub hg.per⟩

theorem smul (hf : WellField L f) (c : ℂ) : WellField L (c • f) :=
  ⟨hf.toSol.smul c, hf.per.comp (c • ·)⟩

theorem sum {f : ι → VF} (hf : ∀ i ∈ s, WellField L (f i)) :
    WellField L (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

theorem total [Fintype ι] {w : Wire ι} (h : ∀ i, WellField L (w.f i)) :
    WellField L w.total :=
  sum fun i _ => (h i).smul (w.c i)

theorem shift (hf : WellField L f) (d : R3) : WellField L (shift d f) where
  toSol := hf.toSol.shift d
  per := by
    unfold LocalizedVorticity.shift
    simp only [sub_eq_add_neg]
    exact hf.per.comp_add_right _

end WellField

namespace Confined

theorem support (hf : Confined A f) : Function.support f ⊆ Metric.closedBall 0 A :=
  fun _ hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (hf h))

theorem mono (hf : Confined A f) (hle : A ≤ B) : Confined B f :=
  fun _ hx => hf (hle.trans_lt hx)

theorem sub (hf : Confined A f) (hg : Confined A g) : Confined A (f - g) :=
  fun _ hx => by rw [Pi.sub_apply, hf hx, hg hx, sub_self]

end Confined

namespace IsPacket

theorem mono (hf : IsPacket A f) (hle : A ≤ B) : IsPacket B f :=
  ⟨hf.toSol, hf.supp.mono hle⟩

theorem zero (A : ℝ) : IsPacket A 0 := ⟨Sol.zero, fun _ _ => rfl⟩

theorem neg (hf : IsPacket A f) : IsPacket A (-f) :=
  ⟨hf.toSol.neg, fun _ hx => by rw [Pi.neg_apply, hf.supp hx, neg_zero]⟩

theorem add (hf : IsPacket A f) (hg : IsPacket A g) : IsPacket A (f + g) :=
  ⟨hf.toSol.add hg.toSol, fun _ hx => by
    rw [Pi.add_apply, hf.supp hx, hg.supp hx, add_zero]⟩

theorem sub (hf : IsPacket A f) (hg : IsPacket A g) : IsPacket A (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem smul (hf : IsPacket A f) (c : ℂ) : IsPacket A (c • f) :=
  ⟨hf.toSol.smul c, fun _ hx => by rw [Pi.smul_apply, hf.supp hx, smul_zero]⟩

theorem sum {f : ι → VF} (hf : ∀ i ∈ s, IsPacket A (f i)) : IsPacket A (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero A) hf

theorem shift (hf : IsPacket A f) (d : R3) : IsPacket (A + ‖d‖) (shift d f) :=
  ⟨hf.toSol.shift d, fun _ hx => hf.supp
    ((lt_sub_iff_add_lt.mpr hx).trans_le (norm_sub_norm_le _ _))⟩

theorem compact (hf : IsPacket A f) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 A)
    hf.supp.support

theorem size (hf : IsPacket A f) : SupLe f (size f) := by
  obtain ⟨C, hC⟩ := hf.cont.bounded_above_of_compact_support hf.compact
  exact SupLe.tight (A := C) hC

end IsPacket

namespace Cell

variable {p : Cell}

theorem unpack_origin (p : Cell) (f : VF) :
    p.unpack 0 f = fun x => f (p.h • x) :=
  funext fun _ => congrArg f (zero_add _)

theorem supLe_unpack_iff {z : R3} (hh : 0 < p.h) :
    SupLe (p.unpack z f) A ↔ SupLe f A := by
  refine ⟨fun h x => ?_, fun h _ => h _⟩
  simpa [unpack, hh.ne'] using h (p.h⁻¹ • (x - z))

end Cell

end

/-! ## Environment and score -/

theorem Gentle.mono {I J : Set ℝ} {B : Set R3} {w g : ℝ} {f : ℝ → VF}
    (hf : Gentle B w g I f) (h : J ⊆ I) : Gentle B w g J f where
  speed _ ht := hf.speed _ (h ht)
  grad hs ht := hf.grad (h hs) (h ht)
  far hs ht := hf.far (h hs) (h ht)

namespace Env

variable {r : Room} {e : Env} {I J : Set ℝ} {δ : ℝ}

theorem Regular.mono (he : Regular r e I) (h : J ⊆ I) : Regular r e J :=
  ⟨he.reg.mono h, fun _ ht => he.div _ (h ht), he.ν⟩

theorem Small.mono (he : Small r δ I e) (h : J ⊆ I) : Small r δ J e :=
  ⟨he.toRegular.mono h, he.viscosity, fun _ ht => he.w _ (h ht)⟩

theorem Charged.mono {B : Set R3} {w g : ℝ} (he : Charged r B δ w g I e)
    (h : J ⊆ I) : Charged r B δ w g J e :=
  ⟨he.toRegular.mono h, he.toGentle.mono h, he.viscosity⟩

theorem Hol.mono {e : ℂ → Env} {U : Set ℂ} (he : Hol I e U) (h : J ⊆ I) : Hol J e U :=
  ⟨fun _ ht => he.1 _ (h ht), he.2⟩

end Env

namespace MotionSchedule

variable {S T : MotionSchedule}

theorem left_subset (he : S.b = T.a) (ht : T.a ≤ T.b) : S.I ⊆ (S.seq T).I :=
  Icc_subset_Icc_right (he.le.trans ht)

theorem right_subset (he : S.b = T.a) (hs : S.a ≤ S.b) : T.I ⊆ (S.seq T).I :=
  Icc_subset_Icc_left (hs.trans he.le)

end MotionSchedule

section

variable {r : Room} {S T : MotionSchedule} {e : Env} {J K : Track} {t : ℝ}

theorem velocity_seq_before (ht : t < S.b) :
    r.velocity (S.seq T) e (splice S.b J K) t = r.velocity S e J t := by
  funext x
  simp only [Room.velocity, induced, MotionSchedule.drift,
    MotionSchedule.seq, splice, Pi.add_apply, ite_eq_left ht]

theorem velocity_seq_after (ht : S.b ≤ t) :
    r.velocity (S.seq T) e (splice S.b J K) t = r.velocity T e K t := by
  funext x
  simp only [Room.velocity, induced, MotionSchedule.drift, MotionSchedule.seq, splice, Pi.add_apply,
    ite_eq_right ht.not_gt]

end

theorem splice_self {α : Sort*} (b : ℝ) (f : ℝ → α) : splice b f f = f :=
  funext fun _ => by simp [splice]

theorem splice_all {α : Sort*} {f g : ℝ → α} {a b b' c : ℝ} (he : b = b')
    (P : ℝ → α → Prop) (hf : ∀ t ∈ Icc a b, P t (f t)) (hg : ∀ t ∈ Icc b' c, P t (g t)) :
    ∀ t ∈ Icc a c, P t (splice b f g t) := by
  rintro t ⟨l, r⟩
  unfold splice
  split
  · exact hf t ⟨l, le_of_lt ‹_›⟩
  · exact hg t ⟨he.ge.trans (le_of_not_gt ‹_›), r⟩

/-! ## Parameters growing at least polynomially -/

open Analysis.AsymptoticField Filter

variable [Scale] {a : RepresentativeSequence ℝ}

theorem grows_of_large (h : (1 : RepresentativeSequence ℝ) ≺ a) (h₁ : Ev i, 1 ≤ a i) : Grows a := by
  obtain ⟨d, hd, hm⟩ := h
  refine ⟨d, hd, ?_⟩
  filter_upwards [hm, h₁] with i hi hn
  rw [Pi.one_apply, norm_one, abs_of_nonneg (zero_le_one.trans hn),
    scalePower_neg, Pi.inv_apply] at hi
  exact ((one_lt_inv_mul₀ (scalePower_pos d i)).mp hi).le

namespace Grows

theorem tendsto (h : Grows a) : Tendsto a ultra atTop :=
  let ⟨_, hd, hm⟩ := h
  tendsto_atTop_mono' _ hm (scalePower_tendsto hd)

theorem shrinks (h : Grows a) {p : ℝ} (hp : p < 0) :
    (fun i => a i ^ p) ≺ 1 := by
  obtain ⟨d, hd, h⟩ := h
  rw [← scalePower_zero]
  refine (Growth.of_le_scalePower ?_).trans_smaller (smaller_scalePower (mul_neg_of_pos_of_neg hd hp))
  filter_upwards [h] with i hi
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ((scalePower_pos _ _).le.trans hi) _), scalePower,
    Real.rpow_mul (Scale.pos i).le]
  exact Real.rpow_le_rpow_of_nonpos (scalePower_pos _ _) hi hp.le

theorem log (h : Grows a) {b : RepresentativeSequence ℝ} (hp : PolyGrowth b)
    (hs : Ev i, 1 ≤ b i) {e : ℝ} (he : 0 < e) :
    Ev i, Real.log (b i) ≤ a i ^ e := by
  obtain ⟨d, hd, hm⟩ := h
  obtain ⟨t, ht⟩ := polyGrowth_iff_le_scalePower.mp hp
  have ho := (isLittleO_log_rpow_atTop (mul_pos hd he)).const_mul_left t
  filter_upwards [hs, ht, hm, Scale.tendsto.eventually (ho.bound zero_lt_one)] with i hs hv hi ho
  have heq : ‖t * Real.log (Scale.n i)‖ ≤ scalePower (d * e) i :=
    ho.trans_eq ((one_mul _).trans (Real.norm_of_nonneg (scalePower_pos _ i).le))
  calc
    _ ≤ Real.log (scalePower t i) :=
      Real.log_le_log (zero_lt_one.trans_le hs) ((le_abs_self _).trans hv)
    _ ≤ scalePower (d * e) i := by
      rw [scalePower, Real.log_rpow (Scale.pos i)]
      exact (le_abs_self _).trans heq
    _ ≤ _ := by
      rw [scalePower, Real.rpow_mul (Scale.pos i).le]
      exact Real.rpow_le_rpow (scalePower_pos d i).le hi he.le

theorem huge (h : Grows a) (C : ℝ) {x : ℝ} (hx : 0 < x) : Ev i, C ≤ a i ^ x :=
  ((tendsto_rpow_atTop hx).comp h.tendsto).eventually (eventually_ge_atTop C)

theorem mono {b : RepresentativeSequence ℝ} (h : Grows a) (hge : Ev i, a i ≤ b i) : Grows b :=
  let ⟨d, hd, hm⟩ := h
  ⟨d, hd, (hm.and hge).mono fun _ hs => hs.1.trans hs.2⟩

theorem of_Npow {d : ℝ} (hd : 0 < d) : Grows (scalePower d) :=
  ⟨d, hd, Eventually.of_forall fun _ => le_rfl⟩

end Grows

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
