module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Bleaching.ExteriorConeEstimate
import OAI.Analysis.Calculus.JetBounds.Mollify
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Parked regions and margins in a purification card

The apron is outside the active stage; there the motion is mild. The
parked parts (spectator and pilot) operate well inside this apron.
We also build transported cutoffs for Active and Pilot; they are
identically one at entrance sites and supported within intended exit
sites (even at intermediate times).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

open Filter Set
open scoped Topology ContDiff FastVector

open Purify Purify.Executive Metric LP LocalizedVorticity.Lens

variable {K : Type} [RCLike K] {d : Rigging} {r : Slot d}

def apron (r : Slot d) : Set R3 :=
  {x | perDist d.L 0 x ∈ Icc (3 * r.band) (d.p.tierBudget 70000)}

/-- A smaller apron. -/
def park (r : Slot d) : Set R3 :=
  {x | perDist d.L 0 x ∈ Icc (9 * r.band) (d.p.tierBudget 60000)}

/-- Pilot exit and entrance sites (finish only). -/
abbrev lodge (p : TierBudgets) := closedBall p.pilot (p.tierBudget 32000)
abbrev pen (p : TierBudgets) := closedBall p.pilot (p.tierBudget 31600)

variable {x y : R3} {t : ℝ}

private lemma near_radius {a b c : ℝ} (h : |a - b| ≤ c) : a ≤ b + c ∧ b ≤ a + c := by
  rw [abs_le] at h; constructor <;> linarith

lemma park_ball (hx : x ∈ r.park) (hy : y ∈ closedBall x 4) : y ∈ r.apron := by
  have g := near_radius ((abs_perDist_sub_perDist_le d.L 0 y x).trans
    ((perDist_le ..).trans hy))
  constructor <;> payfund [r.band_bounds, hx.1, hx.2, g, perDist_nonneg d.L 0 y]

lemma park_apron (hx : x ∈ r.park) : x ∈ r.apron :=
  park_ball hx (mem_closedBall_self (by norm_num))

lemma bwd_eq (r : Slot d) (t x) : r.bwd t x = r.F.symm.D t x := by
  change r.F.symm.D t (r.F t (r.F.symm t x)) = _
  rw [Motion.apply_symm_apply]

namespace Good
variable (h : r.Good)
include h

lemma Lpos : 0 < d.L := by payfund [h.ok.length_lower]

lemma per_fwd (t) : IsPer d.L (r.fwd t) :=
  h.card.per.symm.comp _ (h.card.per.fderiv _)

lemma per_bwd (t) : IsPer d.L (r.bwd t) := by
  rw [funext (bwd_eq r t)]
  exact h.card.per.symm.fderiv _

lemma apart (hx : x ∈ r.OnStage t) : x ∉ r.apron := by
  obtain ⟨X, hX, rfl⟩ := hx
  intro ha
  have lo := ha.1
  rw [perDist_zero_of_mem_perBox (h.place_mem t hX)] at lo
  payfund [lo, h.place_band t hX, r.band_bounds]

-- Reach apron point by inverting the mild tether. There, actual
-- motion agrees locally; thus mild derivatives both ways.
private lemma aproned_box (t) (hx : ‖x‖ ∈ Icc (3 * r.band) (d.p.tierBudget 70000)) :
    ‖r.fwd t x‖ ≤ d.p.geom ∧ ‖r.bwd t x‖ ≤ d.p.geom := by
  obtain ⟨U, b, radial, he⟩ := h.card.tether
  rw [h.ok.aperture.cost] at b
  let y := U.symm t x
  have rad := near_radius (radial t y)
  rw [U.apply_symm_apply, h.ok.aperture.radial] at rad
  have e : r.F t =ᶠ[𝓝 y] U t := by
    have hin : y ∈ ball 0 (d.L / 2) := mem_ball_zero_iff.mpr
      (by payfund [rad, hx.2, h.ok.length_lower])
    have hout : y ∈ (closedBall 0 r.band)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff]
      exact not_le.mpr (by payfund [rad, hx.1, r.band_bounds])
    filter_upwards [isOpen_ball.mem_nhds hin,
      isClosed_closedBall.isOpen_compl.mem_nhds hout] with z hz hz'
    exact he t ⟨ball_subset_perBox _ hz, hz'⟩
  have ey : r.F.symm t x = y :=
    calc r.F.symm t x = r.F.symm t (r.F t y) := by rw [e.eq_of_nhds, U.apply_symm_apply]
         _ = _ := r.F.symm_apply_apply ..
  have eD : r.F.D t y = U.D t y := e.fderiv_eq
  change ‖r.F.D t (r.F.symm t x)‖ ≤ _ ∧ ‖r.F.B t (r.F.symm t x)‖ ≤ _
  rw [ey, ← Motion.inverse_D, eD, Motion.inverse_D]
  constructor
  · payfund [(b.jetNorm_D t 0 y).norm_le]
  · exact (b.symm.jetNorm_D t 0 (U t y)).norm_le.trans (by payfund [])

lemma aproned (t) (hx : x ∈ r.apron) :
    ‖r.fwd t x‖ ≤ d.p.geom ∧ ‖r.bwd t x‖ ≤ d.p.geom := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.Lpos x
  rw [← (h.per_fwd t).perShift x k, ← (h.per_bwd t).perShift x k]
  apply h.aproned_box
  rw [← perDist_zero_of_mem_perBox hk, (isPer_perDist _ _).perShift]
  exact hx

lemma at_storage (ht : t ∈ r.c.I) {X} (hx : d.spec.LabelAt d.L t x X) : x ∈ r.park := by
  obtain ⟨hX, k, rfl⟩ := hx
  have rad := near_radius (h.ok.stored t (h.sub ht) X hX)
  have box : d.spec.F t X ∈ perBox d.L := ball_subset_perBox _
    (mem_ball_zero_iff.mpr (by payfund [rad, h.ok.length_lower]))
  simp only [park, mem_ofPred, (isPer_perDist _ _).perShift, perDist_zero_of_mem_perBox box]
  constructor <;> payfund [rad, r.band_bounds]

omit h in
private lemma lodge_radius (hx : x ∈ lodge d.p) :
    d.p.tierBudget 34000 ≤ ‖x‖ ∧ ‖x‖ ≤ d.p.tierBudget 36000 := by
  have rad := near_radius (c := d.p.tierBudget 32000) ((abs_norm_sub_norm_le x d.p.pilot).trans
    (by rw [← dist_eq_norm]; exact mem_closedBall.mp hx))
  rw [TierBudgets.norm_pilot] at rad
  constructor <;> payfund [rad]

lemma lodge_box (hx : x ∈ lodge d.p) : x ∈ perBox d.L :=
  ball_subset_perBox _ (mem_ball_zero_iff.mpr (by payfund [lodge_radius hx, h.ok.length_lower]))

lemma at_lodge (ho : r.c.o = .finish) (t) (hx : x ∈ lodge d.p) :
    r.F t x ∈ perBox d.L ∧ r.F t x ∈ r.park := by
  have hb : r.band = d.p.tierBudget 33000 := by simp [band, Op.seat, ho]
  obtain ⟨U, _, radial, he⟩ := h.card.tether
  have rad := near_radius (radial t x)
  have hl : x ∉ closedBall 0 r.band :=
    fun hx' => by payfund [mem_closedBall_zero_iff.mp hx', hb, lodge_radius hx]
  rw [← he t ⟨h.lodge_box hx, hl⟩, h.ok.aperture.radial] at rad
  have box : r.F t x ∈ perBox d.L := ball_subset_perBox _
    (mem_ball_zero_iff.mpr (by payfund [rad, lodge_radius hx, h.ok.length_lower]))
  refine ⟨box, ?_⟩
  simp only [park, mem_ofPred, perDist_zero_of_mem_perBox box]
  constructor <;> payfund [rad, lodge_radius hx, hb]

end Good

/-! ## Smooth collar lemma -/

open _root_.MeasureTheory

/-- Periodic smooth cutoff, one on A and vanishing outside
  its δ-tube, with gradient cost O(1/δ). -/
private lemma collar {L δ : ℝ} (A : Set R3) (hδ : 0 < δ) :
    ∃ g : R3 → ℝ, IsPer L g ∧ ContDiff ℝ ∞ g ∧ (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, ‖fderiv ℝ g x‖ ≤ 1e9 / δ) ∧ (∀ x ∈ A, g x = 1) ∧
      ∀ x, 0 < g x → ∃ y ∈ A, perDist L y x < δ := by
  classical
  let S := {x | ∃ y ∈ A, perDist L y x < δ / 2}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun x ⟨y, hy, e⟩ =>
    ((continuous_perDist L y).continuousAt.eventually (gt_mem_nhds e)).mono
      fun z ez => ⟨y, hy, ez⟩
  let f := S.indicator (fun _ => (1 : ℝ))
  have hi : LocallyIntegrable f volume := (locallyIntegrable_const _).indicator ho.measurableSet
  have hf x : ‖f x‖ ≤ 1 := by unfold f indicator; split <;> simp
  have he : 0 < δ / 4 := by positivity
  refine ⟨mollify (δ / 4) f, ?_, contDiff_mollify he hi, ?_, ?_, ?_, ?_⟩
  · refine isPer_iff.mpr fun x k => ?_
    rw [mollify_translate]
    apply congrArg (fun g => mollify _ g x)
    ext
    simp [f, indicator, S]
  · intro x
    refine ⟨integral_nonneg fun y => mul_nonneg (mollifier_nonneg y)
      (indicator_nonneg (fun _ _ => zero_le_one) _),
      le_trans (le_abs_self _) (norm_mollify_le he.le (fun _ _ => hf _))⟩
  · intro x
    have h := jetOn_mollify_bounded (k := 1) he hi hf x (mem_univ x)
    rw [finrank_euclideanSpace_fin] at h
    exact (h.fderiv_le (by positivity) le_rfl).trans (by norm_num; pay [hδ])
  · intro x hx
    refine (mollify_congr he.le (fun y hy => indicator_of_mem ?_ _)).trans
      (congrFun (mollify_const _ _) x)
    exact ⟨x, hx, (perDist_le ..).trans_lt (by rw [dist_comm]; pay [mem_closedBall.mp hy, hδ])⟩
  · intro x hx
    by_contra h
    apply hx.ne'
    refine (mollify_congr he.le (fun y hy => indicator_of_notMem ?_ _)).trans
      (congrFun (mollify_const _ _) x)
    rintro ⟨z, hz, ez⟩
    refine h ⟨z, hz, (perDist_triangle L z y x).trans_lt ?_⟩
    linarith [perDist_le L y x, mem_closedBall.mp hy]

/-- Transported cutoff; affordable in LP energy weights. -/
structure Wick (r : Slot d) (χ : LP.Field ℝ) : Prop where
  mask : Mask (arena d) ⟨r.a, r.b⟩ χ
  grad : ∀ t ∈ r.c.I, ∀ x, ‖fderiv ℝ (χ t) x‖ ≤ d.p.V / d.p.tierBudget 159500

-- δ margin in labels. Gradient of transported cutoff costs
-- O(1/δ) times inverse derivative; only need the latter on B.
private lemma wick (h : r.Good) (A B : Set R3) (δ : ℝ) (hδ : 0 < δ)
    (hab : ∀ x ∈ A, closedBall x δ ⊆ B)
    (hb : ∀ y ∈ B, ∀ t ∈ r.c.I, r.F t y ∈ perBox d.L)
    (price : ∀ y ∈ B, ∀ t ∈ r.c.I,
      1e9 / δ * ‖r.bwd t (r.F t y)‖ ≤ d.p.V / d.p.tierBudget 159500) :
    ∃ χ, r.Wick χ ∧ (∀ y ∈ A, χ r.a (r.F r.a y) = 1) ∧
      ∀ t ∈ r.c.I, ∀ x ∈ perBox d.L, 0 < χ t x → x ∈ r.F t '' B := by
  obtain ⟨g, hg, hs, hr, hd, fill, supp⟩ := collar (L := d.L) A hδ
  let χ : LP.Field ℝ := fun t => g ∘ r.F.symm t
  have per (t) : IsPer d.L (χ t) := h.card.per.symm.comp _ hg
  have reg : CxPer ∞ d.L χ r.c.I :=
    ⟨cxOn_of_contDiff (hs.comp r.F.symm.smooth), fun t _ => per t⟩
  have eq t y : χ t (r.F t y) = g y := congrArg g (r.F.symm_apply_apply ..)
  have deep t (ht : t ∈ r.c.I) x (hx : x ∈ perBox d.L) (ha : 0 < χ t x) :
      x ∈ r.F t '' B := by
    obtain ⟨y, hy, dlt⟩ := supp (r.F.symm t x) ha
    obtain ⟨k, hk⟩ := exists_perDist_eq h.Lpos (r.F.symm t x) y
    rw [perDist_comm, hk] at dlt
    have hz := hab y hy (mem_closedBall.mpr dlt.le)
    refine ⟨_, hz, ?_⟩
    have eq' := h.card.per.perShift t (r.F.symm t x) k
    rw [Motion.apply_symm_apply] at eq'
    rw [eq']
    have hk₁ : x + perShift d.L k ∈ perBox d.L := eq' ▸ hb _ hz t ht
    have hk₀ : x + perShift d.L 0 ∈ perBox d.L := by simpa
    rw [(existsUnique_shift_mem_perBox h.Lpos x).unique hk₁ hk₀]; simp
  refine ⟨χ, ⟨⟨reg, ?_, fun t _ x => hr _⟩, ?_⟩,
    fun y hy => (eq _ _).trans (fill y hy), deep⟩
  · apply material (g := 0) (reg.toSpatialContDiffOn.of_le (by simp)) h.velocity
    intro t _ y
    simp only [eq]
    exact hasDerivWithinAt_const ..
  · intro t ht x
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.Lpos x
    rw [← (per t).fderiv.perShift x k]
    generalize x + perShift d.L k = z at hk ⊢
    by_cases ha : 0 < χ t z
    · obtain ⟨y, hy, eqy⟩ := deep t ht z hk ha
      rw [show χ t = g ∘ r.F.symm t from rfl,
        fderiv_comp z (hs.differentiable (by simp) _) (r.F.symm.diff t _)]
      have b := price y hy t ht
      rw [eqy, bwd_eq] at b
      exact (ContinuousLinearMap.opNorm_comp_le ..).trans
        ((mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)).trans b)
    · have m : IsLocalMin (χ t) z :=
        Eventually.of_forall fun _ => (not_lt.mp ha).trans (hr _).1
      rw [m.fderiv_eq_zero, norm_zero]; payfund []

structure Lamps (r : Slot d) where
  active : LP.Field ℝ
  pilot : LP.Field ℝ
  wick_active : r.Wick active
  wick_pilot : r.Wick pilot
  enter_active : ∀ X ∈ r.A, active r.a (r.place r.a X) = 1
  enter_pilot : r.c.o = .finish → ∀ x ∈ pen d.p, pilot r.a x = 1
  at_active {t : ℝ} {x : R3} : t ∈ r.c.I → x ∈ perBox d.L → 0 < active t x → x ∈ r.place t '' r.B
  at_pilot {t : ℝ} {x : R3} : t ∈ r.c.I → x ∈ perBox d.L → 0 < pilot t x →
    r.c.o = .finish ∧ x ∈ r.F t '' lodge d.p

attribute [local trop_rule] bleach.eq_1

lemma Good.lamps (h : r.Good) : Nonempty (Lamps r) := by
  let δ := d.p.κ ^ (-0.98191 : ℝ) * d.h
  have hab : ∀ x ∈ r.S.label '' r.A, closedBall x δ ⊆ r.S.label '' r.B := by
    rintro _ ⟨X, hX, rfl⟩
    simpa [δ, h.pitch] using h.warm.inject hX
  obtain ⟨a, wa, ha, fa⟩ := wick h _ _ δ (by unfold δ; payfund [h.hpos]) hab (by
    rintro _ ⟨X, hX, rfl⟩ t _
    exact h.place_mem t (h.warm.inside hX)) (by
    rintro _ ⟨X, hX, rfl⟩ t ht
    obtain ⟨q, g⟩ := h.focus ht
    have s : r.F t (r.S.label X) ∈ r.OnStage t := ⟨X, h.warm.inside hX, rfl⟩
    payfund [g.onstage s, g.cap.bleach_le, g.ord, h.hpos])
  let A := {x | r.c.o = .finish ∧ x ∈ pen d.p}
  let B := {x | r.c.o = .finish ∧ x ∈ lodge d.p}
  obtain ⟨p, wp, hp, fp⟩ := wick h A B 1 zero_lt_one (by
    intro x hx y hy
    exact ⟨hx.1, (dist_triangle y x _).trans (by
      payfund [mem_closedBall.mp hy, mem_closedBall.mp hx.2])⟩) (by
    intro y hy t _
    exact (h.at_lodge hy.1 t hy.2).1) (by
    intro y hy t _
    payfund [(h.aproned t (park_apron (h.at_lodge hy.1 t hy.2).2)).2])
  refine ⟨a, p, wa, wp, fun X hX => ha _ ⟨X, hX, rfl⟩, ?_, ?_, ?_⟩
  · intro ho x hx; simpa only [h.last ho, id_eq] using hp x ⟨ho, hx⟩
  · intro t x ht hx hax
    obtain ⟨_, ⟨X, hX, rfl⟩, rfl⟩ := fa t ht x hx hax
    exact ⟨X, hX, rfl⟩
  · intro t x ht hx hpx
    obtain ⟨y, hy, rfl⟩ := fp t ht x hx hpx
    exact ⟨hy.1, y, hy.2, rfl⟩

namespace Lamps
variable (f : Lamps r)

lemma stage (h : r.Good) (ht : t ∈ r.c.I) (hx : x ∈ perBox d.L)
    (ha : 0 < f.active t x) : x ∈ r.OnStage t :=
  image_mono h.warm.inside (f.at_active ht hx ha)

lemma at_hot {q} (g : r.Focus t q) (ha : 0 < f.active t x) :
    ‖r.bwd t x‖ ≤ geo d.p / q.d ∧ x ∉ r.apron := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox g.Lpos x
  rw [← (f.wick_active.mask.reg.per t g.time).perShift x k] at ha
  have hs := f.stage g.toGood g.time hk ha
  rw [← (g.per_bwd t).perShift x k]
  refine ⟨g.onstage hs, fun hx => g.apart hs ?_⟩
  simpa only [apron, mem_ofPred, (isPer_perDist _ _).perShift] using hx

lemma parked (h : r.Good) (ht : t ∈ r.c.I) (hp : 0 < f.pilot t x) :
    x ∈ r.park := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.Lpos x
  rw [← (f.wick_pilot.mask.reg.per t ht).perShift x k] at hp
  obtain ⟨ho, y, hy, ey⟩ := f.at_pilot ht hk hp
  have hm : x + perShift d.L k ∈ r.park := ey ▸ (h.at_lodge ho t hy).2
  simpa only [park, mem_ofPred, (isPer_perDist _ _).perShift] using hm

end Lamps

end VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

end

end OAI.MathematicalPhysics.NavierStokes
