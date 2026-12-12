import OAI.Geometry.ExoticSphere.AnnularWords.CrossingGerm
import OAI.Geometry.Skein.CellGrading

/-!
Single and paired torus sheets are compared using their normal framings.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace AnnularWords
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein
open Skein.TangleCategory Skein.EnhancedSewing Skein.FramedFamily
open Skein.SeparatingCut.Phases (unitDirection inPlane contAt_unitDirection)
open scoped _root_.Manifold ContDiff

variable {M : Models} {K : BallOperations} {h : PhaseMode}
  {x y : PhasedTangle (M.emptyBoundary (h := h))}

def SingleSheet (p : PhasedFilm K x y) (pos : Bool) : Prop :=
  p.diagram.list = [] ∧ ∃ a : Band, ∃ t : OpenUnit,
    TangleCategory.support p.diagram.w = {z | z.2 = t ∧ z.1.2 = a} ∧
    ∃ c d : ℝ, c ≠ 0 ∧ d ≠ 0 ∧ (0 < c*d ↔ pos = true) ∧
      ∀ z v, p.diagram.w ((z, a), t) v 0 = c * (id (α := ℝ) v.2) ∧
             p.diagram.w ((z, a), t) v 1 = d * (id (α := ℝ) v.1.2)

namespace TorusSheets

open OAI.Topology.AlexanderSpanier

def levelTorus (a : Band) (t : OpenUnit) : Set spacetime.X :=
  {z | z.2 = t ∧ z.1.2 = a}

lemma counts_levelTorus (a t) :
    IsCompact (levelTorus a t) ∧ HasEuler (levelTorus a t) 0 := by
  let f : Torus → spacetime.X := fun z => ((z, a), t)
  have e : levelTorus a t = range f := by
    ext ⟨⟨z, w⟩, u⟩
    change u = t ∧ w = a ↔ _
    constructor
    · rintro ⟨rfl, rfl⟩
      exact mem_range_self (f := f) z
    · rintro ⟨z', g⟩
      exact ⟨congrArg Prod.snd g.symm, congrArg (fun p => p.1.2) g.symm⟩
  have ct : Continuous f :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  let : T2Space spacetime.X := inferInstanceAs (T2Space ((Torus × Band) × OpenUnit))
  rw [e]
  exact ⟨isCompact_range ct, hasEuler_range
    (ct.isClosedEmbedding (fun _ _ h => congrArg (fun z => z.1.1) h)).isEmbedding
    Retiming.EulerGrading.torus_euler_eq_zero⟩

lemma degree_zero (p : PhasedFilm K x y)
    (e : p.diagram.list = []) (a : HasEuler (TangleCategory.support p.diagram.w) 0) :
    p.eval = 0 := by
  have d : p.diagram.exteriorSurface = TangleCategory.support p.diagram.w := by simp [Filling.exteriorSurface,Filling.exterior,e]
  have g : TangleCategory.support (M.emptyBoundary (h := h)).ends.points.w = ∅ := by
    change TangleCategory.support (FramedPoints.empty _).w = ∅
    simp [TangleCategory.support, FramedPoints.w, FramedPoints.empty]
  simp only [PhasedFilm.eval, degree, TangleCategory.Filling.degree]
  erw [e, d, a.2, g]
  simp

end TorusSheets
open TorusSheets

lemma SingleSheet.degree_zero {p : PhasedFilm K x y} {pos} (s : SingleSheet p pos) :
    p.eval = 0 := by
  obtain ⟨e, a, t, c, -⟩ := s
  apply TorusSheets.degree_zero _ e
  rw [c]
  exact (counts_levelTorus a t).2

lemma OppositeSheets.degree_zero {p : PhasedFilm K (M.empty .lifted) (M.empty .lifted)}
    (s : OppositeSheets p) :
    p.eval = 0 := by
  obtain ⟨e, a, b, h, t, c, -⟩ := s
  apply TorusSheets.degree_zero _ e
  rw [c]
  have f : {z : spacetime.X | z.2 = t ∧ (z.1.2 = a ∨ z.1.2 = b)}
      = levelTorus a t ∪ levelTorus b t :=
    Set.ext fun _ => and_or_left
  erw [f]
  let : TopologicalSpace.MetrizableSpace spacetime.X :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace ((Torus × Band) × OpenUnit))
  exact Topology.AlexanderSpanier.hasEuler_disjoint_union
    (counts_levelTorus a t).1 (counts_levelTorus b t).1
    (counts_levelTorus a t).2 (counts_levelTorus b t).2
    (disjoint_left.mpr fun _ l r => h.ne (l.2.symm.trans r.2))

namespace TorusSheets

def center : Set TorusSheets.cylinder.X := {z | |height z| ≤ 3/4}

lemma center_compact : IsCompact center := by
  have c : IsCompact {w : Band | |w.val| ≤ 3/4} := by
    apply IsInducing.isCompact_iff IsEmbedding.subtypeVal.isInducing |>.mpr
    have f : Subtype.val '' {w : Band | |w.val| ≤ 3/4} =
        Icc (- (3/4)) (3/4) := by
      ext z
      constructor
      · rintro ⟨w, h, rfl⟩; exact abs_le.mp h
      · intro h
        exact ⟨⟨z, by obtain ⟨l, r⟩ := h; constructor <;> linarith⟩, abs_le.mpr h, rfl⟩
    rw [f]
    exact isCompact_Icc
  have f : center = univ (α := Torus) ×ˢ {w : Band | |w.val| ≤ 3/4} :=
    Set.ext fun _ => (and_iff_right trivial).symm
  rw [f]
  exact isCompact_univ.prod c

lemma center_far {z} (h : z ∉ center) : 3/4 ≤ |height z| :=
  (not_le.mp h).le

def quarter : OpenUnit := ⟨1/4, by norm_num⟩

lemma chargeSign (M : Models) :
    ∃ d : OpenUnit, d ≤ quarter ∧ ∀ z t, t < d → M.torus.cylinder.body.innerCollar (z, t) ∉
      center := by
  obtain ⟨d, h⟩ := M.torus.cylinder.avoid center_compact
  refine ⟨min quarter d, min_le_left .., fun z t ht hh => ?_⟩
  have b := h _ hh
  rw [M.torus.cylinder.interiorDepth_innerCollar] at b
  exact (ht.trans_le (min_le_right ..)).not_gt b

lemma compact_whole (M : Models) (s : Set M.torus.cylinder.X) :
    IsCompact (closure s) := by
  let : CompactSpace M.torus.cylinder.X := inferInstanceAs (CompactSpace (Torus × ClosedBand))
  exact isClosed_closure.isCompact

def twistPhase (n : ℤ) (z : TorusSheets.cylinder.X) : Circle :=
  loopAt (ramp (height z)) ^ n

lemma twistPhase_continuous (n) : Continuous (twistPhase n) :=
  (loopAt_continuous.comp (ramp_continuous.comp height_continuous)).zpow _

lemma twistPhase_far (n) {z} (h : z ∉ center) : twistPhase n z = 1 := by
  change loopAt (Profile.up.heightRamp (height z)) ^ n = 1
  rw [Profile.up.unit_far (center_far h), one_zpow]

end TorusSheets

/-- Empty with phase changing `n` turns along band height. -/
def twistedVacuum (M : Models) (n : ℤ) : PhasedTangle (M.emptyBoundary (h := .lifted)) where
  tangle := (M.empty .bare).tangle
  phase := twistPhase n
  compatiblePhase := by
    exact ⟨by simp, fun _ _ _ => (twistPhase_continuous _).continuousAt.continuousWithinAt,
      fun _ _ _ h => (h rfl).elim⟩
  collar := by
    obtain ⟨d, _, g⟩ := TorusSheets.chargeSign M
    exact ⟨d, fun z hz => twistPhase_far _ (g _ _ hz)⟩
  compactSupport := compact_whole _ _

lemma twistedVacuum_u (M n) : (twistedVacuum M n).phase = twistPhase n := rfl

lemma twistedVacuum_zero (M) : twistedVacuum M 0 = M.empty .lifted := by
  refine PhasedTangle.ext rfl (funext fun z => ?_)
  exact zpow_zero _

namespace TorusSheets.Profile

lemma footprint (s : Profile) (x) :
    x ∈ TangleCategory.support s.frame ↔ time x = 1/2 ∧ s.heightRamp (height x.1) = 1/2 :=
  (s.frame_supp x).trans (s.normalMap_zero x)

lemma frame_far (s : Profile) {z} (h : z ∉ TorusSheets.center) (t) :
    s.frame (z, t) = 0 := by
  by_contra g
  have k := ((s.footprint (z, t)).mp g).2
  have e := s.unit_far (center_far h)
  dsimp only at k
  rw [k, loopAt_half] at e
  have := congrArg (fun z : Circle => (z : ℂ)) e
  norm_num at this

def bareMotion (s : Profile) (M) : CompactMovie (Models.torus M).cylinder .bare where
  frame := s.frame
  phase := 1
  regular := s.frame_nice
  compatiblePhase := compatiblePhase_bare_iff.mpr rfl
  compactSupport := ⟨TorusSheets.center, center_compact, fun _ h t => ⟨s.frame_far h t, rfl⟩⟩
  emptyNearEnds := by
    refine ⟨quarter, fun z t ht => ⟨?_, rfl⟩⟩
    by_contra g
    have a : t.val = 1/2 := ((s.footprint (z, t)).mp g).1
    change t.val < 1/4 ∨ 1-t.val < 1/4 at ht
    rw [a] at ht
    norm_num at ht

def bareSheet (s : Profile) (M K) : PhasedFilm K (Models.empty M .bare) (M.empty .bare) :=
  (s.bareMotion M).phasedFilm K

/-- `PhasedFilm` over `bareSheet` with initial and final phases. -/
def phasedSheet (s : Profile) (K)
    (i j : PhasedTangle (M.emptyBoundary (h := .lifted)))
    (ei : i.tangle = (M.empty .bare).tangle) (ej : j.tangle = (M.empty .bare).tangle)
    (f : TorusSheets.cylinder.X → ℝ → Circle)
    (c : Continuous (fun x : spacetime.X => f x.1 (normalizedTime x)))
    (a : ∀ z, f z 0 = i.phase z)
    (b : ∀ z, loopAt (s.heightRamp (height z)) * f z 1 = j.phase z)
    (far : ∀ z ∉ TorusSheets.center, ∀ t, f z t = 1) :
    PhasedFilm K i j where
  diagram := (s.bareSheet M K).diagram
  phase := fun x => phase (s.param x) * f x.1 (normalizedTime x)
  strip := by rw [ei,ej]; exact (s.bareSheet M K).strip
  small := compact_whole _ _
  compatiblePhase := by
    rw [show (s.bareSheet M K).diagram.exterior = univ from by
      simp [Filling.exterior, show (s.bareSheet M K).diagram.list = [] from rfl]]
    exact s.frame_phase c
  collar := by
    obtain ⟨d, hd, g⟩ := TorusSheets.chargeSign M
    change d.val ≤ 1/4 at hd
    refine ⟨d, fun z t ht => ?_, fun z t ht => ?_, fun z w t hw => ?_⟩
    · have e : normalizedTime (z, t) = 0 :=
        timeRamp_left (le_trans (show t.val ≤ d.val from ht.le) hd)
      rw [param, e, phase_left, one_mul]
      exact a z
    · have e : normalizedTime (z, t) = 1 := timeRamp_right (by change 3/4 ≤ t.val; linarith)
      rw [param, e, phase_right]
      exact b z
    · have h := g z w hw
      dsimp only [param, heightProfile]
      rw [phase_unit _ (s.unit_far (center_far h)), one_mul]
      exact far _ h _

def pairedSheet (M K) : PhasedFilm K (Models.empty M .lifted) (M.empty .lifted) :=
  peak.phasedSheet K _ _ rfl rfl (fun z t => (loopAt (t * peak.heightRamp (height z)))⁻¹)
    ((loopAt_continuous.comp (clock_continuous.mul
      ((peak.heightRamp_continuous.comp height_continuous).comp continuous_fst))).inv)
    (fun z => by simp [loopAt_zero]; rfl)
    (fun z => by rw [one_mul, mul_inv_cancel]; rfl)
    (fun z hz t => by rw [peak_far (center_far hz), mul_zero, loopAt_zero, inv_one])

end TorusSheets.Profile

def raiseTwist (M K n) : PhasedFilm K (twistedVacuum M n) (twistedVacuum M (n+1)) :=
  Profile.up.phasedSheet K _ _ rfl rfl (fun z _ => twistPhase n z)
    ((twistPhase_continuous n).comp continuous_fst)
    (fun _ => rfl)
    (fun z => by rw [twistedVacuum_u, twistPhase, twistPhase, zpow_add, zpow_one, mul_comm]; rfl)
    (fun _ hz _ => twistPhase_far n hz)

def lowerTwist (M K n) : PhasedFilm K (twistedVacuum M (n+1)) (twistedVacuum M n) :=
  Profile.down.phasedSheet K _ _ rfl rfl (fun z _ => twistPhase (n+1) z)
    ((twistPhase_continuous (n+1)).comp continuous_fst)
    (fun _ => rfl)
    (fun z => by
      rw [twistedVacuum_u, twistPhase, twistPhase, zpow_add, zpow_one]
      simp only [Profile.heightRamp, loopAt_one_sub]
      rw [mul_comm (_ ^ n), inv_mul_cancel_left])
    (fun _ hz _ => twistPhase_far _ hz)

def bareSheet (M K) : Bool → PhasedFilm K (Models.empty M .bare) (M.empty .bare)
  | true => Profile.up.bareSheet M K
  | false => Profile.down.bareSheet M K

namespace TorusSheets.Profile

def midpoint : OpenUnit := ⟨1/2, by norm_num⟩

def low : Band := ⟨-(1/2), by norm_num⟩

def high : Band := ⟨1/2, by norm_num⟩

def zeroBand : Band := ⟨0, by norm_num⟩

lemma footprint' (s : Profile) (x) :
    x ∈ TangleCategory.support s.frame ↔ x.2 = midpoint ∧ s.heightRamp (height x.1) = 1/2 :=
  (s.footprint _).trans (and_congr_left (fun _ => (by symm; exact Subtype.ext_iff)))

open scoped Real

lemma span (s : Profile) {w : Band} (h : s.heightRamp w = 1/2) (z v) :
    s.frame ((z, w), midpoint) v 0 = 4 * (show ℝ from v.2) ∧
    s.frame ((z, w), midpoint) v 1 = π * s.slope w * (show ℝ from v.1.2) := by
  have g := (s.footprint' ((z, w), midpoint)).mpr ⟨rfl, h⟩
  rw [s.frame_eq g]
  exact s.jet_normalMap ((s.frame_supp _).mp g) _

lemma oppositeSheets_pairedSheet (M K) : OppositeSheets (Profile.pairedSheet M K) := by
  refine ⟨rfl,low,high,show -(1/2:ℝ) < 1/2 by norm_num,midpoint,?_,4,π*2,
    by norm_num, by positivity, fun z v => ?_, fun z v => ?_⟩
  · refine Set.ext fun x =>
      (peak.footprint' x).trans (and_congr_right (fun _ =>
        (peak_half _).trans (or_congr (by symm; exact Subtype.ext_iff) (by symm; exact Subtype.ext_iff))))
  · rw [← show peak.slope low = 2 by norm_num [slope, low]]
    exact peak.span (w := low) ((peak_half _).mpr (.inl rfl)) _ _
  · rw [← mul_neg, ← show peak.slope high = -2 by norm_num [slope, high]]
    exact peak.span (w := high) ((peak_half _).mpr (.inr rfl)) _ _

lemma up_singleSheet (p : PhasedFilm K x y) (l : p.diagram.list = []) (e : p.diagram.w = up.frame) :
    SingleSheet p true := by
  refine ⟨l, zeroBand, midpoint, ?_, 4, π*2, by norm_num, by positivity, ?_, fun z v => ?_⟩
  · rw [e]
    exact Set.ext (fun z => (up.footprint' z).trans (and_congr_right fun _ =>
      (up_half _).trans (by symm; exact Subtype.ext_iff)))
  · exact iff_of_true (by positivity) rfl
  · rw [e]
    exact up.span (w := zeroBand) ((up_half _).mpr rfl) _ _

lemma down_singleSheet (p : PhasedFilm K x y) (l : p.diagram.list = [])
    (e : p.diagram.w = down.frame) :
    SingleSheet p false := by
  refine ⟨l,zeroBand,midpoint,?_,4,π*(-2),by norm_num,
    mul_ne_zero Real.pi_pos.ne' (by norm_num), ?_, fun z v => ?_⟩
  · rw [e]
    exact Set.ext (fun z => (down.footprint' z).trans (and_congr_right fun _ =>
      (down_half _).trans (by symm; exact Subtype.ext_iff)))
  · exact iff_of_false (by linarith [Real.pi_pos]) (by decide)
  · rw [e]
    exact down.span (w := zeroBand) ((down_half _).mpr rfl) _ _

end TorusSheets.Profile

theorem singleSheet_raiseTwist (M K n) : SingleSheet (raiseTwist M K n) true :=
  Profile.up_singleSheet _ rfl rfl

theorem singleSheet_lowerTwist (M K n) : SingleSheet (lowerTwist M K n) false :=
  Profile.down_singleSheet _ rfl rfl

theorem singleSheet_bareSheet (M K pos) : SingleSheet (bareSheet M K pos) pos := by
  cases pos
  · exact Profile.down_singleSheet _ rfl rfl
  · exact Profile.up_singleSheet _ rfl rfl

def pairedSheet (M K) : Detection.TraceMovie K (Models.empty M .lifted) :=
  ⟨Profile.pairedSheet M K, (Profile.oppositeSheets_pairedSheet ..).degree_zero⟩

theorem oppositeSheets_pairedSheet (M K) : OppositeSheets (pairedSheet M K).movie :=
  Profile.oppositeSheets_pairedSheet ..

end AnnularWords

end

end OAI.Geometry.ExoticSphere
