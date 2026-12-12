module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.SynchronizedMeasures
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.Resolution
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.Center

/-! Specialization, via interpolation. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Grid Transport
open Function

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open scoped LaurentSeries

namespace LinkedMeasurements
variable {S : Scale} {v : ℕ} {N : ℕ → ℕ} (r : LinkedMeasurements S v N)
variable {X : ComparisonFamily S.diagram i} {D : S.Pick → GL i (★ℝ)} {F : ModuleFlag S.K⸨X⸩ i}

open Classical in
def ripple (q : r.P.GridSite) (X : ComparisonFamily S.diagram i) (F : ModuleFlag S.K⸨X⸩ i) (z : ★ℂ) :=
  if h : InSmallDisc S.Soft z then push (X.P q.p).val ((r.pool q.p).view F h) else ⊥

def coast (q : r.P.GridSite) (X : ComparisonFamily S.diagram i) (F : ModuleFlag S.K⸨X⸩ i)
    (D : S.Pick → GL i (★ℝ)) (z : ★ℂ) : Case i :=
  {scene X F.sp D q.p with F := r.ripple q X F z}

def SpecializationsAgree : Prop :=
  ∀ {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    {X : ComparisonFamily S.diagram i} {F D} (q : r.P.GridSite),
    S.HorizontalData X F D →
    ∀ {m K}, (scene X F.sp D q.p).Costs S.k m → Wide S.k (N m) K →
    ∀ {g}, Both Limited g →
    q.bench.DiskRep (S.radius q.β) (fun z =>
      untwist g ((r.meter q).run K (r.coast q X F D z)))

lemma coast_phase (s : X.Still) (t : r.P.Tick) :
    r.coast t.seat X F D t.phase.s = r.mixer.mix X D (r.see F) t := by
  have h : r.mixer.pipe X t = 1 := s.spin ..
  simp only [InductionData.mix,h,Units.val_one,push_one,coast,ripple,dite_eq_left (t.visitor.wet r.good)]
  rfl

lemma coast_center (d : 8*v ≤ S.C) (a : S.HorizontalData X F D) (q : r.P.GridSite) (z)
    (hz : cnorm z ≤ sExp (-S.C*S.k)) :
    (scene X F.sp D q.p).NearCases S.k q.β v (r.coast q X F D z) := by
  have := r.good.giant
  have := r.good.starboard_giant
  have := r.good.breeze_giant
  have := (r.meter q).swell_giant
  have : MulTo S.Error S.Soft S.Error :=
    r.good.stern_gap.lift.mul_right
  have h := r.good.hush hz
  have w : InSmallDisc S.Soft z := h.relax r.good.error
  simp only [coast,ripple,dite_eq_left w,scene]
  refine ⟨?_, ⟨1,zero_lt_one,.refl _⟩,.refl _⟩
  have b := (r.pool q.p).view_near (a.reel ..) a.good w h
  rw [SmallDisc.view_origin] at b
  exact (b.symm.act (a.sound.P q.p)).relax (r.good.sharpens d)

lemma travel (s : X.Still) (t : r.P.Tick) :
    r.mixer.path X t = r.broadcast.travel X t.seat :=
  congrArg (· * _) (s.move ..)

lemma shore (d : 8*v ≤ S.C) (h : r.SpecializationsAgree)
    (a : S.HorizontalData X F D) (s : X.Still) (y : r.Sampled X F D) :
    r.broadcast.Read X F.sp D := by
  refine ⟨a.toSolid,a.good.sp,?_⟩
  intro _
  have b := r.broadcast.steady a.toSolid a.good.sp
  obtain ⟨m,bw⟩ := b.bound
  refine MeasurementSystem.heard b (N m) ?_
  intro K w
  have y : r.mixer.toMeasurementSystem.Heard _ _ := y
  refine r.L.specialize (y.sync w.valid) ?_
  intro q
  refine ⟨_,h q a (bw q) w (b.path q),fun z => ?_, S.C, r.good.C, ?_⟩
  · unfold MeasurementSystem.signals
    rw [r.travel s]
    erw [← r.coast_phase s]
  · intro z hz
    have hz := r.coast_center d a q z hz
    have := r.good.giant
    rw [← (r.meter q).stable w.valid (bw q).good ((bw q).of_haze hz).good hz]
    rfl

end LinkedMeasurements
end OAI.AlgebraicGeometry.ZilberPink.Availability
