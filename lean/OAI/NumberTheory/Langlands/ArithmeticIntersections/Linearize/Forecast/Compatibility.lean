module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.PrismLayer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.NumberTheory.Langlands.Dilational
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Compatibility of specialization on all points
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Geometry.Langlands Langlands

open Arith Langlands.LMS

variable [CompletionTheory.{0}] {C : Ac.{0}} [Tensor C] [Rows C] {ι : Type}
    {G : LMS C} [G.Cone] {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}
    {H : Height G n L R} {E : Arith} [Full E] (f : Forecast H E)
    {A : Row C} [LampOK (G A)] [Scannable (G A)]

theorem Forecast.compatibility (i) (s : Specialization (f.v i)) [s.Good] (x : G A) :
    f.loc i (R i x) = s.app (f.generic x) := by
  have p : IsSolar 0 0 (fun x : G A => f.loc i (R i x)) :=
    ((f.loc i).toSolar.isSolar A).comp ((R i).isSolar A)
  have q : IsSolar 0 0 (fun x : G A => s.app (f.generic x)) :=
    (s.solar.isSolar _).comp (f.generic.toSolar.isSolar A)
  refine (p.prism_sends x).unique ?_
  suffices h : p.prism = q.prism by rw [h]; exact q.prism_sends x
  suffices h : p.prism.rect = q.prism.rect by
    generalize p.prism = B, q.prism = D at *
    cases B; cases D; cases h; rfl
  funext w u
  ext
  rw [p.prism_rect, q.prism_rect]
  refine closure_minimal (t := {y : G A |
    f.loc i (R i (dilate w y)) = s.app (f.generic (dilate w y))}) ?_ ?_ (f.lamp_dense u.2)
  · rintro y ⟨hy, hf⟩
    rw [Set.mem_ofPred_eq]
    obtain ⟨k, hk, hr, hv⟩ := f.calibration hy hf
    have hky : f.generic y = (f.F.row A).ofScore (.ind k) := by
      rw [← hk, Row.ofScore_toScore]
    rw [f.generic.map_dilate, hky, s.app_dilate_ind _ w.2, hv _ _ w.2.le,
      Specialization.strip, s.sp_eq_spRat _ _ hr]
  · have d : Continuous (fun x : G A => dilate w x) :=
      continuous_const.dilate continuous_id
    have r : LipschitzWith 1 (fun x : G A => R i x) :=
      LipschitzWith.of_dist_le_mul fun x y => by simpa using (R i).dist_le x y
    exact isClosed_eq (((f.loc i).continuous A).comp (r.continuous.comp d))
      ((s.continuous_app _).comp ((f.generic.continuous A).comp d))
