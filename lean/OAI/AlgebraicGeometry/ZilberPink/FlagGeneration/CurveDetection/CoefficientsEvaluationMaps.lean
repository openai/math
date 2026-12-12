module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsLineDivisor
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineCoordinates
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanSystem

/-!
# Evaluation morphisms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

open Polynomial

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

structure EvaluationMaps (D : MobiusBoundary P) (H : SeparatedDivisors Y P b c) where
  map : CoverCosts D H
  bay : Hom P.H Y.D
  cast : Hom D.full.total.H Y.H
  main : Hom D.out.total.H Y.U
  side : Bool → Hom D.full.total.H (LegendreFamily.line E).H
  pure : Hom D.full.total.H (Clean.line E c).H
  bay_pt (p) : Y.face.coord (bay.pt p) = P.coord p ∘ some ∘ xi
  cast_pt (t) :
    Y.coord (cast.pt t) =
      H.R.W.here (P.coord (D.full.base.pt t) ∘ some) (t D.full.z)
  main_pt (t) :
    Y.open.coord (main.pt t) =
      H.R.W.here (P.coord (D.out.base.pt t) ∘ some) (t D.out.z)
  side_pt (i t) :
    (LegendreFamily.line E).coord ((side i).pt t) () =
      aux i (P.coord (D.full.base.pt t) ∘ some) (t D.full.z)
  pure_pt (t) :
    (Clean.line E c).coord (pure.pt t) () = H.fresh (D.full.base.pt t) (t D.full.z)

lemma has_x (B : P.Strip) (i) :
    Has B.total.H (fun t => (P.coord (B.base.pt t) ∘ some) i) :=
  (Has.coord P (some i)).pull B.base

lemma CoverCosts.evaluationMaps (s : CoverCosts D H) : Nonempty (EvaluationMaps D H) := by
  obtain ⟨bay,e⟩ := Has.exists_hom Y.face le_rfl
    (v := fun p => P.coord p ∘ some ∘ xi) (fun i => Has.coord ..) (fun p => by
      have h := (H.safe p 0 (H.zero p)).here
      rw [H.R.W.zero] at h; exact (Y.good_face _).mpr h)
  obtain ⟨full,ef⟩ := Has.exists_hom Y.toPlain le_rfl
    (v := fun t => H.R.W.here (P.coord (D.full.base.pt t) ∘ some) (t D.full.z))
    (H.R.W.rep_here (has_x _) (Has.atom _) D.denom_pt)
    (fun t => (s.safe_pt t).here)
  obtain ⟨main,em⟩ := Has.exists_hom Y.open le_rfl
    (v := fun t => H.R.W.here (P.coord (D.out.base.pt t) ∘ some) (t D.out.z))
    (H.R.W.rep_here (has_x _) (Has.atom _) D.denout_pt)
    (fun t => (s.safe _ _ ((D.good ..).mp (D.out.good_coord t)).2).ok (D.zout_pt t))
  choose side es using fun i => Has.exists_hom (LegendreFamily.line E) le_rfl
    (v := fun t _ => aux i (P.coord (D.full.base.pt t) ∘ some) (t D.full.z))
    (fun _ => Pole.rep_aux (has_x _) (Has.atom _) D.denom_pt i)
    (fun t => (s.safe_pt t).aux i)
  have good t := (s.good ..).mp (D.full.good_coord t)
  have fresh : Has D.full.total.H (fun t => H.fresh (D.full.base.pt t) (t D.full.z)) :=
    (Has.rat _).add ((((Has.coord _ _).pull D.full.base).mul (Has.atom _)).div
      ⟨_,fun t => D.full.ringMap_apply t _⟩ (fun t => (good t).1))
  obtain ⟨clean,ea⟩ := Has.exists_hom (Clean.line E c) le_rfl
    (v := fun t _ => H.fresh (D.full.base.pt t) (t D.full.z))
    (fun _ => fresh)
    (fun t => (Clean.good_iff ..).mpr (good t).2)
  exact ⟨⟨s,bay,full,main,side,clean,e,ef,em,fun i t => congrFun (es i t) (),
    fun t => congrFun (ea t) ()⟩⟩

lemma evaluationMaps_exists (Y : BoundaryPair E ι) (hb : b ≠ 0) (hc : c ≠ 0) (hne : b ≠ c) :
    ∃ P, ∃ D : MobiusBoundary P, ∃ H : SeparatedDivisors Y P b c, Nonempty (EvaluationMaps D H) := by
  obtain ⟨P,⟨H⟩⟩ := horn_exists Y hb hc hne
  obtain ⟨D,s⟩ := lineDivisor_exists H
  exact ⟨P,D,H,s.evaluationMaps⟩

namespace EvaluationMaps

variable (A : EvaluationMaps D H)

lemma bay_X (i) : A.bay.ψ (Y.face.X i) = P.X (some (xi i)) :=
  hall_ext (S := P.H) fun p => congrFun (A.bay_pt p) i

lemma loc : Y.loc.comp A.main = A.cast.comp D.letIn := by
  refine hom_ext fun t => Y.toPlain.injective_coord ?_
  rw [comp_pt,comp_pt,Y.coord_loc,A.main_pt,A.cast_pt,D.base_pt,D.z_pt]

lemma base : Y.base.comp A.bay = A.cast.comp D.origin := by
  refine hom_ext fun t => Y.toPlain.injective_coord ?_
  rw [comp_pt,comp_pt,Y.coord_base,A.bay_pt,A.cast_pt,D.origin_pt,D.full.make_base,D.full.make_z,
    H.R.W.zero]
  rfl

lemma slope : A.cast.ψ (Y.X none) = D.t :=
  hall_ext (S := D.full.total.H) fun t => by
    change Y.coord (A.cast.pt t) none = _
    rw [A.cast_pt,H.R.W.q,D.t_pt,A.map.slope]

lemma side_pair : (A.side false).comp D.origin = (A.side true).comp D.origin := by
  refine hom_ext fun t => (LegendreFamily.line E).injective_coord (funext ?_)
  rintro ⟨⟩
  rw [comp_pt,comp_pt,A.side_pt,A.side_pt,D.origin_pt,D.full.make_z,aux_zero,aux_zero]

lemma fresh_base :
    (A.pure.comp D.origin).ψ ((Clean.line E c).X ()) = algebraMap ℚ _ b :=
  hall_ext (S := P.H) fun p => by
    change (Clean.line E c).coord ((A.pure.comp D.origin).pt p) () = _
    rw [comp_pt,A.pure_pt,D.origin_pt,D.full.make_z,H.fresh_zero,cast_q]
