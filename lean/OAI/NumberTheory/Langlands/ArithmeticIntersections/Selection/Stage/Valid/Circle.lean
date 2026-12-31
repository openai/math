module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Lines
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Export
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ExpandAE
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.TitsMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SunClear

/-! # Sector restriction respects parallel sets -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)

open _root_.MeasureTheory

variable {u v : B.R.Place} {A : Lab o.proto.kit}

local notation "L(" u "," A ")" => (fun t => Arith.Place.canSun u (S.line A t))
local notation "l(" e "," A ")" => (fun t => Arith.Place.Eval.canSun e (S.line A t))

private theorem port_line (a : v.SectorOf u) (e : v.Eval) (A) :
    (a.port e).toFun ∘ l(e.expand u,A) = l(e,A) := by
  funext t; dsimp only [Function.comp_apply]
  rw [← u.rep_canSun,
    a.port_rep (u.good_canSun _), SolarGrouping.res_canSun a, v.rep_canSun]

include h

theorem groups_parallel {ι : Type} {f : ι → B.R.Place} (a : u.Groups f)
    (x : u.system (S.proto.row A)) :
    GeoParallel L(u,A) x ↔ ∀ i, GeoParallel L(f i,A) (u.res (f i) x) := by
  simp_rw [((h.guard _).line A).parallel_iff]
  apply a.ae_rep_iff x (fun e y => GeoParallel l(e,A) y)
  intro i e y
  have z := geoParallel_isometry ((h.fiber (e.expand u)).line A)
    (((a.sector i).port e).isometry _) y
  rwa [port_line, iff_comm] at z

private theorem ae_slide (x : u.system (S.proto.row A)) (t) :
    ∀ᵐ e ∂u.law, u.sections.rep (slide L(u,A) x t) e =
      slide l(e,A) (u.sections.rep x e) t := by
  have g := (h.guard u).line A
  exact (u.sections.rel_rep x).slide g.integrated (.of_forall g.fiber) g.rel t

theorem res_slide (a : v.SectorOf u)
    (x : u.system (S.proto.row A)) (t) :
    u.res v (slide L(u,A) x t) = slide L(v,A) (u.res v x) t := by
  apply (v.sections.eq_iff_rep _ _).mpr
  have h' : ∀ᵐ e ∂v.law, u.sections.rep (slide L(u,A) x t) (e.expand u) =
      slide l(e.expand u,A) (u.sections.rep x (e.expand u)) t :=
    (a.ae_expand_iff (P := fun d => u.sections.rep _ d = slide l(d,A) (u.sections.rep x d) t)).mpr
      ((h.ae_slide x t).mono fun _ hz _ => hz)
  filter_upwards [h', h.ae_slide (u.res v x) t, a.port_rep_ae x,
    a.port_rep_ae (slide L(u,A) x t)] with e he he' hp hp'
  rw [← hp', he, he', ← hp]
  have z :=
    (slide_isometry ((h.fiber (e.expand u)).line A)
      ((a.port e).isometry _) (u.sections.rep x (e.expand u)) t).symm
  rwa [port_line] at z

omit h [Equipment]
theorem groups_centered {ι : Type} {f : ι → B.R.Place} (a : u.Groups f)
    {D : Row B.R.B} (x : u.system D) :
    u.system.Centered x ↔ ∀ i, (f i).system.Centered (u.res (f i) x) := by
  rw [u.sections.centered_iff]
  have z := a.ae_rep_iff x (fun _ y => rk y = 0)
    (fun i e y => by rw [LMS.Embedding.rk_map])
  refine z.trans (forall_congr' fun i => ?_)
  exact ((f i).sections.centered_iff _).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
