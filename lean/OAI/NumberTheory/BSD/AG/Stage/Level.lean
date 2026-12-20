module
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.End.Isogeny
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.WidthRR.API
import OAI.NumberTheory.BSD.AG.Stage.Clean
import OAI.NumberTheory.BSD.AG.Widths.Level
import OAI.NumberTheory.BSD.AG.Widths.Positive
import OAI.NumberTheory.BSD.AG.Stage.SubComp

/-!
# Level comparison of width lines
-/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)
open scoped ComplexOrder

variable [GradeAPI]
variable (E : Geo) {A : Type} [CommRing A] (u : A) {J : Scope} {W : Width}

theorem rel_pull_line_proj (hw : RawWidth false W) (hs : W.In J)
    (hu : u^2 = -1 ∨ RealMatrix W) (d : ℕ+) :
    Rel ((line E u false J W).pull (proj E A J d))
      (line E u true J (pullW (lev J (d : ℚ)⁻¹) W)) := by
  rw [← sub_lev_inv (u := u)]
  exact rel_pull_line_sub E u J (AGSubst.lev.mode le_rfl (by decide))
    hw hs (hu.imp_right fun h => ⟨h,.lev⟩) .lev

theorem rel_pull_line_step (hw : RawWidth false W) (hs : W.In J)
    (hu : u^2 = -1 ∨ RealMatrix W) (d : ℕ+) :
    Rel ((line E u false J W).pull (step E A J d))
      (line E u false J (pullW (lev J d) W)) := by
  rw [← sub_lev (u := u)]
  exact rel_pull_line_sub E u J .lev_natCast
    hw hs (hu.imp_right fun h => ⟨h,.lev⟩) .lev

variable {d : ℕ+}

theorem rel_pull_line_proj_lev (hs : W.In J)
    (hu : u^2 = -1 ∨ RealMatrix W)
    (hd : RawWidth false (pullW (lev J d) W)) :
    Rel ((line E u false J (pullW (lev J d) W)).pull (proj E A J d))
      (line E u true J W) := by
  have h := rel_pull_line_proj E u hd (hs.in_pullW_lev ..)
    (hu.imp_right fun h => h.pullW .lev) d
  rwa [pullW_pullW, lev_mul_inv _ (by positivity), hs.pullW_proj] at h

theorem rel_pull_line_step_lev (hs : W.In J)
    (hu : u^2 = -1 ∨ RealMatrix W)
    (hd : RawWidth false (pullW (lev J d) W)) (e : ℕ+) :
    Rel ((line E u false J (pullW (lev J d) W)).pull (step E A J e))
      (line E u false J (pullW (lev J (d*e : ℕ+)) W)) := by
  have h := rel_pull_line_step E u hd (hs.in_pullW_lev ..)
    (hu.imp_right fun h => h.pullW .lev) e
  rw [pullW_pullW, lev_mul_lev] at h
  simpa using h

variable [Curve.IsogenyAPI] [Curve.GeometryAPI]
variable [Smooth E A]

/-- Acyclicity for a PD width line, even on division stages: descend
to a sufficiently divisible level and apply the ordinary theorem there
and at all higher levels. -/
theorem acyclic_line [WidthRR] {t : Bool} (hw : RawWidth t W) (hp : W.PD J)
    (hu : u^2 = -1 ∨ RealMatrix W) :
    (line E u t J W).Acyclic := by
  cases t
  · exact line_acyclic E u hw hp hu
  obtain ⟨d,h⟩ := Axis.eventually_dlarge.mp hw.eventually_lev
  have hd := h d dvd_rfl J
  refine (rel_pull_line_proj_lev E u hp.supp hu hd).iso.acyclic_iff.mp
    (acyclic_pull_proj (fun e => ?_) d)
  refine (rel_pull_line_step_lev E u hp.supp hu hd e).iso.acyclic_iff.mpr ?_
  exact line_acyclic E u (h (d*e) (dvd_mul_right _ _) J) (hp.pullW_lev (by positivity))
    (hu.imp_right fun h => h.pullW .lev)

end OAI.NumberTheory.BSD.AG.stage
