module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Frame
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.SignLoop
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SignTwist
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Irreducibility
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Paths

/-!
# EtaleInduction after sign twist along the spinning unit.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

namespace Spin

variable {n : Type} [DecidableEq n] [Fintype n]
variable {c} (s : c.Spin) (L : Coeff b.star.U.H n)

def beacon : c.Z.Aˣ := s.unit.unit

def torch : c.U.Aˣ := Units.map c.gap.loc.ψ.toMonoidHom s.beacon

def flare : Coeff c.U n := (L.pull c.back).twist s.torch

lemma induce [EtaleInduction] (good : L.Good) :
    ∃ W, Nonempty (Induced c.down c.bar (s.flare L) W) :=
  EtaleInduction.induce c.down le_rfl c.frame.1 _ c.frame.2 (s.flare L) ((good.pull _).twist _)

-- As Rich.response, using surjectivity
lemma rich_flare (hr : Rich L.toArithmeticSystem) : Rich (s.flare L).toArithmeticSystem := by
  apply Coeff.twist_rich
  let x := c.U.zero
  rw [Coeff.pull_toArithmeticSystem, rich_betti_iff _ x]
  rw [rich_betti_iff _ (c.back.lift x)] at hr
  refine top_unique (hr.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨δ,rfl⟩
  have e := (c.back.loc_lift x).symm
  obtain ⟨γ,p⟩ := c.open_back.paths_surjective _ _ (δ.cast e e)
  refine ⟨γ,?_⟩
  dsimp only
  rw [L.pull_betti c.back _ _ _ δ (.trans (heq_of_eq p) (Path.Homotopic.Quotient.cast_heq ..))]

open Sign Classical

private lemma overlap (x y : b.star.U.H.Mark) (e : x = y) (p) :
    L.shift x y p = 1 := by subst y; apply ArithmeticSystem.shift_rfl

lemma flare_shift (p : C(I,c.U.Mark)) (pr : ∀ i,
    c.B.open.coord (c.down.pt (c.U.loc (p i))) = s.p i) :
    ∃ e, ((s.flare L).shift (p 0) (p 1) e).val =
      if c.enter.pt (c.U.loc (p 0)) = s.y then -1 else 1 := by
  let a := c.back.lift.comp p
  have y i : b.ran (a i) = c.enter.pt (c.U.loc (p i)) := c.back_pt _
  obtain ⟨w,r⟩ := s.runs a (fun i => by rw [y, coordinates, pr])
  have e := c.enter_inj ((y 0).symm.trans ((congrArg b.ran w.symm).trans (y 1)))
  refine ⟨e,?_⟩
  change c.back.lift (p 1) = c.back.lift (p 0) at w
  rw [flare, Coeff.twist_shift,Coeff.pull_toArithmeticSystem,ArithmeticSystem.pull_shift,overlap L _ _ w.symm,
    Units.val_one]
  have t := r ⟨_,(continuous_root s.torch).comp p.continuous⟩ (fun i => by
    rw [y]
    exact root_sq _ _)
  rw [y] at t
  have d := root_dock s.torch _ _ e
  change root _ _ = if _ then -root _ _ else root _ _ at t
  rw [t] at d
  split at d <;> rename_i h
  · have q : eps s.torch _ _ (c.U.dock e) = -1 := Int.cast_injective (α := ℂ)
      (mul_right_cancel₀ (root_ne s.torch _) (by rw [← d]; simp))
    simp [h,q]
  · have q : eps s.torch _ _ (c.U.dock e) = 1 := Int.cast_injective (α := ℂ)
      (mul_right_cancel₀ (root_ne s.torch _) (by rw [← d]; simp))
    simp [h,q]

variable {s L}
lemma rich_induced {W} (D : Induced c.down c.bar (s.flare L) W)
    (hr : Rich L.toArithmeticSystem) : Rich W.toArithmeticSystem := by
  obtain ⟨x,hx⟩ := point_slot _ s.p s.good
  obtain ⟨m₀,e⟩ := c.B.U.surjective (x 0)
  let p := c.B.U.covering.liftPath x m₀ e.symm
  have coord i : c.B.open.coord (c.B.U.loc (p i)) = s.p i :=
    (congrArg _ (congrFun (c.B.U.covering.liftPath_lifts _ _ e.symm) i)).trans (hx i)
  have loop := c.B.open.injective_coord ((coord 0).trans ((coord 1).trans s.loop).symm)
  obtain ⟨u,eu,du⟩ := c.admit _ _ (s.at_y.trans (coord 0).symm)
  obtain ⟨i₀,rfl⟩ := D.sheetLift_surj _ _ du
  choose eq he using fun i => s.flare_shift L ((D.sheetLift i).comp p) (fun i => by
    rw [ContinuousMap.comp_apply,D.sheetLift_over,coord])
  refine D.rich (s.rich_flare _ hr) _ _ loop i₀ eq ?_
  intro i
  refine (he i).trans (if_congr ?_ rfl rfl)
  rw [← eu, c.enter_inj.eq_iff]
  exact (D.sheetLift_inj _).eq_iff

end Spin

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
