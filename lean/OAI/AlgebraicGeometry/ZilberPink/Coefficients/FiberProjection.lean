module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InducedComparison

/-!
# Projection of an induced coefficient onto a sheet

The projection is compatible with arithmetic transport and comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace EtaleBasis
open FlagGeneration.CurveDetection.CocycleAction

variable {H J : Hall} {I : Type}
  [Algebra H.A J.A] [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A]
  [DecidableEq I] [Fintype I] (g : EtaleBasis H J I)
variable {n : Type} [DecidableEq n] [Fintype n] (V : Coeff J n)
variable (s : H.Mark) (x : J.Mark) (e : g.f.pt (J.loc x) = H.loc s)

def sheet : I :=
  (g.sol s).symm (g.yOver e)

lemma sheet_loc : J.loc (g.sheetLift (g.sheet s x e) s) = J.loc x :=
  congrArg g.up ((g.sol s).apply_symm_apply (g.yOver e))

def beta : Matrix n (I × n) ℚ :=
  (V.shift _ _ (g.sheet_loc s x e)).val * proj n ℚ (g.sheet s x e)

lemma beta_surj : ∃ M : Matrix (I × n) n ℚ, g.beta V s x e * M = 1 := by
  refine ⟨(proj n ℚ (g.sheet s x e))ᵀ * ((V.shift _ _ (g.sheet_loc s x e))⁻¹).val, ?_⟩
  rw [beta, Matrix.mul_assoc, ← Matrix.mul_assoc (proj n ℚ _), proj_mul_transpose]
  simp

lemma beta_P (h : V.Good) :
    (g.beta V s x e).map (algebraMap ℚ ℂ) * (g.P V s).val =
      (V.P x).val * fiberProjection n (fun i => J.eval x (g.b i)) := by
  rw [beta, Matrix.map_mul, proj_map, Matrix.mul_assoc, proj_P, ← Matrix.mul_assoc,
    h.P_eq _ _ (g.sheet_loc s x e)]
  rw [show J.eval (g.sheetLift (g.sheet s x e) s) = J.eval x from
    congrArg Sol.toRingHom (g.sheet_loc s x e)]
  rfl

lemma beta_map :
    (g.beta V s x e).map (algebraMap ℚ ℚ_[2]) =
      (V.tr _ _ (J.dock (g.sheet_loc s x e))).val * proj n ℚ_[2] (g.sheet s x e) := by
  rw [beta, Matrix.map_mul, proj_map, V.tr_dock]
  rfl

lemma beta_tr (t y) (d : g.f.pt (J.loc y) = H.loc t) (r : J.Route (J.loc x) (J.loc y)) :
    (g.beta V t y d).map (algebraMap ℚ ℚ_[2]) *
        ((g.arithmeticSystem V.toArithmeticSystem).tr s t (g.f.send e d r)).val =
      (V.tr x y r).val * (g.beta V s x e).map (algebraMap ℚ ℚ_[2]) := by
  let i := g.sheet s x e
  let j := g.sheet t y d
  have h := g.sheet_loc s x e
  have k := g.sheet_loc t y d
  let q := ((J.dock h).trans r).trans (J.dock k.symm)
  have p : g.send s i t j q = g.f.send e d r := by
    unfold send q
    rw [g.f.send_trans _ d, g.f.send_trans _ e, g.f.send_dock, g.f.send_dock]
    simp only [Hall.dock_rfl, Site.FPath.refl_trans, Site.FPath.trans_refl]
  have z : q.trans (J.dock k) = (J.dock h).trans r := by
    unfold q
    rw [Site.FPath.trans_assoc, ← J.dock_trans, Hall.dock_rfl, Site.FPath.trans_refl]
  rw [beta_map, beta_map, Matrix.mul_assoc]
  change _ * (proj n ℚ_[2] j * (g.tr V.toArithmeticSystem _ _ _).val) = _
  rw [g.tr_row _ _ _ p, ← Matrix.mul_assoc, ← Units.val_mul, ← V.tr_trans, z, V.tr_trans,
    Units.val_mul, Matrix.mul_assoc]

open OAI.NumberTheory.Transcendence.IteratedPeriods
attribute [local instance] etaleAnFacts

lemma beta_const {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (s : C(X,H.Mark)) (x : C(X,J.Mark)) (e : ∀ a, g.f.pt (J.loc (x a)) = H.loc (s a))
    (a b) : g.beta V _ _ (e a) = g.beta V _ _ (e b) := by
  let p : Path.Homotopic.Quotient a b := .mk (PathConnectedSpace.somePath _ _)
  -- Cf. ArithmeticSystem.sendLift_sail
  have m : g.f.send (e a) (e b) (J.sail ((p.map x).map J.loc)) =
      H.sail ((p.map s).map H.loc) := by
    unfold Hall.sail
    rw [Arch.path_map, Arch.path_map, Arch.path_map, Arch.path_map]
    exact OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_arch g.f.spec (g := (J.seat.comp J.loc).comp x)
      (i := (H.seat.comp H.loc).comp s) (fun z => g.f.seatOfEq (e z)) p
  have h := g.beta_tr V _ _ (e a) _ _ (e b) (J.sail ((p.map x).map J.loc))
  rw [m, ArithmeticSystem.tr_sail, ArithmeticSystem.tr_sail, Units.val_one, Units.val_one, Matrix.mul_one, Matrix.one_mul] at h
  exact Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective h.symm

end EtaleBasis
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
