module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonData
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations

/-!
# Single embedding-return

Part of a MarkedOrbitBranch (PeriodBounds.SchwarzBounds), for a single pick.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open PeriodBounds MarkedSystems

@[ext]
structure EmbeddingReturn (H : Hall) where
  x : H.Mark
  y : H.Mark
  φ : ℂ →+* ℂ
  via : φ.comp (H.eval x) = H.eval y

namespace EmbeddingReturn

variable {H J : Hall} (p : EmbeddingReturn H)

instance : Nonempty (EmbeddingReturn H) := ⟨H.zero,H.zero,RingHom.id _, rfl⟩

lemma spec (a) : p.φ (H.loc p.x a) = H.loc p.y a := DFunLike.congr_fun p.via a

def route : H.Route (H.loc p.x) (H.loc p.y) := H.via p.φ p.spec

def pass (f : Pass H J) : EmbeddingReturn J where
  x := f.lift p.x
  y := f.lift p.y
  φ := p.φ
  via := by
    ext a
    change p.φ (J.loc (f.lift _) a) = J.loc (f.lift _) a
    rw [f.loc_lift,f.loc_lift]
    exact p.spec _

lemma pass_route (f : Pass H J) :
    (p.pass f).route = f.sendLift p.x p.y p.route :=
  (f.send_via _ _ p.φ p.spec).symm

variable {i j : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]

def move (X : ArithmeticSystem 2 H i) : GL i ℚ_[2] := X.tr p.x p.y p.route

def shot (X : Panel 2 H i) : PointComparison i where
  P := X.P p.y
  M := X.fiber p.y
  tr := p.move X.toArithmeticSystem
  N := 0
  nil := .zero

lemma pass_move (f : Pass H J) (X : ArithmeticSystem 2 J i) :
    (p.pass f).move X = p.move (X.pull f) := by
  unfold move
  rw [pass_route]
  rfl

lemma pass_shot (f : Pass H J) (X : Panel 2 J i) :
    (p.pass f).shot X = p.shot (X.pull f) := by
  simp only [shot,pass_move]; rfl

variable (X : Panel 2 H i) (Y : Panel 2 H j)

lemma shot_unit : p.shot (.tate _ _ 0) = PointComparison.unit := by
  simp [shot,move,PointComparison.unit]

lemma shot_sum : p.shot (X.sum Y) = (p.shot X).sum (p.shot Y) := by
  apply PointComparison.ext <;> try rfl
  simp [shot,PointComparison.sum]

lemma shot_tensor : p.shot (X.tensor Y) = (p.shot X).tensor (p.shot Y) := by
  apply PointComparison.ext <;> try rfl
  simp [shot,PointComparison.tensor]

lemma shot_dual : p.shot X.dual = (p.shot X).dual := by
  rfl

end EmbeddingReturn
end OAI.AlgebraicGeometry.ZilberPink.Availability
