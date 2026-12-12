module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# Arithmetic shifts under transport
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable {S H J : Hall}
  {x y : S.Pt} {u v : H.Pt}
  {n : Type} [DecidableEq n] [Fintype n]

lemma sending_eq {f g : Hom S H} (e : f = g)
    {i : f.pt x = u} {j : f.pt y = v} {k : g.pt x = u} {l : g.pt y = v}
    (r : S.Route x y) :
    f.send i j r = g.send k l r := by
  cases e; rfl

lemma sending_refl (f : Hom S H) (i : f.pt x = u) :
    f.send i i (.refl _) = .refl _ :=
  Tangent.send_refl _ (congrArg (Tangent.forget H) i)

lemma sending_symm (f : Hom S H) (i : f.pt x = u) (j : f.pt y = v) (r : S.Route x y) :
    f.send j i r.symm = (f.send i j r).symm :=
  Tangent.send_symm _ (congrArg (Tangent.forget H) i) (congrArg (Tangent.forget H) j) r

lemma sending_sail (f : Hom S H) (i : f.pt x = u) (j : f.pt y = v)
    (p : Path x y) (q : Path u v)
    (e : ∀ t, f.pt (p t) = q t) :
    f.send i j (S.sail (.mk p)) = H.sail (.mk q) := by
  subst u v
  have : p.map f.pt.continuous = q := Path.ext (funext e)
  rw [← this]
  exact f.send_sail (.mk p)

-- Cf Crossing
lemma sending_shift (V : ArithmeticSystem 2 H n)
    (f g : Hom S H) (e : f = g)
    {a b c d : H.Mark}
    (i : f.pt x = H.loc a) (j : f.pt y = H.loc b)
    (k : g.pt x = H.loc c) (l : g.pt y = H.loc d)
    (p : H.loc a = H.loc c) (q : H.loc b = H.loc d)
    (r : S.Route x y) :
    V.tr c d (g.send k l r) * GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (V.shift a c p) =
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (V.shift b d q) * V.tr a b (f.send i j r) := by
  rw [← V.tr_dock, ← V.tr_dock, ← V.tr_trans, ← V.tr_trans,
    Hom.send_dock_square f g e i j k l p q]
