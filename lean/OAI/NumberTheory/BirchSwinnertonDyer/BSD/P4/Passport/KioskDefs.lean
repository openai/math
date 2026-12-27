module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Blades
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Criteria
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Solvable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place

/-!
# Uniform bridge families and path collision

For bounded points on an affine étale sheet over the curve, we get a uniform
bridge background (stand) and interpolation tables for both sides at each
point. Edges from one point to another use the first-side and second-side
tables respectively. Eligible rows are based over their point. A sufficiently
small archimedean edge has the collision property, with a compatible lift of
its path between row labels.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSD.Common
open scoped unitInterval BSD.Common.Analytic

namespace BSD.P4.Passport

open Interp
local notation "Ω" => AlgebraicClosure ℚ

variable {W : Site}

/-- Bridge families and path collision. By convention the edge goes from
side `false` at a point to side `true` at another. -/
structure Kiosk (D : System W) (F : Sheet W.U) (S : Set (F.V.pts Ω)) where
  s : Stand
  along : Along s.T D
  finite : IsFinite along.target.scheme.left
  wing : Bool → S → Interp.Fork s
  over (a p i k) : (wing a p).ok i k →
    along.target.onPts Ω (((wing a p).table (.first i)).pt k) = F.φ.onPts Ω p

  range : Set (W.U.pts Ω)
  safe : Safe range
  source (k) : along.target.onPts Ω (s.S.pt k) ∈ range
  bound (a p i k) : along.target.onPts Ω (((wing a p).table (.first i)).pt k) ∈ range

  r : ℝ
  one_le : 1 ≤ r
  collision (p q : S) (γ : ArchSector) (w : ℚ) (hw : 0 < w) (h : ℝ) (hh : 0 ≤ h)
    (f : I → F.V.pt γ.emb.toRingHom)
    (hf : F.Crosses γ p q (Real.exp (-(r * (1 + h / w)))) f)
    (n : ℕ+) (i j : Bool) (k : (wing false p).Index (.first i) n) :
    (wing false p).ok i k.base →
      ∃ l : (wing true q).Index (.first j) n, (wing true q).ok j l.base ∧
        (((wing false p).table (.first i)).table s.S n w).Collides γ.toPlace.val.abs k
          (s.S.point n l.pt) ((w : ℝ) * l.mult) h ∧
        ∃ g : I → (D.Y n).pt γ.emb.toRingHom, Continuous g ∧
          g 0 = (D.Y n).map γ.emb.toRingHom rfl (along.label k) ∧
          g 1 = (D.Y n).map γ.emb.toRingHom rfl (along.label l) ∧
          ∀ t, (D.map n).app _ (g t) = F.φ.app _ (f t)


end BSD.P4.Passport

end OAI.NumberTheory.BirchSwinnertonDyer
