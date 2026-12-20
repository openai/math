module

public import OAI.NumberTheory.BSD.C13.Frame.Defs
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.C03.Slope.Defs

@[expose] public section

open OAI.NumberTheory.RankCircuits.EC (Geo)
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C13

variable {E : Geo} {J : Scope} {A : AC}

/-- Module supporting change-of-center comparisons. The mass formula
is only required at centers zero.
`ℓ` measures unrestricted increments there. -/
structure Weighed (S : Split J) (F : BLex (widthChart E J) A) (ℓ : Width →ₗ[ℝ] ℝ) : Prop where
  good {W} : S.pos W → F.Good W
  rank_diag {a} (ha : S.Positive a) :
    (F.eval (S.diag a)).rank = (F.eval (S.diag 1)).rank * S.vol a
  mass_diag {a R} (ha : S.Positive a) (hR : GoodWidthIn S.u R) :
    (F.eval (S.diag a + R)).mass =
      ((F.eval (S.diag 1)).mass + (F.eval (S.diag 1)).rank * ℓ R) * S.vol a

/-- Centered bundle B, compared to diagonal D; k (expected rank). -/
structure CenterBound (B D : A.Bundle) (k : ℝ) : Prop where
  rank : B.rank = k
  rank_eq : B.rank = D.rank
  mass : B.mass = D.mass
  bound (g : ℝ → ℝ) (h : ∀ X, D.deg X ≤ ↑(g (len X))) :
    ∀ X, B.deg X ≤ ↑(g (len X))

class CenterLaw : Prop where
  run {E : Geo} {J : Scope} {A : AC} [A.Tensor]
    {S : Split J} {F : BLex (widthChart E J) A} {ℓ : Width →ₗ[ℝ] ℝ} (w : Weighed S F ℓ)
    {a p R} (ha : S.Positive a) (hp : S.Centers p) (hR : GoodWidthIn S.u R) :
    CenterBound (F.eval (S.center a p + R)) (F.eval (S.diag a + R))
      ((F.eval (S.diag 1)).rank * S.vol a)

theorem CenterBound.slopesGE {B D : A.Bundle} {k s : ℝ} (b : CenterBound B D k)
    (h : D.SlopesGE s) : B.SlopesGE s :=
  B.slope_lower_iff.mpr fun X hX => by
    rw [b.mass, b.rank_eq]
    exact le_sub_comm.mp (B.deg_le_coe.mp
      (b.bound (fun x => D.mass - s * (D.rank - x))
        (fun Y => D.deg_le_coe.mpr fun hY => le_sub_comm.mp (h.le_mass_sub hY)) X) hX)

namespace Weighed

variable [A.Tensor] [CenterLaw]
variable {S : Split J} {F : BLex (widthChart E J) A} {ℓ : Width →ₗ[ℝ] ℝ} (w : Weighed S F ℓ)
variable {a : Axis → ℚ} {p : Axis → MarkRow} {R : Width}
variable (ha : S.Positive a) (hp : S.Centers p) (hR : GoodWidthIn S.u R)
include w ha hp hR

theorem compare_center :
    CenterBound (F.eval (S.center a p + R)) (F.eval (S.diag a + R))
      ((F.eval (S.diag 1)).rank * S.vol a) :=
  CenterLaw.run w ha hp hR

theorem rank_center :
    (F.eval (S.center a p + R)).rank = (F.eval (S.diag 1)).rank * S.vol a :=
  (w.compare_center ha hp hR).rank

theorem mass_center :
    (F.eval (S.center a p + R)).mass =
      ((F.eval (S.diag 1)).mass + (F.eval (S.diag 1)).rank * ℓ R) * S.vol a :=
  (w.compare_center ha hp hR).mass.trans (w.mass_diag ha hR)

theorem bound_center (g : ℝ → ℝ)
    (h : ∀ X, (F.eval (S.diag a + R)).deg X ≤ ↑(g (len X))) :
    ∀ X, (F.eval (S.center a p + R)).deg X ≤ ↑(g (len X)) :=
  (w.compare_center ha hp hR).bound g h

theorem semi_center {s : ℝ} (h : (F.eval (S.diag a + R)).Semistable s) :
    (F.eval (S.center a p + R)).Semistable s := by
  have b := w.compare_center ha hp hR
  exact ⟨by rw [b.mass, b.rank_eq]; exact h.1, b.bound (s * ·) h.2⟩

theorem slopesGE_center {s : ℝ} (h : (F.eval (S.diag a + R)).SlopesGE s) :
    (F.eval (S.center a p + R)).SlopesGE s :=
  (w.compare_center ha hp hR).slopesGE h

end Weighed
end OAI.NumberTheory.BSD.C13
