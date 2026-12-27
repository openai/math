module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open _root_.CategoryTheory CategoryTheory P3.Vol Ban _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]
variable {I K D : Type} {W : Ban ℝ P}


namespace Web

variable {G : Web P D}
namespace Cast

/-- Defect estimate for an equation family, rows `N`.

`a` acts on unknowns, `b` on residuals; equation is approximately
intertwined after cuts. Uniform weights on all edges, parameter
`fee` ~ log N + fineness. Log prec -N for defect. Rank fees
apply at sufficiently fine levels. No relation between source and
target cuts required.
-/
def Drift (d : G.Cast W) {X Y : ℕ × D → Ban ℝ P} (F : VH X Y)
    (obs : VH X (fun _ => W)) : Prop :=
  let u (N : ℕ) := ell N
  vwt u 0 F ∧
  ∃ (a : G.EOp X X) (b : G.EOp Y Y),
    G.wt u 0 a ∧ G.wt u 0 b ∧
    G.post a obs = G.pre obs (fun x => d.m x.2) ∧
    ∃ (S : ∀ N, ℕ → ∀ p, (X (N,p)).Space)
      (T : ∀ N, ℕ → ∀ q, (Y (N,q)).Space),
      Weight (G.fee u) (fun x => -(x.1:ℝ))
        (fun x => (S x.1 (G.J x.2) (G.p x.2)).ι.over _ ≫
          (G.post a F - G.pre F b) x ≫ (T x.1 (G.J x.2) (G.q x.2)).π.over _) ∧
      ∃ B : Growth, ∀ N J, B (u N) ≤ (J : ℕ) →
        (∀ p, (S N J p).quot.rank ≤ ENNReal.ofReal (Real.exp (-u N))) ∧
        (∀ q, (T N J q).rank ≤ ENNReal.ofReal (Real.exp (-u N)))

end Cast
end Web
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
