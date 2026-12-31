module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs

/-!
# Null geodesics under conformal change

If `h = Ω²g` on an open region, the null geodesics through the same phase
point correspond by increasing reparametrization. If `t` is `g`-affine
time and `s` is `h`-affine time, then `ds/dt` is `Ω²` at `t` divided by `Ω²`
at the initial point. This applies on the **maximal** life intervals in
the given region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

public section
noncomputable section

class ReshapeAPI : Prop where
  conformal_null {N : Mfd 4} {g h : Lor N} {M : Set N} (hg : g.Regular 2 M)
      (hh : h.Regular 2 M) (Ω : N → ℝ)
      (hΩ : ∀ x ∈ M, CdAt N line 1 Ω x)
      (hpos : ∀ x ∈ M, 0 < Ω x)
      (he : ∀ x ∈ M, h.mat x = Ω x ^ 2 • g.mat x)
      {p : Tangent N} (hp : p.base ∈ M) (hn : g.normSq p = 0) :
      ∃ s : ℝ → ℝ, s 0 = 0 ∧ StrictMonoOn s (g.life M p) ∧
        s '' g.life M p = h.life M p ∧
        ∀ t ∈ g.life M p,
          HasDerivAt s (Ω (g.pos M p t) ^ 2 / Ω p.base ^ 2) t ∧
          g.flow M p t = (Ω (g.pos M p t) ^ 2 / Ω p.base ^ 2) • h.flow M p (s t)

namespace Regular
export ReshapeAPI (conformal_null)
end Regular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
