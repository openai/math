module

public import OAI.NumberTheory.Langlands.Compress
public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Compression contract locally

`R t` sends a local point to a point in the window from depth 0 to t in the packet.
Only the values on solar images of bounded nonnegative scores matter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Compress

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {D : Degree L} {E : Degree M} (C : Compress D E)
  {X Y : Type}
  [Lattice X] [Ranked X] [BT X] [MetricSpace X]
  [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y]
  {o : X} {p : Y}

structure Local (P : Prism L o) (Q : Prism M p) where
  R : ℝ → X → Y
  range {t} : 0 ≤ t → ∀ x, R t x ∈ Set.Icc p (shift p t)
  clip {t u} : 0 ≤ t → t ≤ u → ∀ x, R t x = R u x ⊓ shift p t
  lower {t} : 0 ≤ t → ∀ {f}, Score.Bounded f → 0 ≤ f →
    Q.send (C.S f) ⊓ shift p t ≤ R t (P.send f)
  concave {t} : 0 ≤ t → ∀ {f g h}, Score.Bounded f → 0 ≤ f →
    Score.Bounded g → 0 ≤ g → Score.Bounded h → 0 ≤ h →
    ∀ a : ℝ, interp (P.send f) (P.send g) a = P.send h →
    interp (R t (P.send f)) (R t (P.send g)) a ≤ R t (P.send h)
  upper {t} : 0 ≤ t → ∀ {f}, Score.Bounded f → 0 ≤ f →
    rk (R t (P.send f)) - rk p ≤ f.mean
  exact_neutral {t} : 0 ≤ t → ∀ {f}, Score.Bounded f → 0 ≤ f →
    (∀ a, D (f.ge a) = 0) →
    R t (P.send f) = Q.send (C.S f) ⊓ shift p t
  clean {t} : 0 ≤ t → ∀ {f g u N}, Score.InRange f 0 N → 0 ≤ N →
    D u = 0 → C.Rec g → IsCompl u (g.gt 0) → u ≤ f.ge N →
    rk (R t (P.send f)) - rk p ≤ f.mean + rk u * (t-N)

end OAI.NumberTheory.Langlands.Compress
