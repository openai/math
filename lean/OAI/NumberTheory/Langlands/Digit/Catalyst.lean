module

public import OAI.NumberTheory.Langlands.Digit.Unfold
public import OAI.NumberTheory.Langlands.Digit.DepthRing

/-!
# The catalyst lattice for a physical installation

P1 §H1.5.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

variable (p : ℕ) [Fact p.Prime]

instance (t : ℝ) : Algebra (AinfC p) (DepthRing p t) :=
  ((depthMk p t).comp (Ainf.theta p (Cp p))).toAlgebra

lemma depthRing_algebraMap (t : ℝ) (x : AinfC p) :
    algebraMap (AinfC p) (DepthRing p t) x = depthMk p t (Ainf.theta p (Cp p) x) := rfl

variable {p} {D : Type} [AddCommGroup D]

/-- Fiber kernel for an additive reading into O modulo depth t, at depth s ≤ t.
For greater depths s the depth is capped to t. -/
def readLat {t : ℝ} (d : D →+ DepthRing p t) (s : ℝ) : Raw p (DA p D) :=
  (LinearMap.ker (DA.extend p
    ((depthMap p (min_le_right s t)).toAddMonoidHom.comp d))).map (inc p _)

/-- The catalyst lattice on its active band; standard lattice off-band.
Half-open convention as throughout. -/
def catalystBand (a b h : ℝ) (d : D →+ DepthRing p (b * h)) : DShell p D :=
  (Set.Ioc (-Real.log b) (-Real.log a)).piecewise
    (fun u => readLat d (h * Real.exp (-u))) (fun _ => std p _)

/-- The catalyst lattice for physical installation, unfolded to all frequencies
(in particular giving the representative on the canonical slit). -/
def catalyst (a b h : ℝ) (d : D →+ DepthRing p (b * h)) : DShell p D :=
  periodize (-Real.log b) (catalystBand a b h d)

end OAI.NumberTheory.Langlands.Digit
