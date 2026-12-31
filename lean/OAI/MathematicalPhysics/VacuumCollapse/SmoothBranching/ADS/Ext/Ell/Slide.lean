module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRSeal

/-!
# Sliding elliptic fields

For recovering local anisotropic regularity (e.g. conormal gains).
Consider a sufficiently small disc and an analytic family of motions
inside the disc, starting at the identity. If the data moves analytically,
so does the solution.

The motions themselves are arbitrary under the hypotheses; they can
be nontrivial over the whole disc. In particular one can take motions
that are simple in an adapted chart.

`Glides.jet` records motion of *all* derivatives (at fixed points and
with fixed directions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

section

variable [Zoom]

structure Slide (p : ℝ) (x : KV 4) (V : K → KV 4 → KV 4) : Prop where
  hol : Hol (Function.uncurry V) (delta ×ˢ disc p x)
  zero : ∀ y ∈ disc p x, V 0 y = 0
  price : ∀ t ∈ delta, ∀ y ∈ disc p x, Price p (V t y)

variable {E : Type} [Arcs E]

def Moves (p : ℝ) (x : KV 4) (V : K → KV 4 → KV 4) (f : KV 4 → E) : Prop :=
  ∀ y ∈ disc p x, Arc fun t => f (y + V t y)

structure Glides (p : ℝ) (x : KV 4) (V : K → KV 4 → KV 4) (g : KFieldM) : Prop where
  moves : Moves p x V g
  jet (n : ℕ) (v : Fin n → KV 4) : Moves p x V (fun y => iterZ n g y v)

end

class SlideTheory [KRespond] : Prop where
  glides [Zoom] {w : ℝ} {h a Λ : K} {S : KFieldM} {H : KFieldV} :
    Light w h a Λ S H →
    ∀ {p : ℝ} {x : KV 4}, 0 ≤ p → x ∈ kBelt → Patch h p x →
    ∀ {V}, Slide p x V → Moves p x V S → Moves p x V H →
    Glides p x V (kcr h a Λ S H)
  hol [Zoom] {w : ℝ} {h a Λ : K} {S : KFieldM} {H : KFieldV} :
    Light w h a Λ S H →
    ∀ {p : ℝ} {x : KV 4}, 0 ≤ p → x ∈ kBelt → Patch h p x →
    Hol S (disc p x) → Hol H (disc p x) → Hol (kcr h a Λ S H) (disc p x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
