module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalObserverAPI

/-!
# Recognizing the last cut (§3)

Comparison with other completions and the affine-length test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus

set_option autoImplicit false
@[expose] public section

open Set Filter
open scoped ContDiff Topology
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section

variable {N X : Mfd 4}

/-! ## Affine-length test -/

/-- Nonzero future null. -/
def Light (g : Lor N) (p : Tangent N) : Prop :=
  g.IsCausal p ∧ g.normSq p = 0 ∧ p.vec ≠ 0

/-- The intrinsic criterion at the level of individual null rays.
Take a future-complete ray p. Transport a future null field W along it, not
parallel to p (thus pairing negative), and from each p(t) launch that new ray.
Then

* p has endpoint (u,θ) in the finished sky (ordinary Scri plus last cut);
* W has a nonzero limit, `b` times the conformal gradient
  (= generator / lapse);
* the affine times of the new rays tend to
  (remaining Bondi time) / `b`.

In particular this limit is zero exactly for endpoint at the cut, since on each
generator Bondi time increases strictly. -/
def AffineTest (g : Lor N) (M B : Set N) (F : Sky N) : Prop :=
  ∀ p, Light g p → Ici 0 ⊆ g.life M p →
  ∀ W : ℝ → V 4, Light g ⟨p.base, W 0⟩ → bil (g.mat p.base) p.vec (W 0) < 0 →
    N.ParallelOn g.mat (g.pos M p) W (Ici 0) →
    let w : ℝ → Tangent N := fun t => ⟨g.pos M p t, W t⟩
    ∃ (u : ℝ) (θ : sph 2), u ≤ F.cut B θ ∧ ∃ b > (0 : ℝ),
      Tendsto w atTop
        (𝓝 ⟨F.e (u, θ), (b / F.lapse (u, θ)) • F.generator (u, θ)⟩) ∧
      (∀ᶠ t in atTop, BddAbove (g.life M (w t))) ∧
      Tendsto (fun t => sSup (g.life M (w t))) atTop
        (𝓝 ((F.last B θ - F.bondi (u, θ)) / b))

/-! ## Comparison class -/

/-- A possible patch with Scri; ambient manifold as with the original sky.
`P` the interior, `D` that with boundary; `g` physical, `h` conformal. -/
structure Collar (X : Mfd 4) where
  g : Lor X
  h : Lor X
  Ω : X → ℝ
  P : Set X
  D : Set X

namespace Collar
variable (c : Collar X)

def normal (x : X) : V 4 := (c.h.mat x)⁻¹ *ᵥ jac X line c.Ω x 0

/-- Coordinates adapted to the half space. `x 0` is allowed to differ from Ω.
C¹ trace requirement and derivative bound in these C² coordinates. Bounding
metric derivatives is equivalent to bounding Christoffels. -/
structure Chart (x : X) (e : OpenPartialHomeomorph X (V 4)) : Prop where
  source : x ∈ e.source
  chart : IsChart X 2 e
  side : ∀ᶠ z in 𝓝 x, (z ∈ c.D ↔ 0 ≤ e z 0) ∧ (z ∈ c.P ↔ 0 < e z 0)
  ratio : ∃ f : X → ℝ, 0 < f x ∧ CdAt X line 1 f x ∧
    ∀ᶠ z in 𝓝 x, c.Ω z = e z 0 * f z
  trace : ContDiffWithinAt ℝ 1 (c.h.inChart e).mat {z | z 0 = 0} (e x)
  bound : ∃ C, ∀ᶠ z in 𝓝 (e x), 0 < z 0 →
    ∀ v, √(z 0) * ‖fderiv ℝ (c.h.inChart e).mat z v‖ ≤ C * ‖v‖

/-- Comparison class as in §3, except for transport (see below). -/
structure Good : Prop where
  atlas : Reg X 3
  regular : c.g.Regular 2 c.P
  regular_h : c.h.Regular 2 c.P
  continuous : c.h.GoodOn c.D
  subset : c.P ⊆ c.D
  cd : ∀ x ∈ c.D, CdAt X line 2 c.Ω x
  pos : ∀ x ∈ c.P, 0 < c.Ω x
  conformal : ∀ x ∈ c.P, c.h.mat x = c.Ω x ^ 2 • c.g.mat x
  same : c.g.SameCones c.h
  future : ∀ x ∈ c.D \ c.P, Light c.h ⟨x, c.normal x⟩
  chart : ∀ x ∈ c.D \ c.P, ∃ e, c.Chart x e

/-- Transport of the screen metric under flow of the normal. Formulated by
testing with parameterizations taking time lines into generators of the
boundary: the pulled-back metric is time independent. Exactly the usual
condition — here normal is C¹ along the boundary by C¹ traces; in its local
flowboxes the induced metric has only angular components. -/
def Transport : Prop :=
  ∀ U : Set (ℝ × sph 2), IsOpen U → ∀ p : ℝ × sph 2 → X,
    let J := jac (line ×ᵐ sph 2) X p
    MapsTo p U (c.D \ c.P) → CdOn (line ×ᵐ sph 2) X 1 p U →
    (∀ z ∈ U, ∃ a : ℝ, (J z).col 0 = a • c.normal (p z)) →
    ∀ z ∈ U, ∀ᶠ t in 𝓝 z.1,
      (J (t, z.2))ᵀ * c.h.mat (p (t, z.2)) * J (t, z.2) =
      (J z)ᵀ * c.h.mat (p z) * J z

end Collar

/-- Comparison identified with an open subset of the ordinary sky. We specify
the C¹ diffeomorphism and write the conformal identities in the direction
from sky to comparison: `S` is its domain, `f` that map and `j` its inverse.
`r` is the positive ratio Ω'/Ω (for Ω' transported back).

Then `normal`, `affine` say the parameter changes on generators are positive
affine (locally on that generator, hence along each stretch in the domain).
Indeed we have df∙grad Ω = r ∙ grad Ω', with r constant along that generator.
We write that condition against `F.generator` (scaled by the lapse). -/
structure Comparison (h : Lor N) (M B : Set N) (F : Sky N)
    (c : Collar X) (i : X → N) (S : Set N) (f : N → X) (j : X → N)
    (r : N → ℝ) : Prop where
  subset : S ⊆ B
  nhds : ∀ x ∈ S, S ∈ 𝓝[B] x
  mapsTo : MapsTo f S c.D
  mapsTo_inv : MapsTo j c.D S
  inv : InvOn j f S c.D
  cd : CdOn N X 1 f S
  cd_inv : CdOn X N 1 j c.D
  eq : EqOn j i c.P
  mem : ∀ x ∈ S, f x ∈ c.P ↔ x ∈ M
  continuous : ContinuousOn r S
  pos : ∀ x ∈ S, 0 < r x
  ratio : ∀ x ∈ S, c.Ω (f x) = r x * F.Ω x
  conformal : ∀ x ∈ S,
    let J := jacWithin N X f S x
    Jᵀ * c.h.mat (f x) * J = r x ^ 2 • h.mat x
  normal : ∀ p ∈ F.dom, F.e p ∈ S →
    jacWithin N X f S (F.e p) *ᵥ F.generator p =
      (F.lapse p * r (F.e p)) • c.normal (f (F.e p))
  affine : ∀ p ∈ F.dom, F.e p ∈ S → ∀ᶠ t in 𝓝 p.1, r (F.e (t, p.2)) = r (F.e p)

/-- The ordinary sky is itself in the comparison class and contains all
comparison patches. -/
structure Canonical (g h : Lor N) (M B : Set N) (F : Sky N) : Prop where
  good : Collar.Good ⟨g, h, F.Ω, M, B⟩
  transport : Collar.Transport ⟨g, h, F.Ω, M, B⟩
  comparison {X : Mfd 4} (c : Collar X) (i : X → N) :
    c.D.Nonempty → c.Good → c.Transport → c.g.IsoEmb g 2 c.P M i →
    ∃ S f j r, Comparison h M B F c i S f j r

/-! ## Interface -/

/-- Tangential metric derivatives bounded and tangentially Lipschitz on
positive side. -/
def Tangential (H : V 4 → Mat 4 4) (x : V 4) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ C, ∀ y ∈ U, ∀ z ∈ U, 0 < y 0 → y 0 = z 0 →
    ‖H y - H z‖ ≤ C * ‖y - z‖ ∧
    ∀ v : V 4, v 0 = 0 →
      ‖fderiv ℝ H y v‖ ≤ C * ‖v‖ ∧
      ‖fderiv ℝ H y v - fderiv ℝ H z v‖ ≤ C * ‖y - z‖ * ‖v‖

structure Collar.Strong (c : Collar X) : Prop extends c.Good where
  strong : ∀ x ∈ c.D \ c.P, ∃ e, c.Chart x e ∧ Tangential (c.h.inChart e).mat (e x)

class SkyTestAPI : Prop where
  test {N : Mfd 4} {g h : Lor N} {M B P D : Set N} {F : Sky N} :
    Collar.Strong ⟨g, h, F.Ω, P, D⟩ → F.Ok g h P D → F.End g h M B P D →
    M.Nonempty → IsOpen M → g.PastSet P M → g.Exhausts M P D →
    Canonical g h M B F ∧ AffineTest g M B F

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus
