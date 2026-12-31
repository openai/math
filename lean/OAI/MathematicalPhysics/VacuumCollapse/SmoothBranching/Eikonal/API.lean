module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Optical functions

Local construction of optical functions in a regular sliced metric;
transport along the null generators; stability on nonfocal patches.
See Ge4, Iq2.1 and the coordinate constructions in V.

Use `Bichar.Optical g u x` (a pointwise, differential condition).
For a point reached from a fixed slice along a characteristic of an
existing optical function, `back g u a x` returns its foot on that slice.
To solve the initial value problem for optical functions with given
slice label `A`, use `A ∘ foot g a A b`, with an initial guess `b`
(to specify the branch). This produces one function ready for use
at all points of interest without further gluing.

* Near any point of the slice, use `localFoot`, i.e., `b = sp`. See
  also `API.localFoot_param` for stability there, allowing dependence
  on one auxiliary parameter.
* More generally we require a nonfocal ray from the slice (`Shot`) and
  the guess to select it; see `API.solve` (a single metric), `API.stable`
  (stability around such a shot).
* In particular we can perturb an existing optical function. For this
  use its `back` as the guess; see `API.perturb`.

Here labels are nondecreasing in the future-causal direction and the first
coordinate is future time. Propagation can go either way.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

/-- Future null direction field of an optical function, normalized. -/
def direction (g : Met) (u : V 4 → ℝ) (x : V 4) : V 4 :=
  let v := (g x)⁻¹ *ᵥ grad u x
  (v 0)⁻¹ • v

section

variable (g : Met) (a : ℝ) (A : V 3 → ℝ)

/-- Spatial position reached at time `t` from `z` on the slice. -/
def position (t : ℝ) (z : V 3) : V 3 :=
  (ray g a (z, grad A z) t).1

/-- Foot on the slice. Of potentially multiple inverses we take the
one nearest to our guess. Only used where this rule works. -/
def foot (b : V 4 → V 3) (x : V 4) : V 3 :=
  Classical.epsilon fun z =>
    position g a A (x 0) z = sp x ∧
    ∀ y, position g a A (x 0) y = sp x → dist z (b x) ≤ dist y (b x)

def localFoot : V 4 → V 3 := foot g a A sp

/-- Nonfocal shot. -/
structure Shot (z : V 3) (x : V 4) : Prop where
  cd_A : ContDiffAt ℝ 2 A z
  lives : Lives g a (z, grad A z) (x 0)
  eq : position g a A (x 0) z = sp x
  inv : (fderiv ℝ (position g a A (x 0)) z).IsInvertible

/-- Solution conclusions at a point. -/
structure Foot (B : V 4 → V 3) (x : V 4) : Prop extends Shot g a A (B x) x where
  cd : ContDiffAt ℝ 1 B x
  left : ∀ᶠ p in 𝓝 (x 0, B x), B (tx p.1 (position g a A p.1 p.2)) = p.2
  trace : x 0 = a → B x = sp x
  optical : Optical g (A ∘ B) x
  covector : grad (A ∘ B) x = cov g (x 0) (ray g a (B x, grad A (B x)) (x 0))
  transport : fderiv ℝ B x (direction g (A ∘ B) x) = 0

end

/-- Open-germ regular optical function at a point. -/
structure Solution (g : Met) (u : V 4 → ℝ) (x : V 4) : Prop where
  regular : Regular g x
  cd : ContDiffAt ℝ 2 u x
  optical_near : ∀ᶠ y in 𝓝 x, Optical g u y

/-- Deterministic back projection for an existing optical function. -/
def back (g : Met) (u : V 4 → ℝ) (a : ℝ) (x : V 4) : V 3 :=
  (ray g (x 0) (sp x, sp (grad u x)) a).1

/-- Can follow a characteristic back to the slice. -/
structure Reach (g : Met) (u : V 4 → ℝ) (a : ℝ) (x : V 4) (γ : ℝ → V 4) : Prop where
  here : γ (x 0) = x
  solution : ∀ t ∈ uIcc a (x 0), Solution g u (γ t)
  time : ∀ t ∈ uIcc a (x 0), γ t 0 = t
  deriv : ∀ t ∈ uIcc a (x 0), HasDerivAt γ (direction g u (γ t)) t

/-- Stability conclusions at a point. -/
structure TendsFoot {ι : Type} (k : ℕ∞ω) (l : Filter ι) (a : ℝ)
    (gi : ι → Met) (Ai : ι → V 3 → ℝ) (Bi : ι → V 4 → V 3)
    (B : V 4 → V 3) (u : V 4 → ℝ) (z : V 3)
    (x : V 4) (γ : ℝ → V 4) : Prop where
  value : B x = z
  tends : TendsCAt k l Bi B x
  tends_u : TendsCAt k l (fun i => Ai i ∘ Bi i) u x
  eventually_foot : ∀ᶠ p in l ×ˢ 𝓝 x, Foot (gi p.1) a (Ai p.1) (Bi p.1) p.2
  upgrade {m : ℕ∞ω} : 1 ≤ m → m ≤ ∞ →
    (∀ᶠ p in l ×ˢ 𝓝 z, ContDiffAt ℝ (m + 1) (Ai p.1) p.2) →
    (∀ t ∈ uIcc a (x 0), ∀ᶠ p in l ×ˢ 𝓝 (γ t), ContDiffAt ℝ (m + 1) (gi p.1) p.2) →
    ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ m (Bi p.1) p.2 ∧ ContDiffAt ℝ m (Ai p.1 ∘ Bi p.1) p.2

class API : Prop where
  /-- Nondegeneracy is enough on the tangent plane to the level set. -/
  shot_of_tangent {g : Met} {a : ℝ} {A : V 3 → ℝ} {z : V 3} {x : V 4}
    (cd : ContDiffAt ℝ 2 A z)
    (lives : Lives g a (z, grad A z) (x 0))
    (eq : position g a A (x 0) z = sp x)
    (inj : ∀ v, fderiv ℝ A z v = 0 → fderiv ℝ (position g a A (x 0)) z v = 0 → v = 0) :
    Shot g a A z x

  solve {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {a : ℝ} {A : V 3 → ℝ} {z : V 3} {x : V 4} {b : V 4 → V 3}
    (h : Shot g a A z x) (hb : b x = z) (hc : ContinuousAt b x)
    (hA : ContDiffAt ℝ (k + 1) A z)
    (hg : ∀ t ∈ uIcc a (x 0), ContDiffAt ℝ (k + 1) g (tx t (position g a A t z))) :
    foot g a A b x = z ∧ ContDiffAt ℝ k (foot g a A b) x ∧
      ∀ᶠ y in 𝓝 x, Foot g a A (foot g a A b) y

  /-- Solve in a neighborhood of the initial slice. -/
  localFoot_germ {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {a : ℝ} {A : V 3 → ℝ} {z : V 3}
    (hA : ContDiffAt ℝ (k + 1) A z) (hne : grad A z ≠ 0)
    (hg : ContDiffAt ℝ (k + 1) g (tx a z))
    (hs : ∀ᶠ y in 𝓝 (tx a z), Sliced (g y)) :
    localFoot g a A (tx a z) = z ∧ ContDiffAt ℝ k (localFoot g a A) (tx a z) ∧
      ∀ᶠ y in 𝓝 (tx a z), Foot g a A (localFoot g a A) y

  /-- Upgrade regularity along a solved branch, in particular to smoothness. -/
  cd {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {a : ℝ} {A : V 3 → ℝ} {x : V 4} {B : V 4 → V 3}
    (h : Foot g a A B x) (hA : ContDiffAt ℝ (k + 1) A (B x))
    (hg : ∀ t ∈ uIcc a (x 0), ContDiffAt ℝ (k + 1) g (tx t (position g a A t (B x)))) :
    ContDiffAt ℝ k B x

  stable {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {Ai : ι → V 3 → ℝ}
    {g : Met} {a : ℝ} {A : V 3 → ℝ} {z : V 3} {x : V 4} {b : V 4 → V 3}
    (h : Shot g a A z x) (hb : b x = z) (hc : ContinuousAt b x)
    (hA : TendsCAt (k + 1) l Ai A z)
    (hg : ∀ t ∈ uIcc a (x 0), TendsCAt (k + 1) l gi g (tx t (position g a A t z)))
    (hs : ∀ t ∈ uIcc a (x 0),
      ∀ᶠ p in l ×ˢ 𝓝 (tx t (position g a A t z)), Sliced (gi p.1 p.2)) :
    TendsFoot k l a gi Ai (fun i => foot (gi i) a (Ai i) b) (foot g a A b)
      (A ∘ foot g a A b) z x (fun t => tx t (position g a A t z))

  /-- Stability near the slice, with a parameter. -/
  localFoot_param {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {ι : Type} {l : Filter ι}
    {gi : ι → ℝ → Met} {Ai : ι → ℝ → V 3 → ℝ}
    {g : ℝ → Met} {a : ℝ} {A : ℝ → V 3 → ℝ} {z : V 3} {r : ℝ}
    (hne : grad (A r) z ≠ 0)
    (hA : TendsCAt (k + 1) l (fun i p => Ai i p.1 p.2) (fun p => A p.1 p.2) (r, z))
    (hg : TendsCAt (k + 1) l (fun i p => gi i p.1 p.2) (fun p => g p.1 p.2) (r, tx a z))
    (hs : ∀ᶠ p in 𝓝 (r, tx a z), Sliced (g p.1 p.2))
    (hsi : ∀ᶠ p in l ×ˢ 𝓝 (r, tx a z), Sliced (gi p.1 p.2.1 p.2.2)) :
    TendsCAt k l (fun i p => localFoot (gi i p.1) a (Ai i p.1) p.2)
      (fun p => localFoot (g p.1) a (A p.1) p.2) (r, tx a z) ∧
    ∀ᶠ p in l ×ˢ 𝓝 (r, tx a z),
      Foot (gi p.1 p.2.1) a (Ai p.1 p.2.1) (localFoot (gi p.1 p.2.1) a (Ai p.1 p.2.1)) p.2.2

  localFoot_tends {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {Ai : ι → V 3 → ℝ}
    {g : Met} {a : ℝ} {A : V 3 → ℝ} {z : V 3}
    (hne : grad A z ≠ 0)
    (hA : TendsCAt (k + 1) l Ai A z) (hg : TendsCAt (k + 1) l gi g (tx a z))
    (hs : ∀ᶠ y in 𝓝 (tx a z), Sliced (g y))
    (hsi : ∀ᶠ p in l ×ˢ 𝓝 (tx a z), Sliced (gi p.1 p.2)) :
    TendsFoot k l a gi Ai (fun i => localFoot (gi i) a (Ai i)) (localFoot g a A)
      (A ∘ localFoot g a A) z (tx a z) (fun _ => tx a z)

  /-- No caustic along an existing solution. -/
  back_info {g : Met} {u : V 4 → ℝ} {a : ℝ} {x : V 4} {γ : ℝ → V 4} {A : V 3 → ℝ}
    (h : Reach g u a x γ) (he : u ∘ tx a =ᶠ[𝓝 (sp (γ a))] A) :
    back g u a x = sp (γ a) ∧ Foot g a A (back g u a) x ∧
    A ∘ back g u a =ᶠ[𝓝 x] u ∧
    ∀ t ∈ uIcc a (x 0), tx t (position g a A t (sp (γ a))) = γ t

  /-- Perturb an existing solution along any ray which can be traced
  back through the regular region. Only convergence germs at points
  of that ray are needed; of course convergence implies some regularity
  on larger sets. -/
  perturb {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {Ai : ι → V 3 → ℝ}
    {g : Met} {u : V 4 → ℝ} {a : ℝ} {x : V 4} {γ : ℝ → V 4} {A : V 3 → ℝ}
    (h : Reach g u a x γ) (he : u ∘ tx a =ᶠ[𝓝 (sp (γ a))] A)
    (hA : TendsCAt (k + 1) l Ai A (sp (γ a)))
    (hg : ∀ t ∈ uIcc a (x 0), TendsCAt (k + 1) l gi g (γ t))
    (hs : ∀ t ∈ uIcc a (x 0), ∀ᶠ p in l ×ˢ 𝓝 (γ t), Sliced (gi p.1 p.2)) :
    TendsFoot k l a gi Ai (fun i => foot (gi i) a (Ai i) (back g u a))
      (back g u a) u (sp (γ a)) x γ

  /-- Follow characteristics to the slice within a compact, provided
  a local stay condition holds in this direction. For instance a compact
  level on the slab with no other boundaries will work; or it can be
  truncated at an additional boundary where transversality is checked.
  We phrase the check using curves with prescribed first derivative:
  along such curves transverse functions increase strictly from their
  starting value (or decrease strictly). -/
  reach {g : Met} {u : V 4 → ℝ} {K : Set (V 4)} {x : V 4} {a : ℝ}
    (hK : IsCompact K) (hx : x ∈ K) (hs : ∀ y ∈ K, Solution g u y)
    (stay : ∀ y ∈ K, y 0 ∈ uIcc a (x 0) → y 0 ≠ a → u y = u x →
      ∀ c : ℝ → V 4, c (y 0) = y → HasDerivAt c (direction g u y) (y 0) →
      ∀ᶠ t in 𝓝 (y 0), t ∈ uIcc a (y 0) → c t 0 = t → u (c t) = u y → c t ∈ K) :
    ∃ γ, Reach g u a x γ ∧ ∀ t ∈ uIcc a (x 0), γ t ∈ K ∧ u (γ t) = u x

  /-- Uniqueness at a slice. -/
  unique {g : Met} {u v : V 4 → ℝ} {a : ℝ} {z : V 3}
    (hu : Solution g u (tx a z)) (hv : Solution g v (tx a z))
    (he : u ∘ tx a =ᶠ[𝓝 z] v ∘ tx a) :
    u =ᶠ[𝓝 (tx a z)] v

  /-- Uniqueness for transported quantities at a slice. -/
  unique_transport {g : Met} {u : V 4 → ℝ} {a : ℝ} {z : V 3}
    (hu : Solution g u (tx a z))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b c : V 4 → E}
    (hb : ∀ᶠ y in 𝓝 (tx a z), DifferentiableAt ℝ b y ∧ fderiv ℝ b y (direction g u y) = 0)
    (hc : ∀ᶠ y in 𝓝 (tx a z), DifferentiableAt ℝ c y ∧ fderiv ℝ c y (direction g u y) = 0)
    (he : b ∘ tx a =ᶠ[𝓝 z] c ∘ tx a) :
    b =ᶠ[𝓝 (tx a z)] c

  /-- One-sided extension; here no gradient orientation is assumed. -/
  extend_optical {k : ℕ∞ω} (hk : 2 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {u : V 4 → ℝ} {x : V 4}
    (hg : ContDiffAt ℝ (k + 1) g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hu : ContDiffAt ℝ (k + 1) u x) (hne : grad u x ≠ 0)
    (ho : ∀ᶠ y in 𝓝 x, y 0 < x 0 → bil (g y)⁻¹ (grad u y) (grad u y) = 0) :
    ∃ v, ContDiffAt ℝ k v x ∧ ∀ᶠ y in 𝓝 x,
      bil (g y)⁻¹ (grad v y) (grad v y) = 0 ∧ (y 0 < x 0 → v y = u y)

  /-- Reachability persists locally. Can keep additional conditions
  holding locally along the ray or near the point on the slice. -/
  reach_eventually {g : Met} {u : V 4 → ℝ} {a : ℝ} {x : V 4} {γ : ℝ → V 4}
    (h : Reach g u a x γ)
    {S Z : Set (V 4)} (hS : ∀ t ∈ uIcc a (x 0), S ∈ 𝓝 (γ t)) (hZ : Z ∈ 𝓝 (γ a)) :
    ∀ᶠ y in 𝓝 x, ∃ η, Reach g u a y η ∧ η a ∈ Z ∧ ∀ t ∈ uIcc a (y 0), η t ∈ S

  /-- Continue a null hypersurface to nearby optical levels (compare
  Ge4). The compact portion `K` must admit following characteristics
  back to the slice; this is expressed like the local stay condition in
  `reach`. We only need the optical equation on the hypersurface itself,
  with nonvanishing gradient and correct orientation (`Optical`).
  Assume moreover agreement of the initial label and the given defining
  function on the slice up to sign-preserving change (localized along
  the hypersurface). Then we get a single optical solution working around
  this portion, preserving the sign, even proportional with one positive
  factor.
  -/
  surface {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {F : V 4 → ℝ} {a : ℝ} {K : Set (V 4)} {A : V 3 → ℝ}
    (hK : IsCompact K) (h0 : ∀ x ∈ K, F x = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ (k + 2) g x)
    (hs : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hc : ∀ x ∈ K, ContDiffAt ℝ (k + 2) F x)
    (ho : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, F y = 0 → Optical g F y)
    (stay : ∀ y ∈ K, y 0 ≠ a →
      ∀ c : ℝ → V 4, c (y 0) = y → HasDerivAt c (direction g F y) (y 0) →
      ∀ᶠ t in 𝓝 (y 0), t ∈ uIcc a (y 0) → c t 0 = t → F (c t) = 0 → c t ∈ K)
    (slice : ∀ z, tx a z ∈ K → ContDiffAt ℝ (k + 2) A z ∧ grad A z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, ∃ c : ℝ, 0 < c ∧ A y = c * F (tx a y)) :
    ∃ u μ : V 4 → ℝ, (∀ x ∈ K, Solution g u x ∧ ContDiffAt ℝ (k + 1) u x ∧
        ContDiffAt ℝ k μ x ∧ 0 < μ x ∧ u =ᶠ[𝓝 x] μ * F) ∧
      ∀ z, tx a z ∈ K → u ∘ tx a =ᶠ[𝓝 z] A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal
