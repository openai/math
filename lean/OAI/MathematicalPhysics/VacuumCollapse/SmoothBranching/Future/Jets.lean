module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorEinstein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The curvature jet coordinates

For the records of "Smooth futures" (see `Full`), using exactly the
spatial STF projection of the manuscript for electric and magnetic parts.

Given a spacetime point and an orthonormal frame, we use the Weyl
components and **covariant** derivatives in that frame. More precisely we
define covariant derivative components by horizontal differentiation
on the frame bundle: apply a directional derivative in the frame direction
with frame itself varied by the parallel transport rule, so every slot
(including previous derivative slots) gets the connection correction.

Sign conventions: signature -+++, round sphere positive curvature;
magnetic components by positive cyclic shift (01 to 23), i.e. star
on first skew pair with volume form positive in the frame.

* `Faithful`: these coordinates are intrinsic and determine the whole
  covariant Weyl jet.
* Also needed (`JetAPI`): reading Kretschmann and tidal measurements
  from order zero; slope and span properties for the prescription proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

namespace Jet

abbrev Phase := V 4 × Mat 4 4
abbrev Fld := V 4 → Mat 4 4
abbrev Word := List (Fin 4)

/-- Horizontal lift of frame vector i. -/
def hor (g : Fld) (i : Fin 4) (p : Phase) : Phase :=
  (p.2.col i, Matrix.of fun a j => -Coord.christApply g p.1 (p.2.col i) (p.2.col j) a)

/-- Horizontal differentiation; repeated, outermost slot first. -/
def D (g : Fld) (i : Fin 4) (f : Phase → ℝ) (p : Phase) : ℝ :=
  fderiv ℝ f p (hor g i p)

def DList (g : Fld) (l : Word) (f : Phase → ℝ) : Phase → ℝ :=
  l.foldr (D g) f

def weylD (g : Fld) (l : Word) (p : Phase) : T4 4 := fun i j k h =>
  DList g l (fun z => pull4 (Coord.weyl g z.1) z.2 i j k h) p

/-- Frame components of covariant derivatives of Weyl. -/
def components {N : Mfd 4} (g : Lor N) (x : N) (b : Mat 4 4) (l : Word) : T4 4 :=
  weylD (N.inChart g.mat (N.chart x)) l (N.chart x x, b)

abbrev Slots (l : ℕ) := Fin (l + 2) → Fin 3
abbrev Tensor (l : ℕ) := EuclideanSpace ℝ (Slots l)

def slots {l : ℕ} (a b : Fin 3) (i : Fin l → Fin 3) : Slots l :=
  Fin.cons a (Fin.cons b i)

/-- Spatial symmetric trace-free tensors. Symmetry can be tested by
transposing each slot with the second slot. Trace in first two slots only. -/
def stf (l : ℕ) : Submodule ℝ (Tensor l) where
  carrier := {t |
    (∀ s i, t (s ∘ Equiv.swap i 1) = t s) ∧
    (∀ v, ∑ a, t (slots a a v) = 0)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => Finset.sum_const_zero⟩
  add_mem' {t u} ht hu := by
    refine ⟨fun s i => congrArg₂ (· + ·) (ht.1 s i) (hu.1 s i), fun v => ?_⟩
    change ∑ a, (t (slots a a v) + u (slots a a v)) = 0
    rw [Finset.sum_add_distrib, ht.2, hu.2, add_zero]
  smul_mem' c t ht := by
    refine ⟨fun s i => congrArg (c * ·) (ht.1 s i), fun v => ?_⟩
    change ∑ a, c * t (slots a a v) = 0
    rw [← Finset.mul_sum, ht.2, mul_zero]

def project (l : ℕ) : Tensor l →L[ℝ] stf l :=
  (stf l).orthogonalProjectionOnto

/-- Electric slot pair, or (if magnetic) dual pair. -/
def pair (magnetic : Bool) (a : Fin 3) : Fin 4 × Fin 4 :=
  if magnetic then ((a + 1).succ, (a + 2).succ) else (0, a.succ)

def word (q : ℕ) {l : ℕ} (v : Fin l → Fin 3) : Word :=
  (List.ofFn fun i => (v i).succ) ++ List.replicate (q - l) 0

def raw (c : Word → T4 4) (q l : ℕ) (magnetic : Bool) : Tensor l :=
  WithLp.toLp 2 fun s =>
    let ab := pair magnetic (s 0)
    c (word q (fun i : Fin l => s i.succ.succ)) ab.1 ab.2 0 (s 1).succ

/-- Indices q (derivative order), l (spatial derivatives),
electric/magnetic (false/true). -/
abbrev Index (m : ℕ) := Σ q : Fin (m + 1), Fin (q.val + 1) × Bool

abbrev Space (m : ℕ) := PiLp 2 (fun i : Index m => ↥(stf i.2.1.val))

end Jet

open Jet

/-- Product of all the spatial STF spaces through derivative order m. -/
def Readings (m : ℕ) := Space m

instance (m : ℕ) : NormedAddCommGroup (Readings m) :=
  inferInstanceAs (NormedAddCommGroup (Space m))

instance (m : ℕ) : InnerProductSpace ℝ (Readings m) :=
  inferInstanceAs (InnerProductSpace ℝ (Space m))

instance (m : ℕ) : FiniteDimensional ℝ (Readings m) :=
  inferInstanceAs (FiniteDimensional ℝ (Space m))

def Jet.decode (m : ℕ) : Readings m ≃ₗᵢ[ℝ] Space m := LinearIsometryEquiv.refl ..

def Jet.projected (m : ℕ) (c : Word → T4 4) : Readings m :=
  (decode m).symm (WithLp.toLp 2 fun i => project _ (raw c i.1.val i.2.1.val i.2.2))

/-- Coordinates of the curvature jet in the given frame (columns b). -/
def curvatureJet (m : ℕ) {N : Mfd 4} (g : Lor N) (x : N) (b : Mat 4 4) : Readings m :=
  projected m (components g x b)

/-- Intrinsic and complete (on shell). -/
structure Jet.Faithful : Prop where
  natural {M N : Mfd 4} {g : Lor M} {h : Lor N}
      {U : Set M} {V : Set N} {f : M → N} {x : M} :
    g.Regular ∞ U → h.Regular ∞ V → g.LocalIso h ∞ U V f → x ∈ U →
    ∀ b, components h (f x) (jac M N f x * b) = components g x b
  complete {M N : Mfd 4} {g : Lor M} {h : Lor N} {Λ : ℝ} {m : ℕ}
      {U : Set M} {V : Set N} {x : M} {y : N} {a b : Mat 4 4} :
    g.Einstein Λ ∞ U → h.Einstein Λ ∞ V → x ∈ U → y ∈ V →
    pull (g.mat x) a = eta 4 → pull (h.mat y) b = eta 4 →
    curvatureJet m g x a = curvatureJet m h y b →
    ∀ l : Word, l.length ≤ m → components g x a l = components h y b l

/-! ## Inputs to the prescription proof

Use coordinate metrics (also, arbitrary matrix fields when testing
variations) and a fixed constant rescaling c. -/

def coordJet (m : ℕ) (c : ℝ) (g : Fld) (q : Phase) : Readings m :=
  curvatureJet m ((Lor.ofSlice g).scale c) q.1 q.2

def dRec (m : ℕ) (c : ℝ) (g : Fld) (q : Phase) (h : Fld) : Readings m :=
  deriv (fun t : ℝ => coordJet m c (g + t • h) q) 0

class JetAPI : Prop where
  faithful : Jet.Faithful
  kretsch :
    ∃ f : Readings 0 → ℝ, Continuous f ∧ Dense {x | f x ≠ 0} ∧
      ∀ {N : Mfd 4} {g : Lor N} {Λ : ℝ} {U : Set N} {x : N} {b : Mat 4 4},
        g.Einstein Λ ∞ U → x ∈ U → pull (g.mat x) b = eta 4 →
        g.kretsch x - 8 * Λ ^ 2 / 3 = f (curvatureJet 0 g x b)
  tide (Λ : ℝ) (v : V 4) (hz : v 0 = 0) (hu : bil (eta 4) v v = 1) :
    ∃ (L : Readings 0 →L[ℝ] ℝ) (d : ℝ), L ≠ 0 ∧
      ∀ {N : Mfd 4} {g : Lor N} {U : Set N} {x : N} {b : Mat 4 4},
        g.Einstein Λ ∞ U → x ∈ U → pull (g.mat x) b = eta 4 →
        N.riemannApply g.mat x (b.col 0) (b *ᵥ v) (b.col 0) (b *ᵥ v) =
          L (curvatureJet 0 g x b) + d
  smooth {m : ℕ} {c : ℝ} (hc : 0 < c)
      {ι : Type} {l : Filter ι} {g : ι → Fld} {g₀ : Fld} {q : Phase} :
    (g₀ q.1).det ≠ 0 → TendsCAt ∞ l g g₀ q.1 →
    TendsCAt 1 l (fun i => coordJet m c (g i)) (coordJet m c g₀) q
  slope {m : ℕ} {c : ℝ} (hc : 0 < c)
      {ι : Type} {l : Filter ι} {g h : ι → Fld} {g₀ h₀ : Fld}
      {q : ι → Phase} {q₀ : Phase} {t : ι → ℝ} :
    (g₀ q₀.1).det ≠ 0 → TendsCAt ∞ l g g₀ q₀.1 → TendsCAt ∞ l h h₀ q₀.1 →
    Tendsto q l (𝓝 q₀) → Tendsto t l (𝓝 0) → (∀ᶠ i in l, t i ≠ 0) →
    Tendsto (fun i => (t i)⁻¹ • (coordJet m c (g i + t i • h i) (q i) -
      coordJet m c (g i) (q i))) l (𝓝 (dRec m c g₀ q₀ h₀))
  -- A change beyond order m+2 doesn't affect dRec.
  tail {m : ℕ} {c : ℝ} (hc : 0 < c) {g : Fld} {q : Phase}
      {φ : V 4 → ℝ} {h h' B : Fld} :
    ContDiffAt ℝ ∞ g q.1 → (g q.1).det ≠ 0 → ContDiffAt ℝ ∞ φ q.1 → φ q.1 = 0 →
    ContDiffAt ℝ ∞ h' q.1 → ContDiffAt ℝ ∞ B q.1 →
    (h =ᶠ[𝓝 q.1] fun x => h' x + φ x ^ (m + 3) • B x) →
    dRec m c g q h = dRec m c g q h'
  -- Test dRec with conormal jets φ^j A. Take null conormals in any
  -- open aperture around the basic ray, any transverse trace-free
  -- polarization M, and leading amplitude M/j!. Higher phase and
  -- amplitude derivatives are arbitrary. Together the outputs span.
  span {m : ℕ} {c : ℝ} (hc : 0 < c) {g : Fld} {q : Phase}
      {W : Submodule ℝ (Readings m)} :
    ContDiffAt ℝ ∞ g q.1 → Sliced (g q.1) → pull (c • g q.1) q.2 = eta 4 →
    (∀ᶠ p in 𝓝 (Pi.single 0 1 : V 3), ∀ (M : Mat 4 4) (j : ℕ), M.IsSymm →
      M *ᵥ ((g q.1)⁻¹ *ᵥ Bichar.wav (g q.1) p) = 0 → ((g q.1)⁻¹ * M).trace = 0 →
      2 ≤ j → j ≤ m + 2 →
      ∃ (φ : V 4 → ℝ) (A : Fld),
        ContDiffAt ℝ ∞ φ q.1 ∧ φ q.1 = 0 ∧ grad φ q.1 = Bichar.wav (g q.1) p ∧
        ContDiffAt ℝ ∞ A q.1 ∧ A q.1 = (j.factorial : ℝ)⁻¹ • M ∧
        dRec m c g q (fun x => φ x ^ j • A x) ∈ W) →
    W = ⊤

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
