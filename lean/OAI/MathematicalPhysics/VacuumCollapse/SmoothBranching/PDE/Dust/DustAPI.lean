module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Symmetric systems with a smoothly varying law

Another consequence of periodic stability: smooth WP with arbitrary
variations in the nonlinearities (with smooth compact convergence
on the base × state domain). Also uniqueness and support via flux signs.

We use this version of WP for a dust model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Dust

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

variable {ι : Type} [Fintype ι]

/-- Coefficients of a first-order quasilinear system for a vector indexed by ι. -/
structure Law (ι : Type) where
  A : V 4 × (ι → ℝ) → Fin 4 → Matrix ι ι ℝ
  f : V 4 × (ι → ℝ) → (ι → ℝ)

def domain (I : Set ℝ) : Set (V 4 × (ι → ℝ)) :=
  {p | p.1 ∈ slab I ∧ ‖p.2‖ < 1}

/-- Smooth symmetric hyperbolic system on the given spacetime slab with
unit ball state domain. Outside a spatial ball the system is trivial. -/
structure Good (L : Law ι) (I : Set ℝ) (R : ℝ) : Prop where
  smooth_A : ContDiffOn ℝ ∞ L.A (domain I)
  smooth_f : ContDiffOn ℝ ∞ L.f (domain I)
  sym : ∀ p ∈ domain I, ∀ i, (L.A p i).IsSymm
  pos : ∀ p ∈ domain I, ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (L.A p 0 *ᵥ v)
  far : ∀ p ∈ domain I, R ≤ ‖sp p.1‖ → L.f p = 0 ∧ ∀ i, i ≠ 0 → L.A p i = 0
/-- Solution on the slab with zero data at time τ. -/
structure Sol (L : Law ι) (I : Set ℝ) (R τ : ℝ) (u : V 4 → ι → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ u (slab I)
  small : ∀ x ∈ slab I, ‖u x‖ < 1
  eqn : ∀ x ∈ slab I, ∑ i, L.A (x, u x) i *ᵥ pd i u x = L.f (x, u x)
  far : ∀ x ∈ slab I, R ≤ ‖sp x‖ → u x = 0
  data : ∀ x, x 0 = τ → u x = 0

variable {I J : Set ℝ} {L : Law ι} {R τ : ℝ} {u : V 4 → ι → ℝ}

lemma Good.mono (h : Good L I R) (hs : J ⊆ I) : Good L J R := by
  have hd : domain (ι := ι) J ⊆ domain I := fun _ hp => ⟨hs hp.1, hp.2⟩
  exact ⟨h.1.mono hd, h.2.mono hd, fun _ hp => h.3 _ (hd hp),
    fun _ hp => h.4 _ (hd hp), fun _ hp => h.5 _ (hd hp)⟩

lemma Sol.mono (h : Sol L I R τ u) (hs : J ⊆ I) : Sol L J R τ u :=
  ⟨h.1.mono (fun _ hx => hs hx), fun _ hx => h.2 _ (hs hx), fun _ hx => h.3 _ (hs hx),
    fun _ hx => h.4 _ (hs hx), h.5⟩

lemma Sol.zero (hf : ∀ x ∈ slab I, L.f (x, 0) = 0) :
    Sol L I R τ (fun _ => 0) := by
  refine ⟨contDiffOn_const, by simp, fun x hx => ?_, by simp, by simp⟩
  rw [hf x hx]
  simp [pd]

/-- Flux sign for propagating vanishing on the side φ > 0 (positive sign for
backwards propagation). -/
def Sign (s : ℝ) (φ : V 4 → ℝ) (x : V 4) (A : Fin 4 → Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, 0 ≤ s * ∑ i, pd i φ x * (v ⬝ᵥ (A i *ᵥ v))

/-- One-sided support theorem on a compact set K, localized to {φ > 0}.
Vanishing propagates from t = τ towards t = a. The usual application has K
a spatial region × closed time interval, with u vanishing near the lateral
boundary. Only a zero germ near boundary points with φ > 0 is required.

For semilinear presentation, A may depend on u implicitly (evaluated on
the given solution), while f must satisfy the vanishing condition at zero
state. -/
class Barrier : Prop where
  zero {ι : Type} [Fintype ι] {a τ : ℝ} {K : Set (V 4)} (hc : IsCompact K)
    (hk : K ⊆ slab (uIcc a τ))
    {u : V 4 → ι → ℝ} {φ : V 4 → ℝ}
    {A : V 4 → Fin 4 → Matrix ι ι ℝ}
    {f : V 4 × (ι → ℝ) → ι → ℝ}
    (hu : ∀ x ∈ K, ContDiffAt ℝ 1 u x)
    (hφ : ∀ x ∈ K, ContDiffAt ℝ 1 φ x)
    (hA : ∀ x ∈ K, ContDiffAt ℝ 1 A x)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f (x, 0))
    (sym : ∀ x ∈ K, ∀ i, (A x i).IsSymm)
    (pos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (A x 0 *ᵥ v))
    (sign : ∀ x ∈ K, 0 < φ x → Sign (τ - a) φ x (A x))
    (eqn : ∀ x ∈ K, 0 < φ x → ∑ i, A x i *ᵥ pd i u x = f (x, u x))
    (hom : ∀ x ∈ K, 0 < φ x → f (x, 0) = 0)
    (data : ∀ x ∈ K, 0 < φ x → x 0 = τ → u x = 0)
    (lateral : ∀ x ∈ K, 0 < φ x → K ∈ 𝓝[slab (uIcc a τ)] x ∨ u =ᶠ[𝓝 x] 0) :
    ∀ x ∈ K, 0 < φ x → u x = 0

class API : Prop where
  unique {ι : Type} [Fintype ι] {I : Set ℝ} {R τ : ℝ} (ho : IsOpen I)
    (hc : I.OrdConnected) (hτ : τ ∈ I) {L : Law ι} (h : Good L I R)
    {u v : V 4 → ι → ℝ} (hu : Sol L I R τ u) (hv : Sol L I R τ v) :
    EqOn u v (slab I)

  support {ι : Type} [Fintype ι] {I : Set ℝ} {R τ a : ℝ} (ho : IsOpen I)
    (hi : uIcc a τ ⊆ I) {L : Law ι} (h : Good L I R)
    {u : V 4 → ι → ℝ} (hu : Sol L I R τ u) {φ : V 4 → ℝ}
    (hφ : ∀ x ∈ slab (uIcc a τ), ContDiffAt ℝ 1 φ x)
    (sign : ∀ x ∈ slab (uIcc a τ), 0 < φ x → Sign (τ - a) φ x (L.A (x, u x)))
    (hom : ∀ x ∈ slab (uIcc a τ), 0 < φ x → L.f (x, 0) = 0) :
    ∀ x ∈ slab (uIcc a τ), 0 < φ x → u x = 0

  solve {ι : Type} [Fintype ι] {I : Set ℝ} {R τ a b : ℝ}
    (ho : IsOpen I) (hi : Icc a b ⊆ I) (hτ : τ ∈ Ioo a b)
    {L : Law ι} (h : Good L I R) {u : V 4 → ι → ℝ} (hu : Sol L I R τ u)
    {α : Type} {l : Filter α} {M : α → Law ι}
    (hg : ∀ᶠ i in l, Good (M i) I R)
    (hA : TendsCOn ∞ l (fun i => (M i).A) L.A (domain I))
    (hf : TendsCOn ∞ l (fun i => (M i).f) L.f (domain I)) :
    ∃ v, TendsCOn ∞ l v u (slab (Ioo a b)) ∧ ∀ᶠ i in l, Sol (M i) (Ioo a b) R τ (v i)

/-- Continuous dependence for *any* choice of solutions on a fixed open slab. -/
lemma Sol.tends [API] (ho : IsOpen I) (hc : I.OrdConnected) (hτ : τ ∈ I)
    (h : Good L I R) (hu : Sol L I R τ u)
    {α : Type} {l : Filter α} {M : α → Law ι}
    (hg : ∀ᶠ i in l, Good (M i) I R)
    (hA : TendsCOn ∞ l (fun i => (M i).A) L.A (domain I))
    (hf : TendsCOn ∞ l (fun i => (M i).f) L.f (domain I))
    {v} (hv : ∀ᶠ i in l, Sol (M i) I R τ (v i)) :
    TendsCOn ∞ l v u (slab I) := by
  intro x hx
  have hseg : uIcc τ (x 0) ⊆ I := hc.uIcc_subset hτ hx
  obtain ⟨a, ha, ha'⟩ := (eventually_nhdsWithin_of_eventually_nhds
    (ho.eventually_mem (hseg (left_mem_Icc.mpr (inf_le_sup)))) |>.and
      (eventually_mem_nhdsWithin (s := Iio (min τ (x 0))))).exists
  obtain ⟨b, hb, hb'⟩ := (eventually_nhdsWithin_of_eventually_nhds
    (ho.eventually_mem (hseg (right_mem_Icc.mpr (inf_le_sup)))) |>.and
      (eventually_mem_nhdsWithin (s := Ioi (max τ (x 0))))).exists
  obtain ⟨at', ax⟩ := lt_min_iff.mp (mem_Iio.mp ha')
  obtain ⟨tb, xb⟩ := max_lt_iff.mp (mem_Ioi.mp hb')
  have ht : τ ∈ Ioo a b := ⟨at', tb⟩
  have hx' : x ∈ slab (Ioo a b) := ⟨ax, xb⟩
  have hi := hc.out ha hb
  have hi' := Ioo_subset_Icc_self.trans hi
  obtain ⟨w, hw, he⟩ := API.solve ho hi ht h hu hg hA hf
  refine (hw _ hx').congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually he, tendsto_fst.eventually hg, tendsto_fst.eventually hv,
    tendsto_snd.eventually ((isOpen_slab isOpen_Ioo).eventually_mem hx')] with z he hg hv hz
  exact API.unique isOpen_Ioo ordConnected_Ioo ht (hg.mono hi') he (hv.mono hi') hz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Dust
