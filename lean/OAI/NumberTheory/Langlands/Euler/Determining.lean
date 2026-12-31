module

public import OAI.NumberTheory.Langlands.Euler.Degree
public import Mathlib.Topology.Separation.Basic
import OAI.NumberTheory.Langlands.Euler.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Determining sets for Euler polynomials

These transport through surjective affine maps. Includes images of nonempty opens
in smaller coefficient spaces (e.g., rational labels).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

open MvPolynomial

variable {k σ τ : Type*} [Field k]
variable {S T : Set (σ → k)} {p q : MvPolynomial σ k}

/-- Zariski dense in affine space, in the sense no nonzero polynomial vanishes. -/
def Determining (S : Set (σ → k)) : Prop :=
  ∀ ⦃p : MvPolynomial σ k⦄, (∀ x ∈ S, eval x p = 0) → p = 0

lemma Determining.ext (hS : Determining S) (h : ∀ x ∈ S, eval x p = eval x q) :
    p = q :=
  sub_eq_zero.mp (hS (fun x hx ↦ by rw [map_sub, h x hx, sub_self]))

lemma Determining.mono (hS : Determining S) (h : S ⊆ T) : Determining T :=
  fun _ hp ↦ hS fun _ hx ↦ hp _ (h hx)

lemma determining_univ [Infinite k] : Determining (Set.univ : Set (σ → k)) := by
  intro _ hp
  apply MvPolynomial.funext
  intro x
  rw [hp x (Set.mem_univ _), map_zero]

lemma determining_pi {U : σ → Set k} (h : ∀ i, (U i).Infinite) :
    Determining (Set.univ.pi U) := by
  intro p hp
  apply MvPolynomial.funext_set U h
  intro x hx
  rw [hp x hx, map_zero]

lemma Determining.affine [Finite σ] [Infinite k] (hS : Determining S)
    (u : τ → k) {L : (σ → k) →ₗ[k] (τ → k)} (hL : Function.Surjective L) :
    Determining ((fun x ↦ u + L x) '' S) := by
  intro p hp
  have : pull u L p = 0 := by
    apply hS
    intro x hx
    rw [eval_pull]
    exact hp _ (Set.mem_image_of_mem _ hx)
  apply determining_univ
  intro y _
  obtain ⟨x, hx⟩ := hL (y - u)
  have : eval x (pull u L p) = 0 := by rw [this, map_zero]
  rwa [eval_pull, hx, add_sub_cancel] at this

open scoped Topology

lemma determining_image_nhds {α : Type*} [TopologicalSpace α] [T1Space α]
    [∀ a : α, (𝓝[≠] a).NeBot] {ι : α → k} (hι : Function.Injective ι)
    {U : Set (σ → α)} {x : σ → α} (hU : U ∈ 𝓝 x) :
    Determining ((fun y i ↦ ι (y i)) '' U) := by
  rw [nhds_pi] at hU
  obtain ⟨_, _, V, hV, hVU⟩ := Filter.mem_pi.mp hU
  have hinf (i) : (ι '' V i).Infinite :=
    Set.Infinite.image hι.injOn (infinite_of_mem_nhds (x i) (hV i))
  refine (determining_pi hinf).mono fun z hz ↦ ?_
  choose y hy ey using fun i ↦ hz i (Set.mem_univ i)
  exact ⟨y, hVU (fun i _ ↦ hy i), _root_.funext ey⟩

lemma determining_nhds [TopologicalSpace k] [T1Space k]
    [∀ a : k, (𝓝[≠] a).NeBot] {x : σ → k} (h : S ∈ 𝓝 x) :
    Determining S := by
  simpa only [id_eq, Set.image_id'] using determining_image_nhds Function.injective_id h

/-- Removing a hypersurface doesn't cost determination. -/
lemma Determining.remove (hS : Determining S) (hp : p ≠ 0) :
    Determining {x ∈ S | eval x p ≠ 0} := by
  intro q hq
  apply (mul_eq_zero.mp (show p * q = 0 from ?_)).resolve_left hp
  refine hS fun x hx ↦ ?_
  rw [map_mul]
  by_cases h : eval x p = 0
  · exact mul_eq_zero_of_left h _
  · exact mul_eq_zero_of_right _ (hq x ⟨hx, h⟩)

lemma Determining.totalDegree_le [Finite σ] [CharZero k] (hS : Determining S) {d : ℕ}
    (h : ∀ v ∈ S, ∃ x, (line x v p).natDegree ≤ d) :
    p.totalDegree ≤ d := by
  by_cases hp : p = 0
  · simp [hp]
  by_contra! hd
  refine component_top_ne hp (hS ?_)
  intro v hv
  obtain ⟨x, hx⟩ := h v hv
  rw [← coeff_line_top x v le_rfl]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hx.trans_lt hd)

end OAI.NumberTheory.Langlands.Euler
