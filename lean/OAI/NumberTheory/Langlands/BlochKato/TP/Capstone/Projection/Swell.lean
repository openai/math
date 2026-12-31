module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Crystal
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Isomorphism by near-sharp shared readings

Two maps, finite-length Stone targets of same length. One map is
surjective. Both maps detect every reading in some family with
ranks approaching that same length (the family can consist of
slightly shallower truncations).

Then the maps have the same kernel and both are surjective.
Equivalently, identified targets. No Stone needed of the source.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Topology ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

variable {E : Point} {U X Z : Type}
  [AddCommGroup U] [Module E.R U]
  [AddCommGroup X] [Module E.R X] [AddCommGroup Z] [Module E.R Z]

private lemma tight {a : ℝ≥0∞} {f : U →ₗ[E.R] X} {N : Submodule E.R U}
    (fin : a ≠ ∞) (stone : E.Stone X) (len : E.length X = a)
    (high : a ≤ E.h univ (N : Set U)) (le : f.ker ≤ N) : f.ker = N := by
  let B := N.map f
  let g := B.mkQ.comp f
  have ker : g.ker = N := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_map_eq_self le]
  have fee : a ≤ E.length (X ⧸ B) := by
    apply le_trans _ (E.length_submodule_le g.range)
    rwa [E.length_range, ker]
  have zero : E.length B = 0 := by
    refine nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left fin).mp ?_)
    exact (add_le_add_left fee _).trans (by rw [E.length_quotient_add_length, len, add_zero])
  have bot := (Crown.Glass.of_stone stone).eq_bot zero
  apply le_antisymm le
  intro x hx
  exact show f x ∈ (⊥ : Submodule E.R X) from bot ▸ (⟨x,hx,rfl⟩ : f x ∈ B)

theorem swell {a : ℝ≥0∞} {f : U →ₗ[E.R] X} {g : U →ₗ[E.R] Z}
    (fin : a ≠ ∞) (x : E.Stone X) (z : E.Stone Z)
    (lx : E.length X = a) (lz : E.length Z = a)
    (sx : Surjective f)
    (high : a ≤ E.h univ ((f.ker ⊔ g.ker : Submodule E.R U) : Set U)) :
    ∃ e : X ≃ₗ[E.R] Z, ∀ u, e (f u) = g u := by
  have ker := (tight fin x lx high le_sup_left).trans (tight fin z lz high le_sup_right).symm
  let j := (f.ker.liftQ g ker.le).comp (f.quotKerEquivOfSurjective sx).symm.toLinearMap
  have eq u : j (f u) = g u := by simp [j]
  have inj : Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro v h
    obtain ⟨u,rfl⟩ := sx v
    rw [eq] at h
    exact ker.ge h
  have surj := (Crown.Glass.of_stone z).surjective x j inj (by rw [lz,lx]) (by rwa [lx])
  exact ⟨LinearEquiv.ofBijective j ⟨inj,surj⟩, eq⟩

/-- Apply at finite depths when each pair detects shallower readings
and the length formula varies continuously. -/
theorem swell_tower {A B : NNReal → Type}
    [∀ d, AddCommGroup (A d)] [∀ d, Module E.R (A d)]
    [∀ d, AddCommGroup (B d)] [∀ d, Module E.R (B d)]
    (a : NNReal → ℝ≥0∞) (fin : ∀ d, a d ≠ ∞) (cont : Continuous a)
    {f : ∀ d, U →ₗ[E.R] A d} {g : ∀ d, U →ₗ[E.R] B d}
    (src : ∀ᶠ d in atTop, E.Stone (A d) ∧ E.length (A d) = a d ∧ Surjective (f d))
    (tgt : ∀ᶠ d in atTop, E.Stone (B d) ∧ E.length (B d) = a d)
    (detect : ∀ᶠ d in atTop, ∀ D, d < D →
      (f D).ker ≤ (f d).ker ∧ (g D).ker ≤ (f d).ker) :
    ∀ᶠ D in atTop, ∃ e : A D ≃ₗ[E.R] B D, ∀ u, e (f D u) = g D u := by
  obtain ⟨d₀,h⟩ := eventually_atTop.mp (src.and detect)
  filter_upwards [eventually_gt_atTop d₀, src, tgt] with D hD s t
  refine swell (fin D) s.1 t.1 s.2.1 t.2 s.2.2 ?_
  have : (𝓝[<] D).NeBot := nhdsLT_neBot_of_exists_lt ⟨d₀,hD⟩
  have tend : Tendsto a (𝓝[<] D) (𝓝 (a D)) := cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto tend
  filter_upwards [Ioo_mem_nhdsLT hD] with d hd
  obtain ⟨⟨_,el,surj⟩,both⟩ := h d hd.1.le
  obtain ⟨x,y⟩ := both D hd.2
  apply le_trans _ (E.h_mono Subset.rfl (show _ ≤ (f d).ker from sup_le x y))
  rw [← el, ← E.length_range, LinearMap.range_eq_top.mpr surj, E.length_top]

/-- Batched source and twice-batched target. -/
theorem swell_batch {Δ : Type} [Fintype Δ] {A B : NNReal → Type}
    [∀ d, AddCommGroup (A d)] [∀ d, Module E.R (A d)]
    [∀ d, AddCommGroup (B d)] [∀ d, Module E.R (B d)]
    (a : NNReal → ℝ≥0∞) (fin : ∀ d, a d ≠ ∞) (cont : Continuous a)
    {f : ∀ d, U →ₗ[E.R] A d}
    {g : ∀ d, (Δ → U) →ₗ[E.R] Δ → Bool → B d}
    (src : ∀ᶠ d in atTop, E.Stone (A d) ∧ E.length (A d) = 2*a d ∧ Surjective (f d))
    (tgt : ∀ᶠ d in atTop, E.Stone (B d) ∧ E.length (B d) = a d)
    (detect : ∀ᶠ d in atTop, ∀ D, d < D →
      (f D).ker ≤ (f d).ker ∧ ∀ u, g D u = 0 → ∀ i, f d (u i) = 0) :
    ∀ᶠ D in atTop, ∃ e : (Δ → A D) ≃ₗ[E.R] (Δ → Bool → B D),
      ∀ u, e (fun i => f D (u i)) = g D u := by
  let fΔ d : (Δ → U) →ₗ[E.R] (Δ → A d) := LinearMap.piMap fun _ => f d
  let k : ℝ≥0∞ := Fintype.card Δ * 2
  have kf : k ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp)
  refine swell_tower (f := fΔ) (g := g) (fun d => k * a d)
    (fun d => ENNReal.mul_ne_top kf (fin d))
    (continuous_const.ennreal_mul cont (fun d => .inr (fin d)) (fun _ => .inr kf))
    ?_ ?_ ?_
  · filter_upwards [src] with d s
    refine ⟨.pi (fun _ => s.1), by simp [E.length_pi,s.2.1,k,mul_assoc], ?_⟩
    intro x
    choose u e using fun i => s.2.2 (x i)
    exact ⟨u, funext e⟩
  · filter_upwards [tgt] with d t
    exact ⟨.pi (fun _ => .pi (fun _ => t.1)), by simp [E.length_pi,t.2,k,mul_assoc]⟩
  · filter_upwards [detect] with d m D lt
    obtain ⟨x,y⟩ := m D lt
    exact ⟨fun _ h => funext fun i => x (congrFun h i), fun _ h => funext (y _ h)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
