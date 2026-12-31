module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.Definition
public import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Compact representatives for periodic fields

A compact set meeting every orbit suffices to turn continuity into
bounds and to make time continuity uniform in space. For Lℤ³ we
use the centered closed cube of side L.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set

open Filter OAI.Analysis.Calculus.JetBounds
open scoped Topology

/-- A compact set of representatives modulo Γ. Boundary overlaps are allowed. -/
structure CompactCell (Γ : AddSubgroup R3) where
  region : Set R3
  compact : IsCompact region
  covers : ∀ x : R3, ∃ g : Γ, x - g ∈ region

variable {L : ℝ}

/-- Use the closed cube for a cubic period lattice. -/
def cubicCell (hL : 0 < L) : CompactCell (cubicLattice L) where
  region := {x | ∀ i : Fin 3, |x i| ≤ L / 2}
  compact := by
    let e := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
    have box := isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a := -(L / 2)) (b := L / 2))
    convert box.image e.symm.continuous using 1
    rw [e.symm.image_eq_preimage_symm]
    ext x
    exact ⟨fun h i _ => abs_le.mp (h i), fun h i => abs_le.mpr (h i (mem_univ _))⟩
  covers x :=
    ⟨⟨WithLp.toLp 2 (fun i => (⌊(x i + L / 2) / L⌋ : ℤ) * L), fun _ => ⟨_, rfl⟩⟩,
      fun i => by
        change |x i - ⌊(x i + L / 2) / L⌋ * L| ≤ L / 2
        rw [abs_le]
        constructor
        · linarith [Int.sub_floor_div_mul_nonneg (x i + L / 2) hL]
        · linarith [Int.sub_floor_div_mul_lt (x i + L / 2) hL]⟩

/-- Coordinate periods give all periods of the cubic lattice. -/
theorem periodic_cubic {α : Type*} {f : R3 → α}
    (per : ∀ i : Fin 3, Function.Periodic f (EuclideanSpace.single i L))
    (g : cubicLattice L) : Function.Periodic f (g : R3) := by
  choose n hn using show ∀ i, ∃ a : ℤ, (g : R3) i = a * L from g.2
  rw [show (g : R3) = ∑ i, n i • EuclideanSpace.single i L by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, hn]]
  exact Finset.sum_induction _ (Function.Periodic f) (fun _ _ => Function.Periodic.add_period)
    (fun _ => by simp) (fun i _ => (per i).zsmul _)

namespace CompactCell

variable {Γ : AddSubgroup R3} (K : CompactCell Γ)
include K
variable {E : Type} [NormedAddCommGroup E] {f : R3 → E}

theorem bound (per : ∀ g : Γ, Function.Periodic f (g : R3)) (cont : Continuous f) :
    ∃ M, ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, h⟩ := K.compact.exists_bound_of_continuousOn cont.continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨g, hg⟩ := K.covers x
  rw [← (per g).sub_eq x]
  exact h _ hg

theorem bc [NormedSpace ℝ E] {k : ℕ} (per : ∀ g : Γ, Function.Periodic f (g : R3))
    (smooth : ContDiff ℝ k f) : BoundedContDiff k f := by
  obtain ⟨M, h⟩ := bcOn_of_compact K.compact fun _ _ => smooth.contDiffAt
  refine ⟨M, fun x _ => ?_⟩
  obtain ⟨g, hg⟩ := K.covers x
  rw [sub_eq_neg_add] at hg
  have eq : (fun y => f (-(g : R3) + y)) = f :=
    funext fun y => by rw [← sub_eq_neg_add]; exact (per g).sub_eq y
  exact eq ▸ (h _ hg).shift

/-- Time continuity is uniform on the whole covering space. -/
theorem uniform {I : Set ℝ} {u : ℝ → R3 → E} {t ε : ℝ} (ht : t ∈ I)
    (per : ∀ s ∈ I, ∀ g : Γ, Function.Periodic (u s) (g : R3))
    (cont : ContinuousOn (Function.uncurry u) (I ×ˢ univ)) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[I] t, ∀ x, ‖u s x - u t x‖ < ε := by
  have tube : ∀ᶠ s in 𝓝 t, ∀ x ∈ K.region, s ∈ I → ‖u s x - u t x‖ < ε := by
    apply K.compact.eventually_forall_of_forall_eventually
    intro y _
    have freeze : ContinuousOn (fun p : ℝ × R3 => u t p.2) (I ×ˢ univ) :=
      cont.comp (continuous_const.prodMk continuous_snd).continuousOn fun _ _ => ⟨ht, trivial⟩
    have ev := ((cont.sub freeze).norm (t, y) ⟨ht, trivial⟩).eventually
      (gt_mem_nhds (by simpa using hε))
    exact (eventually_nhdsWithin_iff.mp ev).mono fun _ h hs => h ⟨hs, trivial⟩
  filter_upwards [tube.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h hs
  intro x
  obtain ⟨g, hg⟩ := K.covers x
  rw [← (per s hs g).sub_eq x, ← (per t ht g).sub_eq x]
  exact h _ hg hs

end CompactCell

end OAI.MathematicalPhysics.NavierStokes.Periodization
