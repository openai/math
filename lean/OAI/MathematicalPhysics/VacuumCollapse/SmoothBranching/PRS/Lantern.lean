module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.Topology.UnitInterval

/-!
# Moving stations

See PRS IV (infinite-rank path), VI (disk construction).
We need only continuous paths and local joins up to replacing a piece
by *some* continuous path. Here is the data that moves continuously
along an arc of the path:

* metric
* damping setting (we don't keep the solver-only actuator used in
  obtaining the vacuum station)
* threshold for fast modes

Both fields are represented in Cartesian coordinates on the punctured
space; continuity in compact-open jets suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Filter
open scoped Topology ContDiff unitInterval

structure Lantern where
  g : Fabric
  T : V 4 → V 4
  rate : ℝ

namespace Lantern
open SmoothBranching.Extensions

def tune (a : Lantern) (β : ℝ) : Lantern := { a with rate := β }

structure Motion (H : ℕ) (w : I → Lantern) : Prop where
  g (t : I) : TendsCOn H (𝓝 t) (fun s => (w s).g) (w t).g X
  T (t : I) : TendsCOn H (𝓝 t) (fun s => (w s).T) (w t).T X
  rate : Continuous (fun s => (w s).rate)

variable {H : ℕ} {u v : I → Lantern}

theorem Motion.refl {a : Lantern} (hg : ∀ x ∈ X, ContDiffAt ℝ H a.g x)
    (hT : ∀ x ∈ X, ContDiffAt ℝ H a.T x) :
    Motion H (fun _ => a) :=
  ⟨fun _ x hx => (hg x hx).tendsCAt,
    fun _ x hx => (hT x hx).tendsCAt,
    continuous_const⟩

theorem Motion.comp (hu : Motion H u) {τ : I → I} (h : Continuous τ) :
    Motion H (fun t => u (τ t)) :=
  ⟨fun t x hx => (hu.g (τ t) x hx).reindex (h.tendsto t),
    fun t x hx => (hu.T (τ t) x hx).reindex (h.tendsto t),
    hu.rate.comp h⟩

theorem Motion.of_local (h : ∀ t, ∃ v, Motion H v ∧ u =ᶠ[𝓝 t] v) :
    Motion H u := by
  refine ⟨?_, ?_, continuous_iff_continuousAt.2 ?_⟩
  · intro t x hx
    obtain ⟨v, hv, e⟩ := h t
    rw [e.eq_of_nhds]
    exact (hv.g t x hx).congr
      ((tendsto_fst.eventually e.symm).mono fun _ eq => by rw [eq]) .rfl
  · intro t x hx
    obtain ⟨v, hv, e⟩ := h t
    rw [e.eq_of_nhds]
    exact (hv.T t x hx).congr
      ((tendsto_fst.eventually e.symm).mono fun _ eq => by rw [eq]) .rfl
  · intro t
    obtain ⟨v, hv, e⟩ := h t
    exact hv.rate.continuousAt.congr_of_eventuallyEq (e.mono fun _ eq => congrArg Lantern.rate eq)

/-- Concatenate with a pause so that continuity is local even at the splice. -/
theorem Motion.trans (hu : Motion H u) (hv : Motion H v) (e : u 1 = v 0) :
    ∃ w : I → Lantern, Motion H w ∧ w 0 = u 0 ∧ w 1 = v 1 ∧
      ∀ t, w t ∈ Set.range u ∪ Set.range v := by
  let l : I → I := fun t => Set.projIcc 0 1 zero_le_one (3 * (t : ℝ))
  let r : I → I := fun t => Set.projIcc 0 1 zero_le_one (3 * (t : ℝ) - 2)
  let w : I → Lantern := fun t => if (t : ℝ) ≤ 1 / 3 then u (l t) else v (r t)
  refine ⟨w, Motion.of_local ?_, ?_, ?_, ?_⟩
  · intro t
    rcases le_or_gt (t : ℝ) (1 / 3) with ht | ht
    · have cl : Continuous l :=
        continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
      refine ⟨_, hu.comp cl, ?_⟩
      have ht' : (t : ℝ) < 2 / 3 := ht.trans_lt (by norm_num)
      filter_upwards [(continuous_subtype_val.tendsto t).eventually (gt_mem_nhds ht')] with s hs
      change (if (s : ℝ) ≤ 1 / 3 then _ else _) = _
      split
      · rfl
      · rename_i h
        have h₁ : l s = 1 := Set.projIcc_of_right_le _ (by linarith only [h])
        have h₀ : r s = 0 := Set.projIcc_of_le_left _ (by linarith only [hs])
        rw [h₁, h₀, e]
    · have cr : Continuous r := continuous_projIcc.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const)
      refine ⟨_, hv.comp cr, ?_⟩
      exact ((continuous_subtype_val.tendsto t).eventually (lt_mem_nhds ht)).mono
        fun _ hs => ite_eq_right hs.not_ge
  · norm_num [w, l]
  · norm_num [w, r]
  · intro t
    dsimp [w]
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩

end Lantern

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
