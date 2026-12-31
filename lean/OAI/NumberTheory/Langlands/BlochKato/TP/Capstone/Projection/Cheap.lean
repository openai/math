module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Crystal
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# A pointwise uniqueness lemma

Suppose we have a family of submodules on which observations are cheap
to erase — the cost vanishes in the limit. We have two observers
jointly giving a clear gaze; cheapness checked separately suffices.
The conclusion is that a point frequently in those submodules has
identically zero observations.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Topology ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

open Crown

variable {E : Point} {X Δ : Type} [AddCommGroup X] [Module E.R X]
    {I : Type} (l : Filter I) (W : I → Submodule E.R (Δ → X))

def Cheap (g : Gaze E X) : Prop :=
  ∀ d (ε : ℝ≥0∞), 0 < ε →
    ∀ᶠ i in l, E.h (W i : Set (Δ → X)) ((g.batch Δ).ker d) ≤ ε

variable {l W}

theorem Cheap.duo {g h : Gaze E X} (cg : Cheap l W g) (ch : Cheap l W h) :
    Cheap l W (g.duo h) := by
  intro d ε hp
  filter_upwards [cg d _ (ENNReal.half_pos hp.ne'), ch d _ (ENNReal.half_pos hp.ne')]
    with i hg hh
  have a : E.Stable (W i : Set (Δ → X)) := E.stable_submodule _
  have t := a.h_inter ((g.batch Δ).ker d) ((h.batch Δ).ker d)
  refine le_trans (E.h_mono .rfl ?_) (t.trans ?_)
  · rintro x ⟨y,z⟩ j hj
    exact ⟨y j hj, z j hj⟩
  · exact (add_le_add hg ((E.h_mono inter_subset_left .rfl).trans hh)).trans
      (ENNReal.add_halves _).le

theorem Cheap.invisible {g : Gaze E X} (c : Cheap l W g) (gc : g.Clear)
    (x : Δ → X) (hx : ∃ᶠ i in l, x ∈ W i) :
    ∀ j, g.showing (x j) = 0 := by
  intro j
  refine (Submodule.Quotient.mk_eq_zero _).mpr (g.mem_dark.mpr fun d => ?_)
  obtain ⟨Y,p,st,ker⟩ := gc d
  let q := p.comp (LinearMap.proj (φ := fun _ : Δ => X) j)
  have a : q '' ({x} : Set (Δ → X)) ⊆ ({0} : Set Y) := by
    refine st.reflect E.compact_zero ?_
    rw [← (E.equivar_linearMap q).h_preimage]
    refine bot_unique (le_of_forall_gt_imp_ge_of_dense ?_)
    intro ε hp
    obtain ⟨i,mem,bd⟩ := (hx.and_eventually (c d _ hp)).exists
    refine (E.h_mono (singleton_subset_iff.mpr mem) ?_).trans bd
    exact fun _ z => ker.ge ((g.batch_mem Δ).mp z j)
  exact ker.le (a ⟨x,rfl,rfl⟩)

lemma cheap_bound {g : Gaze E X} {d} {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (f : (Δ → X) →ₗ[E.R] Y)
    (eq : (g.batch Δ).ker d = f.ker) {ε}
    (h : ∀ᶠ i in l, E.length ((W i).map f) ≤ ε) :
    ∀ᶠ i in l, E.h (W i : Set (Δ → X)) ((g.batch Δ).ker d) ≤ ε := by
  filter_upwards [h] with i hi
  rwa [eq, ← E.length_map]

lemma Cheap.zero {g : Gaze E X} (c : Cheap l W g) (gc : g.Clear)
    {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (listen : Y →ₗ[E.R] X) (inj : Injective (g.showing ∘ₗ listen)) (z : Δ → Y)
    (hz : ∃ᶠ i in l, (fun j => listen (z j)) ∈ W i) :
    z = 0 := by
  funext j
  change z j = 0
  apply inj
  rw [map_zero]
  exact c.invisible gc _ hz j

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
