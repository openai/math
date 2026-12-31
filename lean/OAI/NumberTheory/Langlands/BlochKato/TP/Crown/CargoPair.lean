module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Vial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.View

/-!
# Joint posting

To track joint observations, it suffices that one map hits the test
and controls each of a family of single readings.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Filter
open scoped ENNReal NNReal

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {Δ I D : Type}
  {g h : Gaze E X}
  {Y : D → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]

private theorem leakage
    {read : ∀ j, (Δ → X) →ₗ[E.R] Y j}
    {d : ℝ≥0} {x y : D}
    (hx : (g.batch Δ).ker d = (read x).ker)
    (hy : (h.batch Δ).ker d = (read y).ker)
    (U : Submodule E.R (Δ → X)) :
    E.h (U : Set (Δ → X)) (((g.duo h).batch Δ).ker d) ≤
      E.length (U.map (read x)) + E.length (U.map (read y)) := by
  have ker : ((g.duo h).batch Δ).ker d = (g.batch Δ).ker d ⊓ (h.batch Δ).ker d := by
    ext z
    simp_rw [Submodule.mem_inf, Gaze.batch_mem, Gaze.duo_mem, forall_and]
  rw [ker, hx, hy, Submodule.coe_inf, E.length_map, E.length_map]
  exact ((E.stable_submodule U).h_inter _ _).trans
    (add_le_add le_rfl (E.h_mono Set.inter_subset_left Set.Subset.rfl))

variable {l : Filter I} {u : I → Vial E}

abbrev Vial.Parcel (v : Vial E) (X Δ : Type) [AddCommGroup X] [Module E.R X] :=
  (Δ → X) →ₗ[E.R] (Δ → Bool → v.full)

/-- Fixed-depth tracking with zero leak at every reading. -/
structure Secure (g : Gaze E X) (v : Vial E) (p : v.Parcel X Δ) : Prop where
  raw : ∀ w t j, p w t j ∈ v.raw
  leak : ∀ d, E.h (((v.send Δ ∘ₗ p).ker) : Set (Δ → X)) ((g.batch Δ).ker d) ≤ 0

theorem Secure.pair {v : Vial E} (p : v.Parcel X Δ)
    (read : ∀ j, (Δ → X) →ₗ[E.R] Y j)
    (x y : ℝ≥0 → D)
    (hx : ∀ d, (g.batch Δ).ker d = (read (x d)).ker)
    (hy : ∀ d, (h.batch Δ).ker d = (read (y d)).ker)
    (raw : ∀ w t j, p w t j ∈ v.raw)
    (sharp : ∀ j, E.length ((v.send Δ ∘ₗ p).ker.map (read j)) = 0) :
    Secure (g.duo h) v p := by
  refine ⟨raw, fun d ↦ (leakage (hx d) (hy d) _).trans ?_⟩
  rw [sharp, sharp, add_zero]

theorem Secure.dispatch {p : ∀ i, (u i).Parcel X Δ}
    (ok : ∀ᶠ i in l, Secure g (u i) (p i)) :
    Dispatch g Δ True l u := by
  refine ⟨p, ok.mono fun _ s ↦ s.raw, ?_, fun _ ↦ ?_⟩
  · intro d ε _
    exact ok.mono fun _ s ↦ (s.leak d).trans bot_le
  filter_upwards [ok] with i s
  intro d ε _
  exact eventually_pure.mpr ((s.leak d).trans bot_le)

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
