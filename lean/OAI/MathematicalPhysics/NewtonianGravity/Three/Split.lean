module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.GPredCore
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Knobs

/-!
# Splitting the hierarchy

Common pattern for making the arguments with "early" and "late" parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter NC Topology

/-- Batch of problems:
fix early knobs, vary late knobs and data. -/
structure SplitBatch (r : ℕ) (X : Knobs → Type*) (κ : Type) where
  o : Outer κ
  early : Knobs
  late : κ → Knobs
  tend : Tendsto late o.l hierarchy
  t : ∀ j, X (hybrid r early (late j))

namespace SplitBatch

variable {κ : Type} {r : ℕ} {X : Knobs → Type*} (b : SplitBatch r X κ)

abbrev k (j : κ) := hybrid r b.early (b.late j)

theorem high {s : ℕ} (hs : r ≤ s) :
    Tendsto (fun j => (b.k j).hi s) b.o.l atTop :=
  ((tendsto_knob_hi s).comp b.tend).congr fun _ =>
    by dsimp [k, Knobs.hi, Knobs.hiq]; rw [hybrid_ge hs]

theorem low {s : ℕ} (hs : r ≤ s) :
    Tendsto (fun j => (b.k j).lo s) b.o.l (𝓝 0) := by
  simp only [Knobs.lo_eq_inv]
  exact tendsto_inv_atTop_zero.comp (b.high hs)

end SplitBatch

/-- Reduce "for all data" to solving batches after splitting.
Data can live in a high universe; the index type of the batch remains small. -/
theorem hierarchy_test (r : ℕ) {X : Knobs → Type*} {P : ∀ k, X k → Prop}
    (h : ∀ ⦃κ : Type⦄ (b : SplitBatch r X κ), ∀ᶠ j in b.o.l, P (b.k j) (b.t j)) :
    ∀ᶠ k in hierarchy, ∀ x, P k x := by
  refine (hierarchy_split r).mpr (.of_forall fun u => ?_)
  let κ := {v // ∃ x, ¬ P (hybrid r u v) x}
  choose t bad using (fun j : κ => j.property)
  let b : SplitBatch r X κ :=
    ⟨⟨comap Subtype.val hierarchy, _, (tendsto_knob_ord 0).comp tendsto_comap⟩,
      u, Subtype.val, tendsto_comap, t⟩
  refine (eventually_comap.mp (h b)).mono fun v hv x => ?_
  by_contra hn
  let j : κ := ⟨v, x, hn⟩
  exact bad j (hv j rfl)

variable {κ : Type} {ι : κ → Type} {o : Outer κ} {C : ∀ j, Ctx (ι j)}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F] {S : κ → Set E}

/-- Predictions at any late rank give cheap predictions. -/
theorem cheap_of_rank {k : κ → Knobs} {r : ℕ} {f : ∀ j, LGerm (C j).l (S j) F}
    (late : Tendsto (fun j => (k j).hi r) o.l atTop)
    (hm : GCModerate o C f)
    (h : ∀ᶠ j in o.l, GPred (C j) ((k j).lo r) ((k j).hi r) (f j)) :
    GCheap o C f := by
  refine ⟨hm, fun b hb p => ?_⟩
  filter_upwards [h, late.eventually (eventually_ge_atTop b⁻¹),
    late.eventually (eventually_ge_atTop p)] with j hj h₁ h₂
  exact hj.mono ((Knobs.lo_eq_inv ..).trans_le
    ((inv_le_inv₀ ((k j).hi_pos r) (inv_pos.mpr hb)).mpr h₁ |>.trans (inv_inv b).le)) h₂

end OAI.MathematicalPhysics.NewtonianGravity.Three
