module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Realizer
public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
public import OAI.NumberTheory.Langlands.BlochKato.Price.Stabilization.Stable
import OAI.NumberTheory.Langlands.BlochKato.Price.Coverage
import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Studio.Valid
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios

/-! # Realization assembly -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

variable {k I : Type} [NormedField k] [IsUltrametricDist k]

lemma estimate {s : Set I} (R : Room k s) : Estimate R :=
  fun t ht => ⟨R.profile_nn t, R.eval_le_profile ht⟩

lemma installing [Stabilization] {C : Venue (o k)} (r : Rank C)
    {i j : I} (ne : i ≠ j) {w : ℝ} (hw : 0 < w) (pay : r.Pays w) :
    Nonempty (ThermalRoom r i j w) := by
  obtain ⟨D, u, t, F, l, e, h⟩ := Stabilization.ranked C r
  have pay' : (t.rank u).Pays w := by
    intro a
    rw [h.scalar l]
    exact pay a
  obtain ⟨H⟩ := Studio.site_room u t ne hw pay'
  exact across F l e h H

public theorem realize [Stabilization] : Realization := by
  intro k I _ _ _ i j ne w hw C r pay
  obtain ⟨H⟩ := installing r ne hw pay
  exact ⟨H.priced.optimal (estimate _) H.covers rfl, ⟨H⟩,
    fun N => ⟨N.priced.width, N.profile, fun _ => N.priced.formula⟩⟩

public theorem realizer [Stabilization] : VenueRealizer where
  occurs m l r w hw price :=
    PairMap.Priced.occurs (m := m) (r := r) ⟨l, price⟩ (estimate _) hw
  to_room r i j ne w hw pay := by
    obtain ⟨H⟩ := installing r ne hw pay
    exact ⟨H.R, H.priced.width, H.profile⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions
