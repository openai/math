module

public import OAI.NumberTheory.Langlands.BlochKato.World.PoiseLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.GlowGap

/-!
# Cost of horizontal shear
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open ArithmeticIntersections.Packet

theorem abs_shear {S T : RankPP Mat ℝ} (o : Obs S T) (f : Cut S → ℝ)
    (h : ∀ X Y, f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y) + o.cutBonus X Y)
    {X U F : Cut S} (s : X ≤ U) (t : U ⊓ F ≤ X)
    (z : f (U ⊓ F) = 0) (p : f F = 0) (q : f U = 0) (r : f (U ⊔ F) = 0) :
    |f X - f (X ⊔ F)| ≤ o.cutBonus U F := by
  have e : X ⊓ F = U ⊓ F := le_antisymm (inf_le_inf_right _ s) (le_inf t inf_le_right)
  have d : U ⊓ (X ⊔ F) = X := by
    rw [sup_comm, ← inf_sup_assoc_of_le _ s, sup_of_le_right t]
  have g : U ⊔ (X ⊔ F) = U ⊔ F := by rw [← sup_assoc, sup_of_le_left s]
  rw [abs_sub_le_iff]
  constructor
  · have b : o.cutBonus X F ≤ o.cutBonus U F := by
      unfold Obs.cutBonus
      rw [e]
      exact sub_le_sub (Cut.rk_mono (inf_le_inf (o.cut_mono s) le_rfl)) le_rfl
    specialize h X F
    rw [e,z,p] at h
    linarith
  · have b : o.cutBonus U (X ⊔ F) ≤ o.cutBonus U F := by
      rw [o.cutBonus_sup, o.cutBonus_sup, g]
      exact sub_le_sub le_rfl (Cut.rk_mono (sup_le_sup le_rfl (o.cut_mono le_sup_right)))
    specialize h U (X ⊔ F)
    rw [q,d,g,r] at h
    linarith

end Descent
namespace World

open ArithmeticIntersections Packet Mega

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}
  [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
  {p : Nat.Primes} {z : W.Visit p}

open Arith Place

theorem exists_tip_bonus (h : IsScalarBound 0 z) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ X Y,
      W.tip p z X + W.tip p z Y ≤ W.tip p z (X ⊔ Y) + W.tip p z (X ⊓ Y) +
        (W.mega.window (W.spec p) 0 H).cutBonus X Y := by
  obtain ⟨y,r⟩ := Cell.exists_lat h
  obtain ⟨a,b,e⟩ := y.exists_between
  have g : (shift y (-a)).Between 0 (b - a) := by
    refine ⟨sub_nonneg.mpr e.le, ?_, ?_⟩
    · simpa [Lat.scalarLat_eq] using shift_mono_left (-a) e.lo
    · simpa [Lat.scalarLat_eq, sub_eq_add_neg] using shift_mono_left (-a) e.hi
  refine ⟨_,g.le,fun X Y => ?_⟩
  have f : ∀ T, W.tip p z T =
      W.mega.margin (W.spec p) (Lat.pt (A := W.mega.hubRow) (shift y (-a))) T :=
    fun T => by rw [tip, Lat.pt_shift, r, W.mega.margin_shift]
  simp only [f, W.mega.margin_pt, Cut.rk_sup]
  linarith only [W.mega.J_bonus (W.spec p) g X Y]

end World
end OAI.NumberTheory.Langlands.BlochKato
