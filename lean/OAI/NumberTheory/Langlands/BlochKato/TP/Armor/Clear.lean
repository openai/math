module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Sound.Rest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Gust
public import OAI.NumberTheory.Langlands.GeoFrobenius
import OAI.NumberTheory.Langlands.LFieldFrobenius

/-!
# Lifting the needed Frobenius powers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {ρ : AbsGal ℚ → Matrix I I ℤ_[p]} {S : Finset (Place ℚ)}

/-- Conjugate of the chosen conjugacy representative. -/
def Gusty (v : FinPlace ℚ) (g : AbsGal ℚ) : Prop :=
  ∃ t, g = t * v.aFrob * t⁻¹

lemma clear {v : FinPlace ℚ} {L : GField} (hp : 2 < logPrime v.p) (hu : v.Unram L) :
    Clean v L (Gusty v) := by
  refine ⟨hp,hu,fun w hw => ?_⟩
  have h : LField.of (ClosureHom.id ℚ) ≤ L.toLField := by
    rw [← LField.U_le, LField.U_of]
    exact fun t _ => ⟨t, ClosureHom.id_galMap_apply _⟩
  obtain ⟨t,ht⟩ := (FinPlace.frobenius_label h w (hu w hw)
    (by simp only [ClosureHom.id_galMap_apply]; exact L.surjective_proj _) v
    (by rw [Subsingleton.elim (LField.map h).base (algebraMap ℚ L)]; exact hw)).2
  rw [ClosureHom.id_galMap_apply] at ht
  exact ⟨_, ⟨t,rfl⟩,ht⟩

lemma Sound.clean (hr : Sound ρ S) (hs : Safe p S) {v : FinPlace ℚ} (hv : v.toPlace ∉ S) (m : ℕ) :
    Clean v (hr.banner m) (Gusty v) :=
  clear (lt_trans (by norm_num) (hs.pitch _ hv)) (hr.rest hs m v hv)
