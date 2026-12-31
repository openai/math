module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Sound.Duty
import OAI.NumberTheory.Langlands.LFieldLocal
public import OAI.NumberTheory.Langlands.PlacesContactSum
import OAI.NumberTheory.Langlands.GField.TollDegree

/-!
# No mask duty away from the bad places, and bounded at them
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor


variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {ρ : AbsGal ℚ → Matrix I I ℤ_[p]} {S : Finset (Place ℚ)}

namespace Sound
open Filter

lemma rest (hr : Sound ρ S) (hs : Safe p S) (m : ℕ)
    (v : FinPlace ℚ) (hv : v.toPlace ∉ S) : v.Unram (hr.banner m) := by
  rw [GField.unram_iff]
  intro t ht
  rw [GField.proj_eq_one, U_banner, hr.mem_cut]
  refine ⟨(GField.proj_eq_one ..).mp ((GField.unram_iff ..).mp (hs.qi _ hv) t ht), ?_⟩
  rw [hr.unram _ hv t ht, map_one]

lemma duty [LocalContactSum] (hr : Sound ρ S) (hs : Safe p S) :
    ∀ᶠ C in atTop, hr.Duty C := by
  obtain ⟨C,hC⟩ := hr.exists_duty_of (hr.rest hs)
    (fun L q => (L.toll_le q).trans_eq (add_comm ..))
  exact (eventually_ge_atTop C).mono fun _ => hC.mono
