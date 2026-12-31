module

public import OAI.NumberTheory.Langlands.Fr.Degree
import OAI.NumberTheory.Langlands.Witt.Laurent.Order

/-! Frame order selects the least surviving residue digit. -/

public section
namespace OAI.NumberTheory.Langlands.Fr

open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
local notation "ρ" => Frame.red p (Tilt p (Cp p))

theorem ord_spec {x : FrameC p} (h : IsUnit x) :
    IsLeast {i | (ρ x).digit i ≠ 0} (ord x) := by
  obtain ⟨n,hn⟩ := Laurent.exists_ord_eq (h.map ρ).ne_zero
  obtain ⟨hf,hv⟩ := Laurent.ord_eq_iff.mp hn
  have s : IsLeast {i | (ρ x).digit i ≠ 0} n :=
    ⟨hv, fun i hi => le_of_not_gt fun l => hi (hf i l)⟩
  rwa [show ord x = n from s.csInf_eq]

end OAI.NumberTheory.Langlands.Fr
