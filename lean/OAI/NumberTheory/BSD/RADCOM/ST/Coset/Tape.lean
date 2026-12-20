module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.BoxProfile
public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs
import OAI.NumberTheory.HeckeWeil.AR.Gap

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.ST
open OAI.NumberTheory.HeckeWeil.AR

variable {G : QGroup} {L : Type*} [ValLat L] [OrderBot L]

/-- Laws of a tape kernel assignment at one width. -/
structure TapeLaws (w ρ : ℝ) (i : Intensity G) (K : Profile G → L) : Prop where
  width_pos : 0 < w
  ρ_pos : 0 < ρ
  bot : len (⊥ : L) = 0
  sup (P Q) : K (P ⊔ Q) = K P ⊓ K Q
  lip (P Q) : d1 (K P) (K Q) ≤ ρ * i.δ P Q
  frame {B : Box} {P} (hB : B.mass = w) (hP : P ≤ B.profile) :
    len (K P) = ρ * (w - i.m P)
  separate {n : ℕ} (B : Fin n → Box) (disj : Pairwise (fun j k => (B j).Disj (B k).band))
    (mass : ∑ j, (B j).mass = w) (x : L) (hx : ∀ j, x ≤ K (B j).profile) : x ≤ ⊥

namespace TapeLaws

variable {w ρ : ℝ} {i : Intensity G} {K : Profile G → L}
    (laws : TapeLaws w ρ i K)

include laws

lemma anti : Antitone K := by
  intro P Q h
  have e := laws.sup P Q
  rw [sup_eq_right.mpr h] at e
  exact e.trans_le inf_le_left

lemma le_total (P : Profile G) : K P ≤ K 0 := laws.anti P.nonneg

lemma total : len (K 0) = ρ * w := by
  let I : Band := default
  let B : Box := ⟨I, w/I.ell, (div_pos laws.width_pos I.ell_pos).le⟩
  have hw : B.mass = w := div_mul_cancel₀ _ I.ell_pos.ne'
  rw [laws.frame hw B.profile.nonneg, Intensity.m_zero, sub_zero]

lemma gap_le (P Q : Profile G) :
    gap (K P) (K Q) ≤ ρ * (i.m (P ⊔ Q) - i.m P) := by
  rw [← i.δ_of_le (show P ≤ P ⊔ Q from le_sup_left)]
  refine le_trans ?_ (laws.lip _ _)
  rw [laws.sup, d1_of_ge inf_le_left]
  exact le_refl _

lemma gap_div (P Q : Profile G) :
    gap (K P) (K Q) / ρ = len (K P) / ρ - len (K (P ⊔ Q)) / ρ := by
  rw [laws.sup, gap, sub_div]

local notation:max "r " P:max => (len (K P) / ρ)

lemma r_nonneg (P : Profile G) : 0 ≤ r P :=
  div_nonneg (laws.bot.symm.trans_le (len_mono bot_le)) laws.ρ_pos.le

lemma r_zero : r 0 = w := by
  rw [laws.total, mul_div_cancel_left₀ _ laws.ρ_pos.ne']

lemma r_anti : Antitone (fun P => r P) :=
  fun _ _ h => div_le_div_of_nonneg_right (len_mono (laws.anti h)) laws.ρ_pos.le

lemma r_subadd (P Q S : Profile G) (hQ : P ≤ Q) (hS : P ≤ S) :
    r P - r (Q ⊔ S) ≤ (r P - r Q) + (r P - r S) := by
  rw [laws.sup, ← sub_div, ← sub_div, ← sub_div, ← add_div]
  apply div_le_div_of_nonneg_right _ laws.ρ_pos.le
  linarith [len_val (K Q) (K S), len_mono (sup_le (laws.anti hQ) (laws.anti hS))]

lemma r_lip (P Q : Profile G) : |r P - r Q| ≤ i.δ P Q := by
  rw [← sub_div, abs_div, abs_of_pos laws.ρ_pos, div_le_iff₀' laws.ρ_pos]
  exact (abs_sub_le_d1 ..).trans (laws.lip ..)

end TapeLaws
end OAI.NumberTheory.BSD.RADCOM.ST
