module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Basic
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.IndependentMore
import OAI.NumberTheory.BSD.RADCOM.C04.First.Paint

/-!
# Packet ranks in one component
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil First

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Page
variable (p : Page T E ι) [T.Slots] {w : ℝ} {B : Box}

lemma slot_indep (hw : B.mass ≤ w) :
    iSupIndep (fun g => T.slot p.dim w B g) := by
  exact T.indep_slot p.dim hw

lemma packet_len (hw : B.mass ≤ w) (C) :
    len (p.packet w B C) = p.scale C * B.mass := by
  rw [packet, (p.slot_indep hw).len_biSup_const C (fun _ _ => le_rfl)
    (fun g _ => T.len_slot p.dim hw g), scale]
  ring

variable {κ : Type} [Fintype κ]

lemma len_join_packet (hw : 0 ≤ w) (B : κ → Box) (C : κ → Set T.Color)
    (hd : Pairwise (fun i j => (B i).Disj (B j).band)) :
    len (⨆ i, p.packet w (B i) (C i)) =
      min (p.rho * w) (∑ i, p.scale (C i) * (B i).mass) := by
  classical
  let J := (i : κ) × C i
  have disj : Pairwise (fun i j : J => (i.2 : T.Color) = j.2 → (B i.1).Disj (B j.1).band) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ne he
    apply hd
    rintro rfl
    exact ne (congrArg (Sigma.mk i) (Subtype.ext he))
  have eq : (⨆ i, p.packet w (B i) (C i)) =
      ⨆ j : J, T.slot p.dim w (B j.1) j.2 := by
    simp only [J, iSup_sigma, iSup_subtype, packet]
  rw [eq, T.len_slots p.dim hw (fun j : J => B j.1) (fun j => j.2) disj,
    mul_min_of_nonneg _ _ p.dim.ratio_nonneg, ← mul_assoc]
  simp only [J, Fintype.sum_sigma, scale, Nat.card_eq_fintype_card, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum, ← mul_assoc]
  rfl

lemma packet_indep (hw : 0 ≤ w) {B : κ → Box} (hm : ∀ i, (B i).mass ≤ w)
    {C : κ → Set T.Color} (hd : Pairwise (fun i j => (B i).Disj (B j).band))
    (hs : ∑ i, p.scale (C i) * (B i).mass ≤ p.rho * w) :
    iSupIndep (fun i => p.packet w (B i) (C i)) := by
  apply iSupIndep_iff_len.mpr
  rw [p.len_join_packet hw B C hd, min_eq_right hs]
  simp_rw [p.packet_len (hm _)]

omit [T.Slots] in
lemma packet_univ (w : ℝ) (B : Box) :
    p.packet w B univ = ⨆ g, T.slot p.dim w B g := by simp [packet]

lemma complemented_inside [T.Act] (hw : B.mass ≤ w)
    (C : Set T.Color) {x : T.Color → p.L w}
    (hx : ∀ g ∈ C, x g ≤ T.slot p.dim w B g)
    (hc : ∀ g ∈ C, IsComplemented (x g)) :
    IsComplemented (⨆ g ∈ C, x g) := by
  apply (p.slot_indep hw).complemented_biSup _ C hx hc
  exact T.complemented_iSup_slot p.dim (B.mass_nonneg.trans hw) B

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
