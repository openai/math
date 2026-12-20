module

public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.FlowDefs
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cover

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open Filter Topology

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)

/-- Coarse formula. -/
public structure Coarse : Prop extends F.KernelLaw where
  pos : 0 < F.fam.ρ
  charge {P} (h : F.Regular P) (B w) :
    F.charge B w P = ↑(W.d (F.PS B P w) / F.fam.ρ : ℝ)
  affine {P} (h : F.Regular P) (B w t) :
    W.d (F.PS B P (w+t)) = W.d (F.PS B P w) + t * (F.prSlot B P).speed
  bounds {P} (h : F.Regular P) {B : Box} (hp : P ≤ B.profile) :
    B.nuLo * (F.fam.ρ * F.intensity.m P) ≤ (F.prSlot B P).speed ∧
    (F.prSlot B P).speed ≤ B.nuHi * (F.fam.ρ * F.intensity.m P)
  le {A B : Box} (a : A ≤ B) {P} (hp : P ≤ A.profile) (h : F.Regular P) (w : ℝ) :
    W.d (F.PS B P w) ≤ W.d (F.PS A P w)

namespace KernelLaw
variable {F} (h : F.KernelLaw) {P Q : Profile G}

include h

public lemma prSlot_clip (B : Box) (P : Profile G) :
    F.prSlot B (P ⊓ B.profile) = F.prSlot B P := by
  have e : F.prKer B (P ⊓ B.profile) = F.prKer B P := by
    funext
    unfold prKer
    rw [h.slotKer_clip]
  rw [prSlot, prSlot, e]

public lemma prSlot_congr (B : Box) (d : F.intensity.δ P Q = 0) :
    F.prSlot B P = F.prSlot B Q := by
  have e : F.prKer B P = F.prKer B Q := by
    funext
    unfold prKer
    rw [h.slotKer_congr _ _ d]
  rw [prSlot, prSlot, e]

public lemma regular_clip (hP : F.Regular P) (B : Box) :
    F.Regular (P ⊓ B.profile) :=
  h.regular_inf hP (h.regular_box B)

end KernelLaw

namespace Coarse
open Sheet
variable {F} (h : F.Coarse) {P Q : Profile G} {A B : Box}

private lemma eq_of_affine_le {a b c d : ℝ} (hle : ∀ w : ℝ, a + w*b ≤ c + w*d) :
    b = d := by
  by_contra hne
  let w := (c + 1 - a) / (b-d)
  have bad : (1:ℝ) ≤ 0 := by
    have e : w*(b-d) = c+1-a := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    linear_combination hle w - e
  exact not_le.mpr zero_lt_one bad

include h

private lemma speed_res (a : A ≤ B) (hp : P ≤ A.profile) (hP : F.Regular P) :
    (F.prSlot B P).speed = (F.prSlot A P).speed := by
  apply eq_of_affine_le (a := W.d (F.PS B P 0)) (c := W.d (F.PS A P 0))
  intro w
  rw [← h.affine hP, ← h.affine hP]
  exact h.le a hp hP _

private lemma speed_zero (B : Box) : (F.prSlot B 0).speed = 0 := by
  obtain ⟨l,r⟩ := h.bounds h.regular_zero (B := B) bot_le
  rw [F.intensity.m_zero, mul_zero, mul_zero] at l r
  exact le_antisymm r l

private lemma speed_add (hP : F.Regular P) (hQ : F.Regular Q) (d : Disjoint P Q)
    (B : Box) :
    (F.prSlot B (P ⊔ Q)).speed = (F.prSlot B P).speed + (F.prSlot B Q).speed := by
  apply eq_of_affine_le (a := W.d (F.PS B (P ⊔ Q) 0))
    (c := W.d (F.PS B P 0) + W.d (F.PS B Q 0))
  intro w
  have e := h.charge_submod B (0+w) P Q
  rw [d.eq_bot, bot_eq_zero, h.charge_zero, add_zero, h.charge (h.regular_sup hP hQ),
    h.charge hP, h.charge hQ, ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div,
    div_le_div_iff_of_pos_right h.pos] at e
  rw [mul_add, add_add_add_comm, ← h.affine hP, ← h.affine hQ, ← h.affine (h.regular_sup hP hQ)]
  exact e

private lemma speed_sup {ι : Type} {f : ι → Profile G}
    (hr : ∀ i, F.Regular (f i)) (hd : Pairwise (fun i j => Disjoint (f i) (f j)))
    (B : Box) (s : Finset ι) :
    F.Regular (s.sup f) ∧
      (F.prSlot B (s.sup f)).speed = ∑ i ∈ s, (F.prSlot B (f i)).speed := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, bot_eq_zero, Finset.sum_empty]
    exact ⟨h.regular_zero, h.speed_zero B⟩
  | @insert i s hn ih =>
    rw [Finset.sup_insert, Finset.sum_insert hn, h.speed_add (hr i) ih.1]
    · exact ⟨h.regular_sup (hr i) ih.1, congrArg (_ + ·) ih.2⟩
    · exact Finset.disjoint_sup_right.mpr fun j hj => hd (ne_of_mem_of_not_mem hj hn).symm

private lemma speed_err (a : A ≤ B) (hp : P ≤ A.profile) (hP : F.Regular P) :
    |(F.prSlot B P).speed - F.fam.ρ * F.intensity.M P| ≤
      F.fam.ρ * A.h * (A.dNu * A.ell) := by
  obtain ⟨l,r⟩ := h.bounds hP hp
  have l' := F.intensity.nuLo_mul_m_le_M hp
  have r' := F.intensity.M_le_nuHi_mul_m hp
  have rp := h.pos
  rw [h.speed_res a hp hP]
  apply le_trans (b := A.dNu * (F.fam.ρ * F.intensity.m P))
  · rw [abs_le, Band.dNu]
    exact ⟨by linear_combination l + F.fam.ρ * r', by linear_combination r + F.fam.ρ * l'⟩
  · have e := F.intensity.m_le_mass hp
    rw [Box.mass] at e
    have := A.dNu_pos
    linear_combination (A.dNu * F.fam.ρ) * e

public lemma speed (hP : F.Regular P) (B : Box) :
    (F.prSlot B P).speed = F.fam.ρ * F.intensity.M (P ⊓ B.profile) := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply B.le_of_subdivision (F.fam.ρ * B.h)
  intro ι _ g p
  have r i := h.toKernelLaw.regular_clip hP (B.withBand (g i))
  rw [sub_zero, ← h.toKernelLaw.prSlot_clip B P,
    h.toKernelLaw.prSlot_congr B (p.δ_clips F.intensity P),
    (h.speed_sup r (p.disjoint_clips P) B Finset.univ).2,
    p.M_clips, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  exact h.speed_err (B.withBand_le (p.le i)) inf_le_right (r i)

public lemma d (hP : F.Regular P) (B : Box) (w t : ℝ) :
    W.d (F.PS B P (w+t)) = W.d (F.PS B P w) + t * (F.fam.ρ * F.intensity.M (P ⊓ B.profile)) := by
  rw [h.affine hP, h.speed hP]

public lemma charge_add (B : Box) (P : Profile G) (w t : ℝ) :
    F.charge B (w+t) P = F.charge B w P + ↑(t * F.intensity.M (P ⊓ B.profile) : ℝ) := by
  let Q := P ⊓ B.profile
  have hp : Q ≤ B.profile := inf_le_right
  have clip (w) : F.charge B w P = F.charge B w Q := by
    unfold PhaseRF.charge
    rw [h.slotKer_clip]
  rw [clip, clip]
  by_cases hr : F.Regular Q
  · rw [h.charge hr, h.charge hr, ← EReal.coe_add, h.d hr, inf_eq_left.mpr hp]
    have := h.pos
    unfold Q
    congr 1
    field_simp
  · have top (w) : F.charge B w Q = ⊤ :=
      not_ne_iff.mp fun ne => hr (h.toKernelLaw.regular_of_charge_ne_top hp ne)
    rw [top, top, EReal.top_add_coe]

public lemma recover (full : F.fam.IsRF S) (hp : P ≤ B.profile) (w : ℝ) :
    Tendsto (fun v => F.h v P - ↑((v-w) * F.intensity.M P : ℝ)) atTop (𝓝 (F.charge B w P)) := by
  apply h.toKernelLaw.tendsto_h_sub full hp
  intro v
  simpa [inf_eq_left.mpr hp] using h.charge_add B P w (v-w)

public lemma d_unique (full : F.fam.IsRF S) (ap : P ≤ A.profile) (bp : P ≤ B.profile)
    (hP : F.Regular P) (w : ℝ) :
    W.d (F.PS A P w) = W.d (F.PS B P w) := by
  have e := tendsto_nhds_unique (h.recover full ap w) (h.recover full bp w)
  rw [h.charge hP, h.charge hP, EReal.coe_eq_coe_iff] at e
  exact (div_left_inj' h.pos.ne').mp e

end Coarse
end OAI.NumberTheory.BSD.RADCOM.PhaseRF
