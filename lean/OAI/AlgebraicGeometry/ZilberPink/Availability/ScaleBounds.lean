module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Admissibility
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth

/-! Some elementary scale facts. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale

open Nonstandard

lemma hasPic : ∀ᵂ M, ∀ {S : Scale} (i : S.Packet), Nonempty (S.PacketPick i) := by
  eventually M =>
  intro S i
  obtain ⟨p,_⟩ : ∃ _ : S.PacketPick i, True := by
    transfer
    simp
  exact ⟨p⟩

lemma Good.pick : ∀ᵂ M, ∀ {S : Scale}, S.Good → Nonempty S.Pick := by
  eventually M =>
  intro S h
  obtain ⟨i⟩ := h.packet
  obtain ⟨p⟩ := ‡hasPic i
  exact ⟨⟨i,p⟩⟩

variable [M : World] [Arith M]

namespace Good

variable {S : Scale} (h : S.Good)
include h

lemma γ_pos : 0 < st S.γ := h.α_pos.trans h.αγ
lemma γ_lt : st S.γ < 1 := h.γb.trans (h.interval.trans h.upper)

lemma C_pos : 0 < S.C := zero_lt_one.trans_le h.C_one
lemma C_inv : Limited S.C⁻¹ :=
  Limited.one.of_le (inv_nonneg.mpr h.C_pos.le) (inv_le_one_of_one_le₀ h.C_one)

lemma le_Ck : S.k ≤ S.C * S.k := le_mul_of_one_le_left h.k.nonneg h.C_one
lemma Ck : Huge (S.C * S.k) := fun n => (h.k n).trans_le h.le_Ck

lemma Ck_cost : Cost S.k 1 (S.C * S.k) := by
  simpa using (h.C.subpower h.k).cost.mul h.k.cost h.C_pos.le h.k

lemma width : S.b₀ ≤ S.b₁ := (h.b₀.lt_of_st_lt h.b₁ h.interval).le

variable {β} (w : β ∈ Set.Icc S.b₀ S.b₁)
include w

lemma beta : Limited β :=
  h.b₁.of_le (((Limited.zero.lt_of_st_lt h.b₀
    (by simpa using h.γ_pos.trans h.γb)).le).trans w.1) w.2

lemma st_beta : st β ∈ Set.Icc (st S.b₀) (st S.b₁) :=
  ⟨h.b₀.st_mono (h.beta w) w.1,(h.beta w).st_mono h.b₁ w.2⟩

lemma beta_floor : 7/10 < st β := h.floor.trans_le (h.st_beta w).1
lemma beta_gap : (1 + st S.α)/2 < st β := h.gap.trans_le (h.st_beta w).1
lemma γ_beta : st S.γ < st β := h.γb.trans_le (h.st_beta w).1
lemma beta_pos : 0 < st β := h.γ_pos.trans (h.γ_beta w)
lemma beta_lt : st β < 1 := (h.st_beta w).2.trans_lt h.upper

end Good
end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
