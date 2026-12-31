module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.SlopeBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Matrix

/-!
# Euler slopes: varying one width
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

def axis (i : I) : I → P := Pi.single i 1

theorem plus : slash false = axis 0 + axis 1 := by
  funext i; fin_cases i <;> simp [slash,axis]
theorem minus : slash true = axis 0 - axis 1 := by
  funext i; fin_cases i <;> simp [slash,axis]

lemma Polar.slashes (m : Polar) :
    m.q (slash false) + m.q (slash true) = 2 * (m.q (axis 0) + m.q (axis 1)) := by
  rw [plus,minus,q_add,q_sub]; ring

lemma Polar.total (m : Polar) (h₀ : m.cross (axis 2) (axis 0) = 0)
    (h₁ : m.cross (axis 2) (axis 1) = 0) :
    m.q 1 = m.q (axis 2) + m.q (slash false) := by
  rw [show 1 = slash false + axis 2 by
    funext i; fin_cases i <;> simp [axis,slash]]
  rw [plus,q_add,m.add,m.symm (axis 0),m.symm (axis 1),h₀,h₁]
  ring

namespace Box

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [IsOrderedAddMonoid Γ]
  [PosSMulMono ℝ Γ] [Division] [TorsionData]
variable {b : Box E R Γ}
variable {S : Slot E R Γ} {C : I → Γ}

namespace Valid

variable (h : b.Valid)
include h

private theorem trim (c : Γ) (hc : 0 < b.width c) (t : ℝ) (ht : t ≤ 1) :
    ∃ d ≤ c, b.width d = t * b.width c := by
  refine ⟨c - ((1-t)*b.width c) • b.H, sub_le_self _
    (smul_nonneg (mul_nonneg (sub_nonneg.mpr ht) hc.le) h.H_nn), ?_⟩
  rw [map_sub, map_smul,h.H_width,smul_eq_mul]
  ring

private theorem trimZ (hc : b.Wide S C) (t : ℝ) (pos : 0 < t) (ht : t ≤ 1) :
    ∃ A ≤ C, b.Wide S A ∧ b.x A = b.x C ∧ b.y A = b.y C ∧ b.z A = t * b.z C := by
  obtain ⟨d,le,eq⟩ := h.trim (C 2) hc.2.2 t ht
  refine ⟨![C 0, C 1,d], fun i => ?_,
    ⟨hc.1,hc.2.1,(mul_pos pos hc.2.2).trans_eq eq.symm⟩, rfl,rfl,eq⟩
  fin_cases i
  exact le_rfl
  exact le_rfl
  exact le

private theorem trimX (hc : b.Wide rect C) (t : ℝ) (pos : 0 < t) (ht : t ≤ 1) :
    ∃ A ≤ C, b.Wide rect A ∧ b.x A = t * b.x C ∧ b.y A = b.y C ∧ b.z A = b.z C := by
  obtain ⟨d,le,eq⟩ := h.trim (C 0) hc.x0 t ht
  refine ⟨![d,C 1,C 2], fun i => ?_,
    ⟨(mul_pos pos hc.x0).trans_eq eq.symm,hc.2.1,hc.2.2⟩, eq,rfl,rfl⟩
  fin_cases i
  exact le
  exact le_rfl
  exact le_rfl

theorem axisAt (hc : b.Wide S C) (i) :
    b.At S C (Pi.single i 1) ((1:ℚ) • Width.sq (axis i)) (C + b.toll (Pi.single i 1)) := by
  rw [one_smul,axis,Width.sq_single_one]
  exact h.there hc (fun j => by simp [Pi.single_apply]; split <;> simp)

end Valid

namespace Atlas

variable (s : b.Atlas) (h : b.Valid)
include h

theorem slot_axis (hs : b.SlotValid S) (hc : b.Wide S C) (i : I) :
    (s.p S C).q (axis i) =
    b.rate * b.height i * ![S.vx * b.z C, S.vy * b.z C, b.fee S C] i := by
  have a := h.axisAt hc i
  have vol := (s.proper (.inr hs) hc).size _ _ a.good
  rw [s.slot_size hs hc a, s.slot_size hs hc (here hc), Rat.cast_one, one_mul] at vol
  rw [p, eq_sub_iff_add_eq'.mpr vol.symm]
  unfold slotVolume fee x y z
  rw [h.width_toll, h.width_toll, h.width_toll]
  fin_cases i <;> simp <;> ring

theorem rect_axis (hc : b.Wide rect C) (i : I) :
    (s.p rect C).q (axis i) =
    b.rate * b.height i * ![b.y C * b.z C, b.x C * b.z C, b.x C * b.y C] i := by
  have a := h.axisAt hc i
  have vol := (s.proper rectTrack hc).size _ _ a.good
  rw [s.rect_size h hc a, s.rect_size h hc (here hc), a.wide.vol, hc.vol,
    Rat.cast_one, one_mul] at vol
  rw [p, eq_sub_iff_add_eq'.mpr vol.symm]
  unfold x y z
  rw [h.width_toll, h.width_toll, h.width_toll]
  fin_cases i <;> simp <;> ring

theorem passive_orthogonal (hs : b.Track S) (hc : b.Wide S C) {i}
    (hi : i = 0 ∨ i = 1) :
    (s.p S C).cross (axis 2) (axis i) = 0 := by
  refine Polar.orthogonal fun t pos ht => ?_
  obtain ⟨A, le, ha, x', y', z'⟩ := h.trimZ hc t pos ht
  refine ⟨_, s.psd hs ha, s.smaller h hs ha le, ?_⟩
  rcases hs with rfl|hs
  · rw [s.rect_axis h ha, s.rect_axis h hc, s.rect_axis h ha, s.rect_axis h hc, x', y', z']
    rcases hi with rfl|rfl <;> simp <;> ring
  · rw [s.slot_axis h hs ha, s.slot_axis h hs hc,
      s.slot_axis h hs ha, s.slot_axis h hs hc, z']
    rw [show b.fee S A = b.fee S C by simp [fee, x', y']]
    rcases hi with rfl|rfl <;> simp <;> ring

theorem rect_orthogonal (hc : b.Wide rect C) :
    (s.p rect C).cross (axis 0) (axis 1) = 0 := by
  refine Polar.orthogonal fun t pos ht => ?_
  obtain ⟨A, le, ha, x', y', z'⟩ := h.trimX hc t pos ht
  refine ⟨_, s.psd rectTrack ha, s.smaller h rectTrack ha le, ?_⟩
  rw [s.rect_axis h ha, s.rect_axis h hc, s.rect_axis h ha, s.rect_axis h hc, x', y', z']
  simp
  ring

theorem passive_split (hs : b.Track S) (hc : b.Wide S C) :
    (s.p S C).q 1 = (s.p S C).q (axis 2) + (s.p S C).q (slash false) :=
  Polar.total _ (s.passive_orthogonal h hs hc (.inl rfl))
    (s.passive_orthogonal h hs hc (.inr rfl))

theorem rect_loss (hc : b.Wide rect C) (l) :
    l * (s.p rect C).q 1 = b.volume C * b.ratio C l := by
  rw [s.passive_split h rectTrack hc, plus, Polar.q_add, s.rect_orthogonal h hc,
    s.rect_axis h hc, s.rect_axis h hc, s.rect_axis h hc, ratio, hc.vol]
  have := hc.x0
  have := hc.y0
  have := hc.z0
  simp
  field_simp
  ring

omit h [IsOrderedAddMonoid Γ] [PosSMulMono ℝ Γ] in
theorem charge_size (hs : b.Track S) (hc : b.Wide S C) (l : Bill)
    (good : b.good S C (-charge l)) :
    ((s.plot S C).X (-charge l)).size =
      ((s.plot S C).X 0).size - l.total * (s.p S C).q 1 := by
  have k : - charge l = (-(l.total : ℚ)) • Width.sq 1 := (neg_smul ..).symm
  rw [k, (s.proper hs hc).size _ _ (k ▸ good), Rat.cast_neg, Rat.cast_natCast, neg_mul]
  rfl

theorem rect_charge (l : Bill) (hc : b.Admits rect C l.total) :
    ((s.plot rect C).X (-charge l)).size = b.wallVolume C l.total := by
  rw [s.charge_size rectTrack hc.1 _ (h.room l hc), s.rect_size h hc.1 (here hc.1),
    hc.wallVolume, s.rect_loss h hc.1]
  ring

/-- For both signs it suffices to upper bound. -/
theorem slash_price (hs : b.SlotValid S) (hc : b.Wide S C)
    (g : ∀ i, (s.p S C).q (slash i) ≤ b.rate * S.q i * b.z C) :
    (s.p S C).q (slash false) = b.rate * S.q false * b.z C := by
  refine (g _).eq_of_not_lt ?_
  have e := (s.p S C).slashes
  rw [s.slot_axis h hs hc, s.slot_axis h hs hc] at e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
  linarith only [e, g true, congrArg (fun x => b.rate * x * b.z C) hs.both]

theorem slot_charge_of (hs : b.SlotValid S) (l : Bill) (hc : b.Admits S C l.total)
    (g : ∀ i, (s.p S C).q (slash i) ≤ b.rate * S.q i * b.z C) :
    ((s.plot S C).X (-charge l)).size = b.slotVolume S C - b.loss S C l.total := by
  rw [s.charge_size (.inr hs) hc.1 _ (h.room l hc), s.slot_size hs hc.1 (here hc.1),
    s.passive_split h (.inr hs) hc.1, s.slash_price h hs hc.1 g, s.slot_axis h hs hc.1]
  simp [loss]
  ring

end Atlas
end Box
end OAI.NumberTheory.Langlands.BlochKato.TP.Edges
