module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack

/-!
# Movement fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A fee built from pins on either end. -/
def Oars (x y : ℕ) (fee : Paint K) : Prop :=
  ∃ g h : Pin, fee = tack K x g + tack K y h

/-- Standard movement tariff on the root. -/
def tariff (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (D : Finset (Place ℚ)) (c : ℝ) (x : ℕ) (b : ℝ) : Paint K :=
  tack K x (∑ v ∈ D, (c * b) • Pin.base v)

variable {x y : ℕ} {D : Finset (Place ℚ)} {c b : ℝ} {u v : Paint K}

theorem tariff_nonneg (hc : 0 ≤ c) (hb : 0 ≤ b) :
    0 ≤ tariff K D c x b :=
  (tack_nonneg ..).mpr (
    Finset.sum_nonneg fun v _ x =>
      mul_nonneg (mul_nonneg hc hb) (Pin.base_nonneg v x))

namespace Oars

theorem left {g} : Oars x y (tack K x g) := ⟨g,0,by simp⟩

theorem right {h} : Oars x y (tack K y h) := ⟨0,h,by simp⟩

theorem tariff : Oars x y (tariff K D c x b) := left

theorem zero : Oars (K := K) x y 0 := ⟨0,0,by simp⟩

theorem symm (a : Oars x y u) : Oars y x u := by
  obtain ⟨g,h,rfl⟩ := a
  exact ⟨h,g,add_comm ..⟩

theorem neg (a : Oars x y u) : Oars x y (-u) := by
  obtain ⟨g,h,rfl⟩ := a
  exact ⟨-g,-h,by rw [map_neg, map_neg, neg_add]⟩

theorem add (a : Oars x y u) (b : Oars x y v) : Oars x y (u + v) := by
  obtain ⟨g,h,rfl⟩ := a
  obtain ⟨i,j,rfl⟩ := b
  exact ⟨g+i,h+j,by rw [map_add, map_add, add_add_add_comm]⟩

theorem sub (a : Oars x y u) (b : Oars x y v) : Oars x y (u - v) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem bound (a : Oars x y u) :
    ∃ g h, 0 ≤ g ∧ 0 ≤ h ∧ u ≤ tack K x g + tack K y h := by
  obtain ⟨g,h,rfl⟩ := a
  exact ⟨g ⊔ 0, h ⊔ 0, le_sup_right, le_sup_right,
    add_le_add (tack_mono _ _ le_sup_left) (tack_mono _ _ le_sup_left)⟩

theorem snd (a : Oars x y u) : u.2 = 0 := by
  obtain ⟨_,_,rfl⟩ := a
  exact add_zero _

end Oars
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
