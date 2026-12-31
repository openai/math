module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Blank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Zone

/-! Independent increments and convolution bound. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

variable [Algebra ℚ A]

namespace Market
variable (w : Market ι A Ω)
  {S T : Scene ι A R} {f g : Signal A R} {t : Entry ι A R}

variable {Z : Zone A R} {i : R}

theorem independent_lower (hs : Z.OK S) (B : Book ι) (hi : Fresh S i) :
    w.P S + w.premium B ≤ w.P (S ∪ B.taps (X i)) := by
  obtain ⟨I,F,u,c⟩ := w.chart hs.fin
  rw [c.eq hs.legal]
  refine le_trans ?_ (c.union (w.book B (X i))).lower
  unfold premium cost
  rw [← w.rates.product]
  apply w.rates.gate (fun z => z.1.2 i = 0)
    (fun z => ((z.1.1,z.2.1),z.1.2 + Finsupp.single i z.2.2))
  · exact fun _ _ e => by rw [(Format.single_eqAt ..).mp e.1.2 rfl]
  · intro z j k eq
    refine ⟨⟨eq.1.1,eq.2.1⟩,(Format.single_eqAt ..).mpr (fun he => ?_)⟩
    dsimp only
    rw [(Format.single_eqAt ..).mp eq.1.2 he,(Format.single_eqAt ..).mp eq.2.2 he]
  · rintro ⟨⟨j,k⟩,l,n⟩ hk
    constructor
    · change F.s j + (-w.rent * Finsupp.degree k) + ((w.page B).s l + (-w.rent * n)) =
        F.s j + (w.page B).s l + (-w.rent * Finsupp.degree (k + Finsupp.single i n))
      rw [map_add,Finsupp.degree_single,Nat.cast_add]
      ring
    · dsimp only [times]
      rw [(c.avoid hi j).shift _ _ hk]
      simp [Book.model]
  · rintro ⟨⟨j,k⟩,l,n⟩ hk
    dsimp only [times]
    rw [not_ne_iff.mp (mt (c.avoid hi j k) hk),smul_zero]

/-- Adding a book of taps of one signal costs at most the premium.

Wire the product by the book model to the book tapping `f`. The power of
the tapped signal is recovered from the model row. Convolve on the left.
Positive degree ensures row finiteness as well as score inequality. -/
theorem premium_bound (hs : Z.OK S) (B : Book ι) (hf : Z.good f) :
    w.P (S ∪ B.taps f) ≤ w.P S + w.premium B := by
  obtain ⟨I,F,u,c⟩ := w.chart hs.fin
  rw [Set.union_comm, ((w.book B f).union c).eq ((Zone.OK.taps B hf).union hs).legal,
    c.eq hs.legal]
  unfold premium cost
  rw [← w.rates.product]
  apply w.rates.free (R := Σ _ : Mono R × Mono R, ℕ)
  refine {
    site := w.x
    menu j := (Finset.antidiagonal j.2).sigma (fun p => Finset.Iic (Finsupp.degree p.1))
    pick j r := ((j.1.2,r.1.2),j.1.1,r.2)
    coeff _ := 1
    left r := (f ^ r.2).coeff r.1.1
    right _ := 1
    left_one h := (h rfl).elim
    right_one _ _ := rfl
    local_menu _ _ eq := by rw [(Format.single_eqAt ..).mp eq.2 rfl]
    local_pick _ _ _ _ _ _ _ eq same :=
      ⟨⟨eq.1.2,(Format.single_eqAt ..).mpr (fun h => by rw [same h])⟩,
        eq.1.1,(Format.single_eqAt ..).mpr (fun h => by rw [same h])⟩
    fee := ?_
    signal := ?_
  }
  · rintro ⟨⟨i,j⟩,k⟩ ⟨p,n⟩ h
    have eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp h).1
    have le : n ≤ Finsupp.degree p.1 := Finset.mem_Iic.mp (Finset.mem_sigma.mp h).2
    change (w.page B).s i + F.s j + (-w.rent * Finsupp.degree k) ≤
      F.s j + (-w.rent * Finsupp.degree p.2) + ((w.page B).s i + (-w.rent * n)) + 0
    rw [← eq,map_add,Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr le) w.rent_nn]
  · rintro ⟨⟨i,j⟩,k⟩
    dsimp only [times]
    rw [convolution,Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Book.model,ite_smul,one_smul,zero_smul,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',
      Finset.mem_Iic]
    split
    · rfl
    · rename_i h
      rw [not_ne_iff.mp (mt (high_degree (Z.positive hf)) h),zero_mul]

theorem independent (hs : Z.OK S) (B : Book ι) (hi : Fresh S i) :
    w.P (S ∪ B.taps (X i)) = w.P S + w.premium B :=
  le_antisymm (w.premium_bound hs B (Z.var i)) (w.independent_lower hs B hi)

end Market
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
