module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Wheel
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceOps

/-! # Invoice negative exterior -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {E : Point} {F : Fabric E.R (Paint K)}
    {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}

def scale (b : ℕ → ℝ) (ν : ℝ) (I : Finset ℕ) := ν / ∏ i ∈ I, b i

lemma Wheel.scale_nonneg (h : Wheel F P b ν) (I) :
    0 ≤ scale b ν I :=
  div_nonneg h.nonneg (Finset.prod_nonneg (fun _ _ => (h.pos _).le))

lemma Wheel.bill (h : Wheel F P b ν)
    {l : Route (Pole K) (Seam K)} (hl : l.Legal (shortRoad K)) (full : l.pay = l.used)
    {I J : Finset ℕ} {d : Paint K}
    (sub : l.pay ⊆ I) (ej : I \ l.pay = J) (hd : d.axes ⊆ I)
    (free : (P.bed b).Pays (l.pay : Set ℕ)ᶜ d.2 0)
    (cold : ∀ i ∈ J, (P.bed b).w d i ≤ 0) :
    (F.slot l.cuts d).Pure J.card ∧
      E.length ((F.slot l.cuts d).H J.card) =
        ENNReal.ofReal (scale b ν I * l.fee (P.bed b) * ∏ i ∈ J, (-(P.bed b).w d i)) := by
  have pure := h.boost.pure_spectators rfl hl full free J
    (by rw [← ej]; exact Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2)
    cold (by
      intro i hij hi
      rw [Bed.w_of_outside_axes]
      · exact (h.pos i).le
      · exact fun g => hij (ej ▸ Finset.mem_sdiff.mpr ⟨hd g,hi⟩))
  refine ⟨pure, ?_⟩
  change (F.slot l.cuts d).betti _ = _
  rw [← ENNReal.ofReal_toReal ((h.finite hl d).finite _)]
  congr 1
  have inv := h.invoice hl full sub hd free
  rw [euler_of_single _ pure, alt_natCast, ej] at inv
  push_cast at inv
  unfold scale
  conv_rhs => arg 2; arg 2; ext i; rw [← neg_one_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm, ← inv, ← mul_assoc, ← mul_pow]
  simp

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
