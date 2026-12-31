module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.PieCut
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Match

/-!
# Light: finite comb estimates

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {c : Comb K}

lemma Comb.OK.sum_le (h : c.OK R) : ∑ i, c.F i ≤ c.P := by
  intro z
  rw [Profile.sum_apply]
  by_cases e : ∃ i, c.F i z ≠ 0
  · obtain ⟨i,hi⟩ := e
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact h.le i z
    · intro j _ n
      by_contra hj
      exact Set.disjoint_left.mp (h.sep n) (subset_tsupport _ hj) (subset_tsupport _ hi)
  · rw [Finset.sum_eq_zero]
    · exact c.P.nonneg z
    · intro i _
      exact not_not.mp (fun hi => e ⟨i,hi⟩)

lemma Comb.OK.loss_nonneg (h : c.OK R) : 0 ≤ c.loss := by
  have l := Profile.mass_le_mass h.sum_le
  rw [Profile.mass_sum] at l
  exact (sub_nonneg.mpr l).trans (le_max_left ..)

end

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}

namespace Lit
variable (l : p.Lit R)
include l

variable {c : Comb K}

lemma unslack (h : c.OK R) (ha : 0 ≤ a) (hb : 0 ≤ b) (w : p.Wide (slack c a b) d) :
    p.Wide c.r (d - p.x a - p.y b) := by
  have := Pole.width_nonneg ha
  have := Pole.width_nonneg hb
  have := h.nonneg
  obtain ⟨x,y⟩ := w
  unfold slack at x y
  rw [Wide,l.u_y,l.u_x,l.v_y,l.v_x]
  constructor <;> linarith

variable [R.Valid]

lemma comb_write (h : c.OK R) (w : p.Wide c.r d) :
    Writes (p.w (d - p.cut c.bill)) (p.w d) (fun i => p.z (c.F i) d) := by
  intro i
  obtain ⟨H,g,k,t⟩ := h.split i
  have j := l.guard t (h.small i).gentle g Gentle.zero w.1 w.2
  simp only [l.z_zero,cut_zero,sub_zero] at j
  exact j.trans (sup_le_sup le_rfl (le_rest (l.z_le g d)
    (fun m n => l.z_anti (h.small m).gentle g (k m n) d)))

lemma stitch (h : c.OK R) (w : p.Wide c.r d)
    (x) (hx : ∀ i, x i ∈ p.w (d - p.cut c.bill)) :
    ∃ y, p.Stitch c d x y :=
  (l.comb_write h w).patch x hx

lemma pie (h : c.OK R) (ma : a ⊓ c.bill false = 0) (mb : b ⊓ c.bill true = 0)
    (w : p.Wide (slack c a b) d) :
    p.Pie c a b d := by
  have ha := Beam.posL ma
  have hb := Beam.posL mb
  have g := h.large.gentle
  have k := fun i => (h.small i).gentle
  refine ⟨l.le_holes g k h.le ha hb d, l.peb_holes k a b d,l.peb_joint g a b d,?_⟩
  have w' := l.unslack h ha hb w
  cases e : c.side
  · refine (l.holes_x h.large h.small h.le ha hb w' ?_).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right ..)
        (le_add_of_nonneg_right (Pole.width_nonneg hb))
        (Pole.width_nonneg ha) h.loss_nonneg) (l.f_nonneg d))
    intro t j i
    refine ⟨c.bill false, (inf_comm ..).trans ma, ?_, ?_⟩
    · simp only [Comb.bill,e,Pi.single_eq_same,Pole.width_pin,Bool.cond_false]
      rw [← le_sub_iff_add_le,← l.u_x]
      exact h.width.trans j.1.le
    · simpa [Comb.bill,e] using l.comb_write h (l.widen_x ha j) i
  · refine (l.holes_y h.large h.small h.le ha hb w' ?_).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left ..)
        (le_add_of_nonneg_left (Pole.width_nonneg ha))
        (Pole.width_nonneg hb) h.loss_nonneg) (l.f_nonneg d))
    intro t j i
    refine ⟨c.bill true, (inf_comm ..).trans mb, ?_, ?_⟩
    · simp only [Comb.bill,e,Pi.single_eq_same,Pole.width_pin,Bool.cond_true]
      rw [← le_sub_iff_add_le,← l.v_y]
      exact h.width.trans j.2.le
    · simpa [Comb.bill,e] using l.comb_write h (l.widen_y hb j) i

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
