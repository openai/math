module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Twinned
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Rungs

/-!
# Cofinality of the high-width test at each port
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}

lemma Floor.w_flat (q : Floor K) {d : Paint K} (flat : d.2 = 0) (i) :
    q.w d i = q.b i + Pole.width (d.1 i) := by
  rw [show d = rect d.1 from Prod.ext rfl flat]
  exact Bed.w_rect ..

namespace Duo

variable {q : Floor K} {y : ℕ} {bad : Set ℝ}
  {b : Boom K} {x : ℕ} {c : ℝ} {J : Set (Paint K)} {d e : Paint K}

open Rungs

lemma Port.ne (p : Port q y bad b x c J) : x ≠ y :=
  fun eq => p.out (eq ▸ b.mem x)

def asking (b : Boom K) (x : ℕ) (c C : ℝ) (i : ℕ) :=
  hem x (C * c) i + b.fee x i

lemma Port.target (p : Port q y bad b x c J) (C) :
    Target y (asking b x c C) where
  blank := by simp [asking,hem,p.ne.symm,Boom.fee_zero p.out]
  sparse := by
    apply (b.axes x).finite_toSet.subset
    intro i (hi : 0 < asking b x c C i)
    by_contra h
    have ne : i ≠ x := by rintro rfl; exact h (b.mem _)
    simp [asking,hem,ne,Boom.fee_zero h] at hi

variable {R : Rungs K y} {C : ℝ}

lemma Port.high (p : Port q y bad b x c J) (nn : 0 ≤ q.b) (mem : d ∈ R.widths)
    (pay : Pays (asking b x c C) d) :
    High q y bad R.widths C b x c J d where
  toBase := ⟨p,mem⟩
  space := by
    refine ⟨R.flat mem,p.legal,p.out,fun i _ => ?_⟩
    rw [q.w_flat (R.flat mem)]
    exact (pay i).trans (le_add_of_nonneg_left (nn i))

lemma High.widen (h : High q y bad R.widths C b x c J d)
    (mem : e ∈ R.widths) (le : d ≤ e) :
    High q y bad R.widths C b x c J e where
  toBase := ⟨h.toPort,mem⟩
  space := by
    refine ⟨R.flat mem,h.legal,h.out,fun i ne => (h.space.room i ne).trans ?_⟩
    rw [q.w_flat h.space.rect,q.w_flat (R.flat mem)]
    exact add_le_add le_rfl (Pole.width_mono (le.1 i))

lemma Base.above (h : Base q y bad R.widths b x c J d) (nn : 0 ≤ q.b) (C) :
    ∃ e, High q y bad R.widths C b x c J e ∧ d ≤ e := by
  obtain ⟨e,mem,pay,le⟩ := R.cofinal (h.target C) _ h.mem
  exact ⟨e,h.high nn mem pay,le⟩

lemma Base.common {b' x' c' J'} (h : Base q y bad R.widths b x c J d)
    (h' : Base q y bad R.widths b' x' c' J' d) (nn : 0 ≤ q.b) (C) :
    ∃ e, High q y bad R.widths C b x c J e ∧
      High q y bad R.widths C b' x' c' J' e ∧ d ≤ e := by
  obtain ⟨f,hf,le⟩ := h.above nn C
  obtain ⟨e,he,l⟩ := Base.above ⟨h'.toPort,hf.mem⟩ nn C
  exact ⟨e,hf.widen he.mem l,he,le.trans l⟩

lemma Base.above_paid {d' r} (h : Base q y bad R.widths b x c J e)
    (nn : 0 ≤ q.b) (C) (pay : d + r ≤ e)
    (mem : d ∈ R.widths) (mem' : d' ∈ R.widths) (le : d ≤ d') :
    ∃ f, High q y bad R.widths C b x c J f ∧ e ≤ f ∧ d' + r ≤ f := by
  have w : (d' - d) + e ∈ R.widths :=
    R.widths.add_mem (R.widths.sub_mem mem' mem) h.mem
  obtain ⟨f,hf,l⟩ := Base.above ⟨h.toPort,w⟩ nn C
  refine ⟨f,hf,(le_add_of_nonneg_left (sub_nonneg.mpr le)).trans l, le_trans ?_ l⟩
  calc d' + r = (d' - d) + (d + r) := by rw [← add_assoc, sub_add_cancel]
       _ ≤ _ := add_le_add le_rfl pay

end Duo

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
