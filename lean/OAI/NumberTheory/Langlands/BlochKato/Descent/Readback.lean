module

public import OAI.NumberTheory.Langlands.BlochKato.Counter

/-!
# Reading a scan from all scalar prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Trace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}

namespace Descent

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]

theorem scan_additive (d : ι → B.D) (x y : ι → Score2 E) (p : Spot B) :
    scan d (x+y) p = scan d x p + scan d y p := by
  unfold scan
  split
  next h =>
    have k := Score.add_scale (x h.choose).toScore (y h.choose).toScore (p.r (d h.choose))
    simp only [Score2.dilate_eq]
    exact Score2.ext (congrArg _ k)
  · simp


theorem Tray.readback {d : ι → B.D} (t : Tray d) (x : ι → Score2 E)
    (p : Spot B) (v) :
    pairing (scan d x p) v = p.r (∑ j, pairing (x j) v • d j) := by
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  unfold scan
  split
  next h =>
    rw [pairing_dilate _ _ h.choose_spec.le, Finset.sum_eq_single h.choose, mul_comm]
    · intro j _ n
      rw [t.quiet p h.choose_spec n.symm,mul_zero]
    · simp
  next h =>
    rw [pairing_comm,pairing_zero]
    push Not at h
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [le_antisymm (h j) (map_nonneg p.r (t.slot j).nonneg),mul_zero]

theorem scan_eq {d : ι → B.D} {e : κ → B.D} (t : Tray d) (u : Tray e)
    {x : ι → Score2 E} {y : κ → Score2 E}
    (h : ∀ v, ∑ j, pairing (x j) v • d j = ∑ j, pairing (y j) v • e j)
    (p : Spot B) :
    scan d x p = scan e y p := by
  have k (v) : pairing (scan d x p) v = pairing (scan e y p) v := by
    rw [t.readback,u.readback,h]
  unfold pairing at k
  have a := k (scan d x p)
  have b := k (scan e y p)
  rw [dist_self,dist_comm (scan e y p) (scan d x p)] at a
  rw [dist_self] at b
  apply dist_eq_zero.mp
  nlinarith

end Descent
end OAI.NumberTheory.Langlands.BlochKato
