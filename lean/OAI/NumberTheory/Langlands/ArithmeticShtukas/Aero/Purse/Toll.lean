module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Purse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PaletteMore

/-!
# Toll for comparing sparks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace Purse

open Lab Supply Filter
variable {I : Type} {U : UFrame I} {G : Galaxy g K}

private def colors (a b : Spark g) (i : Col) : g.clock.Color :=
  if i ∈ a.face then a.colors i else b.colors i

private def merge (a b : Spark g) (U : UFrame I) (r : g.d.Leg → ℝ) :=
  ((a.atTurn r).palette U).patch ((b.atTurn r).palette U)

set_option backward.isDefEq.respectTransparency.types false in
private lemma painted (v : Vista g K) (a b : Spark g) (r) :
    Painted v (merge a b U r)
      (fun i => g.clock.shift (-v.r) (g.clock.shift r (colors a b i))) := by
  intro i _
  refine tendsto_const_nhds.congr (fun _ => ?_)
  refine congrArg (g.clock.shift (-v.r)) ?_
  unfold merge
  rw [Ramp.col_apply]
  change _ = (((a.atTurn r).ramp I).patch ((b.atTurn r).ramp I)).colors _ i
  rw [Ramp.patch_colors]
  simp only [colors, Spark.ramp_shape, Spark.atTurn_face, Spark.ramp_colors]
  split <;> exact (Spark.atTurn_colors ..).symm

variable {f : Purse U G} {i : ℕ}

/-- Uniform toll in the plain vista to change between two sparks
at the same slot and co-rotating, each with its own price point
(dilate both prices together). -/
lemma Valid.toll (h : f.Valid i) {a b : Spark g} (hd : Disjoint a.face b.face)
    (ha : a.slot = i) (hb : b.slot = i)
    {z w} (hz : z ∈ a.face.cone.tube) (hw : w ∈ b.face.cone.tube) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : Pole g K} {v : Vista g K} {r t u L}, v.Fresh q.d →
      (a.atTurn r).All v.plain.Fits → (b.atTurn r).All v.plain.Fits →
      0 < (t:ℝ) → 0 < L →
      f.due q v ((b.atTurn r).palette U) (t • w) u L →
      f.due q v ((a.atTurn r).palette U) (t • z) u (C * L) := by
  let A : Face := a.face ∪ b.face
  obtain ⟨z',iz⟩ := Invoice.at_spark (col := colors a b) a
    (show _ ⊆ A from Finset.subset_union_left)
    (fun i hi => ite_eq_left hi) hz
  obtain ⟨w',iw⟩ := Invoice.at_spark (col := colors a b) b
    (show _ ⊆ A from Finset.subset_union_right)
    (fun i hi => ite_eq_right (Finset.disjoint_right.mp hd hi)) hw
  obtain ⟨s,hs,fit⟩ := ray_fits (w := w') iz.to_mem
  obtain ⟨C,hC,cost⟩ := h.change s hs
  refine ⟨C,hC,?_⟩
  intro q v r t u L fresh pa pb ht hL due
  have pa' : Pal v ((a.atTurn r).palette U) i := ha ▸ pa.abs_pal
  have pb' : Pal v ((b.atTurn r).palette U) i := hb ▸ pb.abs_pal
  have pm : Pal v (merge a b U r) i := pa'.patch pb'
  have paint := painted (U := U) v a b r
  have left := ((iz.shift r).shift (-v.r)).scale ht
  have right := ((iw.shift r).shift (-v.r)).scale ht
  apply (h.entry fresh pa' pm Ramp.le_patch paint left (mul_pos hC hL)).mpr
  apply cost fresh pm left.to_mem right.to_mem (fit ht) hL
  exact (h.entry fresh pb' pm (Ramp.le_patch_right hd) paint right hL).mp due

end Purse
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
