module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Side
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox
import OAI.NumberTheory.Langlands.GaloisDense

/-!
# Approximating integers at faces
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

variable {p : ℕ} [Fact p.Prime]

theorem Face.dense_eval (w : Face p) : DenseRange w.eval :=
  (Cp.denseRange p).comp (w.α.denseRange_bar w.α.dense_padic)
    (continuous_algebraMap ..)

open _root_.NumberField

theorem Face.approximate (w : Face p) (x : Cp p) (hx : ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : integralClosure ℤ (AlgClosure ℚ), ‖w.eval z - x‖ < ε := by
  obtain ⟨t,ht⟩ := w.dense_eval.exists_dist_lt x (lt_min (half_pos hε) one_pos)
  obtain ⟨K,y,rfl⟩ := LField.exists_emb t
  let v := w.loc K
  have m (z : K) : ‖algebraMap K v.Comp z‖ = ‖w.eval (K.emb z)‖ := by
    rw [norm_eval, ← abv_loc, Place.norm_algebraMap]
  rw [dist_comm, dist_eq_norm] at ht
  have hy : algebraMap K v.Comp y ∈ integers v.Comp := by
    change ‖_‖ ≤ (1:ℝ)
    rw [m]
    exact (sub_add_cancel _ x ▸ IsUltrametricDist.norm_add_le_max (_ - x) x).trans
      (max_le (lt_min_iff.mp ht).2.le hx)
  obtain ⟨z,hz⟩ := v.denseRange_int.exists_dist_lt ⟨_,hy⟩ (half_pos hε)
  change dist (algebraMap K v.Comp y) (algebraMap K v.Comp z) < _ at hz
  rw [dist_comm, dist_eq_norm, ← map_sub, m, map_sub, map_sub] at hz
  let Z : IsIntegral ℤ (K.emb z) := IsIntegral.map (K.emb.toIntAlgHom) z.property
  exact ⟨⟨_,Z⟩, (norm_sub_le_norm_sub_add_norm_sub ..).trans_lt
    ((add_lt_add hz (lt_min_iff.mp ht).1).trans_eq (add_halves ε))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
