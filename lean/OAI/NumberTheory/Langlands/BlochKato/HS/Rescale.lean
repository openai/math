module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Trace
public import OAI.NumberTheory.Langlands.Rescale

/-!
# Changing distance units in a trace
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.HS

open Geometry.Langlands

variable {X : Type*} [MetricSpace X] [CAT0 X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (c : PosReal) {n : ℕ}

lemma eval_rescale (v : Box n (Rescaled c X)) (p : Fin n → ℝ) :
    (v.eval p).val = Box.eval (fun i => (v i).val) p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Box.eval, Rescaled.val_interp, Box.eval, ih, ih]

variable [CompleteSpace X]

lemma joint_rescale (D : DegreePair X) (a b x) :
    joint (D.rescale c) a b x = ⟨joint D a b x.val⟩ := by
  rw [joint, DegreePair.mix_rescale, Concave.prox_rescale _ _ one_pos]

omit [CompleteSpace X] in
lemma above_rescale (D : DegreePair X) (χ a b x) :
    above (D.rescale c) ((c : ℝ) ^ 2 * χ) a b x =
      (c : ℝ) ^ 2 * above D χ a b x.val := by
  rw [above, above, DegreePair.surplus_rescale]
  ring

omit [CompleteSpace X] in
lemma miss_rescale (D : DegreePair X) (a b x y) :
    miss (D.rescale c) a b x y =
      (c : ℝ) ^ 2 * miss D a b x.val y.val := by
  simp only [miss, DegreePair.mix_rescale, Concave.rescale_apply,
    Concave.M_rescale, Rescaled.dist_eq]
  ring

theorem Trace.rescale {D : DegreePair X} {w : X → H} {χ}
    (h : Trace D w χ) :
    Trace (D.rescale c) (fun x => (c : ℝ) ^ 2 • w x.val) ((c : ℝ)^2 * χ) where
  reserve := h.reserve.rescale c
  stable := by
    intro a b ha hb x y hy
    rw [joint_rescale, dist_smul₀, Real.norm_of_nonneg (sq_nonneg _),
      miss_rescale, above_rescale]
    linear_combination (c : ℝ)^4 * h.stable ha hb x.val (y := y.val) hy
  pays := by
    intro a b ha hb n v L s e d _ hL hs hv hr hd hm
    have cp := c.property
    have pos := pow_pos cp 2
    have key : ∑ i, (d i / (c : ℝ)^2)^2 ≤ (s / c)^2 * (2 * (e / (c : ℝ)^2)) := by
      refine h.pays ha hb (fun i => (v i).val) L _ _ _ (fun _ => Set.mem_univ _) hL
        (div_nonneg hs cp.le) ?_ ?_ (fun i => div_nonneg (hd i) pos.le) ?_
      · exact fun i j => (le_div_iff₀' cp).mpr (hv i j)
      · obtain ⟨δ, hδ, hr⟩ := hr
        refine ⟨δ / c, by positivity, fun p hp x hx => (le_div_iff₀' pos).mpr ?_⟩
        have : dist (Rescaled.mk x) (v.eval p) < δ := by
          rw [Rescaled.dist_eq, eval_rescale]
          exact (lt_div_iff₀' cp).mp hx
        simpa only [above_rescale] using hr p hp _ this
      · intro i hi p hp
        apply (div_le_iff₀' pos).mpr
        have H := hm i (fun eq => hi (by rw [eq, zero_div])) p hp
        rw [Function.comp_apply, Function.comp_apply, ← smul_sub, map_smul,
          Pi.smul_apply, smul_eq_mul, joint_rescale, joint_rescale] at H
        simpa only [eval_rescale, Function.comp_apply] using H
    simp only [div_pow, ← Finset.sum_div] at key
    field_simp at key
    simpa only [mul_assoc] using key

end OAI.NumberTheory.Langlands.BlochKato.HS
