module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Sharp
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Reach

/-!
# Sharpness

Use a tilted spectator and the reach recurrence for
matrix kernels to close the approximation argument.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

namespace Spectator

variable {E : Experiment W G} {u : QCol ℕ} {b : ℝ}
  (S : Spectator E i u b)

-- price calculation when choosing b² = A.quad x + D q

private def half : ℝ := -(1/2)

private def mesh (n : ℕ) : ℝ := 1 / (2 * n)

private lemma backward_pos {n : ℕ} (hn : 2 ≤ n) : 0 < 1 + (half - mesh n) := by
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold half mesh
  have hv : 1 / (2 * (n:ℝ)) < 1/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

private lemma backward_lim : Tendsto (fun n => half - mesh n) atTop (𝓝 half) := by
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  simpa only [mesh, sub_zero] using
    ((t.const_mul_atTop (show 0 < (2:ℝ) by norm_num)).const_div_atTop 1).const_sub half

private lemma half_C (pin : b • u = i.border.C * E.q) :
    (S.tilt half).C * E.q = 0 := by
  rw [S.tilt_C, show half / (1+half) = -1 by norm_num [half],
    neg_one_mul, neg_smul, pin, add_neg_cancel]

private lemma tilt_scalar (sq : A.quad E.x + i.border.D.quad E.q = b^2)
    {a} (ha : 0 < 1+a) :
    (1+a) * (A.quad E.x + (S.tilt a).D.quad E.q) =
      b^2 * (1 + 2*a) := by
  rw [S.tilt_D, ← add_assoc, sq]
  field_simp
  ring

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW

private lemma half_price (pin : b • u = i.border.C * E.q)
    (sq : A.quad E.x + i.border.D.quad E.q = b^2)
    (p : P.Valid i.axes) (w : W.Valid E.r A) :
    E.price S.next (S.slide P half) A = 0 := by
  have ha : 0 < 1 + half := by norm_num [half]
  rw [S.price p w ha,
    p.asym_clear (S.tilt_valid half) E.pin_q (S.half_C pin),
    ← mul_assoc, S.tilt_scalar sq ha]
  norm_num [half]

private lemma half_slope (nonzero : b ≠ 0) (pin : b • u = i.border.C * E.q)
    (sq : A.quad E.x + i.border.D.quad E.q = b^2)
    (p : P.Valid i.axes) (w : W.Valid E.r A) :
    b^2 * P.slope i.axes (S.tilt half) = E.raw i P A := by
  rw [E.raw_eq p w, Patch.profile_eq, sq, max_eq_left (sq_nonneg b), ← pin,
    QMat.cov_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ nonzero), one_smul,
    Patch.slope_eq, S.tilt_A, show half / (1+half) = -1 by norm_num [half],
    neg_one_smul, ← sub_eq_add_neg]
  rfl

variable [Variation]

private lemma price_bound {c z} (t : Term W i.axes c z)
    (w : W.Valid E.r A)
    (sq : A.quad E.x + i.border.D.quad E.q = b^2)
    {a} (ha : 0 < 1+a) :
    let P := Patch.term W c z
    E.price S.next (S.slide P a) A ≤ b^2 * (1+2*a) * P.slope i.axes (S.tilt a) := by
  intro P
  rw [S.price (Patch.term_valid t) w ha, ← S.tilt_scalar sq ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Patch.asym_bound_term t (S.tilt_valid a) (E.positive i) E.pin_q _) ha.le

private lemma obtain_bound {c z} (hz : Kernel W i.axes c z)
    (w : W.Valid E.r A)
    (pin : b • u = i.border.C * E.q)
    (sq : A.quad E.x + i.border.D.quad E.q = b^2)
    {n : ℕ} (hn : 2 ≤ n) :
    let P := Patch.term W c z
    ∃ U, P.Sub S.next.axes U ∧
      b^2 * P.slope i.axes (S.tilt (half - mesh n)) ≤ E.price S.next (P.upto U) A := by
  intro P
  have hx : (0:ℝ) < n := by positivity
  have endpt : half + n * mesh n = 0 := by
    unfold half mesh
    field_simp
    ring
  have got := S.achieve hz (show 0 < mesh n by unfold mesh; positivity) w half n
  dsimp only at got
  rw [endpt, S.slide_zero, S.half_price pin sq (Patch.term_valid hz.term) w] at got
  obtain ⟨U,hu,e⟩ := got
  refine ⟨U,hu,?_⟩
  rw [e, zero_add, zero_sub, mul_neg]
  have hp := mul_le_mul_of_nonneg_left (S.price_bound hz.term w sq (backward_pos hn)) hx.le
  have m : (n:ℝ) * (1 + 2 * (half - mesh n)) = -1 := by
    unfold half at *
    linarith only [endpt]
  rw [← mul_assoc, mul_left_comm (n:ℝ), m, mul_neg_one, neg_mul] at hp
  exact (neg_neg _).symm.trans_le (neg_le_neg hp)

omit [Appending] [HMat.RegionTheory] in
private lemma slope_limit (p : P.Valid i.axes) :
    Tendsto (fun n => P.slope i.axes (S.tilt (half - mesh n))) atTop
      (𝓝 (P.slope i.axes (S.tilt half))) := by
  have k : Tendsto (fun n => (S.tilt (half - mesh n)).A) atTop
      (𝓝 ((S.tilt half).A)) := by
    simp only [S.tilt_A]
    exact tendsto_const_nhds.add ((backward_lim.div (tendsto_const_nhds.add backward_lim)
      (by norm_num [half])).smul tendsto_const_nhds)
  simp only [Patch.slope_eq]
  exact (p.continuous_survey _ (S.tilt_valid half).A |>.tendsto |>.comp
    (tendsto_nhdsWithin_iff.mpr ⟨k, Eventually.of_forall fun _ => (S.tilt_valid _).A⟩)).const_mul _

include S in
private lemma sharp {c z} (hz : Kernel W i.axes c z)
    (w : W.Valid E.r A) (nonzero : b ≠ 0)
    (pin : b • u = i.border.C * E.q)
    (sq : A.quad E.x + i.border.D.quad E.q = b^2) :
    E.Sharp A i (Patch.term W c z) := by
  refine Experiment.criterion w hz ?_
  intro ε pos
  have p := Patch.term_valid hz.term
  have k := (S.slope_limit p).const_mul (b^2)
  rw [S.half_slope nonzero pin sq p w] at k
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop 2).and
    (k.eventually (lt_mem_nhds (sub_lt_self _ pos)))).exists
  obtain ⟨U,hu,le⟩ := S.obtain_bound hz w pin sq hn
  exact ⟨S.next,S.le,U,hu,sub_lt_comm.mp (lt_of_lt_of_le h le)⟩

end Spectator

namespace Experiment
variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW
variable [Variation]

/-- All patches are sharp. -/
theorem sharp (E : Experiment W G)
    (w : W.Valid E.r A) (p : P.Valid i.axes) :
    E.Sharp A i P := by
  refine sharp_of_kernel w ?_ p
  intro nz j c z hz
  have k := Patch.term_valid hz.term
  let t := A.quad E.x + j.border.D.quad E.q
  rcases le_or_gt t 0 with le|pos
  · apply sharp_bottom k
    refine Eventually.of_forall (fun n => ?_)
    rw [E.kernel hz w, E.raw_eq k w, Patch.profile_eq, max_eq_right le, zero_mul]
  · let b := Real.sqrt t
    have hb : b ≠ 0 := (Real.sqrt_pos_of_pos pos).ne'
    obtain ⟨S⟩ := E.spectator nz (((E.stage j).border.C.mul_pin E.pin_q).smul b⁻¹) b
    exact S.sharp hz w hb (smul_inv_smul₀ hb _) (Real.sq_sqrt pos.le).symm

end Experiment
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
