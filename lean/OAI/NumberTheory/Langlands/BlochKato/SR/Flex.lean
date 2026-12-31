module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Bend
public import OAI.NumberTheory.Langlands.BlochKato.SR.Quotes
import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum.Silence
import OAI.Analysis.Langlands.Age.Motion

/-!
# DC control, both sides

Paper 9 SR §41. To recover the other sign for a tile f,
we could dominate with a positive scalar-null thickness.
However we'd prefer compact tiles. So we exploit the approximate
annihilation of translates of scalar tiles, via its dual consequence
`Silence.discount`: we can make the one-sided estimate on translates
of a large scalar tile, then on a central window of translation
parameters subtract f from that tile. We thus have a better
estimate on the central window, with discount given by the
opposite-side defect for f. So the latter is bounded too.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {D : Deck} {L : Layer R D} {w : D.X → R.M.Space}

structure Flex (R : Spectrum ι) (f : Age R.G) (K : ℝ) : Prop where
  nn : 0 ≤ K
  norm : ‖R.M.vec f‖ ≤ K
  bend {D : Deck} {L : Layer R D} {w : D.X → R.M.Space}
    (h : L.Responds w) (c : Arc D) (x : ℝ) :
    |⟪R.M.vec (f.slide x), c.defect w⟫| ≤ K * c.bend (vol x) (vol x)⁻¹

lemma Arc.bend0 (c : Arc D) (x) : 0 ≤ c.bend (vol x) (vol x)⁻¹ :=
  c.bend_nonneg (vol_pos x).le (inv_pos.mpr (vol_pos x)).le

variable {f g : Age R.G}

private lemma bend_add (c : Arc D) (x t : ℝ) :
    c.bend (vol (x+t)) (vol (x+t))⁻¹ ≤
      vol |t| * c.bend (vol x) (vol x)⁻¹ := by
  rw [vol_add, mul_inv, Arc.bend, Arc.bend, mul_add]
  have hv := vol_pos x
  have ht := vol_mono (le_abs_self t)
  have hn := vol_mono (neg_le_abs t)
  rw [vol_neg] at hn
  rw [← mul_assoc (vol |t|), ← mul_assoc (vol |t|)]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ c.gain_h)
    (mul_le_mul_of_nonneg_right ?_ c.gain_v)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ht hv.le
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hn (inv_pos.mpr hv).le

private lemma cost_add (h : L.Responds w) (c : Arc D)
    {C : ℝ} (Q : Quote R g 1 1 C) (x t : ℝ) :
    ⟪R.M.vec (g.slide (x+t)), c.defect w⟫ ≤
      5 * C * c.bend (vol x) (vol x)⁻¹ * Real.exp (1/2 * |t|) := by
  have := Q.nn
  apply ((Q.slide _).one_side h c).trans
  apply (mul_le_mul_of_nonneg_left (bend_add ..) (by positivity)).trans
  rw [show Real.exp (1/2 * |t|) = vol |t| by unfold vol; rw [one_div_mul_eq_div]]
  exact le_of_eq (by ring)

private lemma other (h : L.Responds w) (c : Arc D) {K C A : ℝ}
    (S : R.Silence (1/2) K) (hA : 2 * K ≤ Real.exp (1/2 * A)) (hs : g.Scalar)
    (Q : Quote R g 1 1 C)
    (Q' : ∀ t, |t| ≤ A → Quote R (g - f.slide t) 1 1 C) (x : ℝ) :
    -⟪R.M.vec (f.slide x), c.defect w⟫ ≤
      2 * K * (5 * C * c.bend (vol x) (vol x)⁻¹) := by
  have := Q.nn
  refine S.discount (by norm_num) (slide_scalar hs x) (c.defect w)
    (mul_nonneg (by positivity) (c.bend0 x)) hA ?_ ?_
  · intro t ht
    rw [slide_add]
    have := cost_add h c (Q' (-t) (by simpa)) x t
    have e : (g - f.slide (-t)).slide (x+t) = g.slide (x+t) - f.slide x := by
      calc
        _ = g.slide (x+t) - (f.slide (-t)).slide (x+t) := Age.left_sub ..
        _ = _ := by rw [slide_add, show -t + (x+t) = x by ring]
    rwa [e, map_sub, inner_sub_left, sub_eq_add_neg] at this
  · intro t _
    rw [slide_add]
    exact cost_add h c Q x t

theorem Spectrum.Tile.flex (hf : R.Tile f) : ∃ K, Flex R f K := by
  obtain ⟨K, S⟩ := R.silence (c := 1/2) (by norm_num)
  let A := 4 * K
  have hA : 2 * K ≤ Real.exp (1/2 * A) :=
    le_trans (by unfold A; linarith) (Real.add_one_le_exp _)
  obtain ⟨g, hg, hs, hm⟩ := hf.majorant A
  obtain ⟨C, Q, Q'⟩ := hg.quote_sub hf
  obtain ⟨D, F⟩ := hf.quote
  refine ⟨max ‖R.M.vec f‖ (max (5*D) (2*K*(5*C))), ?_, le_max_left .., ?_⟩
  · exact (norm_nonneg _).trans (le_max_left ..)
  · intro D' L w h c x
    rw [abs_le', max_mul_of_nonneg _ _ (c.bend0 x),
      max_mul_of_nonneg _ _ (c.bend0 x)]
    constructor
    · exact le_max_of_le_right (le_max_of_le_left ((F.slide x).one_side h c))
    · rw [mul_assoc (2*K)]
      exact le_max_of_le_right (le_max_of_le_right
        (other h c S hA hs Q (fun t ht => Q' t (hm t ht)) x))

end OAI.NumberTheory.Langlands.BlochKato.SR
