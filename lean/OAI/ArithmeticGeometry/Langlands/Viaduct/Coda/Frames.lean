module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Cut
public import OAI.Probability.Langlands.GridSpectrum.GridProof
import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Rebuild

/-!
# Cutting via frames

`TurnCut` lets us read one transition as well as the two halves, and still
be unable to distinguish shared from split. In a deterministic representation,
this applies to each nonzero spectral mode. Each such test means we can also
read a cross-block Gram entry for this mode. Comparing averages weighted by
that Gram entry for every mode and using reconstruction, we can read a
cross-block bit instead.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

open _root_.MeasureTheory ProbabilityTheory Probability.Langlands.GridSpectrum Filter
open scoped Rep RealInnerProductSpace Analysis.Langlands.RealOrth

variable {r : Rep} (cut : TurnCut r.law) (a : Test)

@[expose] public def modeGram (r : Rep) (a : Test) (c : ℝ) (l k : ℕ) (s : Ω) : ℝ :=
  ⟪r.row (a.rowBlock 0 l) s, (eig r.Q c).starProjection (r.row (a.rowBlock 1 k) s)⟫

/-- Read cross-block mode Gram entries via a glance: see both blocks and
one turn. -/
public lemma gram_read {c : ℝ} (hc : c ≠ 0) :
    ∃ d : Turn r.law, ∀ l k, ∃ g : d.View → ℝ, Measurable g ∧
      ∀ᵐ s ∂r.P, g (d.glance (a.cross 0 1 (bitsOf r.b s))) = modeGram r a c l k s := by
  obtain ⟨t, e, he⟩ := r.snapshot_eig hc
  obtain ⟨O, mo, ho⟩ := t.cross
  refine ⟨⟨t.n, O, mo, t.cocycle mo ho⟩, fun l k => ?_⟩
  obtain ⟨u, mu, hu⟩ := t.within l
  obtain ⟨v, mv, hv⟩ := t.within k
  -- Cross-compare l (in the left frame) with k (in the right frame).
  refine ⟨fun p => ⟪(u p.1).val, (p.2.2 • v p.2.1).val⟫, by fun_prop, ?_⟩
  filter_upwards [ho a 0 1, hu a 0, hv a 1] with s h₁ h₂ h₃
  let square i := reindex (a.rowBlock i) (a.colBlock i) (bitsOf r.b s)
  change ⟪(u (square 0)).val, (O (a.cross 0 1 (bitsOf r.b s)) • v (square 1)).val⟫ =
    modeGram r a c l k s
  unfold square
  rw [h₁, h₂, h₃, mul_smul, inv_smul_smul]
  change ⟪t.U a 0 s (t.coord _).val, t.U a 0 s (t.coord _).val⟫ = _
  rw [LinearIsometryEquiv.inner_map_map, he, he, e.inner_map_map]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ..

include cut

lemma turn_law (d : Turn r.law) :
    IdentDistrib (d.observe a false ∘ bitsOf r.b)
      (d.observe a true ∘ bitsOf r.b) r.P r.P := by
  have mb := measurable_bitsOf r.mb
  have m (q) := ((d.measurable_observe a q).comp mb).aemeasurable (μ := r.P)
  refine ⟨m false, m true, ?_⟩
  rw [← Measure.map_map (d.measurable_observe ..) mb,
    ← Measure.map_map (d.measurable_observe ..) mb]
  exact cut d a

/-- Reading the two halves and a cross Gram entry gives the same law,
whether the extra rows are separate or shared. -/
lemma gram_law {c : ℝ} (hc : c ≠ 0) (l k : ℕ) :
    let view (q) (s) := (halves a q (bitsOf r.b s), modeGram r a c l k s)
    IdentDistrib (view false) (view true) r.P r.P := by
  intro view
  obtain ⟨d, hd⟩ := gram_read (r := r) a hc
  obtain ⟨g, mg, hg⟩ := hd l k
  let f (p : (Extra × Extra) × Orth d.n) :=
    (p.1, g ((fun i ↦ p.1.1 (some i)), (fun i ↦ p.1.2 (some i)), p.2))
  have mf : Measurable f := by unfold f; fun_prop
  have rel (q) : IdentDistrib (f ∘ d.observe a q ∘ bitsOf r.b) (view q) r.P r.P :=
    IdentDistrib.of_ae_eq
      (mf.comp ((d.measurable_observe ..).comp (measurable_bitsOf r.mb))).aemeasurable
      (hg.mono fun _ h => Prod.ext rfl h)
  -- This reads the mode Gram entry a.s. in either experiment; conclude by TurnCut.
  exact (rel false).symm.trans (((turn_law cut a d).comp mf).trans (rel true))

lemma cancel_edge (k b : ℕ) (f : Extra × Extra → ℝ) (mf : Measurable f)
    (bf : ∀ p, ‖f p‖ ≤ 1) :
    let d (z) := f (halves a false z) - f (halves a true z)
    (∫ z, d z * num (z (a.rowBlock 1 k) (a.colBlock 0 b)) ∂r.law) = 0 := by
  intro d
  apply reconstruct r d (by unfold d; fun_prop) (1 + 1)
    (fun z => (norm_sub_le ..).trans (add_le_add (bf _) (bf _))) (a.rowBlock 0)
  intro c hc l
  -- Instead of the edge we can test with the Gram entry times a left bit.
  let term (q) (s) := modeGram r a c l k s * (f (halves a q (bitsOf r.b s)) *
    num (bitsOf r.b s (a.rowBlock 0 l) (a.colBlock 0 b)))
  have h : IdentDistrib (term false) (term true) r.P r.P :=
    (gram_law cut a hc l k).comp
      (u := fun p : (Extra × Extra) × ℝ => p.2 * (f p.1 * num (p.1.1 (some l) b))) (by fun_prop)
  have hi : Integrable (term false) r.P := by
    refine Integrable.of_bound h.aemeasurable_fst.aestronglyMeasurable 1 (.of_forall fun s => ?_)
    dsimp only [term]
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (kernel_bound r _ _ _)).trans ((mul_le_of_le_one_left (norm_nonneg _) (bf _)).trans (Rep.num_bound _))
  simp only [d, sub_mul, mul_sub]
  exact (integral_sub hi (h.integrable_snd hi)).trans (sub_eq_zero.mpr h.integral_eq)

public theorem edge_cut : EdgeCut r.law := by
  intro a k b S hs
  have : IsProbabilityMeasure r.law :=
    (Measure.isProbabilityMeasure_map_iff (measurable_bitsOf r.mb).aemeasurable).mpr inferInstance
  let bit (z : Square Bool) := z (a.rowBlock 1 k) (a.colBlock 0 b)
  let A (q) := halves a q ⁻¹' S ∩ {z | bit z = true}
  have m (q) : MeasurableSet (A q) := ((measurable_halves ..) hs).inter
    (measurableSet_eq_fun (by unfold bit; fun_prop) measurable_const)
  have i (q) : Integrable ((A q).indicator (1 : Square Bool → ℝ)) r.law :=
    (integrable_const _).indicator (m q)
  change r.law.real (A false) = r.law.real (A true)
  rw [← integral_indicator_one (m false), ← integral_indicator_one (m true),
    ← sub_eq_zero, ← integral_sub (i false) (i true)]
  let f := S.indicator (1 : Extra × Extra → ℝ)
  have e (q z) : (A q).indicator (1 : Square Bool → ℝ) z = f (halves a q z) * num (bit z) := by
    by_cases hz : halves a q z ∈ S <;> cases h : bit z <;> simp [A, h, num, f, hz]
  simp_rw [e, ← sub_mul]
  exact cancel_edge cut a k b f (measurable_const.indicator hs)
    (fun p => (norm_indicator_le_norm_self _ p).trans (by simp))

end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
