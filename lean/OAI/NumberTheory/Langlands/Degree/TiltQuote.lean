module

public import OAI.NumberTheory.Langlands.LovaszMajorant
import OAI.NumberTheory.Langlands.Degree.LovaszUSC
import OAI.NumberTheory.Langlands.PairD1
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Quoting a bounded score by tilted HN

Instead of the exact quadratic correction (which may be infinite
without L² hypotheses on slopes), use a difference of pairings:
pair the score against the tilted HN and against the tilt.
This always majorizes the Lovász extension, and the bound tends
to equality when tilting further and further in the direction of
that score. Used to prove tensor height identities via HN tensor
identities (even just for finite-step tilts).

The convergence uses a bounded proximal argument. At tilt `G`
approximately `t • F`, with tilted HN `H`, let `Y` be `H/t` clipped
to the score range. The majorant agrees with Lovász on `Y`,
and going from `F` to `Y` increases the majorant by at least
`t * d₂(F,Y)²` up to the approximation error. Quantitative version:
given an upper bound on Lovász in a neighborhood of `F`
(in this score range) and globally on this range, we can get
this neighborhood bound, plus error, on the quote at sufficiently
large `t`. Then use upper semicontinuity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open MeasureTheory Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (D : Degree L) {F G : Score L} {M t : ℝ}

def tiltQuote (D : Degree L) (F G : Score L) : ℝ :=
  (D + G.degree).hn.pair F - G.pair F


private lemma lovasz_add_quote (hF : F.Bounded) (hG : G.L1) :
    D.lovasz F + ↑(G.pair F) = (D + G.degree).lovasz F := by
  rw [lovasz_add (D.admissible_of_bounded hF) (G.degree.admissible_of_bounded hF),
    Score.lovasz_degree hG (hG.pairable hF)]

lemma lovasz_le_tiltQuote (hF : F.Bounded) (hG : G.L1) :
    D.lovasz F ≤ ↑(D.tiltQuote F G) := by
  rw [tiltQuote, EReal.coe_sub, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)), D.lovasz_add_quote hF hG]
  exact lovasz_le_pair_of_bounded _ hF

lemma lovasz_eq_tiltQuote (hF : F.Bounded) (hG : G.L1)
    (ht : ∀ s, (D + G.degree).Tight (F.ge s)) :
    D.lovasz F = ↑(D.tiltQuote F G) := by
  apply le_antisymm (D.lovasz_le_tiltQuote hF hG)
  rw [tiltQuote, EReal.coe_sub, EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)), D.lovasz_add_quote hF hG]
  exact (lovasz_eq_pair _ ((D + G.degree).hn_l1.pairable hF) ht).ge


private lemma scalar (u v : ℝ) (hM : 0 ≤ M) (ht : 0 < t)
    (hv : v ∈ Set.Icc (-M) M) :
    let y := max (min (t⁻¹ * u) M) (-M)
    u * v - t * (y * v) ≤ u * y - t * (y * y) := by
  dsimp
  rcases le_total M (t⁻¹ * u) with hi | hi
  · rw [min_eq_right hi, max_eq_left (neg_le_self hM)]
    nlinarith only [(le_inv_mul_iff₀ ht).mp hi, hv.2]
  rw [min_eq_left hi]
  rcases le_total (t⁻¹ * u) (-M) with lo | lo
  · rw [max_eq_right lo]
    nlinarith only [(inv_mul_le_iff₀ ht).mp lo, hv.1]
  · rw [max_eq_left lo]
    simp [← mul_assoc, ht.ne']

private lemma prox (hM : 0 ≤ M) (ht : 0 < t) (hF : F.InRange (-M) M) :
    ∃ Y : Score L, Y.InRange (-M) M ∧ (∀ s, D.Tight (Y.ge s)) ∧
      D.hn.pair F - t * Y.pair F ≤ D.hn.pair Y - t * Y.pair Y := by
  let Y := D.hn.scale t⁻¹ ⊓ .constant M ⊔ .constant (-M)
  have hY : Y.InRange (-M) M :=
    ⟨le_sup_right, sup_le inf_le_right (Score.constant_mono (neg_le_self hM))⟩
  refine ⟨Y,hY,fun s => ?_, ?_⟩
  · simp only [Y, Score.ge_sup, Score.ge_inf, Score.ge_constant,
      Score.ge_scale _ (inv_pos.mpr ht)]
    split_ifs <;> simp [D.tight_bot, D.tight_top, (D.opt_hn_ge _).tight]
  have rh := D.hn.realizes_fst F
  have rf := D.hn.realizes_snd F
  have ry : (D.hn.pairGrid F).Realizes Y (fun p => max (min (t⁻¹ * p.1) M) (-M)) :=
    ((rh.scale (inv_nonneg.mpr ht.le)).inf (Grid.realizes_constant ..)).sup (Grid.realizes_constant ..)
  have hl := rh.integrable_mul_right rf D.hn_l1 hF.bounded
  have hr := rh.integrable_mul_right ry D.hn_l1 hY.bounded
  have kl := (ry.integrable_mul_right rf hY.l2.l1 hF.bounded).const_mul t
  have kr := (ry.integrable_mul_right ry hY.l2.l1 hY.bounded).const_mul t
  rw [rh.pair rf, ry.pair rf, rh.pair ry, ry.pair ry,
    ← integral_const_mul, ← integral_const_mul, ← integral_sub hl kl, ← integral_sub hr kr]
  refine integral_mono_ae (hl.sub kl) (hr.sub kr) ?_
  filter_upwards [(rf.inRange_iff ..).mp hF] with p hp
  exact scalar _ _ hM ht hp

lemma tiltQuote_gain (hM : 0 ≤ M) (ht : 0 < t) (hF : F.InRange (-M) M) (hG : G.L1) :
    ∃ Y : Score L, Y.InRange (-M) M ∧
      D.lovasz Y = ↑(D.tiltQuote Y G) ∧
      D.tiltQuote F G + t * Y.d2 F ^ 2 ≤
        D.tiltQuote Y G + 2 * M * G.d1 (F.scale t) := by
  obtain ⟨Y,hY,hy,h⟩ := (D + G.degree).prox hM ht hF
  refine ⟨Y,hY,D.lovasz_eq_tiltQuote hY.bounded hG hy,?_⟩
  have hf := hF.l2.l1.scale t
  have i := (abs_le.mp (Score.abs_pair_sub_le_d1 hG hf hM hF)).1
  have j := (abs_le.mp (Score.abs_pair_sub_le_d1 hG hf hM hY)).2
  rw [Score.scale_pair _ _ ht.le] at i j
  rw [Score.pair_comm F] at j
  rw [Score.d2_sq hY.l2 hF.l2]
  unfold tiltQuote
  linarith only [i,j,h]

lemma exists_lovasz_bound (hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ F : Score L, F.InRange (-M) M → D.lovasz F ≤ ↑C := by
  refine ⟨M * D.hn.d1 0, fun F hF =>
    (D.lovasz_le_pair_of_bounded hF.bounded).trans (EReal.coe_le_coe ?_)⟩
  simpa using (abs_le.mp (Score.abs_pair_sub_le_d1 D.hn_l1 (show (0 : Score L).L1 from (0 : Score2 L).l2.l1) hM hF)).2

lemma exists_lovasz_lt_ball (hF : F.InRange (-M) M) {s} (h : D.lovasz F < s) :
    ∃ δ > 0, ∀ Y : Score L, Y.InRange (-M) M → Y.d2 F < δ → D.lovasz Y < s := by
  let x : {Y : Score2 L // Y.InRange (-M) M} := ⟨⟨F, hF.l2⟩, hF⟩
  have e : ∀ᶠ y in 𝓝 x, D.lovasz y.1 < s :=
    eventually_lt_of_limsup_lt
      ((D.limsup_lovasz_le_of_inRange (fun y => y.2) x.2 continuous_subtype_val.continuousAt).trans_lt h)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp e
  exact ⟨δ,hδ, fun Y hY hd => @h ⟨⟨Y,hY.l2⟩,hY⟩ hd⟩


lemma tendsto_tiltQuote (hF : F.Bounded) {ι : Type*} {l : Filter ι}
    {G : ι → Score L} {t : ι → ℝ}
    (hG : ∀ i, (G i).L1) (ht : Tendsto t l atTop)
    (he : Tendsto (fun i => (G i).d1 (F.scale (t i))) l (𝓝 0)) :
    Tendsto (fun i => (D.tiltQuote F (G i) : EReal)) l (𝓝 (D.lovasz F)) := by
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun i =>
    h.trans_le (D.lovasz_le_tiltQuote hF (hG i)), ?_⟩
  obtain ⟨M,hM,hF⟩ := hF.exists_inRange
  intro b hb
  obtain ⟨s,hFs,hsb⟩ := EReal.exists_between_coe_real hb
  obtain ⟨a,hsa,hab⟩ := EReal.exists_between_coe_real hsb
  obtain ⟨C,hC⟩ := D.exists_lovasz_bound hM
  obtain ⟨δ,hδ,hl⟩ := D.exists_lovasz_lt_ball hF hFs
  have ha := he.const_mul (2 * M)
  rw [mul_zero] at ha
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop ((C-s) / δ^2)),
    ha.eventually (gt_mem_nhds (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hsa)))] with i ht hti he
  obtain ⟨Y,hY,hv,hi⟩ := D.tiltQuote_gain hM ht hF (hG i)
  suffices h : D.tiltQuote Y (G i) ≤ s + t i * Y.d2 F ^ 2 by
    refine (EReal.coe_le_coe ?_).trans_lt hab
    change 2 * M * _ < a - s at he
    linarith only [he,h,hi]
  rcases lt_or_ge (Y.d2 F) δ with hd | hd
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact EReal.coe_le_coe_iff.mp (hv.symm.trans_le (hl Y hY hd).le)
  · refine le_trans (EReal.coe_le_coe_iff.mp (hv.symm.trans_le (hC Y hY))) ?_
    rw [← sub_le_iff_le_add']
    exact ((div_le_iff₀ (by positivity : 0 < δ^2)).mp hti).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hd 2) ht.le)

end OAI.NumberTheory.Langlands.Degree
