module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.GlowFlash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Seam
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Degree.OptCharges

/-!
# The master estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open _root_.MeasureTheory Filter
open TimeGroup ArithmeticIntersections FundamentalCurve ED
open scoped NNReal InnerProductSpace _root_.Topology Ac

lemma charge_eq {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] [Fintype d]
    {χ : Chime K d} {H : HilbRep (TimeGroup K)}
    {v} (hi : χ.Implements H v)
    (f : Profile K) (r s : d → ℂ) :
    χ.charge f r s = f.moment * ‖v r‖ ^ 2 + f.mass * ‖v s‖ ^ 2 +
      2 * (⟪f.mean H (v r), v s⟫_ℂ).re := by
  let L := Complex.reCLM.comp ((innerSL ℂ (v s)).restrictScalars ℝ)
  have h (x : H) : L x = (⟪x,v s⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) (v s) x
  have im : Integrable (fun z => Real.exp z.1.toAdd * f z) (kappa K) := by
    simpa only [scale,smul_eq_mul,mul_comm] using f.integrable_smul_continuous continuous_scale
  have ia := f.mean_integrable H (v r)
  rw [Chime.charge,Profile.moment,Profile.mass, ← h,Profile.mean_apply,
    ← L.integral_comp_comm ia, ← integral_const_mul,
    ← integral_mul_const, ← integral_mul_const,
    ← integral_add (im.mul_const _) (f.integrable.mul_const _),
    ← integral_add (by exact (im.mul_const _).add (f.integrable.mul_const _))
      ((L.integrable_comp ia).const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_smul,h,hi.cross_inv_v,hi.wt_v,hi.wt_v,Chime.pair,
    Profile.signal_apply,Real.exp_half,smul_eq_mul]
  unfold scale
  ring

namespace Glow

variable [Division] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]
  {d : Type} [Fintype d] {q : LieQuotient T.K} {w : ℝ} {χ : Chime T.K d}
  {g : Glow q χ w} {R : Rates T.K} {f : Profile T.K}

omit [T.Valid] in
lemma charge_drop (g : Glow q χ w) (hf : OnLevel q f) (r s) :
    (χ.push q).charge (drop q f) r s = χ.charge f r s := by
  have m := kappa_preserving q.proj q.proj_surjective
  have hm : Measurable (fun z => (drop q f) z * (χ.push q).pair r s z) :=
    (drop q f).measurable.mul (g.impl.sound.continuous_pair r s).measurable
  rw [Chime.charge, Chime.charge, ← m.map_eq,
    integral_map m.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [hf.drop_apply,g.lesser.push_pair]

omit [T.Valid] in
lemma toll_le (g : Glow q χ w) (hf : OnLevel q f) {f' : Profile q.G}
    (h : f' ≤ drop q f) (r s) :
    toll f' (T.motion q) B.heightScalar true (g.v r) (g.v s) ≤ χ.charge f r s := by
  rw [← g.charge_drop hf]
  calc
    _ = (χ.push q).charge f' r s := (charge_eq g.impl f' r s).symm
    _ ≤ _ :=
      integral_mono (g.impl.sound.integrable_charge ..) (g.impl.sound.integrable_charge ..)
        (fun z => mul_le_mul_of_nonneg_right (h z) (g.impl.sound.pair_nonneg ..))

variable [SetupPricesAPI] [PennantAPI]

omit [SecondCountableTopology T.K] in
/-- Evaluation on any inscribed pair of slots kills the seam. -/
lemma J_le_eval {a b : Profile q.G} (ha : g.l.SlotOK 0 a) (hb : g.l.SlotOK 0 b)
    (hr : (drop q f).Rect a b) (i j : g.Step) :
    (g.deck i).J (g.deck j) f ≤
      (B.R.gen.map (g.D.eval w a i) ⊗ₐ B.R.gen.map (g.D.eval w b j)).ker := by
  refine ((g.deck i).J_le (g.deck j) hr).trans ?_
  have x : (B.R.gen.map (g.D.eval w a i)).ker = (g.deck i).label.kernel (g.deck i).w a :=
    slot_ker (g.trip.setup i) (g.trip.ok i ha) i.pos.le
  have y : (B.R.gen.map (g.D.eval w b j)).ker = (g.deck j).label.kernel (g.deck j).w b :=
    slot_ker (g.trip.setup j) (g.trip.ok j hb) j.pos.le
  rw [← x,← y]
  change Sb.boxPlus (B.R.gen.map (g.D.eval w a i)).ker (B.R.gen.map (g.D.eval w b j)).ker ≤
    (B.R.gen.map (g.D.eval w a i) ⊗ₐ B.R.gen.map (g.D.eval w b j)).ker
  rw [Sb.boxPlus]
  conv_rhs => rw [← Mor.pull_bot]
  rw [← Mor.push_le_iff, Mor.push_sup, ← Sb.tensor_top, ← Sb.top_tensor,
    Sb.push_tensor, Sb.push_tensor, Mor.push_ker, Mor.push_ker,
    Sb.bot_tensor,Sb.tensor_bot,sup_idem]

variable [MasterAPI]

omit [Division] [SetupPricesAPI] [PennantAPI] in
private lemma capacity (X Y : Deck q) (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)
    (hf : GentleAt q f) :
    Tendsto (fun t => X.source.degree.capacity (X.ker (erode f t)) Y.w)
      (𝓝[>] 0) (𝓝 (rk (X.J Y f))) := by
  rw [X.J_rk Y hx hy hf.onLevel hf.continuous]
  have h t := X.ker_anti hx (gentle_erode hf t).onLevel hf.onLevel (erode_le f t)
  refine X.source.degree.tendsto_capacity ?_ tendsto_const_nhds (.of_forall h)
  rw [tendsto_iff_dist_tendsto_zero]
  have m := ((mass_erode f).const_sub X.w).max (tendsto_const_nhds (x := (0:ℝ)))
  have l := m.sub (tendsto_const_nhds (x := max (X.w - f.mass) 0))
  rw [sub_self] at l
  refine l.congr fun t => ?_
  rw [dist_comm,dist_eq_rdist,rdist_of_le (h t),
    X.ker_rk hx (gentle_erode hf t).onLevel, X.ker_rk hx hf.onLevel]

open ED.Torsion

variable [Stabilizers T.K] [HasContact T.K] [R.Valid] [HaveEdgeGeometry]
  [TorsionData] [TorsionLaws] [Division.Laws] [PencilExtension.{0}]
  [ParadeAPI] [FocusSlopeAPI] [HaveTapeSource] [Arith.DeviationAPI]

lemma charge (h : g.Prices R) (hf : GentleAt q f) (hn : Narrow f)
    {i j i' j' : g.Step} (hb : f.mass < (g.deck i).w)
    {r s} (hi : i'.val - i.val = quad r) (hj : j'.val - j.val = quad s)
    {K : Type} [Finite K] {p : K → P → K0}
    (hu : ∀ k, p k ∈ unary 2) (hs : ∀ k, Pattern.col k ∈ Set.range p) :
    rate (g.pair.mix r s p p (i,j) (i',j')) ⊤ ((g.deck i').J (g.deck j') f) ≤
      R.area f (g.deck i).w (g.deck j).w + 2 * χ.charge f (cx r) (cx s) := by
  have hx := (g.deck_pos i').le
  have hy := (g.deck_pos j').le
  rcases f.mass_nonneg.eq_or_lt with hm|hm
  · have : f = 0 := Profile.coe_injective
      ((hf.continuous.ae_eq_iff_eq (kappa _) continuous_const).mp (f.mass_eq_zero_iff.mp hm.symm))
    subst f
    rw [Deck.J_zero _ _ hx hy]
    simp [rate,gap,Rates.area,R.energy_zero,Chime.charge]
  have hz := Deck.J_clear _ _ hx hy hf.onLevel hf.continuous
  obtain ⟨ι,l,_,F,hk⟩ := h.flash
  have lim := ((tendsto_const_nhds (x := rk ((g.deck i').J (g.deck j') f))).sub
    (capacity _ _ hx hy hf)).const_mul (Nat.card K : ℝ)
  rw [sub_self,mul_zero] at lim
  conv_lhs => rw [← add_zero (rate _ _ _)]
  refine le_of_tendsto_of_tendsto (lim.const_add _) ((area_erode R hf _ _).add_const _) ?_
  filter_upwards [self_mem_nhdsWithin,(mass_erode f).eventually (lt_mem_nhds hm)]
    with t ht hp
  have hg := gentle_erode hf t
  have ho := h.ok hg (narrow_of_le hn (erode_le f t))
  have mp : 0 < (drop q (erode f t)).mass := hg.onLevel.mass_drop.symm ▸ hp
  have mb : (drop q (erode f t)).mass < i.width := by
    rw [hg.onLevel.mass_drop]
    exact (Profile.mass_le_mass (erode_le f t)).trans_lt hb
  refine (g.trip.charge (p := (i,j)) (q := (i',j')) g.real g.duet_ok hi hj ho mp mb hk hz
    ?_ hu hs).trans ?_
  · obtain ⟨_,hv,_,hc,hr⟩ := erode_rect (hf.onLevel.continuous_drop.mpr hf.continuous) ht
    filter_upwards [hk.ok,hk.support hv,hk.le hc] with k hb hs he
    refine J_le_eval ho hb ?_ _ _
    rw [drop_erode hf]
    exact hr _ hs he
  · have le : drop q (erode f t) ≤ drop q f := by rw [drop_erode hf]; exact erode_le (drop q f) t
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (g.toll_le hf.onLevel le _ _) (by norm_num))
    rw [hg.onLevel.mass_drop,hg.onLevel.moment_drop,h.slot hg]
    change _ = R.area _ (i,j).1.width (i,j).2.width
    unfold Rates.area
    ring

end Glow

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
