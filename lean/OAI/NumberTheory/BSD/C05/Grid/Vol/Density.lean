module

public import OAI.NumberTheory.BSD.C05.Grid.Vol.Width
public import OAI.NumberTheory.BSD.C04.Herm.Norm
import OAI.NumberTheory.BSD.C04.Herm.Basic
import OAI.NumberTheory.BSD.C04.Herm.Block
import OAI.NumberTheory.BSD.C04.Herm.Pad
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.RankCircuits.SPD.Chord
public import OAI.NumberTheory.BSD.C04.Herm.Schur
import OAI.NumberTheory.BSD.C05.QEmb.Shear

/-!
# Density of diagonal widths transported through dual rational frames

Each PD pair of widths simultaneously diagonalizes, with the first diagonal
even normalizable to one. Apply simultaneous normal form to `A` and `B⁻¹`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Vol

open Matrix Filter Topology

variable {I J : Type}

section

variable [Fintype I] [DecidableEq I]

private def chart (z : Matrix I I ℝ) (v : I → ℝ) : DWidth (Ax I) :=
  DWidth.pair (Herm.push 1 z) ((Herm.diag v).push z⁻¹ᴴ)

open RankCircuits in
private lemma exists_chart {W : DWidth (Ax I)} (h : W.PD) :
    ∃ z v, IsUnit z ∧ (∀ i, 0 < v i) ∧ W = chart z v := by
  obtain ⟨g,b,hg,hb⟩ := SPD.exists_flat_zero (n := I)
    ⟨_,Herm.pd_iff.mp (h false)⟩ ⟨_,Herm.pd_iff.mp (h true).inv⟩
  have hf : W false = Herm.push 1 g.valᵀ := by
    apply Herm.mat_injective
    simpa [SPD.flat_zero, SPD.mat_pull, Herm.mat_push] using congrArg SPD.mat hg
  have ht : (W true)⁻¹ = (Herm.diag fun i => Real.exp (b i)).push g.valᵀ := by
    apply Herm.mat_injective
    simpa [SPD.flat, SPD.mat_pull, SPD.mat_diagE, Herm.mat_push] using congrArg SPD.mat hb
  refine ⟨g.valᵀ, fun i => (Real.exp (b i))⁻¹, ?_, fun i => inv_pos.mpr (Real.exp_pos _),
    dpair_ext hf ?_⟩
  · simpa only [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] using g.isUnit
  · rw [← (h true).inv_inv, ht, Herm.inv_push, Herm.inv_diag (fun i => Real.exp_ne_zero _)]
    rfl

private lemma chart_cont {z : Matrix I I ℝ} (hz : z.det ≠ 0) (v : I → ℝ) :
    ContinuousAt (fun p => chart p.1 p.2) (z,v) := by
  apply tendsto_pi_nhds.mpr
  intro b
  cases b
  · exact (Herm.continuous_push (A := fun _ => 1) continuous_const continuous_fst).continuousAt
  · have h : Continuous
        (fun p : Matrix I I ℝ × (I → ℝ) => (Herm.diag p.2).push p.1ᴴ) := by
      exact Herm.continuous_push (Herm.continuous_diag.comp continuous_snd)
        continuous_fst.matrix_conjTranspose
    have hinv : ContinuousAt Inv.inv z := continuousAt_matrix_inv z (by
      rw [show (@Ring.inverse ℝ _) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hz)
    have ht := (h.tendsto (z⁻¹,v)).comp
      ((hinv.tendsto.comp (continuous_fst.tendsto (z,v))).prodMk_nhds
        (continuous_snd.tendsto (z,v)))
    simp only [Function.comp_def] at ht
    exact ht

private lemma dual_real (e : QIso I I) :
    (e.M ℝ)⁻¹ᴴ = e.dual.M ℝ := by
  have h : (e.M ℝ)⁻¹ = e.symm.M ℝ := Matrix.inv_eq_left_inv (by
    rw [← QEmb.M_comp, ← QIso.comp_toQEmb, QIso.symm_comp, QIso.id_toQEmb, QEmb.M_id])
  ext i j
  simp [h, QEmb.M_apply, QIso.mat_dual]

private lemma chart_rat (e : QIso I I) (v : I → ℚ) :
    chart (e.M ℝ) (fun i => v i) = (diag v).lift (pair e).toEmb := by
  rw [chart, dual_real]
  exact dpair_ext rfl rfl

private lemma iso_rat (q : Matrix I I ℚ) (hq : (q.map (Rat.castHom ℝ)).det ≠ 0) :
    ∃ e : QIso I I, e.M ℝ = q.map (Rat.castHom ℝ) := by
  change ((Rat.castHom ℝ).mapMatrix q).det ≠ 0 at hq
  rw [← RingHom.map_det] at hq
  have h : q.det ≠ 0 := fun h => hq (by rw [h, _root_.map_zero])
  exact ⟨⟨⟨q,QEmb.indep_of_left (Matrix.nonsing_inv_mul q h.isUnit)⟩,⟨.refl _⟩⟩,rfl⟩

end

lemma dense_cast : DenseRange (fun f : I → ℚ => fun i => (f i : ℝ)) :=
  DenseRange.piMap (f := fun _ => (Rat.cast : ℚ → ℝ)) fun _ => Rat.denseRange_cast

lemma dense_matrix : DenseRange (fun q : Matrix I J ℚ => q.map (Rat.castHom ℝ)) :=
  DenseRange.piMap (ι := I) (f := fun _ (f : J → ℚ) j => (f j : ℝ)) (fun _ => dense_cast)

lemma approx_frame [Finite I] {W : DWidth (Ax I)} (h : W.PD)
    {P : DWidth (Ax I) → Prop} (hP : ∀ᶠ U in 𝓝 W, P U) :
    ∃ (e : QIso I I) (v : I → ℚ), (∀ i, 0 < v i) ∧ P ((diag v).lift (pair e).toEmb) := by
  classical
  cases nonempty_fintype I
  obtain ⟨z,v,hz,hv,rfl⟩ := exists_chart h
  have hn : z.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det z).mp hz).ne_zero
  have h1 : ∀ᶠ p in 𝓝 (z,v), p.1.det ≠ 0 :=
    continuous_fst.matrix_det.continuousAt.eventually_ne hn
  have h2 : ∀ᶠ p in 𝓝 (z,v), ∀ i, 0 < p.2 i :=
    eventually_all.mpr fun i => ((continuous_apply i).comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds (hv i))
  have h3 := (chart_cont hn v).eventually hP
  have hf := mem_closure_iff_frequently.mp (dense_matrix.prodMap dense_cast (z,v))
  obtain ⟨_,⟨⟨q,w⟩,rfl⟩,hq,hw,H⟩ := (hf.and_eventually (h1.and (h2.and h3))).exists
  obtain ⟨e,he⟩ := iso_rat q hq
  exact ⟨e,w,fun i => Rat.cast_pos (K := ℝ) |>.mp (hw i), by rw [← chart_rat, he]; exact H⟩

/-!
## Model determinant and rational frame formula
-/

def model [Finite I] (κ : ℝ) (W : DWidth (Ax I)) : ℝ :=
  (W true).delta * (W false - κ • (W true)⁻¹).delta

private lemma inv_lift_dual [Finite I] (e : QIso I I) (A : Herm I ℝ) :
    (A.lift e.dual.toQEmb)⁻¹ = A⁻¹.lift e.toQEmb := by
  classical
  cases nonempty_fintype I
  rw [Herm.lift_eq_push, Herm.inv_push, dual_real, QIso.dual_dual, Herm.lift_eq_push]

lemma model_lift [Finite I] (κ : ℝ) (e : QIso I I) (W : DWidth (Ax I)) :
    model κ (W.lift (pair e).toEmb) = model κ W := by
  simp only [model, DWidth.lift_apply, DIso.toEmb, pair_false, pair_true, inv_lift_dual]
  rw [← Herm.lift_smul, ← Herm.lift_sub, Herm.delta_lift, Herm.delta_lift,
    mul_mul_mul_comm, ← Rat.cast_mul, mul_comm e.dual.scale, QIso.scale_mul_dual,
    Rat.cast_one, one_mul]

private lemma delta_diag [Fintype I] (d : I → ℝ) :
    (Herm.diag d).delta = ∏ i, max (d i) 0 := by
  by_cases h : ∀ i, 0 < d i
  · rw [(Herm.pd_diag_iff.mpr h).delta, Herm.det_diag]
    exact Finset.prod_congr rfl fun i _ => (max_eq_left (h i).le).symm
  rw [Herm.delta_of_not (mt Herm.pd_diag_iff.mp h)]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right hi)).symm

lemma model_diag [Fintype I] (κ : ℝ) {v : I → ℚ} (h : ∀ i, 0 < v i) :
    model κ (diag v) = ∏ i, max ((v i : ℝ) - κ) 0 := by
  have hr (i) : (0 : ℝ) < v i := Rat.cast_pos.mpr (h i)
  rw [model, ((pd_diag.mpr h) true).delta, diag_false, diag_true, Herm.det_diag,
    Herm.inv_diag (fun i => (hr i).ne'), ← Herm.diag_smul, ← Herm.diag_one,
    ← Herm.diag_sub, delta_diag, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ (hr i).le, mul_zero, mul_sub, mul_one,
    mul_left_comm _ κ, mul_inv_cancel₀ (hr i).ne', mul_one]

private lemma straddle [Finite I] (op : IsOpen {W : DWidth (Ax I) | W.PD})
    {W : DWidth (Ax I)} (h : W.PD) {s} (hs : s ∈ 𝓝 W) :
    (∃ V ∈ s, V ≤ W ∧ ∃ (e : QIso I I) (v : I → ℚ),
      (∀ i, 0 < v i) ∧ V = (diag v).lift (pair e).toEmb) ∧
    (∃ V ∈ s, W ≤ V ∧ ∃ (e : QIso I I) (v : I → ℚ),
      (∀ i, 0 < v i) ∧ V = (diag v).lift (pair e).toEmb) := by
  obtain ⟨t,ht,ot,hwt⟩ := mem_nhds_iff.mp (inter_mem hs (op.mem_nhds h))
  have hl : Tendsto (fun r : ℝ => W - r • 1) (𝓝[>] 0) (𝓝 W) := by
      simpa using (show Continuous (fun r : ℝ => W - r • 1) by fun_prop).continuousWithinAt
        (s := Set.Ioi 0) (x := 0) |>.tendsto
  have hu : Tendsto (fun r : ℝ => W + r • 1) (𝓝[>] 0) (𝓝 W) := by
      simpa using (show Continuous (fun r : ℝ => W + r • 1) by fun_prop).continuousWithinAt
        (s := Set.Ioi 0) (x := 0) |>.tendsto
  obtain ⟨r,(hr : 0 < r),hl',hu'⟩ := (eventually_mem_nhdsWithin.and
    ((hl.eventually_mem (ot.mem_nhds hwt)).and (hu.eventually_mem (ot.mem_nhds hwt)))).exists
  have hp : DWidth.PD (r • (1 : DWidth (Ax I))) := fun _ => Herm.pd_one.smul hr
  constructor
  · have ho : IsOpen {V | DWidth.PD (W - V)} := op.preimage (by fun_prop)
    have hn : ∀ᶠ V in 𝓝 (W - r • 1), V ∈ t ∧ DWidth.PD (W - V) :=
      (ot.inter ho).mem_nhds ⟨hl', show DWidth.PD _ from by simpa⟩
    obtain ⟨e,v,hv,ht',hp'⟩ := approx_frame (ht hl').2 hn
    exact ⟨_,(ht ht').1,sub_nonneg.mp hp'.nonneg,e,v,hv,rfl⟩
  · have ho : IsOpen {V | DWidth.PD (V - W)} := op.preimage (by fun_prop)
    have hn : ∀ᶠ V in 𝓝 (W + r • 1), V ∈ t ∧ DWidth.PD (V - W) :=
      (ot.inter ho).mem_nhds ⟨hu', show DWidth.PD _ from by simpa⟩
    obtain ⟨e,v,hv,ht',hp'⟩ := approx_frame (ht hu').2 hn
    exact ⟨_,(ht ht').1,sub_nonneg.mp hp'.nonneg,e,v,hv,rfl⟩

lemma squeeze_frames [Finite I] (op : IsOpen {W : DWidth (Ax I) | W.PD})
    {α : Type*} {l : Filter α} {f : α → DWidth (Ax I) → ℝ} {g : DWidth (Ax I) → ℝ}
    (mono : ∀ n, ∀ {U V : DWidth (Ax I)}, U.PD → U ≤ V → f n U ≤ f n V)
    (lim : ∀ (e : QIso I I) (v : I → ℚ), (∀ i, 0 < v i) →
      Tendsto (fun n => f n ((diag v).lift (pair e).toEmb)) l
        (𝓝 (g ((diag v).lift (pair e).toEmb))))
    {W} (h : DWidth.PD W) (hg : ContinuousAt g W) :
    Tendsto (fun n => f n W) l (𝓝 (g W)) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨_,hgt,hv,e,v,hp,rfl⟩ := (straddle op h (hg (lt_mem_nhds hx))).1
    filter_upwards [(lim e v hp).eventually (lt_mem_nhds hgt)] with n hn
    exact lt_of_lt_of_le hn (mono n ((pd_diag.mpr hp).lift _) hv)
  · intro x hx
    obtain ⟨_,hgt,hv,e,v,hp,rfl⟩ := (straddle op h (hg (gt_mem_nhds hx))).2
    filter_upwards [(lim e v hp).eventually (gt_mem_nhds hgt)] with n hn
    exact lt_of_le_of_lt (mono n h hv) hn

/-!
## Adding pure axes and taking Schur complements

If the full function has the old value on block widths, it necessarily uses
Schur complement on arbitrary widths. Here we need visibility at rational
splittings of these axes, as long as the old columns have not changed.
We use it at the standard splitting and at upper shears.
-/

abbrev Extra (J : Type) := DPair J Empty
abbrev Big (I J : Type) := DPair (I ⊕ J) I

variable [Finite I] [Finite J]

def stdPlus (I J : Type) [Finite I] [Finite J] : DSplit (Ax I) (Extra J) (Big I J) :=
  dpair (.id _) (.reindex (.sumEmpty ..))

private def shear (T : Matrix I J ℚ) :
    DSplit (Ax I) (Extra J) (DSum (Ax I) (Extra J)) :=
  dpair (.upper T) (.id _)

private lemma shear_stab (T : Matrix I J ℚ) : Stabilizes (shear T) false := by
  intro j; cases j
  · exact .inr ⟨QIso.upper_left _,rfl⟩
  · left
    simp [shear, QIso.id_toQEmb, QEmb.left]

private def plus (T : Matrix I J ℚ) := (stdPlus I J).comp (shear T)

private lemma plus_false (T : Matrix I J ℚ) : plus T false = .upper T :=
  QIso.id_comp _

private lemma plus_true (T : Matrix I J ℚ) : plus T true = stdPlus I J true :=
  QIso.comp_id _

private lemma plus_left (T : Matrix I J ℚ) : (plus T).left = (stdPlus I J).left := by
  apply dpair_ext
  · simp [plus_false, stdPlus, QIso.upper_left, QIso.id_toQEmb]
    exact (QEmb.id_comp _).symm
  · simp [plus_true]

private lemma plus_first [DecidableEq I] [DecidableEq J] (T : Matrix I J ℚ)
    (U : DWidth (Ax I)) (V : DWidth (Extra J)) :
    (plus T).joinWidth U V false =
      ((U false).block (V false)).push (fromBlocks 1 (T.map (Rat.castHom ℝ)) 0 1) := by
  rw [DIso.joinWidth_apply, plus_false, QIso.join_eq, Herm.lift_eq_push]
  congr 1
  ext (_|_) (_|_) <;>
    simp [QEmb.M_apply, QIso.mat_upper, Matrix.one_apply, apply_ite]

private lemma plus_second (T : Matrix I J ℚ) (U : DWidth (Ax I)) (V : DWidth (Extra J)) :
    (plus T).joinWidth U V true = U true := by
  rw [DIso.joinWidth_apply, plus_true]
  simp only [stdPlus, dpair_true, QIso.join_eq, Herm.lift_reindex]
  rfl

omit [Finite I] in
def schur (W : DWidth (Big I J)) : DWidth (Ax I) :=
  DWidth.pair (W false).schurR (W true)

lemma schur_pd {W : DWidth (Big I J)} (h : W.PD) : (schur W).PD :=
  DWidth.pd_iff.mpr ⟨(h false).schurR,h true⟩

lemma pad_schur {F : DWidth (Big I J) → ℝ}
    (vis : ∀ t : DSplit (Ax I) (Extra J) (Big I J),
      t.left = (stdPlus I J).left → ∃ f, Visible F t f)
    {W} (h : DWidth.PD W) (hc : ContinuousAt F W)
    {V : DWidth (Extra J)} (hv : V.PD) :
    F W = F ((stdPlus I J).joinWidth (schur W) V) := by
  classical
  cases nonempty_fintype I
  cases nonempty_fintype J
  let U := schur W
  let Z : DWidth (Extra J) := DWidth.pair ((W false).res Sum.inr) 1
  have hu : U.PD := schur_pd h
  have hr := (h false).res Sum.inr_injective
  have hz : Z.PD := DWidth.pd_iff.mpr ⟨hr,Herm.pd_one⟩
  let m (z : Matrix I J ℝ) : DWidth (Big I J) :=
    DWidth.pair (((U false).block (Z false)).push (fromBlocks 1 z 0 1)) (U true)
  let z : Matrix I J ℝ := (W false).off * (Z false)⁻¹.mat
  have hm : m z = W := dpair_ext (Herm.push_shearR hr.isUnit_det) rfl
  have cm : Continuous m := by
    apply continuous_pi
    intro b; cases b
    · exact Herm.continuous_push continuous_const (by fun_prop)
    · exact continuous_const
  have mt := cm.tendsto z
  rw [hm] at mt
  have ht := hc.tendsto.comp mt
  obtain ⟨f,hf⟩ := vis _ rfl
  rw [hf.pure hu hv]
  by_contra ne
  obtain ⟨_,⟨q,rfl⟩,neq⟩ := ((mem_closure_iff_frequently.mp (dense_matrix z)).and_eventually
    (ht.eventually (eventually_ne_nhds ne))).exists
  apply neq
  have mq : m (q.map (Rat.castHom ℝ)) = (plus q).joinWidth U Z :=
    dpair_ext (plus_first q U Z).symm (plus_second q U Z).symm
  change F (m (q.map (Rat.castHom ℝ))) = _
  rw [mq]
  obtain ⟨g,hg⟩ := vis _ (plus_left q)
  rw [hg.pure hu hz, hg.shear hf rfl (shear_stab q) hu]

def padded (e : I ↪ J) (κ : ℝ) (W : DWidth (DPair J I)) : ℝ :=
  (W true).delta * (W false - κ • (W true)⁻¹.pad e).delta

lemma padded_refl (κ : ℝ) (W : DWidth (Ax I)) :
    padded (.refl I) κ W = model κ W := by
  rw [padded, model, Herm.pad_refl]

lemma padded_of_not (e : I ↪ J) {κ : ℝ} (hk : 0 < κ) {W} (h : ¬ DWidth.PD W) :
    padded e κ W = 0 := by
  by_contra hn
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
  rw [Herm.delta_ne_zero_iff] at h1 h2
  apply h
  refine DWidth.pd_iff.mpr ⟨h2.mono (sub_le_self _ ?_),h1⟩
  rw [← Herm.pad_smul, ← Herm.lift_pad, Herm.lift_eq_push]
  exact Herm.push_nonneg (h1.inv.smul hk).nonneg _

lemma padded_inl (κ : ℝ) (W : DWidth (Big I J)) :
    padded .inl κ W = model κ (schur W) * ((W false).res Sum.inr).delta := by
  rw [padded, sub_eq_add_neg, ← Herm.pad_smul, ← Herm.pad_neg, Herm.pad_inl,
    Herm.delta_schurR (_ + _), Herm.schurR_add_block,
    Herm.res_add, Herm.res_inr_block, add_zero, ← mul_assoc, ← sub_eq_add_neg]
  rfl

lemma schur_delta (W : DWidth (Big I J)) :
    W.delta = (schur W).delta * ((W false).res Sum.inr).delta := by
  rw [DWidth.delta, Herm.delta_schurR, mul_right_comm]
  rfl

end OAI.NumberTheory.BSD.C05.Vol
