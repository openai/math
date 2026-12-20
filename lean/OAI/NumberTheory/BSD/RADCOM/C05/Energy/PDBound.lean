module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Cross

/-!
# Growth from one PD test

For systems satisfying the EI inequality (not presumed finite),
a single energy bound at a positive definite test gives quantitative growth.
Only the pure, uncharged case is used.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy

variable {L : Type*} [RankLat L]

lemma EBase.eBound_of_energy {d : Deg L ℝ} (h : d.EBase) {b : ℝ}
    (hb : d.energy ≤ (b : EReal)) :
    d.EBound √(2*b) := by
  have hf : d.EFin := ⟨h, small_of_le hb⟩
  rw [← hf.coe_s, EReal.coe_le_coe_iff] at hb
  exact hf.bound.mono (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb (by norm_num)))

variable {B : Blocks} {v : Dims B} {d : Deg L (Form v)} {e : Euler v}
  {X Y : Form v} {δ b : ℝ}

lemma le_of_normalized_probes (hδ : 0 < δ)
    (h : ∀ p : Probe v, ‖p.sq‖ = δ → p.sq.dot X ≤ p.sq.dot Y) :
    X ≤ Y := by
  refine Form.le_iff_probe.mpr fun p => ?_
  by_cases hp : p.sq = 0
  · simp [hp]
  have hn : 0 < ‖p.sq‖ := norm_pos_iff.mpr hp
  have ht := div_pos hδ hn
  have hs := h (√(δ / ‖p.sq‖) • p)
  rw [Probe.sq_smul, Real.sq_sqrt ht.le, norm_smul,
    Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hn.ne',
    map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at hs
  exact le_of_mul_le_mul_left (hs rfl) ht

lemma EBase.eBound_of_probe_energy (h : d.EBase) (hδ : 0 < δ)
    (hb : ∀ p : Probe v, ‖p.sq‖ = δ → (d.test p.sq).energy ≤ (b : EReal)) :
    d.EBound (√(2*b)/δ) := by
  have hnon : 0 ≤ √(2*b)/δ := by positivity
  refine ⟨h, hnon, fun x hx => le_of_normalized_probes hδ (fun p hp => ?_)⟩
  rw [← (h.adm hx).fd_test, map_smul, smul_eq_mul]
  have ht := (h.test p.sq_nonneg).eBound_of_energy (hb p hp)
  refine (ht.bound _ hx).trans ?_
  rw [smul_eq_mul, mul_one, mul_right_comm _ (size x) (p.sq.dot 1)]
  apply mul_le_mul_of_nonneg_right _ (size_nonneg _)
  conv_lhs => rw [← div_mul_cancel₀ (√(2*b)) hδ.ne']
  exact mul_le_mul_of_nonneg_left (hp.ge.trans (Form.norm_le_dot_one p.sq_nonneg)) hnon

namespace Ineq

variable (h : d.Ineq e)
include h

omit h in
lemma neg_e_le_of_nonneg (e : Euler v) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    -e X Y ≤ ‖e‖ * ‖X+Y‖^2 := by
  refine le_trans (neg_le_abs _) ((e.le_opNorm₂ X Y).trans ?_)
  rw [sq, ← mul_assoc]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Form.norm_mono hX (le_add_of_nonneg_right hY)) (norm_nonneg _))
    (Form.norm_mono hY (le_add_of_nonneg_left hX)) (norm_nonneg _) (by positivity)

omit h in
lemma le_of_payment {r : EReal} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hr : r + (e X Y : EReal) ≤ (b : EReal)) :
    r ≤ ((b + ‖e‖ * ‖X+Y‖^2 : ℝ) : EReal) := by
  have hl : r ≤ ((b - e X Y : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp)]
    exact hr
  exact hl.trans (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl (neg_e_le_of_nonneg e hX hY)))

lemma energy_le_of_le (hb : (d.test X).energy ≤ (b : EReal))
    (hY : 0 ≤ Y) (hle : Y ≤ X) :
    (d.test Y).energy ≤ ((b + ‖e‖ * ‖X‖^2 : ℝ) : EReal) := by
  simpa using le_of_payment (b:=b) hY (sub_nonneg.mpr hle)
    ((h.test hY (sub_nonneg.mpr hle)).trans (by simpa using hb))

variable (hd : d.EBase)
include hd

lemma bound_of_pd (hδ : 0 < δ) (hX : δ • (1 : Form v) ≤ X)
    (hb : (d.test X).energy ≤ (b : EReal)) :
    d.EBound (√(2 * (b + ‖e‖ * ‖X‖^2)) / δ) := by
  refine hd.eBound_of_probe_energy hδ (fun p hp => h.energy_le_of_le hb p.sq_nonneg ?_)
  exact (Form.le_norm_one _).trans (by rw [hp]; exact hX)

lemma eGrowth (hX : X.PD) (hs : (d.test X).Small) : d.EGrowth := by
  obtain ⟨δ,hδ,hδX⟩ := hX.boundary
  have hf : (d.test X).EFin := ⟨hd.test hX.nonneg, hs⟩
  exact (h.bound_of_pd hd hδ hδX hf.coe_s.ge).eGrowth

lemma growth (hX : X.PD) (hs : (d.test X).Small) : d.Growth :=
  (h.eGrowth hd hX hs).growth

lemma ei (he : e.IsSymm) (hX : X.PD) (hs : (d.test X).Small) : d.EI e :=
  ⟨h.eGrowth hd hX hs, he, h⟩

end Ineq

namespace EBase
variable (h : d.EBase)
include h

lemma energy_le_of_tendsto_test {J : Type*} {l : Filter J} [l.NeBot]
    {Z : J → Form v} (hZ : Tendsto Z l (𝓝 X))
    {r : EReal} {u : J → EReal} (hu : Tendsto u l (𝓝 r))
    (hb : ∀ᶠ j in l, (d.test (Z j)).energy ≤ u j) :
    (d.test X).energy ≤ r := by
  refine energy_le_iff.mpr (fun x hx => ?_)
  have ht : Tendsto (fun j => (d.test (Z j)).obj x) l (𝓝 ((d.test X).obj x)) := by
    simp only [obj, (h.adm hx).fd_test]
    exact (Form.tendsto_dot hZ tendsto_const_nhds).sub_const _
  exact le_of_tendsto_of_tendsto (EReal.tendsto_coe.mpr ht) hu
    (hb.mono fun j hj => (FinReg.obj_le_energy (show (d.test (Z j)).FinReg x from hx)).trans hj)

/-- A variant for the chain criterion: given one finite-energy PD test,
it suffices to have comparison for slightly perturbed probes. -/
lemma eGrowth_of_perturbed
    (hX : X.PD) (hs : (d.test X).Small)
    (e : Euler v)
    (hb : ∀ (p : Probe v) (t : ℝ), 0 < t →
      ∀ Y : Form v, Y.PD →
        (d.test (p.sq + t • (1 : Form v))).energy +
          (e (p.sq + t • (1 : Form v)) Y : EReal) ≤
            (d.test (p.sq + t • (1 : Form v) + Y)).energy) :
    d.EGrowth := by
  obtain ⟨δ,hδ,hδX⟩ := hX.exists_smul_sub
  have hf : (d.test X).EFin := ⟨h.test hX.nonneg, hs⟩
  let b := (d.test X).s + ‖e‖ * ‖X‖^2
  refine (h.eBound_of_probe_energy hδ (b := b) (fun p hp => ?_)).eGrowth
  let Z (t : ℝ) := p.sq + t • (1 : Form v)
  have ht : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hZ : Tendsto Z (𝓝[>] 0) (𝓝 p.sq) := by
    simpa [Z] using (ht.smul (tendsto_const_nhds (x := (1 : Form v)))).const_add p.sq
  have hY : (X - p.sq).PD :=
    hδX.mono (sub_le_sub le_rfl (by rw [←hp]; exact Form.le_norm_one _))
  refine h.energy_le_of_tendsto_test hZ tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin,
    (hZ.const_sub X).eventually (Form.isOpen_pd.mem_nhds hY)] with t ht hpd
  change 0 < t at ht
  change (X - Z t).PD at hpd
  have hpos : 0 ≤ Z t := add_nonneg p.sq_nonneg (smul_nonneg ht.le zero_le_one)
  have he := Ineq.le_of_payment (b := (d.test X).s) hpos hpd.nonneg
    ((hb p t ht _ hpd).trans (by simpa [Z] using hf.coe_s.ge))
  simpa [b] using he

end EBase

end OAI.NumberTheory.BSD.RADCOM.Deg
