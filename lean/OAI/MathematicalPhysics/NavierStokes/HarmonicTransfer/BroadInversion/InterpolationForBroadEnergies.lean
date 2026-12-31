module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Definition
import OAI.Analysis.AsymptoticField.RadialBesov.RadialGain
import OAI.Analysis.AsymptoticField.Chain
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity


open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.NearlyInternalMeasure AsymptoticField.RadialBesov
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.BroadInversion

open AsymptoticField Set Filter

variable [Scale]

/-! ## Geometry: contraction towards a point -/

variable {R : CRect} {I : CIvl}

private lemma apart {x y} (hx : x ∈ I.set) (hy : y ∈ I.set) :
    ‖x - y‖ ≤ ‖I.len‖ :=
  um_trans' (col_step (Icc_subset_uIcc hx)) (col_step (Icc_subset_uIcc hy))

private lemma squeeze {I : CIvl} {x} (hx : x ∈ I.set)
    {c : 𝓡} (hc : c ∈ Ioc 0 1) :
    IsCPull I.vol I.vol (fun y => x + c • (y - x)) √‖c‖⁻¹ := by
  have e : (fun y => x + c • (y - x)) = fun y => (x - x * c) + y * c := by
    funext y; rw [smul_eq_mul]; ring
  rw [e]
  refine CIvl.pull_affine hc.1.ne' ?_
  rw [← e]
  exact fun y hy => (convex_Icc ..).add_smul_sub_mem hx hy ⟨hc.1.le, hc.2⟩

private lemma apart_rect {x y} {d} (h : R.Size d) (hx : x ∈ R.set) (hy : y ∈ R.set) :
    ‖x - y‖ ≤ d :=
  max_le ((apart hx.1 hy.1).trans h.1.le) ((apart hx.2 hy.2).trans h.2.le)

private lemma squeeze_rect {x} (hx : x ∈ R.set) {c : 𝓡} (hc : c ∈ Ioc 0 1) :
    IsCPull R.vol R.vol (fun y => x + c • (y - x)) ‖c‖⁻¹ := by
  have s := (squeeze hx.1 hc).prod (squeeze hx.2 hc)
  rw [Real.mul_self_sqrt (by positivity)] at s
  exact s

private lemma ends {w : 𝓡} (hw : ‖w‖ < ‖I.len‖) :
    ∃ a ∈ I.set, ∃ b ∈ I.set, a = w + b := by
  have e := abs_le.mp (col_abs_lt I.len_nonneg hw).le
  rcases le_total 0 w with h | h
  · exact ⟨_, ⟨le_add_of_nonneg_left h, le_sub_iff_add_le.mp e.2⟩,
      I.lo, left_mem_Icc.mpr I.le, rfl⟩
  · exact ⟨_, ⟨sub_le_iff_le_add.mp (by rw [← neg_sub]; exact e.1), add_le_of_nonpos_left h⟩,
      I.hi, right_mem_Icc.mpr I.le, rfl⟩

private lemma ends_rect (h : Box R) {w : BasePt} (hw : ‖w‖ < ‖emissionTimescale‖) :
    ∃ a ∈ R.set, ∃ b ∈ R.set, a = w + b := by
  obtain ⟨x, hx, x', hx', h₁⟩ := ends ((norm_fst_le w).trans_lt (hw.trans_eq h.size.1.symm))
  obtain ⟨y, hy, y', hy', h₂⟩ := ends ((norm_snd_le w).trans_lt (hw.trans_eq h.size.2.symm))
  exact ⟨(x, y), ⟨hx, hy⟩, (x', y'), ⟨hx', hy'⟩, Prod.ext h₁ h₂⟩

/-! ## Horizontal interpolation -/

public abbrev capOf (d : ℝ) : Set BandPt := {x | ‖x‖ ≤ d} ×ˢ {0}

variable {P : (BandPt → 𝓒) → ℝ → Prop}

section

variable {f g : BandPt → 𝓒} {A : ℝ} (G : Gauges R I P)
include G

private lemma Gauges.sub (hf : P f A) (hg : P g A) : P (f - g) A := by
  have h : P (-g) A := by
    change P (fun p => -g p) _
    simpa using G.mul hg (-1)
  rw [sub_eq_add_neg]
  exact G.mono (G.add hf h) (max_self _).le

private lemma Gauges.smul (hf : P f A) (c : 𝓡) : P (c • f) (‖c‖ * A) := by
  change P (fun p => c • f p) _
  simp_rw [Algebra.smul_def]
  simpa only [norm_algebraMap'] using G.mul hf c

private lemma Gauges.sum {ι : Type} (s : Finset ι) (g : ι → BandPt → 𝓒) (hA : 0 ≤ A)
    (h : ∀ i, P (g i) A) : P (∑ i ∈ s, g i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact G.mono G.zero hA
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact G.mono (G.add (h i) ih) (max_self _).le

end

open Matrix

private lemma read_first {n : ℕ} {u : Fin n → 𝓡} (hu : UnitNodes u)
    (a : 𝓡) (c : ℕ → 𝓒) (hn : 1 < n) {g : Fin n → 𝓒} {E : ℝ}
    (hE : 0 ≤ E)
    (h : ∀ i, ‖g i - ∑ j ∈ Finset.range n, (u i * a) ^ j • c j‖ ≤ E) :
    ‖a • c 1 - ∑ i, (vandermonde u)⁻¹ ⟨1, hn⟩ i • g i‖ ≤ E := by
  have e := hu.extract a c ⟨1, hn⟩
  simp only [pow_one] at e
  rw [norm_sub_rev, ← e, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hE (fun i _ => ?_)
  rw [← smul_sub]
  exact um_smul_left (hu.norm_vandermonde_inv_le _ i) (h i)

private lemma towards {z} (hz : z ∈ R.set)
    {s : 𝓡} (hs : 0 ≤ s) (ns : ‖s‖ ≤ 1)
    {t : 𝓡} (ht : 0 ≤ t) (nt : ‖t‖ < 1) :
    IsCPull R.vol R.vol (fun x => x + t • (s • (z - x))) 1 := by
  have n : ‖t * s‖ < ‖(1 : 𝓡)‖ := by
    rw [norm_one, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ns).trans_lt nt
  have v := squeeze_rect hz ⟨sub_pos.mpr (col_lt zero_le_one n),
    sub_le_self _ (mul_nonneg ht hs)⟩
  rw [um_sub_eq_left n, norm_one, inv_one] at v
  convert v using 1
  ext x : 1
  rw [sub_smul, one_smul, ← neg_sub z, smul_neg, mul_smul]
  abel

section
variable {f : BandPt → 𝓒} {M H d : ℝ}
  (hR : Box R) (hI : RangeI I)
  (G : Gauges R I P) (hb : P f M) (hf : RegularOn f ySlab.dom)
  (hj : ∀ x ∈ ySlab.dom, JetBound (capOf d) f x H)

include hR hI G hb hf hj

/-- Weighted derivative uniformly approximated by combinations of pullbacks,
via Taylor through degree `n-1`. -/
private lemma on_stroke {z} (hz : z ∈ R.set)
    {s : 𝓡} (hs : 0 ≤ s) (ns : ‖s‖ ≤ 1) (sd : ‖s‖ * ‖emissionTimescale‖ = d)
    {n : ℕ} (hn : 1 < n) (r : 𝓡) (hr : 0 ≤ r) (nr : ‖r‖ < 1) :
    ∃ g, P g M ∧ ∀ x ∈ R.set ×ˢ I.set,
      ‖r • dirDerivWithin univ (s • (z - x.1), 0) f x - g x‖ ≤ ‖r‖ ^ n * H := by
  let u : Fin n → 𝓡 := fun i => i.val
  have hu : UnitNodes u := unitNodes_natCast.comp Fin.val_injective
  have b i : ‖u i * r‖ ≤ ‖r‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu.norm_le i)
  let φ i x := x + (u i * r) • (s • (z - x))
  have p i : IsCPull R.vol R.vol (φ i) 1 :=
    towards hz hs ns (mul_nonneg (Nat.cast_nonneg _) hr) ((b i).trans_lt nr)
  refine ⟨∑ i, (vandermonde u)⁻¹ ⟨1, hn⟩ i • (fun x => f (φ i x.1, x.2)), ?_, ?_⟩
  · refine G.sum _ _ (G.nonneg hb) (fun i => ?_)
    refine G.mono (G.smul (G.pull hb (p i)) _) ?_
    rw [one_mul]
    exact mul_le_of_le_one_left (G.nonneg hb) (hu.norm_vandermonde_inv_le _ i)
  intro x hx
  let v := s • (z - x.1)
  have sub := hR.product hI
  let c (k : ℕ) := (k.factorial : 𝓡)⁻¹ • cds univ (List.replicate k (v, 0)) f x
  have one : c 1 = dirDerivWithin univ (s • (z - x.1), 0) f x := by simp [c, cds_singleton, v]
  simp only [← one, Finset.sum_apply, Pi.smul_apply]
  have hH := (hj x (sub hx)).nonneg
  refine read_first hu _ c hn (by positivity) fun i => ?_
  let t := u i * r
  have e : x + t • (v, 0) = (φ i x.1, x.2) := Prod.ext rfl (by simp)
  have tt : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hr
  have seg c (hc : c ∈ uIcc 0 t) : x + c • (v, 0) ∈ R.set ×ˢ I.set := by
    have h := (dc_norm_step hc).trans_lt ((b i).trans_lt nr)
    rw [uIcc_of_le tt] at hc
    exact ⟨(towards hz hs ns hc.1 h).maps hx.1, by simpa using hx.2⟩
  rw [← e]
  simp only [c, ← mul_smul, ← div_eq_mul_inv]
  have hm z hz := sub (seg z hz)
  refine (hf.taylor_le_open ySlab.isOpen n hm (fun c hc =>
    (hj _ (hm c hc)).bound_replicate ?_ _)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (b i) n) hH)
  refine ⟨?_, rfl⟩
  change ‖s • (z - x.1)‖ ≤ d
  rw [norm_smul, ← sd]
  exact mul_le_mul_of_nonneg_left (apart_rect hR.size hz hx.1) (norm_nonneg _)

/-- Differentiate at horizontal rate d⁻¹. Taylor recovers derivatives along
the displacement to any center; subtract two such estimates.

In more detail: write ρ = ‖r‖ for a price just below 1;
choose two centers differing by r T v. For each center get
the derivative in the direction of the displacement scaled by r s,
with ‖s‖ = d / ‖T‖, uniformly approximated by combinations as above.
Subtract and divide by k = r s r T: this gives the derivative
in direction v. The cost is the inverse norm of k, ≈ 1/d. -/
private theorem interpolation (pd : 0 < d) (hd : d ≤ ‖emissionTimescale‖) {v} (hv : v ∈ bandCap) :
    P (dirDerivWithin univ v f) (M / d) := by
  rcases v with ⟨v, y⟩
  obtain ⟨hv, rfl⟩ : ‖v‖ ≤ 1 ∧ y = 0 := hv
  have reg := ((hf.cds_univ ySlab.isOpen [(v, 0)]).ni.mono (hR.product hI))
  refine G.closed reg (div_nonneg (G.nonneg hb) pd.le) ?_
  intro B hB ε he
  have lim : Tendsto (fun ρ : ℝ => ρ * (ρ * d) * B) (nhdsWithin 1 (Iio 1)) (nhds (d * B)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
      ((tendsto_id (α := ℝ) (x := nhds 1)).mul (tendsto_id.mul_const d)).mul_const B)
  obtain ⟨ρ, goal, pr, q⟩ := ((lim.eventually (le_mem_nhds ((div_lt_iff₀' pd).mp hB))).and
    (Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨r, hr, nr⟩ := exists_col_pos pr
  have top := pd.trans_le hd
  obtain ⟨s, hs, sz⟩ := exists_col_pos (div_pos pd top)
  have sd : ‖s‖ * ‖emissionTimescale‖ = d := (eq_div_iff top.ne').mp sz
  have ns := sz.trans_le ((div_le_one top).mpr hd)
  let k := r * (s * (r * emissionTimescale))
  have nk : ‖k‖ = ρ * (ρ * d) := by
    rw [show k = r * _ from rfl, norm_mul, norm_mul, norm_mul, nr, mul_left_comm ‖s‖, sd]
  have pk : 0 < ‖k‖ := by rw [nk]; positivity
  have step : ‖(r * emissionTimescale) • v‖ < ‖emissionTimescale‖ :=
    (um_smul_right (by rw [norm_mul, nr]) hv).trans_lt
    (mul_lt_of_lt_one_left top q)
  obtain ⟨a, ha, b, ha', e⟩ := ends_rect hR step
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one pr.le q).mul_const H
  rw [zero_mul] at h
  obtain ⟨n, hn, small⟩ := ((eventually_gt_atTop (1 : ℕ)).and
    (h.eventually (ge_mem_nhds (mul_pos pk he)))).exists
  have make {z} hz := on_stroke hR hI G hb hf hj (z := z) hz hs.le ns sd hn r hr.le (nr.trans_lt q)
  obtain ⟨_, ga, h₁⟩ := make ha
  obtain ⟨_, gb, h₂⟩ := make ha'
  refine ⟨_, G.mono (G.smul (G.sub ga gb) k⁻¹) ?_, fun x hx => ?_⟩
  · rwa [norm_inv, inv_mul_le_iff₀ pk, nk]
  apply (mul_le_mul_iff_right₀ pk).mp
  rw [← norm_smul, smul_sub, Pi.smul_apply, smul_inv_smul₀ (norm_pos_iff.mp pk)]
  have err := um_sub (h₁ x hx) (h₂ x hx)
  have dir : (s • (a - x.1), (0 : 𝓡)) =
    (s * (r * emissionTimescale)) • (v, 0) + (s • (b - x.1), 0) := by
    simp [e, add_sub_assoc, smul_add, mul_smul]
  rw [sub_sub_sub_comm, ← smul_sub, dir, dirDerivWithin_add_dir, add_sub_cancel_right,
    dirDerivWithin_smul_dir, smul_smul, nr] at err
  exact err.trans small

end

public section

variable {q : HalfOrder} {f : BandPt → 𝓒} {M : ℝ}

/-- With horizontal jets at rate r, pay only r per derivative in energy. -/
theorem BandEnergy.dirDerivWithin_rate (hf : BandEnergy q f M)
    {r : ℝ} (hr : 0 < r) (ht : r⁻¹ ≤ ‖emissionTimescale‖)
    (hj : ∃ H, ∀ x ∈ ySlab.dom, JetBound (capOf r⁻¹) f x H)
    {v} (hv : v ∈ bandCap) :
    BandEnergy q (dirDerivWithin univ v f) (M * r) := by
  obtain ⟨_, hj⟩ := hj
  rw [← div_inv_eq_mul]
  exact ⟨hf.toFieldOn.cd hv, fun hR _ hI =>
    interpolation hR hI q.rules (hf.bound hR hI) hf.reg hj (inv_pos.mpr hr) ht hv⟩

theorem BandEnergy.cd (hf : BandEnergy q f M) {v} (hv : v ∈ bandCap) :
    BandEnergy q (dirDerivWithin univ v f) M := by
  have hj : ∃ H, ∀ x ∈ ySlab.dom, JetBound (capOf (1 : ℝ)⁻¹) f x H := by
    rw [inv_one]
    exact hf.jet
  simpa only [mul_one] using hf.dirDerivWithin_rate one_pos (by tfast) hj hv

theorem BandEnergy.dz (hf : BandEnergy q f M) :
    BandEnergy q (AsymptoticField.dirDerivWithin univ ((0, 1), 0) f) M :=
  hf.cd z_mem_bandCap

theorem BandEnergy.cds (hf : BandEnergy q f M) {vs : List BandPt} (hv : ∀ v ∈ vs, v ∈ bandCap) :
    BandEnergy q (cds univ vs f) M := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    rw [List.forall_mem_cons] at hv
    exact (ih hv.2).cd hv.1

variable {u : BasePt → 𝓒}

theorem Energy.cd (hf : Energy u M) {v} (hv : v ∈ baseCap) :
    Energy (dirDerivWithin univ v u) M := by
  have hy : (0 : 𝓡) ∈ yBand.dom := yBand.lo_mem
  refine ((hf.band.cd (v := (v, 0)) ⟨hv, rfl⟩).eval hy).congr fun x hx => ?_
  exact ((hf.toSheet.band.localReg (x := (x, 0)) ⟨hx, hy⟩).dirDerivWithin_left v).symm

end

/-! ## L² pays for local values -/

variable {f g : BasePt → 𝓒} {M : ℝ}

-- At a maximum, the norm is constant on smaller inward segments.
private lemma inward (hf : Sheet f) {x v} (hv : v ∈ baseCap)
    (h : ∀ t : 𝓡, 0 ≤ t → ‖t‖ < 1 →
      x + t • v ∈ slab.dom ∧ ‖f (x + t • v)‖ ≤ ‖f x‖)
    (pos : 0 < ‖f x‖) {r : 𝓡} (hr : 0 ≤ r) (nr : ‖r‖ < 1) :
    ‖f (x + r • v)‖ = ‖f x‖ := by
  obtain ⟨_, jet⟩ := hf.jet
  have sharp := hf.reg.interp_segment slab.isOpen (fun _ p q => (h _ p q).1)
    (fun _ p q => (jet _ (h _ p q).1).mono_set (singleton_subset_iff.mpr hv))
    (fun _ p q => (h _ p q).2)
  have step t (ht : t ∈ uIcc 0 r) : 0 ≤ t ∧ ‖t‖ < 1 :=
    ⟨(uIcc_of_le hr ▸ ht : t ∈ Icc 0 r).1, (dc_norm_step ht).trans_lt nr⟩
  apply um_eq_of_near
  refine lt_of_le_of_lt ?_ (mul_lt_of_lt_one_left pos nr)
  simpa [cds_nil] using hf.reg.taylor_le_open slab.isOpen 1
    (fun t ht => (h _ (step t ht).1 (step t ht).2).1)
    (fun t ht => (sharp _ (step t ht).1 (step t ht).2).bound_replicate (by simp) _)

private theorem local_l2 (hf : Sheet f) {d : 𝓡} (hd : 0 < d) (nd : 1 ≤ ‖d‖)
    (h : R.Size ‖d‖) {z} (m : ∀ x ∈ R.set, z + x ∈ slab.dom)
    {w} (hw : w ∈ R.set) :
    ‖f (z + w)‖ ≤ R.vol.l2 (fun y => f (z + y)) := by
  have ni := hf.reg.ni.comp ((NearlyInternalOn.const z).add NearlyInternalOn.id) (fun x hx => m x hx)
  have compact : KSet R.set := CRect.compact R
  obtain ⟨x, hx, top⟩ := compact.exists_max_norm ⟨w, hw⟩ ni
  refine (top _ hw).trans (le_of_not_gt fun g => ?_)
  have p := (CMeasure.l2_nonneg ..).trans_lt g
  obtain ⟨ρ, hρ, q⟩ := exists_between ((div_lt_one p).mpr g)
  obtain ⟨r, hr, nr⟩ := exists_col_pos ((div_nonneg (CMeasure.l2_nonneg ..) p.le).trans_lt hρ)
  rw [← nr] at hρ q
  have ratio t (ht : 0 ≤ t) (nt : ‖t‖ < 1) : t / d ∈ Icc 0 1 :=
    ⟨div_nonneg ht hd.le, (div_le_one hd).mpr (col_lt hd.le (nt.trans_le nd)).le⟩
  have c := div_pos hr hd
  have s := squeeze_rect hx ⟨c, (ratio _ hr.le q).2⟩
  have ndp := one_pos.trans_le nd
  have lb y (hy : y ∈ R.set) :
      ‖f (z + x)‖ ≤ ‖f (z + (x + (r / d) • (y - x)))‖ := by
    have hv : d⁻¹ • (y - x) ∈ baseCap := by
      show ‖_‖ ≤ 1
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ ndp, mul_one]
      exact apart_rect h hy hx
    rw [← add_assoc, div_eq_mul_inv, mul_smul]
    refine (inward hf hv (fun t ht nt => ?_) p hr.le q).ge
    have cv : Convex 𝓡 R.set := (convex_Icc ..).prod (convex_Icc ..)
    have k := cv.add_smul_sub_mem hx hy (ratio _ ht nt)
    rw [add_assoc, ← mul_smul, ← div_eq_mul_inv]
    exact ⟨m _ k, top _ k⟩
  have test := (R.vol.l2_mono (NearlyInternalOn.const (f (z + x))) (ni.comp s.ni s.maps) lb).trans
    (s.cost ni)
  rw [CMeasure.l2_const, rect_mass h, le_inv_mul_iff₀ (norm_pos_iff.mpr c.ne'),
    norm_div, ← mul_assoc, div_mul_cancel₀ _ ndp.ne'] at test
  exact ((div_lt_iff₀ p).mp hρ).not_ge test

public theorem Energy.value (hf : Energy f M) {x} (hx : x ∈ slab.dom) : ‖f x‖ ≤ M := by
  obtain ⟨R, hR, hw⟩ := exists_box hx
  refine le_trans ?_ (hf.bound hR)
  have nd : 1 ≤ ‖emissionTimescale‖ := by tfast
  simpa only [zero_add] using
    local_l2 hf.toSheet (cpowN_pos _) nd hR.size (z := 0)
      (fun _ h => by rw [zero_add]; exact hR.sub h) hw

public theorem BandEnergy.value {f} (hf : Plus f M) {x} (hx : x ∈ ySlab.dom) :
    ‖f x‖ ≤ M :=
  (hf.eval hx.2).value hx.1

/-! ## Unit-local operators

By the same argument, L² on a small square bounds the values on
the unit ball within it. Integrate the resulting bound for a local
operator on each full box, using Fubini and energy on nearby
translated boxes. -/

private lemma slide (I : CIvl) (w : 𝓡) :
    ∃ J : CIvl, J.len = I.len ∧
      J.set ⊆ (· + w) '' I.set ∧ IsCPull I.vol J.vol (· + w) 1 := by
  let J : CIvl := ⟨_, _, add_le_add_left I.le w⟩
  refine ⟨J, add_sub_add_right_eq_sub .., ?_, ?_⟩
  · intro x hx
    exact ⟨_, ⟨le_sub_iff_add_le.mpr hx.1, sub_le_iff_le_add.mpr hx.2⟩, sub_add_cancel x w⟩
  · have e : (fun y => w + y * 1) = (· + w) := by ext; rw [mul_one, add_comm]
    have m : MapsTo (fun y => w + y * 1) I.set J.set := by
      rw [e]
      exact fun _ hy => ⟨add_le_add_left hy.1 _, add_le_add_left hy.2 _⟩
    simpa only [norm_one, inv_one, Real.sqrt_one, e] using CIvl.pull_affine one_ne_zero m

private lemma inset {x y : BasePt} (hx : x ∈ slab.dom) (hy : ‖y‖ ≤ Time.radius) :
    x + y ∈ slab.dom := by
  refine ⟨Time.shift hx.1 ?_, trivial⟩
  rw [Prod.fst_add, add_sub_cancel_left]
  exact (norm_fst_le _).trans hy

private lemma square {d : 𝓡} (hd : 0 < d) (h : 1 < ‖d‖) (h' : ‖d‖ ≤ Time.radius) :
    ∃ R : CRect, R.Size ‖d‖ ∧ baseCap ⊆ R.set ∧ ∀ y ∈ R.set, ‖y‖ ≤ Time.radius := by
  let I : CIvl := ⟨-d, d, (neg_nonpos.mpr hd.le).trans hd.le⟩
  have size : ‖I.len‖ = ‖d‖ := by
    change ‖d - -d‖ = _
    rw [sub_neg_eq_add, ← two_mul, norm_mul, norm_ofNat_col, one_mul]
  refine ⟨⟨I, I⟩, ⟨size, size⟩, ?_, ?_⟩
  · have m x (hx : ‖x‖ ≤ 1) : x ∈ I.set := abs_le.mp (col_abs_lt hd.le (hx.trans_lt h)).le
    intro x hx
    exact ⟨m _ ((norm_fst_le _).trans hx), m _ ((norm_snd_le _).trans hx)⟩
  · intro y hy
    exact (max_le (norm_le_of_abs_le (abs_le.mpr hy.1))
      (norm_le_of_abs_le (abs_le.mpr hy.2))).trans h'

private lemma shifted (hf : Energy f M) (hR : Box R) {v : BasePt} (hv : ‖v‖ ≤ Time.radius) :
    R.vol.l2 (fun x => f (x + v)) ≤ M := by
  obtain ⟨J, et, st, pt⟩ := slide R.t v.1
  obtain ⟨K, ez, sz, pz⟩ := slide R.z v.2
  have bx : Box ⟨J, K⟩ := by
    refine ⟨⟨(congrArg _ et).trans hR.size.1, (congrArg _ ez).trans hR.size.2⟩, ?_⟩
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    obtain ⟨a, ha, rfl⟩ := st ht
    obtain ⟨b, hb, rfl⟩ := sz hz
    exact inset (x := (a, b)) (hR.sub ⟨ha, hb⟩) hv
  exact ((pt.prod pz).cost (hf.toSheet.niBox bx)).trans
    (by rw [one_mul, one_mul]; exact hf.bound bx)

/-- Energy is preserved by domination by a unit-local supremum. -/
public theorem Energy.of_local (hf : Energy f M) (hg : Sheet g)
    (loc : ∀ x ∈ slab.dom, ∀ A, (∀ v ∈ baseCap, ‖f (x + v)‖ ≤ A) → ‖g x‖ ≤ A) :
    Energy g M := by
  refine ⟨hg, fun {B} hB => ?_⟩
  have lim : Tendsto (fun d : ℝ => d * M) (nhdsWithin 1 (Ioi 1)) (nhds M) := by
    have t : Tendsto id (nhdsWithin 1 (Ioi (1 : ℝ))) (nhds 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using t.mul_const M
  apply ge_of_tendsto lim
  have margin : 1 < Time.radius := Real.one_lt_exp_iff.mpr (by norm_num)
  filter_upwards [Ioc_mem_nhdsGT margin] with r hr
  obtain ⟨d, hd, e⟩ := exists_col_pos (one_pos.trans hr.1)
  rw [← e] at hr ⊢
  obtain ⟨R, size, sub, b⟩ := square hd hr.1 hr.2
  have ni : NearlyInternalOn (fun p => f (p.1 + p.2)) (B.set ×ˢ R.set) :=
    hf.reg.ni.comp (by fun_prop) (fun _ hp => inset (hB.sub hp.1) (b _ hp.2))
  refine (B.vol.l2_le_prod R.vol (hg.niBox hB) ni zero_le_one (fun x hx => ?_)).trans ?_
  · rw [one_mul]
    exact loc x (hB.sub hx) _ (fun _ hv =>
      local_l2 hf.toSheet hd hr.1.le size (fun _ hw => inset (hB.sub hx) (b _ hw)) (sub hv))
  · rw [one_mul, B.vol.l2_swap R.vol ni]
    rw [← rect_mass size]
    refine R.vol.l2_prod_le B.vol ni.swapPair hf.nonneg (fun v hv => ?_)
    exact shifted hf hB (b v hv)

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
