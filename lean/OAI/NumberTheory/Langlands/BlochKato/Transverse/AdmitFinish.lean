module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Responses
public import OAI.NumberTheory.Langlands.BlochKato.Corner
public import OAI.NumberTheory.Langlands.BlochKato.Section.RRAPI
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Shrink
import OAI.NumberTheory.Langlands.BlochKato.ScalarExact.Line
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.OneAxis
import OAI.NumberTheory.Langlands.BlochKato.MixedStamp

/-!
# Basic responses

Paper 9 sw:X1. Upper semicontinuity along twists small in box norm follows
from the uniform bound in RR. By shrinking we get full convergence.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Filter Topology Section Section.Fam Section.Fam.Model

private abbrev flat (t : ℝ) : Width := fun _ => t

section

variable {D : DivSys}

lemma high_pr {p : D.pr} (hp : 0 ≤ p) :
    ∃ q : D.pr, p ≤ q ∧ ∃ c : ℝ, 0 ≤ c ∧ D.deg q = flat c := by
  have h := D.deg_nonneg hp
  obtain ⟨u,hu,eu⟩ := D.axis false (h true)
  obtain ⟨v,hv,ev⟩ := D.axis true (h false)
  refine ⟨p + (u+v), le_add_of_nonneg_right (add_nonneg hu hv),
    _, add_nonneg (h false) (h true), ?_⟩
  rw [Submodule.coe_add, Submodule.coe_add, map_add, map_add, eu, ev]
  funext i
  cases i <;> simp [wp, flat, add_comm]

variable {F : Fam D} [F.Sound] [RRAPI] {x y : F.Generic} {M : F.Model}

lemma tail_diag (hm : M.FiniteChi) (hc : F.Cell x y) {b} (hb : M.euler x y < b) :
    ∀ᶠ t in atTop, (M.hilb x y (flat t)).toReal - M.poly x y (flat t) < b := by
  simpa only [path_zero, poly, hilb] using
    ((stamp_section hm hc).limit 0).eventually (gt_mem_nhds hb)

lemma poly_twist_mono (hc : F.Cell x y) {w} (hw : 0 ≤ w) :
    Monotone (fun d => (twist d M).poly x y w) := by
  intro d e h
  simp only [poly, F.rr.chargesOn_twist _ hc]
  exact add_le_add le_rfl (polar_mono_left hw (add_le_add le_rfl
    (smul_le_smul_of_nonneg_left (D.deg_mono h) (sub_nonneg.mpr (rk_mono hc.le)))))

lemma poly_diff (hc : F.Cell x y) (q) (t c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      M.poly x y (flat (t + δ * c)) - (twist (-(δ • q)) M).poly x y (flat t) < ε := by
  have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hf : Tendsto (fun δ => flat (t + δ * c)) (𝓝[>] 0) (𝓝 (flat t)) := by
    refine tendsto_pi_nhds.mpr (fun _ => ?_)
    simpa using (h.mul_const c).const_add t
  have h₁ : Tendsto (fun δ => M.poly x y (flat (t + δ * c))) (𝓝[>] 0)
      (𝓝 (M.poly x y (flat t))) :=
    ((tendsto_quad hf).const_mul _).add (tendsto_polar tendsto_const_nhds hf)
  have h₂ : Tendsto (fun δ : ℝ => (twist (-(δ • q)) M).poly x y (flat t)) (𝓝[>] 0)
      (𝓝 (M.poly x y (flat t))) := by
    simp only [poly, F.rr.chargesOn_twist _ hc, map_neg, map_smul]
    refine tendsto_const_nhds.add (tendsto_polar ?_ tendsto_const_nhds)
    simpa using (((h.smul_const (D.deg q)).neg.const_smul (rk y - rk x)).const_add (M.chargesOn x y))
  exact (eventually_mem_nhdsWithin.and ((h.eventually (ge_mem_nhds one_pos)).and
    ((h₁.sub h₂).eventually (gt_mem_nhds (by simpa))))).exists

lemma cone [AxisAPI] (hm : ∀ d, (twist d M).FiniteChi) (hc : F.Cell x y)
    {p : D.pr} (hp : 0 ≤ p) {b} (hb : M.euler x y < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d, |d| ≤ δ • p.val → (twist d M).euler x y ≤ b := by
  obtain ⟨q,hq,c,hc',hq'⟩ := high_pr hp
  have hq0 : 0 ≤ q.val := hp.trans hq
  let ε := (b - M.euler x y) / 3
  have he : 0 < ε := div_pos (sub_pos.mpr hb) (by norm_num)
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.1 (tail_diag (by simpa using hm 0) hc
    (lt_add_of_pos_right (M.euler x y) he))
  obtain ⟨t,⟨ht,ht'⟩,hu⟩ := ((eventually_ge_atTop t₀).and (eventually_ge_atTop 0)
    |>.and (F.rr.resid_uniform M hc (D.deg (-q.val)) he)).exists
  obtain ⟨δ,hδ,hδ',hg⟩ := poly_diff (M := M) hc q.val t c he
  refine ⟨δ,hδ,fun d hd => ?_⟩
  have heq : δ • q.val ≤ q.val := by simpa using smul_le_smul_of_nonneg_right hδ' hq0
  have hdi := hd.trans (smul_le_smul_of_nonneg_left
    (show p.val ≤ q.val from hq) hδ.le)
  have hi := (le_abs_self d).trans hdi
  have lo := neg_le.mp ((neg_le_abs d).trans hdi)
  specialize hu d (D.deg_mono ((neg_le_neg heq).trans lo))
  rw [← coe_euler (hm d) hc, resid_coe hc, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
  have lw : ((twist d M).hilb x y (flat t)).toReal ≤
      (M.hilb x y (flat (t + δ * c))).toReal := by
    apply ENNReal.toReal_mono (F.rr.hilb_finite M hc _).ne
    refine (hilb_mono (twist_mono (show d ≤ (δ • q).val from hi) M) ..).trans_eq ?_
    rw [F.ax.hilb_twist_pr, Submodule.coe_smul_of_tower, map_smul, hq']
    rfl
  specialize ht₀ _ (ht.trans (le_add_of_nonneg_right (mul_nonneg hδ.le hc')))
  linarith only [hu,lw,ht₀,hg,poly_twist_mono (M := M) hc (show 0 ≤ flat t from fun _ => ht') lo,
    show ε = (b - M.euler x y) / 3 from rfl]

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [F.Sound] [AxisAPI] [RRAPI]

lemma shrink_euler {M : F.Model} (hm : M.Admissible) {x y} (hc : F.Cell x y) :
    Shrink (fun d => (twist d M).euler x y) (rk y - rk x) (M.chargesOn x y) where
  nonneg := sub_nonneg.mpr (rk_mono hc.le)
  cross d e := sub_nonneg.mp (stamp_cross hm.finite_twist hc d e).nonneg
  shift d p := by
    rw [twist_add, euler_pr (hm.finite_twist _) hc, F.rr.chargesOn_twist _ hc]
  lower := hm.lower hc
  upper a p hp b hb := by
    obtain ⟨δ,hδ,h⟩ := cone (hm.shift a).finite_twist hc hp hb
    refine ⟨δ,hδ,fun t ht => ?_⟩
    rw [add_comm, twist_add]
    exact h _ ht

public theorem responses [BasicAPI] (hx : ScalarExact B F.scalar F.ell) : F.Responses where
  free := hx.free
  twist := Admissible.shift
  sup := Admissible.sup
  inf := Admissible.inf
  glue := Admissible.glue
  axis hm hn _ _ ha := hm.oneAxis hn ha
  line_lower := hx.line_lower
  line_sharp := hx.line_rel
  center_axis h _ _ ha := center_response h ha
  continuous hm _ _ hc _ _ h := (shrink_euler hm hc).tendsto h

end OAI.NumberTheory.Langlands.BlochKato.Transverse
