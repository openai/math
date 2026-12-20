module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Pose
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Tight
import OAI.NumberTheory.BSD.RADCOM.C10.Var.HessAPI

/-!
# The assembled sites

Repeated normalized Hessians for the box powers give pair data.
Assuming rectangle approximation for the pair, we get all properties.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle
open Sheet Variation Filter Topology MeasureTheory

variable {s : Kit}

/-- All choices for sites. -/
structure Fleet (s : Kit) where
  p : Port s
  T : p.r.Tpl Bool 1
  η : ℝ
  δ : ℝ
  q : Mat
  stead : T.steady
  pos : 0 < η
  le : η ≤ 1
  accuracy : 0 < δ
  hit : p.n.Hit T η (δ / (4 * s.a)) q
  rect : p.r.Rect T
  rectK : p.r.Rect (T.erode η)

namespace Fleet
variable (d : Fleet s)

def pair := d.p.tip d.T d.η

def joint (I : Type) [Fintype I] :=
  d.p.tip (d.p.r.high d.T I) d.η

def m := d.pair.mass 0

def euler (I : Type) [Fintype I] : QEuler (I × Bool) :=
  ((d.joint I).mass 0)⁻¹ • Hess.atZero (d.joint I).mass

def data : PairData ((s.a : ℝ)⁻¹) where
  err := d.δ
  q := d.q
  hess I _ _ := @euler _ d I (.ofFinite I)

theorem data_hess (I : Type) [f : Fintype I] [Nonempty I] :
    d.data.hess I = d.euler I :=
  congrArg (@euler _ d I) (Subsingleton.elim _ f)

theorem m_pos : 0 < d.m := d.hit.pos

def readout (w : d.p.n.Ω.power Bool → ℝ) : ℝ :=
  (∫ ω, d.p.r.layer d.T d.η ω * w ω ∂(d.p.r.Ω.power Bool).μ) / d.m

private theorem second (a b : Bool) :
    |d.readout (d.p.n.second a b) - corr s.a a b d.q| ≤ d.δ := by
  rw [readout, ← d.p.tone_layer]
  refine (d.hit.second a b).trans (div_le_self d.accuracy.le ?_)
  have h : (1 : ℝ) ≤ s.a := by exact_mod_cast s.pos
  linarith

section Correction
variable {I : Type} [Finite I]
local notation "G" => d.data.diag I

private theorem diag (i : I) (a) : (G).diagonal (i,a) = d.q.diagonal a := by
  classical
  rw [HMat.diagonal, PairData.diag, HMat.blockDiag_apply, ite_eq_left rfl]
  rfl

private theorem corr_diag (i : I) (a b) :
    QEuler.corr ((s.a : ℝ)⁻¹) G (axis (i,a)) (axis (i,b)) = corr s.a a b d.q := by
  classical
  have h : (QMat.unitCol (i,a)).adj * (G).mat * QMat.unitCol (i,b) =
      (QMat.unitCol a).adj * d.q.mat * QMat.unitCol b := by
    ext _ _ : 1
    simp only [QMat.adj_unitCol, QMat.mul_unitCol_apply, QMat.unitRow_mul_apply]
    rw [PairData.diag, HMat.blockDiag_apply, ite_eq_left rfl]; rfl
  simp only [axis, corr, QEuler.corr_cov, h, HMat.quad_unitCol, diag]

private theorem corr_disjoint {i j : I} (h : i ≠ j) (a b) :
    QEuler.corr ((s.a : ℝ)⁻¹) G (axis (i,a)) (axis (j,b)) =
      d.q.diagonal a * d.q.diagonal b := by
  classical
  have hz : (QMat.unitCol (i,a)).adj * (G).mat * QMat.unitCol (j,b) = 0 := by
    ext _ _ : 1
    rw [QMat.adj_unitCol, QMat.mul_unitCol_apply, QMat.unitRow_mul_apply,
      PairData.diag, HMat.blockDiag_apply, ite_eq_right h]
    rfl
  rw [axis, axis, QEuler.corr_cov, hz, HMat.quad_unitCol, HMat.quad_unitCol, diag, diag]
  simp

end Correction

variable [s.Law]

private theorem one : d.readout 1 = 1 := by
  simp only [readout, Pi.one_apply, mul_one]
  exact (div_eq_one_iff_eq d.m_pos.ne').mpr (d.p.r.layer_mass _ _)

private theorem steadJoint (I : Type) [Fintype I] : (d.p.r.high d.T I).steady :=
  Term.steady.high d.p d.stead I

private theorem mass (I : Type) [Fintype I] [Nonempty I] :
    (d.joint I).mass 0 = d.m ^ Fintype.card I :=
  d.p.r.high_mass_zero I _ _

variable [s.FirstVar] [s.OfSky] [s.Calib]

private theorem first_integral (a) :
    (∫ ω, d.p.r.layer d.T d.η ω * d.p.n.first a ω ∂(d.p.r.Ω.power Bool).μ)
      = d.m * d.q.diagonal a := by
  rw [← d.p.helm_zero d.stead d.pos d.le, d.hit.helm]
  change (d.m • d.q).diagonal _ = _
  simp [HMat.diagonal]

private theorem first (a) : d.readout (d.p.n.first a) = d.q.diagonal a := by
  rw [readout, d.first_integral, mul_div_cancel_left₀ _ d.m_pos.ne']

section Hessian

variable [s.EndpointLaw]

private theorem reg (I : Type) [Fintype I] : Hess.Reg (d.joint I).mass :=
  d.p.reg (d.steadJoint I) d.pos d.le

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private theorem reindex (f : I ≃ J) :
    QEuler.pull (QMat.select (f.prodCongr (.refl Bool))) (d.euler I) = d.euler J := by
  let e := f.prodCongr (.refl Bool)
  have hg : (d.joint J).mass =ᶠ[𝓝 0] (fun Z => (d.joint I).mass (Z.select e)) := by
    let S := d.p.r.all (J × Bool)
    filter_upwards [S.isOpen_dom.mem_nhds S.zero_mem_dom] with Z hz
    change (d.p.r.all _).mass ((d.p.r.high d.T J).erode d.η) (d.p.r.high d.T J) _ =
      (d.p.r.all _).mass ((d.p.r.high d.T I).erode d.η) (d.p.r.high d.T I) _
    rw [← d.p.r.row_high_equiv _ f, Root.erode_cyl_equiv, Stage.mass, Stage.mass,
      Root.row_ρ_equiv _ _ _ hz, Root.row_ρ_equiv _ _ _ hz]
  apply QEuler.ext; intro X Y
  rw [QEuler.pull_apply, euler, euler, mass, mass, Fintype.card_congr f,
    (d.reg J).atZero_congr hg]
  simp only [smul_apply, (d.reg I).atZero_select]
  rfl

private theorem entry (x y : I × Bool)
    (w : I → d.p.n.Ω.power Bool → ℝ)
    (hw : ∀ ω, d.p.n.second x y ω = ∏ i, w i (fun b => ω (i,b))) :
    d.euler I (axis x) (axis y) = ∏ i, d.readout (w i) := by
  unfold readout
  rw [euler, smul_apply, smul_apply, smul_eq_mul, ← div_eq_inv_mul, mass, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  refine congrArg (· / _) ?_
  refine (d.p.mixed (d.steadJoint I) d.pos d.le x y).trans ?_
  refine Eq.trans ?_ ((d.p.r.row d.T d.η I).moment w)
  apply integral_congr_ae
  filter_upwards with ω
  rw [hw]

private theorem diag_entry (i : I) (a b) :
    d.euler I (axis (i,a)) (axis (i,b)) = d.readout (d.p.n.second a b) := by
  classical
  refine (d.entry _ _ (fun k => if k = i then d.p.n.second a b else 1) ?_).trans ?_
  · intro ω
    simp only [ite_apply, Pi.one_apply, Fintype.prod_ite_eq']
    simp [Noise.second]
  · simp only [apply_ite d.readout, one, Fintype.prod_ite_eq']

private theorem disjoint_entry {i j : I} (h : i ≠ j) (a b) :
    d.euler I (axis (i,a)) (axis (j,b)) = d.q.diagonal a * d.q.diagonal b := by
  classical
  let w (k : I) := (if k = i then d.p.n.first a else 1) * (if k = j then d.p.n.first b else 1)
  refine (d.entry _ _ w ?_).trans ?_
  · intro ω
    simp only [w, Pi.mul_apply, Finset.prod_mul_distrib, ite_apply,
      Pi.one_apply, Fintype.prod_ite_eq']
    simp [Noise.second, h, Noise.first]
  · have hw (k) : d.readout (w k) =
        (if k = i then d.q.diagonal a else 1) * (if k = j then d.q.diagonal b else 1) := by
      by_cases hk : k = i
      · simp [w, hk, h, first]
      · simp [w, hk, apply_ite d.readout, first, one]
    simp only [hw, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

theorem laws : d.data.Laws where
  err_nonneg := d.accuracy.le
  symm I _ _ := by
    let := Fintype.ofFinite I
    rw [data_hess, euler]
    exact QEuler.IsSymm.smul (d.reg I).symm _
  reindex {I J} _ _ _ _ f := by
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    rw [data_hess, data_hess]
    exact d.reindex f
  diagonal {I} _ _ i a b := by
    let := Fintype.ofFinite I
    rw [PairData.diff, data_hess]
    change |d.euler I (axis _) (axis _) - QEuler.corr _ _ (axis _) (axis _)| ≤ _
    rw [diag_entry, corr_diag]
    exact d.second _ _
  disjoint {I} _ _ {i j} h a b := by
    let := Fintype.ofFinite I
    rw [PairData.diff, data_hess]
    change d.euler I (axis _) (axis _) - QEuler.corr _ _ (axis _) (axis _) = _
    rw [d.disjoint_entry h, d.corr_disjoint h, sub_self]

end Hessian

def centered (ω : d.p.n.Ω) := d.p.n.ξ ω - d.q.tr / 2

private theorem budget : ∃ b : ℝ, 0 < b ∧
    d.p.r.Ω.Budget d.centered b (.refl Bool) (d.p.r.layer d.T d.η) := by
  let C := ∫ ω, d.p.r.layer d.T d.η ω *
    d.p.r.Ω.tally d.centered (.refl Bool) ω ^ 2 ∂(d.p.r.Ω.power Bool).μ
  obtain ⟨b,hb⟩ := exists_gt (max 0 (C / (Fintype.card Bool * d.m)))
  have hm : (∫ ω, d.p.r.layer d.T d.η ω ∂(d.p.r.Ω.power Bool).μ) = d.m :=
    d.p.r.layer_mass _ _
  have hc := d.p.r.layer_cont d.η d.T
  refine ⟨b, (le_max_left ..).trans_lt hb, hc, d.p.r.layer_nonneg _ _, ?_, ?_⟩
  · have hp : d.p.r.Ω.pay d.p.n.ξ (.refl Bool) (d.p.r.layer d.T d.η) = d.m * d.q.tr := by
      rw [Samples.pay_sum d.p.n.square _ hc, HMat.tr_fintype, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => d.first_integral a)
    change d.p.r.Ω.pay d.centered _ _ = 0
    unfold centered
    rw [Samples.pay_shift d.p.n.square _ hc, hp, hm, Fintype.card_bool]
    push_cast
    ring
  · rw [hm, mul_assoc]
    exact (div_le_iff₀ (mul_pos (by positivity) d.m_pos)).mp
      ((le_max_right ..).trans hb.le)

theorem sites [s.EndpointLaw] : ∃ v : Site s, v.Laws ∧ v.P.err = d.δ := by
  obtain ⟨b,hb,hu⟩ := d.budget
  have hm : MemLp d.centered 2 d.p.r.Ω.μ := d.p.n.square.sub (memLp_const _)
  refine ⟨⟨d.p.r, d.pair, fun I _ _ => d.joint I, d.data, d.p.n.ξ, b⟩, ?_, rfl⟩
  exact
    { score := d.p.score
      pair := d.p.profile d.stead d.pos d.le
      joint I _ _ := d.p.profile (d.steadJoint I) d.pos d.le
      m_pos := d.m_pos
      boxT _ _ _ := rfl
      boxK I _ _ := d.p.r.high_box_dist I _ _
      mass I _ _ := d.mass I
      rectK := d.rectK
      rectT := d.rect
      laws := d.laws
      q_nonneg := d.hit.nonneg
      q_le := d.hit.le
      off := d.hit.off
      pair_zero := d.hit.helm
      hess I _ _ := by
        change Hess.atZero (d.joint I).mass = (d.joint I).mass 0 • d.data.hess I
        rw [data_hess, euler, mass, smul_inv_smul₀ (pow_pos d.m_pos _).ne']
      budget_pos := hb
      pair_budget := hu
      joint_budget I _ _ := (d.p.r.row d.T d.η I).budget hm hu
      tight := d.hit.tight }

end Fleet
end OAI.NumberTheory.BSD.RADCOM.C10.Isle
