module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Hess
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Rays
public import OAI.NumberTheory.BSD.RADCOM.HMat.Euler
import OAI.NumberTheory.BSD.RADCOM.C10.Var.HessAPI
import OAI.NumberTheory.BSD.RADCOM.HMat.Smooth

/-!
# The drift of the telescope

The allowed rays are in raw coordinates. After centering, to first
order these become a common drift plus the constant-field directions
of the DualVar inequality, with twist transformed by the center.
We compute the drift of the whole telescope.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Drift
open Set Filter Topology DualVar
open scoped RealInnerProductSpace

variable {D : Type}

abbrev Pair (D : Type) := QCol D × ℝ
abbrev Space (D : Type) := HMat D × Pair D

def raw (g : HMat D) (q : Space D) : Space D :=
  (q.1, q.2.1, q.2.2 - g.quad q.2.1)

def centered (g : HMat D) (q : Space D) : Space D :=
  (q.1, q.2.1, q.2.2 + g.quad q.2.1)

def wind (a : ℝ) (g Y : HMat D) (p : Pair D) : Pair D :=
  (a⁻¹ • (Y.mat * (g.mat * p.1)), a⁻¹ * Y.quad (g.mat * p.1))


lemma raw_centered (g : HMat D) (q : Space D) : raw g (centered g q) = q := by
  simp [raw, centered]

lemma centered_raw (g : HMat D) (q : Space D) : centered g (raw g q) = q := by
  simp [raw, centered]

lemma lipAt_raw (g : HMat D) (q : Space D) : LipAt (raw g) q :=
  ContDiffAt.lipAt (by unfold raw; fun_prop)

lemma lipAt_centered (g : HMat D) (q : Space D) : LipAt (centered g) q :=
  ContDiffAt.lipAt (by unfold centered; fun_prop)

lemma hasDerivAt_ray {a : ℝ} (ha : a ≠ 0) (g Y : HMat D) (v : QCol D) (q : Space D) :
    HasDerivAt
      (fun t : ℝ =>
        centered g (raw g q + t • (Y, dir a Y (a⁻¹ • (g.mat * q.2.1) + v))))
      (Y, wind a g Y q.2 + dir a Y v) 0 := by
  let w := a⁻¹ • (g.mat * q.2.1) + v
  let u : Space D := (0, 0, g.quad (Y.mat * w))
  let d := (Y, wind a g Y q.2 + dir a Y v)
  have he (t : ℝ) : centered g (raw g q + t • (Y, dir a Y w)) =
      q + t • d + (t^2) • u := by
    refine Prod.ext (by simp [centered, raw, d, u]) (Prod.ext ?_ ?_)
    · simp [centered, raw, d, u, dir, w, wind, QMat.mul_add]
    · simp only [centered, raw, d, u, dir, wind, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        Prod.fst_add, Prod.smul_fst]
      rw [g.quad_add, g.quad_smul, g.inner_mul_comm, real_inner_smul_left,
        real_inner_comm]
      unfold w
      rw [Y.quad_add, Y.quad_smul, QMat.mul_add, QMat.mul_smul, real_inner_smul_left,
        inner_add_right, real_inner_smul_right, ← Y.quad_eq_inner]
      field_simp
      ring
  simp_rw [show a⁻¹ • (g.mat * q.2.1) + v = w from rfl, he]
  simpa [d, sq] using! (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add q).add
    (((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' _)).smul_const u)


def rays (a : ℝ) : Set (Space D) :=
  {d | 0 ≤ d.1 ∧ ∃ w, d.2 = dir a d.1 w}

variable [Finite D]

lemma spans_rays [Nonempty D] {a : ℝ} (ha : a ≠ 0) : Spans (rays (D := D) a) := by
  constructor
  · rintro d t ⟨hd, w, hw⟩ ht
    refine ⟨smul_nonneg ht hd, w, ?_⟩
    rw [Prod.smul_snd, hw]
    exact Prod.ext (by simp [dir]) (by simp [dir]; ring)
  let S := Submodule.span ℝ (rays (D := D) a)
  have h (Y : HMat D) (hY : 0 ≤ Y) (w) : (Y, dir a Y w) ∈ S :=
    Submodule.subset_span ⟨hY, w, rfl⟩
  have hZ (Y : HMat D) : (Y, 0) ∈ S := by
    simpa [dir] using S.sub_mem
      (h (‖Y‖ • 1) (smul_nonneg (norm_nonneg Y) zero_le_one) 0)
      (h _ (sub_nonneg.mpr Y.le_norm_smul_one) 0)
  have hx (x : QCol D) : (0, x, -a * ‖x‖ ^ 2) ∈ S := by
    simpa [dir] using S.sub_mem (h 1 zero_le_one x) (hZ 1)
  have ht : (0, 0, -a + -a) ∈ S := by
    obtain ⟨i⟩ := ‹Nonempty D›
    simpa using S.add_mem (hx (QMat.unitCol i)) (hx (-(QMat.unitCol i)))
  have ht' (t : ℝ) : (0, 0, t) ∈ S := by
    have ha' : -a + -a ≠ 0 := by intro he; apply ha; linarith
    simpa [div_mul_cancel₀ _ ha'] using S.smul_mem (t / (-a + -a)) ht
  rw [eq_top_iff]
  rintro ⟨Y, x, t⟩ -
  change (Y, x, t) ∈ S
  convert S.add_mem (hZ Y) (S.add_mem (ht' (t - (-a * ‖x‖ ^ 2))) (hx x)) using 1
  simp


def phi (m : HMat D → ℝ) (g : HMat D) (q : Space D) : ℝ :=
  fderiv ℝ m q.1 q.2.1.cov + m q.1 * (q.2.2 - ⟪g, q.2.1.cov⟫)

def psiAux (a : ℝ) (g Y : HMat D)
    (m : ℝ) (F : HMat D →L[ℝ] ℝ) (H : QEuler D) (p : Pair D) : ℝ :=
  let X := p.1.cov
  let X' := fderiv ℝ QMat.cov p.1 (wind a g Y p).1
  F X' + H Y X +
    (m * ((wind a g Y p).2 - ⟪g, X'⟫) + (p.2 - ⟪g, X⟫) * F Y) -
    ⟪g, Y⟫ * (F X + m * (p.2 - ⟪g, X⟫))

def psi (m : HMat D → ℝ) (a : ℝ) (g Y : HMat D) (q : Space D) : ℝ :=
  psiAux a g Y (m q.1) (fderiv ℝ m q.1) (fderiv ℝ (fderiv ℝ m) q.1) q.2

def correction (m : HMat D → ℝ) (a : ℝ) (g : HMat D) (U : Ultrafilter (HMat D)) :
    QEuler D :=
  Hess.along m U - m 0 • QEuler.corr a⁻¹ g

variable {m : HMat D → ℝ} {U : Ultrafilter (HMat D)}

lemma lipAt_phi (hm : LipAt m 0) (hr : Hess.Reg m) (g : HMat D) :
    ∀ᶠ Z in 𝓝 0, ∀ p, LipAt (phi m g) (Z, p) := by
  filter_upwards [hm.eventually, hr.lipAt.eventually] with Z hmZ hf p
  have hc : LipAt (fun q : Space D => q.2.1.cov) (Z,p) :=
    ContDiffAt.lipAt (by fun_prop)
  exact ((hf.comp_of_eq LipAt.id.fst rfl).clm_apply hc).add
    ((hmZ.comp_of_eq LipAt.id.fst rfl).mul
      (LipAt.id.snd.snd.sub ((innerSL ℝ g).lipAt.comp hc)))

local notation "𝕌" => (U : Filter (HMat D))


lemma phi_drift (hU : Hess.Generic U) (hr : Hess.Reg m) (a : ℝ) (g Y : HMat D) :
    ∀ᶠ Z in 𝕌, ∀ p, fderiv ℝ (phi m g) (Z,p) (Y, wind a g Y p) -
      ⟪g, Y⟫ * phi m g (Z,p) = psi m a g Y (Z,p) := by
  filter_upwards [hr.diff.filter_mono hU.near, hU.rademacher hr.lip] with Z hm hH p
  have h := hasFDerivAt_id (𝕜 := ℝ) (Z,p)
  have hc := (QMat.contDiff_cov.differentiable one_ne_zero p.1).hasFDerivAt.comp
    (Z,p) h.snd.fst
  have hf := (((hH.hasFDerivAt.comp (Z,p) h.fst).clm_apply hc).add
    ((hm.hasFDerivAt.comp (Z,p) h.fst).mul
      (h.snd.snd.sub ((innerSL ℝ g).hasFDerivAt.comp _ hc)))).fderiv
  change fderiv ℝ (phi m g) (Z,p) = _ at hf
  rw [hf]
  rfl

private lemma _root_.Filter.Tendsto.evalCL
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {l : Filter ι} {f : ι → E →L[ℝ] F} {f₀}
    {x : ι → E} {x₀} (hf : Tendsto f l (𝓝 f₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => f i (x i)) l (𝓝 (f₀ x₀)) := by
  have hc : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) := by fun_prop
  exact (hc.tendsto _).comp (hf.prodMk_nhds hx)

omit [Finite D] in
lemma tendsto_psiAux (a : ℝ) (g Y : HMat D) {α : Type*} {l : Filter α}
    {u : α → ℝ} {u₀} {F : α → HMat D →L[ℝ] ℝ} {F₀} {H : α → QEuler D} {H₀}
    {p : α → Pair D} {p₀}
    (hu : Tendsto u l (𝓝 u₀)) (hf : Tendsto F l (𝓝 F₀)) (hh : Tendsto H l (𝓝 H₀))
    (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun i => psiAux a g Y (u i) (F i) (H i) (p i)) l
      (𝓝 (psiAux a g Y u₀ F₀ H₀ p₀)) := by
  have hx := (QMat.contDiff_cov (n := 1)).continuous.continuousAt.tendsto.comp hp.fst_nhds
  have hw := (show Continuous (wind a g Y) by unfold wind; fun_prop).continuousAt.tendsto.comp hp
  have hx' := ((QMat.contDiff_cov.continuous_fderiv
    one_ne_zero).continuousAt.tendsto.comp hp.fst_nhds).evalCL hw.fst_nhds
  have ht := hp.snd_nhds.sub ((innerSL ℝ g).continuous.continuousAt.tendsto.comp hx)
  have ht' := hw.snd_nhds.sub ((innerSL ℝ g).continuous.continuousAt.tendsto.comp hx')
  exact (((hf.evalCL hx').add ((hh.evalCL tendsto_const_nhds).evalCL hx)).add
    ((hu.mul ht').add (ht.mul (hf.evalCL tendsto_const_nhds)))).sub
    (tendsto_const_nhds.mul ((hf.evalCL hx).add (hu.mul ht)))

omit [Finite D] in
lemma continuous_psi (a : ℝ) (g Y Z : HMat D) :
    Continuous (fun p => psi m a g Y (Z,p)) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_psiAux a g Y
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_id

omit [Finite D] in
lemma corr (b : ℝ) (g Y : HMat D) (x : QCol D) :
    QEuler.corr b g x.cov Y =
      ⟪g, x.cov⟫ * ⟪g, Y⟫ - b * Y.quad (g.mat * x) := by
  rw [QEuler.corr_apply, ← Y.inner_cov, real_inner_comm _ Y,
    HMat.inner_eq_tr (g.mat * x).cov Y]
  simp [QMat.mul_assoc]

lemma tendsto_psi (hU : Hess.Generic U) (hr : Hess.Reg m) (a : ℝ) (g Y : HMat D)
    (h : ∀ X, fderiv ℝ m 0 X = m 0 * ⟪g, X⟫) (p : Pair D) :
    Tendsto (psi m a g Y) (𝕌 ×ˢ 𝓝 p) (𝓝 (correction m a g U p.1.cov Y)) := by
  have he : psiAux a g Y (m 0) (fderiv ℝ m 0) (Hess.along m U) p =
      correction m a g U p.1.cov Y := by
    change _ = Hess.along m U _ _ - m 0 * QEuler.corr _ g p.1.cov Y
    rw [hr.along_symm hU, corr]
    simp only [psiAux, h, wind]
    ring
  rw [← he]
  have hZ : Tendsto Prod.fst (𝕌 ×ˢ 𝓝 p) (𝓝 0) := tendsto_fst.mono_right hU.near
  exact tendsto_psiAux a g Y (hr.diff.self_of_nhds.continuousAt.tendsto.comp hZ)
    (hr.lipAt.continuousAt.tendsto.comp hZ)
    ((hr.tendsto_along hU).comp tendsto_fst) tendsto_snd

end OAI.NumberTheory.BSD.RADCOM.C10.Drift
