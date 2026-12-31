module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac

/-!
# Pocket units and invariance

We verify the formulas of `PocketTheory`. The change of units is diagonal
on velocities; for reversal we differentiate the chart identity to
obtain the corresponding formula on metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Pocket

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Filter
open scoped Matrix

section

variable [Zoom]
local notation "V" => KV 4

variable (b : Ann K)

/-! ### Affine formulas -/

public lemma affine :
    b.pocket = fun q =>
      ![0,0,b.pdag,0] + Matrix.diagonal b.pocketDiag *ᵥ q := by
  ext q i
  rw [Pi.add_apply, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [Ann.pocket, Ann.pocketDiag, Ann.atDepth] <;> ring

public lemma translate (q v : V) :
    b.pocket (q+v) = b.pocket q + Matrix.diagonal b.pocketDiag *ᵥ v := by
  simp only [affine, Matrix.mulVec_add, add_assoc]

public lemma hol {S} : Hol b.pocket S := by
  rw [affine]
  exact .add (.const _) (Hol.id.linear (Matrix.toLin' _))

lemma jac_pocket (q : V) : jac b.pocket q = Matrix.diagonal b.pocketDiag := by
  rw [affine, jac_affine]

public lemma flip_affine : flip = fun q : V => reversal *ᵥ q := by
  ext q i
  rw [reversal, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [flip]

public lemma reversal_mul : reversal * reversal = (1 : KMat 4 4) := by
  rw [reversal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

lemma rev_affine : AxK.rev = fun q : V => AxK.revM *ᵥ q := by
  ext q i
  rw [AxK.revM, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [AxK.rev, vec4]

lemma rev_mul : AxK.revM * AxK.revM = (1 : KMat 4 4) := by
  rw [AxK.revM, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [vec4]

variable {b} {w : ℝ}

/-! ### Translations -/

lemma slide_metric (h : b.Regular w) {q} (hq : q ∈ b.pocketBand) (t z) :
    b.gPocket (slide t z q) = b.gPocket q := by
  have e : b.pocket (slide t z q) =
      slide (b.pocketDiag 0 * t) (b.pocketDiag 1 * z) (b.pocket q) := by
    rw [slide, translate, slide]
    congr 1
    ext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp
  rw [Ann.gPocket, Ann.gPocket, pull, pull, jac_pocket, jac_pocket, e, h.g_slide hq]

lemma deck_metric (h : b.Regular w) {q} (hq : q ∈ b.pocketBand) {v} (hv : Turn v) :
    b.gPocket (q + Pi.single 3 (b.a * v)) = b.gPocket q := by
  have d : Deck (Pi.single 3 v) := by
    simpa [Deck] using And.intro (show Turn 0 by simp [Turn]) hv
  rw [Ann.gPocket, Ann.gPocket, pull, pull, jac_pocket, jac_pocket, translate,
    Matrix.diagonal_mulVec_single, show b.pocketDiag 3 = b.a⁻¹ from rfl,
    inv_mul_cancel_left₀ h.a.pos.ne', h.g_deck _ d]
  exact hq

/-! ### Chart pullback -/

public lemma band_near {b : Spine K} {q} (hq : q ∈ b.band) : NearZ q b.band := by
  have h : 0 < b.wide - |q 2 - b.p₀| := sub_pos.mpr hq
  obtain ⟨p,l⟩ := exists_low h.ne'
  refine ⟨p, fun r hr => ?_⟩
  exact (abs_sub_le (r 2) (q 2) b.p₀).trans_lt (lt_sub_iff_add_lt.mp
    ((((mem_disc.mp hr).apply 2).abs_lt l).trans_eq (abs_of_pos h)))

lemma hol_chart_at (h : b.Regular w) {q} (hq : q ∈ b.pocketBand) :
    HolAt b.chart (b.pocket q) := ⟨_, h.chart_reg.hol _ hq⟩

variable [ArcTheory]

public lemma pocketBand_near {q} (hq : q ∈ b.pocketBand) : NearZ q b.pocketBand := by
  obtain ⟨p,hp⟩ := band_near (show b.pocket q ∈ b.band from hq)
  obtain ⟨r,hr⟩ := (show HolAt b.pocket q from ⟨0,hol b⟩).contAtZ p
  exact ⟨r, fun _ hx => hp (hr hx)⟩

public lemma chart_hol (h : b.Regular w) {q} (hq : q ∈ b.pocketBand) :
    HolAt b.pocketChart q := (hol_chart_at h hq).comp ⟨0, hol b⟩

lemma jac_chart (h : b.Regular w) {q} (hq : q ∈ b.pocketBand) :
    jac b.pocketChart q = jac b.chart (b.pocket q) * Matrix.diagonal b.pocketDiag := by
  rw [Ann.pocketChart, jac_comp (hol_chart_at h hq) ⟨0, hol b⟩, jac_pocket]

lemma pull_metric (h : b.Regular w) {q} (hq : q ∈ b.pocketBand) :
    b.gPocket q = (b.pocketUnit ^ 2)⁻¹ • pull b.gCart b.pocketChart q := by
  rw [Ann.pocketChart, pull_comp _ (hol_chart_at h hq) ⟨0, hol b⟩,
    Ann.gPocket, pull, Spine.g, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Spine.pocketUnit, div_pow, inv_div, div_eq_mul_inv]
  rfl

/-! ### Reversal -/

public lemma chart_flip (h : b.Regular w) {q} (hq : q ∈ b.pocketBand) :
    jac b.pocketChart (flip q) = AxK.revM * jac b.pocketChart q * reversal := by
  have e : b.pocketChart ∘ flip =ᶠ[nhdsZ q] AxK.rev ∘ b.pocketChart :=
    (mem_nhdsZ.mpr (pocketBand_near hq)).mono fun _ hx => h.pocket_flip hx
  have j := jac_congr e
  have hf : HolAt flip q := by
    rw [flip_affine]
    exact HolAt.id.linear (Matrix.toLin' reversal)
  have hr : HolAt AxK.rev (b.pocketChart q) := by
    rw [rev_affine]
    exact HolAt.id.linear (Matrix.toLin' AxK.revM)
  rw [jac_comp (chart_hol h (show flip q ∈ b.pocketBand from hq)) hf,
    jac_comp hr (chart_hol h hq),
    show jac flip q = reversal by rw [flip_affine, jac_mulVec_const],
    rev_affine, jac_mulVec_const] at j
  rw [← j, Matrix.mul_assoc, reversal_mul, Matrix.mul_one]

lemma flip_metric (h : b.Regular w) {q} (hq : q ∈ b.pocketBand) :
    b.gPocket (flip q) = reversal * b.gPocket q * reversal := by
  have hr : AxK.ReversibleAt b.gCart (b.pocketChart q) := h.rev (h.toCharted.into (show b.pocket q ∈ b.band from hq))
  have rev : ∀ A : KMat 4 4, AxK.revM * (AxK.revM * A) = A := by
    intro A
    rw [← Matrix.mul_assoc, rev_mul, Matrix.one_mul]
  rw [pull_metric h (show flip q ∈ b.pocketBand from hq), pull_metric h hq, pull, pull,
    chart_flip h hq, h.pocket_flip hq, hr, Matrix.transpose_mul, Matrix.transpose_mul,
    show reversalᵀ = (reversal : KMat 4 4) from Matrix.diagonal_transpose _,
    show AxK.revMᵀ = (AxK.revM : KMat 4 4) from Matrix.diagonal_transpose _,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc, rev]

end

public theorem theory [ArcTheory] : PocketTheory where
  jac_pocket := jac_pocket
  jac_pocketChart := jac_chart
  pocket_pull := pull_metric
  pocket_slide := slide_metric
  pocket_deck := deck_metric
  pocket_flip_metric := flip_metric

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.Pocket.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Pocket
