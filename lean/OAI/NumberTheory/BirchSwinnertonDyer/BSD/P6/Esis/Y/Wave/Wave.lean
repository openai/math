module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.PondCurve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Scaling

/-!
# The cubic over the packet ring

We remove the weight of elliptic functions by scaling via
a chosen marking. This produces our short cubic model,
and marked points on it.

We prove separation in the analytic uniformization:
comparing evaluation points of the modular curve, in particular
their coefficients of the cubic, determines a modular transformation.
Then the markings also match, comparing marked points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave

open BSD.Modular GF Auto
open Polar Edge Filter _root_.Topology Topology WeierstrassCurve
open Garden (Tall)
open scoped UpperHalfPlane

variable {D : ℕ} [Tall D]

/-- Everywhere regular nonvanishing weight -1 scale. -/
def scale (M : Label D) : Mer :=
  (Ell.gauge (M.val 0))⁻¹

lemma wt_scale : Weight D (-1) (fun g => scale g.gl) :=
  (Ell.wt_gaugeRow 0).inv

lemma gauge_ne (M : Label D) (τ : ℍ) : Ell.gauge (M.val 0) τ ≠ 0 :=
  Ell.gauge_nz (by
    rw [show addOrderOf (M.val 0) = D from Ell.order_row (GL2.gl.symm M) 0]
    exact Tall.min D) τ

lemma hol_scale (M : Label D) : (scale M).Hol :=
  Mer.hol_inv (gauge_ne M)

lemma scale_ne (M : Label D) (τ : ℍ) : scale M τ ≠ 0 := by
  rw [scale,Mer.inv_apply]
  exact inv_ne_zero (gauge_ne M τ)

lemma scale_switch (M : Label D) (γ : Mob) (τ : ℍ) :
    scale (tag γ M) (γ • τ) = (den γ τ)⁻¹ * scale M τ := by
  have e := wt_scale.slash_apply (fun _ => hol_scale _) (GL2.gl.symm (tag γ M)) γ τ
  change scale _ _ = _ * scale (tag γ M * incl D (Esis.red D γ)) τ at e
  rwa [zpow_neg,zpow_one,show tag γ M * _ = M by simp [tag]] at e

/-- Normalization of a holomorphic packet of nonnegative weight. -/
def norm (n : ℕ) (f : Label D → Mer) (hw : Weight D n (fun g => f g.gl))
    (hr : ∀ M, (f M).Hol) : Shore D :=
  Shore.mk (fun M => scale M ^ n * f M) (by simpa using (wt_scale.pow n).mul hw)
    (fun M τ => ((hol_scale M τ).pow n).mul (hr M τ))

lemma eval_norm (n : ℕ) (f : Label D → Mer) (hw hr) (M) (τ : ℍ) :
    Shore.eval M τ (norm n f hw hr) = scale M τ ^ n * f M τ := by
  rw [norm, Shore.eval_coe, Shore.mer_mk]
  exact (((hol_scale M τ).spec.pow n).mul (hr M τ).spec).eq

/-- Elliptic curve over the modular curve. -/
def model (D : ℕ) [Tall D] : WeierstrassCurve (Shore D) :=
  ⟨0,0,0,norm 4 (fun _ => Ell.A) (Ell.wt_A.lift_const D) (fun _ => Ell.hol_A),
    norm 6 (fun _ => Ell.B) (Ell.wt_B.lift_const D) (fun _ => Ell.hol_B)⟩

instance : (model D).IsShortNF := ⟨rfl,rfl,rfl⟩

lemma a4 (M : Label D) (τ : ℍ) :
    Shore.eval M τ (model D).a₄ = scale M τ ^ 4 * Ell.A τ := by
  simp only [model, eval_norm]

lemma a6 (M : Label D) (τ : ℍ) :
    Shore.eval M τ (model D).a₆ = scale M τ ^ 6 * Ell.B τ := by
  simp only [model, eval_norm]

lemma scaling (M : Label D) (τ : ℍ) :
    Scaling (Ell.short τ) ((model D).map (Shore.eval M τ)) (.id ℂ) (scale M τ) :=
  ⟨scale_ne M τ,a4 M τ,a6 M τ⟩

instance {R : Type} [CommRing R] (f : Shore D →+* R) : ((model D).map f).IsShortNF :=
  ⟨map_zero f,map_zero f,map_zero f⟩

instance : (model D).IsElliptic := by
  refine ⟨Shore.unit_of_eval (fun M z hz => ?_)⟩
  rw [← map_Δ]
  exact ((scaling M ⟨z,hz⟩).elliptic.mp inferInstance).isUnit.ne_zero

def markX (P : Tile D) : Shore D :=
  norm 2 (fun M => Ell.X (display M P)) (Ell.wt_X P) (fun _ => Ell.hol_X _)

def markY (P : Tile D) : Shore D :=
  norm 3 (fun M => Ell.Y (display M P)) (Ell.wt_Y P) (fun _ => Ell.hol_Y _)

lemma eval_markX (P : Tile D) (M) (τ : ℍ) :
    Shore.eval M τ (markX P) = scale M τ ^ 2 * Ell.X (display M P) τ :=
  eval_norm ..

lemma eval_markY (P : Tile D) (M) (τ : ℍ) :
    Shore.eval M τ (markY P) = scale M τ ^ 3 * Ell.Y (display M P) τ :=
  eval_norm ..

omit [Tall D] in
lemma display_ne (M) {P : Tile D} (h : P ≠ 0) : display M P ≠ 0 := by simpa

lemma mark_eq {P : Tile D} (hp : P ≠ 0) :
    (model D).toAffine.Equation (markX P) (markY P) := by
  rw [Affine.equation_iff]
  apply Shore.eval_inj 1
  intro z hz
  let τ : ℍ := ⟨z,hz⟩
  simp only [map_add,map_mul,map_pow]
  rw [eval_markX _ _ τ,eval_markY _ _ τ]
  exact (Affine.equation_iff ..).mp
    (((scaling 1 τ).equation ..).mpr (Ell.nonsingular_mark (display_ne 1 hp) τ).1)

/-- At a fixed τ, evaluation and scale determine the label. -/
lemma mark_separate {M N : Label D} (τ : ℍ)
    (he : Shore.eval M τ = Shore.eval N τ)
    (hs : scale M τ = scale N τ) : M = N := by
  have e (P : Tile D) : display M P = display N P := by
    by_cases hp : P = 0
    · simp [hp]
    apply Ell.mark_injective τ D
    rw [Ell.mark_eq (display_ne M hp),Ell.mark_eq (display_ne N hp),
      Affine.Point.some.injEq]
    constructor
    · apply mul_left_cancel₀ (pow_ne_zero 2 (scale_ne M τ))
      rw [← eval_markX,he,hs,eval_markX]
    · apply mul_left_cancel₀ (pow_ne_zero 3 (scale_ne M τ))
      rw [← eval_markY,he,hs,eval_markY]
  ext i j
  simpa [display_def] using congrFun (e (Pi.single i 1)) j

/-- Evaluation coordinates separate modulo the modular group. -/
lemma separate {M N : Label D} {τ σ : ℍ}
    (he : Shore.eval M τ = Shore.eval N σ) :
    ∃ γ : Mob, γ • τ = σ ∧ tag γ M = N ∧ den γ τ = scale M τ / scale N σ := by
  obtain ⟨γ,hγ,hd⟩ := Ell.separate (τ := τ) (τ' := σ) (s := scale M τ / scale N σ)
    (by rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ (scale_ne N σ)),
      mul_comm, ← a4, ← a4, he])
    (by rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ (scale_ne N σ)),
      mul_comm, ← a6, ← a6, he])
  subst σ
  refine ⟨γ,rfl,mark_separate (γ • τ) ?_ ?_,hd.symm⟩
  · rw [← he, ← mz_smul, Shore.eval_switch _ _ τ.im_pos]
  · rw [scale_switch,← hd, inv_div, div_mul_cancel₀ _ (scale_ne M τ)]

lemma pt_match {M N : Label D} {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : Shore.point M z = Shore.point N w) :
    ∃ γ : Mob, tag γ M = N ∧ mz γ z = w := by
  obtain ⟨γ,hτ,e,_⟩ := separate (τ := ⟨z,hz⟩) (σ := ⟨w,hw⟩) (congrArg Subtype.val h)
  exact ⟨γ,e,(mz_smul γ ⟨z,hz⟩).trans (congrArg _ hτ)⟩

lemma analytic_scale (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (scale M ∘ UpperHalfPlane.ofComplex) z :=
  hol_scale M ⟨z,hz⟩

lemma pt_inj (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    ∃ s ∈ 𝓝 z, Set.InjOn (Shore.point M) s := by
  let τ : ℍ := ⟨z,hz⟩
  have c : Continuous (scale M) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    simpa [Function.comp_def] using (analytic_scale M w.im_pos).continuousAt.comp
      UpperHalfPlane.continuous_coe.continuousAt
  have t : Tendsto (fun p : ℍ × ℍ => (p.1,p.2,scale M p.1 / scale M p.2))
      (𝓝 (τ,τ)) (𝓝 (τ,τ,1)) := by
    rw [← div_self (scale_ne M τ)]
    exact (continuous_fst.prodMk (continuous_snd.prodMk ((c.comp continuous_fst).div
      (c.comp continuous_snd) (fun _ => scale_ne M _)))).tendsto _
  have h := t.eventually (Ell.near_chart τ)
  rw [nhds_prod_eq] at h
  obtain ⟨s,hs,he⟩ := mem_prod_same_iff.mp h
  refine ⟨_,UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hs,?_⟩
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
  obtain ⟨γ,hγ,_,hd⟩ := separate (congrArg Subtype.val e)
  rw [he (a := (v,w)) ⟨hv,hw⟩ γ hγ hd,one_smul] at hγ
  rw [hγ]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Wave
