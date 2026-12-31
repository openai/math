module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.FirstOrder
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Field

/-!
# First-order basics

Evaluation preserves smooth periodic sections; the principal symbol is smooth
and compatible. Also defines the raw differential operator on Fourier arrays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.Micro
local notation "ii" => Complex.I

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma SmoothPer.parts {f : V 3 → E} (h : SmoothPer f) : SmoothPer (parts3 f) :=
  ⟨contDiff_pi.mpr fun i => h.cd.pd i (by simp), fun _ _ => funext fun i => h.per.pd i ..⟩

namespace FirstOrder

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma cd_mtx_of_cd [Axis E] [Axis F] {u : X → E → F}
    (hu : ∀ y, ContDiff ℝ ∞ (fun x => u x y)) :
    ContDiff ℝ ∞ (fun x => mtx (u x)) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_mtx fun _ => (hu _).contDiffAt

lemma cd_uncurry {u : ℝ → V 3 → E → F}
    (hu : ContDiff ℝ ∞ (fun z : V 4 × E => u (z.1 0) (sp z.1) z.2))
    {t : X → ℝ} {x : X → V 3} {y : X → E}
    (ht : ContDiff ℝ ∞ t) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun z => u (t z) (x z) (y z)) := by
  simpa only [Function.comp_def, tx_zero, sp_tx] using
    hu.comp ((ht.tx hx).prodMk hy)

end

lemma lin_long (η : V 3) : IsLinearMap ℝ (long3 (E := E) η) :=
  ⟨fun _ _ => funext fun _ => smul_add .., fun _ _ => funext fun _ => smul_comm ..⟩

lemma lin_long_freq (u : E) : IsLinearMap ℝ (fun η => long3 η u) :=
  ⟨fun _ _ => funext fun _ => add_smul .., fun _ _ => funext fun _ => mul_smul ..⟩

variable {D : FirstOrder E F}

namespace Regular

variable (h : D.Regular)
include h

lemma smoothPer_eval (t) {f} (hf : SmoothPer f) : SmoothPer (D.eval t f) :=
  SmoothPer.add
    (hf.map (cd_uncurry h.cd_K contDiff_const contDiff_fst contDiff_snd) (h.per_K t))
    (hf.parts.map (cd_uncurry h.cd_L contDiff_const contDiff_fst contDiff_snd) (h.per_L t))

lemma lin_top (t x η) : IsLinearMap ℝ (D.top t x η) :=
  (((h.lin_L t x).mk' _).comp ((lin_long η).mk' _)).isLinear

lemma lin_top_freq (t x u) : IsLinearMap ℝ (fun η => D.top t x η u) :=
  (((h.lin_L t x).mk' _).comp ((lin_long_freq u).mk' _)).isLinear

end Regular

lemma Good.section_eval {Y : Mfd 3} [Pack Y] [Turns E] [Turns F] {a : Auxiliary Y}
    (h : D.Good a) (t) {r} (hr : r ≤ 0.9) {f} (hf : SectionAt a r f) :
    SectionAt a r (D.eval t f) :=
  ⟨h.smoothPer_eval t hf.toSmoothPer, h.eval_coh t hr hf.cd hf.coh⟩

variable [Axis E] [Axis F]

def «next» (D : FirstOrder E F) (t : ℝ) (z : PS 3) : MatC E F := mtx (D.K t z.1)

lemma Regular.cd_principal (h : D.Regular) (t) : ContDiff ℝ ∞ (D.principal t) := by
  unfold principal top
  apply ContDiff.fun_smul contDiff_const
  apply cd_mtx_of_cd; intro u
  refine cd_uncurry h.cd_L contDiff_const contDiff_fst (contDiff_pi.mpr fun i => ?_)
  change ContDiff ℝ ∞ (fun z : PS 3 => z.2 i • u)
  exact (contDiff_pi.mp contDiff_snd i).fun_smul contDiff_const

lemma Symbolic.synced {Y : Mfd 3} [Pack Y] [Turns E] [Turns F] [Body E] [Body F] {a : Auxiliary Y}
    (h : D.Symbolic a) (t) {r} (hr : r ≤ 0.9) :
    Synced r (a.bundle E) (a.bundle F) (D.principal t) := by
  intro i j z hz _
  have he := congrArg Prod.snd (jumpP_inv i j z)
  change (Pack.jmat i j (Pack.move j i (Pack.move i j z.1)))ᵀ *ᵥ (jumpP i j z).2 = z.2 at he
  rw [Pack.move_inv] at he
  rw [principal, principal, Matrix.mul_smul, Matrix.smul_mul, a.cmat_bundle,
    a.cmat_bundle, mtx_mul (rotate _).isLinear, mtx_mul (h.lin_top ..)]
  refine congrArg (fun f => ii • mtx f) (funext fun u => ?_)
  rw [jumpP_fst, ← h.top_rotate t (hz.mono hr), he]

/-! ## Array realization -/

variable (E) in
def gradSym (η : V 3) : MatC E (Sp3 E) := ii • mtx (long3 η)

variable (E) in
def gradOp : FOp 3 (Idx E) (Idx (Sp3 E)) := mmulOp (fun k => gradSym E (freq k))

def raw (D : FirstOrder E F) (t : ℝ) : FOp 3 (Idx E) (Idx F) :=
  vmulOp (fun x => mtx (D.K t x)) +
  vmulOp (fun x => mtx (D.L t x)) ∘ₗ gradOp E

lemma Regular.principal_eq (h : D.Regular) (t z) :
    D.principal t z = mtx (D.L t z.1) * gradSym E z.2 := by
  rw [gradSym, Matrix.mul_smul, mtx_mul (h.lin_L ..)]; rfl

lemma vdiff_parse {f : V 3 → E} (hf : SmoothPer f) (i) :
    vdiffOp i (parse f) = parse (pd i f) := by
  rw [parse_eq, parse_eq, ← vanalyze_pd hf.encoded.per (hf.encoded.cd.of_le (by simp))]
  congr 1
  funext x
  rw [pd, fderiv_fun_comp x enc.differentiableAt (hf.diff x), enc.fderiv]; rfl

lemma gradSym_mulVec (η) (v : CV E) (i : Fin 3) (j : Idx E) :
    (gradSym E η *ᵥ v) (i, j) = ii * η i * v j := by
  classical
  rw [gradSym, Matrix.smul_mulVec, Pi.smul_apply]
  change ii * ∑ k, ↑(coords (η i • unitV k) j) * v k = _
  simp [coords_unitV, Pi.single_apply, apply_ite Complex.ofReal, mul_assoc]

lemma grad_parse {f : V 3 → E} (hf : SmoothPer f) :
    gradOp E (parse f) = parse (parts3 f) := by
  funext ⟨k, i, j⟩
  change vecAt k (gradOp E (parse f)) (i,j) = parse (pd i f) (k,j)
  rw [gradOp, vecAt_mmulOp, gradSym_mulVec, ← vdiff_parse hf, vdiffOp_apply]; rfl

lemma Regular.raw_parse (h : D.Regular) (t) {f} (hf : SmoothPer f) :
    D.raw t (parse f) = parse (D.eval t f) := by
  rw [raw, LinearMap.add_apply, LinearMap.comp_apply, grad_parse hf,
    vmul_parse (h.lin_K t) _ hf, vmul_parse (h.lin_L t) _ hf.parts, ← map_add]
  · rfl
  · exact (cd_mtx_of_cd (fun _ =>
      cd_uncurry h.cd_L contDiff_const contDiff_id contDiff_const)).continuous
  · exact (cd_mtx_of_cd (fun _ =>
      cd_uncurry h.cd_K contDiff_const contDiff_id contDiff_const)).continuous

end FirstOrder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
