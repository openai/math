module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Lib.Quad
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analytic Kerr Wick model
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Lib

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ax Kerr

variable {a : ℝ} {p y : V 4}

namespace Hol

def root (z : ℂ) := z ^ (1/2 : ℂ)

lemma root_cast {x : ℝ} (h : 0 < x) : root x = √x := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h.le]
  push_cast; rfl

lemma root_cd {x : ℝ} (h : 0 < x) : ContDiffAt ℂ ω root x :=
  (analyticAt_id.cpow analyticAt_const (show (x : ℂ) ∈ Complex.slitPlane from Or.inl h)).contDiffAt

def spC (y : Z 4) : Z 3 := fun i => y i.succ
def radC (y : Z 4) := root (spC y ⬝ᵥ spC y)
def nC (y : Z 4) := (radC y)⁻¹ • spC y
def H (y : Z 4) := radC y - 1
def d (y : Z 4) := y 0 ^ 2 + H y ^ 2
def dv (y : Z 4) (w : V 4) := nC y ⬝ᵥ emb (sp w)
def dnC (y : Z 4) (w : V 4) :=
  (radC y)⁻¹ • (emb (sp w) - dv y w • nC y)
def bC (y : Z 4) := cross (nC y)
def X (y : Z 4) (w : V 4) := Complex.I * (H y * w 0 - y 0 * dv y w)
def TC (y : Z 4) (w : V 4) := (w 0 : ℂ)^2 + dv y w ^ 2

def sC (a : ℂ) := root (1-a^2)
def h (a : ℂ) := 1 + sC a
def rC (a : ℂ) (y : Z 4) := h a + d y
def DC (a : ℂ) (y : Z 4) := 2*sC a + d y
def SC (a : ℂ) (y : Z 4) := rC a y ^ 2 + a^2 * nC y 2 ^ 2

def qC (a : ℂ) (y : Z 4) (w : V 4) :=
  regular a (d y) (sC a) (DC a y) (rC a y + h a) (SC a y) (h a ^ 2 + a^2*nC y 2^2)
    (TC y w) (dnC y w ⬝ᵥ dnC y w) (bC y ⬝ᵥ bC y) (bC y ⬝ᵥ dnC y w) (X y w)

/-! ### Casting -/

lemma spC_emb (y : V 4) : spC (emb y) = emb (sp y) := rfl

lemma sp_pos (hy : y ∈ wickDom) : 0 < sp y ⬝ᵥ sp y := by
  rw [← rad_sq]; exact sq_pos_of_pos (wick_srad hy)

lemma radC_emb (hy : y ∈ wickDom) : radC (emb y) = srad y := by
  rw [radC, spC_emb, emb_dot, root_cast (sp_pos hy)]; rfl

lemma nC_emb (hy : y ∈ wickDom) : nC (emb y) = emb (unitDir y) := by
  rw [nC, radC_emb hy, spC_emb, ← Complex.ofReal_inv, Complex.coe_smul,
    unitDir, dir, map_smul]

lemma H_emb (hy : y ∈ wickDom) : H (emb y) = height y := by
  rw [H, radC_emb hy, height, Complex.ofReal_sub, Complex.ofReal_one]

lemma d_emb (hy : y ∈ wickDom) : d (emb y) = rho y := by
  rw [d, emb_apply, H_emb hy, rho_eq]; push_cast; rfl

lemma dv_emb (hy : y ∈ wickDom) (w : V 4) :
    dv (emb y) w = (dr y ⬝ᵥ w : ℝ) := by rw [dv, nC_emb hy, emb_dot, dr_sp]

lemma dnC_emb (hy : y ∈ wickDom) (w : V 4) : dnC (emb y) w = emb (dn y w) := by
  rw [dnC, radC_emb hy, dv_emb hy, nC_emb hy, ← Complex.ofReal_inv, Complex.coe_smul,
    Complex.coe_smul, dn_eq (wick_srad hy), map_smul, map_sub, map_smul]

lemma bC_emb (hy : y ∈ wickDom) : bC (emb y) = emb (b y) := by
  rw [bC, nC_emb hy]; funext i; rw [emb_apply]
  fin_cases i
  · exact (Complex.ofReal_neg _).symm
  · rfl
  · exact Complex.ofReal_zero.symm

lemma sC_emb (ha : |a| < 1) : sC a = s a := by
  rw [s, ← root_cast (one_sub_sq_pos ha)]
  push_cast; rfl

lemma h_emb (ha : |a| < 1) : h a = rplus a := by
  rw [h, sC_emb ha, rplus]; push_cast; rfl

lemma rC_emb (ha : |a| < 1) (hy : y ∈ wickDom) : rC a (emb y) = r a y := by
  rw [rC, h_emb ha, d_emb hy, r, Complex.ofReal_add]

lemma DC_emb (ha : |a| < 1) (hy : y ∈ wickDom) : DC a (emb y) = D a y := by
  rw [DC, sC_emb ha, d_emb hy, D]; push_cast; rfl

lemma SC_emb (ha : |a| < 1) (hy : y ∈ wickDom) : SC a (emb y) = S a y := by
  rw [SC, rC_emb ha hy, nC_emb hy, emb_apply, S]; push_cast; rfl

lemma qC_emb (ha : |a| < 1) (hy : y ∈ wickDom) : qC a (emb y) = q a y := by
  funext w
  rw [qC, d_emb hy, sC_emb ha, DC_emb ha hy, rC_emb ha hy, h_emb ha,
    SC_emb ha hy, nC_emb hy, emb_apply, dnC_emb hy, bC_emb hy, X, H_emb hy,
    emb_apply, TC, dv_emb hy, emb_dot, emb_dot, emb_dot]
  rw [q, rotForm, m, S₀, T, angularForm, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    dt_dotProduct, smul_eq_mul, smul_eq_mul]
  push_cast; rfl

/-! ### Analyticity -/

lemma dot {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f g : E → Z n} {p : E} (hf : ContDiffAt ℂ ω f p) (hg : ContDiffAt ℂ ω g p) :
    ContDiffAt ℂ ω (fun x => f x ⬝ᵥ g x) p :=
  ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg i)

lemma qC_cd (ha : |a| < 1) (hy : y ∈ wickDom) (w : V 4) :
    ContDiffAt ℂ ω (fun x : ℂ × Z 4 => qC x.1 x.2 w) (a, emb y) := by
  let x : ℂ × Z 4 := (a, emb y)
  have hf : ContDiffAt ℂ ω Prod.fst x := contDiffAt_fst
  have hg := contDiffAt_pi.mp (show ContDiffAt ℂ ω Prod.snd x from contDiffAt_snd)
  have hsp : ContDiffAt ℂ ω (fun x => spC x.2) x := contDiffAt_pi.mpr fun i => hg i.succ
  have hrad : ContDiffAt ℂ ω (fun x => radC x.2) x := by
    refine ContDiffAt.comp x ?_ (dot hsp hsp)
    dsimp only [x]
    rw [spC_emb, emb_dot]
    exact root_cd (sp_pos hy)
  have hi := hrad.inv (by
    change radC (emb y) ≠ 0
    rw [radC_emb hy]; exact Complex.ofReal_ne_zero.mpr (wick_srad hy).ne')
  have hn : ContDiffAt ℂ ω (fun x => nC x.2) x := hi.smul hsp
  have hH : ContDiffAt ℂ ω (fun x => H x.2) x := hrad.sub contDiffAt_const
  have hd : ContDiffAt ℂ ω (fun x => d x.2) x := ((hg 0).pow 2).add (hH.pow 2)
  have hv : ContDiffAt ℂ ω (fun x => dv x.2 w) x := dot hn contDiffAt_const
  have hdn : ContDiffAt ℂ ω (fun x => dnC x.2 w) x :=
    hi.smul (contDiffAt_const.sub (hv.smul hn))
  have hb : ContDiffAt ℂ ω (fun x => bC x.2) x := by
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiffAt_pi.mp hn 1).neg
    · exact contDiffAt_pi.mp hn 0
    · exact contDiffAt_const (c := 0)
  have hs : ContDiffAt ℂ ω (fun x => sC x.1) x := by
    refine ContDiffAt.comp x ?_ ((contDiffAt_const (c := 1)).sub (hf.pow 2))
    simpa using root_cd (one_sub_sq_pos ha)
  have hh : ContDiffAt ℂ ω (fun x => h x.1) x := contDiffAt_const.add hs
  have hr := hh.add hd
  have term := (hf.pow 2).mul ((contDiffAt_pi.mp hn 2).pow 2)
  unfold qC
  refine cd_regular hf hd hs ((contDiffAt_const.mul hs).add hd) (hr.add hh)
    ((hr.pow 2).add term) ((hh.pow 2).add term)
    (contDiffAt_const.add (hv.pow 2)) (dot hdn hdn) (dot hb hb) (dot hb hdn)
    (contDiffAt_const.mul ((hH.mul contDiffAt_const).sub ((hg 0).mul hv))) ?_ ?_ ?_
  · rw [sC_emb ha]; exact Complex.ofReal_ne_zero.mpr (s_pos ha).ne'
  · rw [DC_emb ha hy]; exact Complex.ofReal_ne_zero.mpr (D_pos ha y).ne'
  · rw [SC_emb ha hy]; exact Complex.ofReal_ne_zero.mpr (S_pos a y).ne'

end Hol

open Hol

def background (a : ℂ) (z : Z 4) := polarize (qC a z)

lemma background_cd (ha : |a| < 1) (hy : y ∈ wickDom) :
    ContDiffAt ℂ ω (Function.uncurry background) (a, emb y) :=
  contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
    ((qC_cd ha hy _).sub ((qC_cd ha hy _).add (qC_cd ha hy _))).div_const 2

lemma background_emb (ha : |a| < 1) (hy : y ∈ wickDom) :
    background a (emb y) = field a y := by rw [background, qC_emb ha hy]; rfl

lemma field_ca (ha : |a| < 1) (hy : y ∈ wickDom) :
    ContinuousAt (field a) y :=
  ((background_cd ha hy).continuousAt.comp
    (f := fun z => ((a : ℂ), emb z)) (continuousAt_const.prodMk emb.continuous.continuousAt)).congr
    ((isOpen_wickDom.eventually_mem hy).mono fun _ => background_emb ha)

variable [BLTheory]

lemma model_field (ha : |a| < 1) (hy : y ∈ wickDom) : (model a).2 y = field a y :=
  partner_eq (field_linked ha) (fun _ hz => (field_ca ha hz).continuousWithinAt) hy

lemma background_model (ha : |a| < 1) (hy : y ∈ wickDom) :
    background a (emb y) = (model a).2 y := by rw [background_emb ha hy, model_field ha hy]

lemma q_eq (ha : |a| < 1) (hy : y ∈ wickDom) (w : V 4) :
    q a y w = quad (field a y) (emb w) := by
  rw [← qC_emb ha hy]
  refine tendsto_nhds_unique_of_frequently_eq
    ((qC_cd ha hy w).continuousAt.comp (f := fun z => ((a : ℂ), emb z))
      (continuousAt_const.prodMk emb.continuous.continuousAt))
    ((quad_cd (emb w)).continuous.continuousAt.comp (field_ca ha hy)) ?_
  refine (mem_closure_iff_frequently.mp (dense_whirl hy)).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [Function.comp_apply, qC_emb ha (whirl_mem hp), field_via ha hp, q_via ha hp]

lemma model_pos (hy : y ∈ wickDom) : Positive ((model 0).2 y) := by
  rw [model_field (by norm_num) hy]
  exact field_pos (q_eq (by norm_num) hy) (posQ_zero hy)

theorem makeChartTheory : ChartTheory where
  model_linked ha p hp := by
    rw [model_field ha (whirl_mem hp)]
    exact field_linked ha p hp
  wick_symm ha hy := by rw [model_field ha hy]; exact field_symm ..
  wick_nonzero {a y} ha hy := by
    rw [model_field ha hy]
    rcases (rho_nonneg y).eq_or_lt with e|h
    · obtain ⟨M, pos, eq⟩ := field_pos (q_eq ha hy) (posQ_bolt ha hy e.symm)
      rw [← eq]
      exact Usable.cast (k := .m) (m := true) (t := M)
        ((Matrix.isUnit_iff_isUnit_det _).mp pos.isUnit).ne_zero
    · obtain ⟨p, hp, rfl⟩ := whirl_surj hy h
      exact field_ne_off ha hp
  wick_analytic {a y} ha hy := by
    refine (((background_cd ha hy).restrict_scalars ℝ).comp
      (f := fun x => ((x.1 : ℂ), emb x.2)) ((a, y) : ℝ × V 4)
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp (a, y) contDiffAt_fst).prodMk
        (emb.contDiff.contDiffAt.comp (a, y) contDiffAt_snd))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds ha),
      continuousAt_snd.eventually (isOpen_wickDom.eventually_mem hy)] with x hx h
    exact (background_model hx h).symm
  wick_pos := model_pos
  boltSchw_quad {y} hy v := by
    change quad (boltSchw y) v = schwQ y v
    apply Complex.ofReal_injective
    rw [← emb_quad, boltSchw, (model_pos hy).cast_re, model_field (by norm_num) hy,
      ← q_eq (by norm_num) hy, q_zero]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Chart.Lib.makeChartTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Lib
