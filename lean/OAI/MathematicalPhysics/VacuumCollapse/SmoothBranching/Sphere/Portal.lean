module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Frame causal algebra and chamber coordinate panels

Further material for the two-chamber constructions of SB Xb, Aa, and Io1.2.

* `View`: algebra in a frame where the metric has product form (up to conformal factor),
  including time orientation. In particular, criteria for causality and temporality.
* `Portal`: a `Panel` in chamber coordinates, radial in space and with sphere-independent
  time delay.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
/-! ## Frame algebra -/

private theorem mul_neg_iff_of_pos_left {a b : ℝ} (ha : 0 < a) : a*b < 0 ↔ b < 0 := by
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ ha (b := b) (c := 0))

private theorem mul_nonpos_iff_of_pos_left {a b : ℝ} (ha : 0 < a) : a*b ≤ 0 ↔ b ≤ 0 := by
  simpa only [mul_zero] using (mul_le_mul_iff_right₀ ha (b := b) (c := 0))

structure FrameEq (G A : Mat 4 4) (q r : ℝ) : Prop where
  pos : 0 < r
  eqn : pull G A = r • baseMat q

/-- A sliced metric written in a frame, with time orientation. Here `r` is the **metric**
factor, not a length factor; `σ` tells whether the `y`-direction points to the future. -/
structure View (G A : Mat 4 4) (q r σ : ℝ) : Prop extends FrameEq G A q r where
  sliced : Sliced G
  sign : σ * σ = 1
  orient : 0 < σ * A 0 1

variable {G A : Mat 4 4} {q r σ : ℝ}

private theorem eta_blocks : eta 4 = blocks (-1) 0 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def slant (q : ℝ) := blocks (1/2-q) 1 (-1/2-q) 1 1

private theorem pull_eta_slant (q : ℝ) : pull (eta 4) (slant q) = baseMat q := by
  rw [pull, eta_blocks, slant, transpose_blocks, transpose_one, blocks_mul,
    blocks_mul, Matrix.one_mul, Matrix.one_mul, baseMat]
  congr 1 <;> rarith

theorem lorentz_baseMat (q : ℝ) : Lorentz (baseMat q) := by
  rw [← pull_eta_slant, lorentz_pull_iff]
  refine ⟨lorentz_eta 4, ?_⟩
  rw [slant, det_blocks, det_one]
  intro h
  rarith [h]

namespace FrameEq

variable (h : FrameEq G A q r)
include h

private theorem lifted : Lorentz (pull G A) := by
  rw [h.eqn, lorentz_smul_iff h.pos]
  exact lorentz_baseMat q

theorem lorentz : Lorentz G := (lorentz_pull_iff.mp h.lifted).1

theorem det : A.det ≠ 0 := (lorentz_pull_iff.mp h.lifted).2

theorem smul {a : ℝ} (ha : 0 < a) : FrameEq (a • G) A q (a * r) where
  pos := mul_pos ha h.pos
  eqn := by rw [smul_pull, h.eqn, smul_smul]

theorem bil_mulVec (u v : V 4) :
    bil G (A *ᵥ u) (A *ᵥ v) = r * bil (baseMat q) u v := by
  rw [← bil_pull, h.eqn, smul_bil]

theorem bil_inv (u v : V 4) :
    bil G⁻¹ u v = r⁻¹ * bil (baseMat q)⁻¹ (Aᵀ *ᵥ u) (Aᵀ *ᵥ v) := by
  rw [← bil_inv_pull G h.det, h.eqn, mat_inv_real_smul, smul_bil]

theorem raise (u : V 4) :
    G⁻¹ *ᵥ u = r⁻¹ • (A *ᵥ (baseMat q)⁻¹ *ᵥ Aᵀ *ᵥ u) := by
  rw [← raise_pull G h.det, h.eqn, mat_inv_real_smul, smul_mulVec, mulVec_smul]

theorem view_of_row {a b : ℝ}
    (he : A.row 0 = pack4 a b 0)
    (hσ : σ * σ = 1) (hb : 0 < σ * b) (ha : 0 < σ * (a + q*b)) :
    View G A q r σ := by
  refine ⟨h, ⟨h.lorentz, ?_⟩, hσ, ?_⟩
  · rw [← bil_single G⁻¹, h.bil_inv, mul_neg_iff_of_pos_left (inv_pos.mpr h.pos),
      mulVec_single_one]
    change bil _ (A.row 0) (A.row 0) < 0
    rw [he, bil_inv_baseMat, zero_dotProduct]
    rarith [mul_pos hb ha, hσ * (b * (a + q*b))]
  · change 0 < σ * A.row 0 1
    rwa [he]

theorem view_of_mulVec
    (hσ : σ * σ = 1)
    (hy : 0 < σ * (A *ᵥ pack4 0 1 0) 0)
    (hk : 0 < σ * (A *ᵥ pack4 1 q 0) 0)
    (hw : ∀ w, (A *ᵥ pack4 0 0 w) 0 = 0) :
    View G A q r σ := by
  change 0 < σ * (A.row 0 ⬝ᵥ _) at hy hk
  change ∀ w, A.row 0 ⬝ᵥ _ = 0 at hw
  let v := A.row 0
  have ht := hw (tail2 v)
  rw [show A.row 0 = _ from (pack4_tail2 v).symm, dot_pack4, mul_zero, mul_zero,
    zero_add, zero_add, dotProduct_self_eq_zero] at ht
  have e : A.row 0 = pack4 (v 0) (v 1) 0 := by rw [← ht, pack4_tail2]
  rw [e, dot_pack4, zero_dotProduct, add_zero, mul_zero, mul_one, zero_add] at hy
  rw [e, dot_pack4, zero_dotProduct, add_zero, mul_one, _root_.mul_comm _ q] at hk
  exact h.view_of_row e hσ hy hk

theorem exists_view (hs : Sliced G) : ∃ σ, View G A q r σ := by
  have ne : A 0 1 ≠ 0 := by
    intro he
    have hca : bil G (A.col 1) (A.col 1) ≤ 0 := by
      rw [← pull_apply, h.eqn, Matrix.smul_apply]
      change r * 0 ≤ 0
      rw [mul_zero]
    have hz := hs.spacelikeTime _ hca he
    rw [← mulVec_single_one] at hz
    exact mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr h.det) (by simp) hz
  rcases ne.lt_or_gt with hn|hp
  · exact ⟨-1,h,hs,by norm_num,by simpa⟩
  · exact ⟨1,h,hs,by norm_num,by simpa⟩

end FrameEq

theorem exists_view (hs : Sliced G) (q : ℝ) : ∃ A σ, View G A q 1 σ := by
  obtain ⟨B,hb⟩ := hs.toLorentz.exists_eta
  have he : FrameEq G (B * slant q) q 1 :=
    ⟨one_pos, by rw [pull_mul, hb, pull_eta_slant, one_smul]⟩
  exact ⟨_, he.exists_view hs⟩

namespace View

variable (h : View G A q r σ)
include h

theorem sign_sq : σ ^ 2 = 1 := (sq _).trans h.sign

theorem sign_ne : σ ≠ 0 := by
  rintro rfl
  simpa using h.sign

theorem smul {a : ℝ} (ha : 0 < a) : View (a • G) A q (a * r) σ :=
  ⟨h.toFrameEq.smul ha, (sliced_smul_iff ha).mpr h.sliced, h.sign, h.orient⟩

private theorem bil_y (s y : ℝ) (w : V 2) :
    bil (Cone.ofSlice G).g (σ • (A *ᵥ pack4 0 1 0)) (A *ᵥ pack4 s y w) =
      r * (-(σ * s)) := by
  rw [Cone.ofSlice_g, bil_smul_left, h.bil_mulVec, bil_baseMat, zero_dotProduct]
  rarith

private theorem bil_k (s y : ℝ) (w : V 2) :
    bil (Cone.ofSlice G).g (σ • (A *ᵥ pack4 1 q 0)) (A *ᵥ pack4 s y w) =
      r * (-(σ * (y - q*s))) := by
  rw [Cone.ofSlice_g, bil_smul_left, h.bil_mulVec, bil_baseMat, zero_dotProduct]
  rarith

theorem causal_y : (Cone.ofSlice G).causal (σ • (A *ᵥ pack4 0 1 0)) := by
  rw [h.sliced.causal_iff]
  constructor
  · rw [← Cone.ofSlice_g G, bil_smul_right, h.bil_y]
    simp
  · rw [Pi.smul_apply, ← single_pack4_one, mulVec_single_one]
    exact h.orient.le

private theorem pair_neg :
    bil (Cone.ofSlice G).g (σ • (A *ᵥ pack4 0 1 0)) (σ • (A *ᵥ pack4 1 q 0)) < 0 := by
  rw [bil_smul_right, h.bil_y]
  rarith [h.sign * r, h.pos]

theorem causal_k : (Cone.ofSlice G).causal (σ • (A *ᵥ pack4 1 q 0)) := by
  refine h.sliced.good.causal_of_bil_neg h.causal_y ?_ h.pair_neg
  rw [bil_smul_right, h.bil_k]
  simp

theorem causal_iff (s y : ℝ) (w : V 2) :
    (Cone.ofSlice G).causal (A *ᵥ pack4 s y w) ↔
      w ⬝ᵥ w ≤ 2*s*(y - q*s) ∧ 0 ≤ σ*s ∧ 0 ≤ σ*(y - q*s) := by
  have hn : bil (Cone.ofSlice G).g (A *ᵥ pack4 s y w) (A *ᵥ pack4 s y w) ≤ 0 ↔
      w ⬝ᵥ w ≤ 2*s*(y - q*s) := by
    rw [Cone.ofSlice_g, h.bil_mulVec, bil_baseMat, mul_nonpos_iff_of_pos_left h.pos]
    constructor <;> intro he <;> rarith [he]
  constructor
  · intro hv
    have hy := h.sliced.good.bil_causal h.causal_y hv
    have hk := h.sliced.good.bil_causal h.causal_k hv
    rw [h.bil_y, mul_nonpos_iff_of_pos_left h.pos, neg_nonpos] at hy
    rw [h.bil_k, mul_nonpos_iff_of_pos_left h.pos, neg_nonpos] at hk
    exact ⟨hn.mp hv.1, hy, hk⟩
  · rintro ⟨hb,hs,hk⟩
    have ht := h.sliced.good.time_add_of_bil_neg h.causal_y h.causal_k h.pair_neg
    rw [h.sliced.good.causal_iff ht, hn, bil_add_left, h.bil_y, h.bil_k,
      ← mul_add, ← neg_add, mul_nonpos_iff_of_pos_left h.pos, neg_nonpos]
    exact ⟨hb, add_nonneg hs hk⟩

theorem temporal_of_radial {p : V 4} {a b : ℝ} (ep : Aᵀ *ᵥ p = pack4 a b 0)
    (hb : 0 < σ*b) (ha : 0 < σ*(a + q*b)) :
    (Cone.ofSlice G).temporal p := by
  have ht := h.sliced.good.time_add_of_bil_neg h.causal_y h.causal_k h.pair_neg
  rw [h.sliced.good.temporal_iff_bil ht, Cone.ofSlice_g, h.bil_inv,
    mul_neg_iff_of_pos_left (inv_pos.mpr h.pos), dotProduct_add,
    dotProduct_smul, dotProduct_smul, ← transpose_mulVec_dot, ← transpose_mulVec_dot,
    ep, bil_inv_baseMat, dot_pack4, dot_pack4, zero_dotProduct, smul_eq_mul, smul_eq_mul]
  constructor
  · rarith [mul_pos hb ha, h.sign * (b*(a + q*b))]
  · rarith [hb, ha]

theorem causal_transfer {H B L : Mat 4 4} {r' : ℝ} (h' : View H B q r' σ)
    (he : L * A = B) (v : V 4) :
    (Cone.ofSlice H).causal (L *ᵥ v) ↔ (Cone.ofSlice G).causal v := by
  obtain ⟨w,rfl⟩ := mulVec_surjective_iff_det_ne.mpr h.det v
  induction w using pack4_cases
  rw [mulVec_mulVec, he, h'.causal_iff, h.causal_iff]

end View

/-! ## Portals -/

/-- Radial chamber coordinates. `height` and `radius` are mutually inverse (the
radius is required positive, the height unrestricted); the panel sends
`(s,y,θ) ↦ (σ(s+lag(y)),radius(y)θ)`. -/
structure Portal where
  σ : ℝ
  height : ℝ → ℝ
  radius : ℝ → ℝ
  lag : ℝ → ℝ
  deriving Inhabited

/-- Inner-first composition for inference, useful with tuple projections. -/
theorem cdComp {k : ℕ∞ω} {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (fun u => g (f u)) x :=
  hg.comp x hf

theorem dot_tx {m : ℕ} (a b : ℝ) (x y : V m) :
    tx a x ⬝ᵥ tx b y = a*b + x ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_succ, tx_zero, tx_succ]

theorem dot_ext {m : ℕ} {u v : V m} (h : ∀ w, u ⬝ᵥ w = v ⬝ᵥ w) : u = v := by
  funext i
  simpa using h (Pi.single i 1)

namespace Portal

variable (p : Portal)

def panel : Panel where
  point t θ := tx (p.σ * (t.1 + p.lag t.2)) (p.radius t.2 • θ)

def y (z : V 4) : ℝ := p.height (rad (sp z))

def loc (z : V 4) : ℝ × ℝ := (p.σ * z 0 - p.lag (p.y z), p.y z)

structure Sound : Prop where
  sign : p.σ * p.σ = 1
  pos : ∀ y, 0 < p.radius y
  height_radius : ∀ y, p.height (p.radius y) = y
  radius_height : ∀ {r}, 0 < r → p.radius (p.height r) = r

/-- Healthy coordinates at a height. -/
structure GoodAt (k : ℕ∞ω) (y : ℝ) : Prop extends p.Sound where
  lag : ContDiffAt ℝ k p.lag y
  radius : ContDiffAt ℝ k p.radius y
  height : ContDiffAt ℝ k p.height (p.radius y)

variable {k : ℕ∞ω}

theorem panel_point (t : ℝ × ℝ) (θ : V 3) :
    p.panel.point t θ = tx (p.σ * (t.1 + p.lag t.2)) (p.radius t.2 • θ) := rfl

theorem sp_atFrame (t : ℝ × ℝ) (g : SO) :
    sp (p.panel.atFrame t g) = p.radius t.2 • SO.ang g :=
  sp_tx ..

theorem atFrame_zero (t : ℝ × ℝ) (g : SO) :
    p.panel.atFrame t g 0 = p.σ * (t.1 + p.lag t.2) := rfl

namespace Sound

variable {p} (h : p.Sound)
include h

theorem rad_atFrame (t : ℝ × ℝ) (g : SO) :
    rad (sp (p.panel.atFrame t g)) = p.radius t.2 := by
  rw [sp_atFrame, rad_smul, abs_of_pos (h.pos _), SO.rad_ang, mul_one]

theorem sp_ne (t : ℝ × ℝ) (g : SO) :
    sp (p.panel.atFrame t g) ≠ 0 := by
  rw [← rad_pos_iff, h.rad_atFrame]
  exact h.pos _

theorem y_atFrame (t : ℝ × ℝ) (g : SO) :
    p.y (p.panel.atFrame t g) = t.2 := by
  rw [y, h.rad_atFrame, h.height_radius]

theorem loc_atFrame (t : ℝ × ℝ) (g : SO) :
    p.loc (p.panel.atFrame t g) = t := by
  rw [loc, h.y_atFrame, atFrame_zero, ← _root_.mul_assoc, h.sign, one_mul,
    add_sub_cancel_right]

theorem dir_atFrame (t : ℝ × ℝ) (g : SO) :
    dir (sp (p.panel.atFrame t g)) = SO.ang g := by
  rw [sp_atFrame, dir_smul (h.pos _), dir_eq (SO.rad_ang _)]

theorem radius_y {z : V 4} (hz : sp z ≠ 0) :
    p.radius (p.y z) = rad (sp z) :=
  h.radius_height (rad_pos_iff.mpr hz)

theorem point_loc {z : V 4} (hz : sp z ≠ 0) :
    p.panel.point (p.loc z) (dir (sp z)) = z := by
  simp only [panel_point, loc, h.radius_y hz, sub_add_cancel, ← _root_.mul_assoc,
    h.sign, one_mul, rad_smul_dir, tx_sp]

theorem exists_atFrame {z : V 4} (hz : sp z ≠ 0) :
    ∃ g, p.panel.atFrame (p.loc z) g = z := by
  obtain ⟨g,hg⟩ := SO.exists_ang (rad_dir hz)
  exact ⟨g, by rw [Panel.atFrame, hg, h.point_loc hz]⟩

theorem injective (D) : p.panel.InjectiveOn D := by
  intro t u g k _ _ e
  constructor
  · simpa only [h.loc_atFrame] using congrArg p.loc e
  · rw [← h.dir_atFrame t, ← h.dir_atFrame u, e]

end Sound

theorem smoothAt_panel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Portal} {a : E} {t : ℝ × ℝ} {θ : V 3}
    (hσ : ContDiffAt ℝ k (fun u => (P u).σ) a)
    (hl : ContDiffAt ℝ k (fun u : E × ℝ => (P u.1).lag u.2) (a,t.2))
    (hr : ContDiffAt ℝ k (fun u : E × ℝ => (P u.1).radius u.2) (a,t.2)) :
    Panel.SmoothAt k (fun u => (P u).panel) a t θ := by
  have hu : ContDiffAt ℝ k (fun u : E × (ℝ × ℝ) × V 3 => (u.1,u.2.1.2)) (a,t,θ) :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst.snd
  exact ((hσ.comp (f := Prod.fst) (a,t,θ) contDiffAt_fst).mul
    (contDiffAt_snd.fst.fst.add (cdComp hu hl))).tx
      ((cdComp hu hr).smul contDiffAt_snd.snd)

namespace GoodAt

variable {p}

theorem of_le {n : ℕ∞ω} {y : ℝ} (h : p.GoodAt k y) (hn : n ≤ k) : p.GoodAt n y where
  toSound := h.toSound
  lag := h.lag.of_le hn
  radius := h.radius.of_le hn
  height := h.height.of_le hn

theorem smoothY {z : V 4} (hz : sp z ≠ 0) (h : p.GoodAt k (p.y z)) :
    ContDiffAt ℝ k p.y z := by
  have hh := h.height
  rw [h.radius_y hz] at hh
  exact hh.comp (f := fun z => rad (sp z)) z
    ((contDiffAt_rad hz).comp z contDiff_sp.contDiffAt)

theorem smoothLoc {z : V 4} (hz : sp z ≠ 0) (h : p.GoodAt k (p.y z)) :
    ContDiffAt ℝ k p.loc z :=
  ((contDiffAt_const.mul (contDiffAt_pi.mp contDiffAt_id 0)).sub
    (h.lag.comp z (h.smoothY hz))).prodMk (h.smoothY hz)

theorem deriv_mul {y : ℝ} (h : p.GoodAt 1 y) :
    deriv p.height (p.radius y) * deriv p.radius y = 1 := by
  rw [← deriv_comp y h.height.differentiableAt_one h.radius.differentiableAt_one,
    show p.height ∘ p.radius = id from funext h.height_radius, deriv_id]

variable {t : ℝ × ℝ}

theorem smooth (h : p.GoodAt k t.2) (θ : V 3) :
    ContDiffAt ℝ k (Function.uncurry p.panel.point) (t,θ) := by
  have hu : ContDiffAt ℝ k (fun u : (ℝ × ℝ) × V 3 => u.1.2) (t,θ) :=
    contDiffAt_fst.snd
  exact (contDiffAt_const.mul (contDiffAt_fst.fst.add (cdComp hu h.lag))).tx
    ((cdComp hu h.radius).smul contDiffAt_snd)

private theorem path
    (h : p.GoodAt 1 t.2) {g : SO} {S Y : ℝ → ℝ} {θ : ℝ → V 3}
    {s y : ℝ} {w : V 2}
    (hs : HasDerivAt S s 0) (hy : HasDerivAt Y y 0)
    (hθ : HasDerivAt θ (SO.up g *ᵥ w) 0)
    (es : S 0 = t.1) (ey : Y 0 = t.2) (eθ : θ 0 = SO.ang g) :
    p.panel.frame t g *ᵥ pack4 s y w =
      tx (p.σ * (s + deriv p.lag t.2 * y))
        (p.radius t.2 • (SO.up g *ᵥ w) + (deriv p.radius t.2 * y) • SO.ang g) := by
  have hd := (h.smooth (SO.ang g)).differentiableAt_one
  rw [Panel.frame_mulVec hd]
  refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq _ ((hs.prodMk hy).prodMk hθ)
    (by rw [es, ey, eθ])).unique ?_
  have hl := h.lag.differentiableAt_one.hasDerivAt.comp_of_eq _ hy ey.symm
  have hr := h.radius.differentiableAt_one.hasDerivAt.comp_of_eq _ hy ey.symm
  have hx := hr.smul hθ
  rw [Function.comp_apply, ey, eθ] at hx
  exact ((hs.add hl).const_mul _).tx hx

private theorem line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

theorem frame_mulVec (h : p.GoodAt 1 t.2) (g : SO) (s y : ℝ) (w : V 2) :
    p.panel.frame t g *ᵥ pack4 s y w =
      tx (p.σ * (s + deriv p.lag t.2 * y))
        (p.radius t.2 • (SO.up g *ᵥ w) + (deriv p.radius t.2 * y) • SO.ang g) :=
  h.path (line t.1 _) (line t.2 _) (line (SO.ang g) _) (by simp) (by simp) (by simp)

end GoodAt

/-- Inverse-frame formula. -/
def back (p : Portal) (y : ℝ) (g : SO) (v : V 4) : V 4 :=
  let dy := deriv p.height (p.radius y) * (SO.ang g ⬝ᵥ sp v)
  pack4 (p.σ * v 0 - deriv p.lag y * dy) dy
    ((p.radius y)⁻¹ • ((SO.up g)ᵀ *ᵥ sp v))

namespace GoodAt

variable {p} {t : ℝ × ℝ}

theorem frame_back (h : p.GoodAt 1 t.2) (g : SO) (v : V 4) :
    p.panel.frame t g *ᵥ back p t.2 g v = v := by
  unfold back
  rw [h.frame_mulVec, sub_add_cancel, ← _root_.mul_assoc, h.sign, one_mul,
    mulVec_smul, smul_inv_smul₀ (h.pos _).ne', ← _root_.mul_assoc, _root_.mul_comm (deriv _ _),
    h.deriv_mul, one_mul, SO.decomp, tx_sp]

theorem det (h : p.GoodAt 1 t.2) (g : SO) :
    (p.panel.frame t g).det ≠ 0 :=
  mulVec_surjective_iff_det_ne.mp fun v => ⟨_, h.frame_back g v⟩

theorem inv_frame_mulVec (h : p.GoodAt 1 t.2) (g : SO) (v : V 4) :
    (p.panel.frame t g)⁻¹ *ᵥ v = back p t.2 g v := by
  conv_lhs => rw [← h.frame_back g v]
  rw [inv_mulVec_mulVec₀ (h.det _)]

theorem regular (h : p.GoodAt k t.2) (hk : 1 ≤ k) (g : SO) :
    p.panel.RegularAt k t g :=
  ⟨h.smooth _, (h.of_le hk).det _⟩

theorem transpose_frame_mulVec (h : p.GoodAt 1 t.2) (g : SO) (a : ℝ) (x : V 3) :
    (p.panel.frame t g)ᵀ *ᵥ tx a x =
      pack4 (p.σ * a)
        (p.σ * a * deriv p.lag t.2 + deriv p.radius t.2 * (x ⬝ᵥ SO.ang g))
        (p.radius t.2 • ((SO.up g)ᵀ *ᵥ x)) := by
  refine dot_ext fun v => pack4_cases (fun s y w => ?_) v
  rw [transpose_mulVec_dot, h.frame_mulVec, dot_tx, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dot_pack4, smul_dotProduct, transpose_mulVec_dot]
  simp only [smul_eq_mul]
  rarith

variable {g : SO}

theorem view (h : p.GoodAt 1 t.2) (hm : FrameEq G (p.panel.frame t g) q r)
    (h₁ : 0 < deriv p.lag t.2) (h₂ : 0 < 1 + q * deriv p.lag t.2) :
    View G (p.panel.frame t g) q r p.σ := by
  refine hm.view_of_mulVec h.sign ?_ ?_ (fun w => ?_) <;> rw [h.frame_mulVec, tx_zero]
  · rwa [mul_one, zero_add, ← _root_.mul_assoc, h.sign, one_mul]
  · rwa [← _root_.mul_assoc, h.sign, one_mul, _root_.mul_comm _ q]
  · rw [mul_zero, zero_add, mul_zero]

/-- Radial covectors are temporal in positive `q` regions with the appropriate sign. -/
theorem radial_temporal (h : p.GoodAt 1 t.2) (hv : View G (p.panel.frame t g) q r p.σ)
    (hq : 0 < q) {c : ℝ} (hc : 0 < p.σ * deriv p.radius t.2 * c) :
    (Cone.ofSlice G).temporal (tx 0 (c • SO.ang g)) := by
  refine hv.temporal_of_radial (a := 0) (b := deriv p.radius t.2 * c) ?_
    (by rwa [← _root_.mul_assoc]) (by rarith [mul_pos hc hq])
  rw [h.transpose_frame_mulVec, mul_zero, zero_mul, zero_add, smul_dotProduct, SO.dot_ang,
    smul_eq_mul, mul_one, mulVec_smul, SO.down_ang, smul_zero, smul_zero]

end GoodAt
end Portal

/-! ## Spatial rotations -/

section
variable {n : ℕ}

def spaceBlock (a : ℝ) (M : Mat n n) : Mat (n+1) (n+1) :=
  of (Fin.cases (tx a 0) (fun i => tx 0 (M.row i)))

variable (a : ℝ) (M : Mat n n)

theorem spaceBlock_zero : (spaceBlock a M).row 0 = tx a 0 := rfl

theorem spaceBlock_succ (i : Fin n) : (spaceBlock a M).row i.succ = tx 0 (M.row i) := rfl

theorem transpose_spaceBlock : (spaceBlock a M)ᵀ = spaceBlock a Mᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

theorem spaceBlock_mulVec_tx (t : ℝ) (x : V n) :
    spaceBlock a M *ᵥ tx t x = tx (a*t) (M *ᵥ x) := by
  change (fun i => (spaceBlock a M).row i ⬝ᵥ tx t x) = _
  refine funext (Fin.cases ?_ (fun i => ?_))
  · rw [spaceBlock_zero, dot_tx, zero_dotProduct, add_zero, tx_zero]
  · rw [spaceBlock_succ, dot_tx, zero_mul, zero_add, tx_succ]
    rfl

theorem spaceBlock_mulVec (z : V (n+1)) :
    spaceBlock a M *ᵥ z = tx (a * z 0) (M *ᵥ sp z) := by
  rw [← spaceBlock_mulVec_tx, tx_sp]

theorem det_spaceBlock : (spaceBlock a M).det = a * M.det := by
  have h (j : Fin n) : spaceBlock a M 0 j.succ = 0 := rfl
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]
  have hs : (spaceBlock a M).submatrix Fin.succ Fin.succ = M :=
    Matrix.ext fun _ _ => rfl
  rw [hs]
  rfl

theorem spaceBlock_one : spaceBlock (n := n) 1 1 = 1 := by
  refine ext_of_mulVec_single fun i => ?_
  rw [spaceBlock_mulVec, one_mulVec, one_mulVec, one_mul, tx_sp]

theorem spaceBlock_mul (b : ℝ) (N : Mat n n) :
    spaceBlock (a*b) (M*N) = spaceBlock a M * spaceBlock b N := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, spaceBlock_mulVec b, spaceBlock_mulVec_tx,
    spaceBlock_mulVec, mulVec_mulVec, _root_.mul_assoc]

variable {a M}

theorem inv_spaceBlock (ha : a ≠ 0) (hM : M.det ≠ 0) :
    (spaceBlock a M)⁻¹ = spaceBlock a⁻¹ M⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← spaceBlock_mul, inv_mul_cancel₀ ha, mat_inv_mul hM, spaceBlock_one]

theorem contDiff_spaceBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} {M : E → Mat n n} {k : ℕ∞ω}
    (ha : ContDiff ℝ k a) (hM : ContDiff ℝ k M) :
    ContDiff ℝ k (fun x => spaceBlock (a x) (M x)) := by
  refine contDiff_matrix.mpr fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact ha
  · exact contDiff_const
  · exact contDiff_const
  · exact hM.matrix_elem ..

end

namespace SO

def spin (g : SO) : Mat 4 4 := spaceBlock 1 g.1

variable (g : SO)

theorem spin_one : spin 1 = 1 := spaceBlock_one

theorem spin_mul (h : SO) : spin (g*h) = spin g * spin h := by
  rw [spin, val_mul, spin, spin, ← spaceBlock_mul, mul_one]

theorem transpose_spin : (spin g)ᵀ = spin g⁻¹ := transpose_spaceBlock 1 g.1

theorem inv_spin : (spin g)⁻¹ = spin g⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [← spin_mul, inv_mul_cancel, spin_one])

theorem det_spin : (spin g).det = 1 := by rw [spin, det_spaceBlock, det, one_mul]

theorem spin_mulVec_tx (t : ℝ) (x : V 3) :
    spin g *ᵥ tx t x = tx t (g.1 *ᵥ x) := by
  rw [spin, spaceBlock_mulVec_tx, one_mul]

theorem spin_mulVec (z : V 4) :
    spin g *ᵥ z = tx (z 0) (g.1 *ᵥ sp z) := by
  rw [spin, spaceBlock_mulVec, one_mul]

theorem dot_spin (z u : V 4) : (spin g *ᵥ z) ⬝ᵥ (spin g *ᵥ u) = z ⬝ᵥ u := by
  rw [← dot_transpose_mulVec, transpose_spin, mulVec_mulVec, ← spin_mul, inv_mul_cancel,
    spin_one, one_mulVec]

theorem rad_spin (z : V 4) : rad (spin g *ᵥ z) = rad z := by rw [rad, dot_spin, rad]

theorem continuous_spin : Continuous spin :=
  (contDiff_spaceBlock (k := 1) contDiff_const contDiff_id).continuous.comp
    continuous_subtype_val

end SO

namespace Panel

/-- Spatial rotational symmetry of a panel. -/
def IsRadial (P : Panel) : Prop :=
  ∀ (R : SO) t g, P.atFrame t (R*g) = SO.spin R *ᵥ P.atFrame t g

variable {P Q : Panel} {t : ℝ × ℝ} {g : SO}

theorem frame_transform {R : SO} {v : ℝ × ℝ} {M : Mat 4 4}
    (hp : P.RegularAt 1 t g)
    (h : ∀ᶠ u in 𝓝 t, ∀ g, Q.atFrame (u + v) (R*g) = M *ᵥ P.atFrame u g) :
    Q.frame (t + v) (R*g) = M * P.frame t g := by
  let L := matCL 4 4 M
  have e : (P.post L).frame t g = Q.frame (t + v) (R*g) :=
    frame_shift (h.mono fun _ he _ => (he _).symm)
  rw [← e, post_frame hp.map.differentiableAt_one L.differentiableAt]
  congr 1
  refine ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, L.fderiv]
  rfl

theorem IsRadial.frame (h : P.IsRadial) (hp : P.RegularAt 1 t g) (R : SO) :
    P.frame t (R*g) = SO.spin R * P.frame t g := by
  have he := frame_transform (Q := P) (R := R) (v := 0) (M := SO.spin R) hp
    (Eventually.of_forall (fun u g => by rw [add_zero]; exact h ..))
  rwa [add_zero] at he

theorem IsRadial.post {f : V 4 → V 4} (h : P.IsRadial)
    (hf : ∀ (R : SO) z, f (SO.spin R *ᵥ z) = SO.spin R *ᵥ f z) :
    (P.post f).IsRadial := by
  intro R t g
  rw [post_atFrame, h R t g, hf, post_atFrame]

end Panel

theorem Portal.radial (p : Portal) : p.panel.IsRadial := by
  intro R t g
  rw [Panel.atFrame, Panel.atFrame, Portal.panel_point, Portal.panel_point, SO.spin_mulVec_tx,
    mulVec_smul, SO.ang_mul]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
