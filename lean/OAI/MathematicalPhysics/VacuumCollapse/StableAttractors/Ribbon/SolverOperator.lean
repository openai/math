module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverIter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverCancellations
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Exact tube operator identities

* Use the carrier derivative (see Ribbon.Carrier); apply scalar wave in tube coordinates.
* Coefficients of the perturbed operator.
* Metric wave expansion (`Regular.met_eq`).

Exact identities, under local regularity and nondegeneracy (no estimates
or iteration hypothesis).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public noncomputable section

open scoped TensRing
open ER

open ER.Raw Filter Topology
open scoped Accelerate

lemma linear_sum {E F ι : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : E → F} (hf : IsLinearMap ℝ f)
    [Fintype ι] (v : ι → E) : f (∑ i, v i) = ∑ i, f (v i) :=
  map_sum (IsLinearMap.mk' f hf) v Finset.univ

namespace Inner
open scoped PD

variable {x : X 4} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Change of coordinates for the scalar wave principal part -/

lemma wave_chain {ι : Type} [Fintype ι] {a : VecF} {b : X 4 → ι → ℝ}
    (ha : CAt 2 a x) (hb : CAt 2 b (a x)) (u : Ten ℝ) (r : ℝ) :
    r • wave u (hes4 (fun y => b (a y)) x) =
      (∑ i, ∑ j, (r * Mat.bil (unpack u) (jac a x i) (jac a x j)) • hes4 b (a x) i j) +
      ∑ i, (r • wave u (hes4 a x)) i • pd i b (a x) := by
  funext t
  simp only [wave, hes4, Mat.bil, jac_apply, show (fun y => b (a y)) = b ∘ a from rfl,
    pd_pd_comp hb ha, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, Finset.sum_apply]
  tens_ring

lemma wave_add {ι : Type} (u : Ten ℝ) (p q : Four (Four (ι → ℝ))) :
    wave u (p + q) = wave u p + wave u q := by
  funext
  simp only [wave, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma wave_smul {ι : Type} (u : Ten ℝ) (r : ℝ) (p : Four (Four (ι → ℝ))) :
    wave u (r • p) = r • wave u p := by
  funext
  simp only [wave, Pi.smul_apply]
  tens_ring

def box (a : Mat 4) (b : X 4) (u : X 4 → E) (x : X 4) : E :=
  (∑ i, ∑ j, a i j • pd i (pd j u) x) + ∑ i, b i • pd i u x

lemma box_clm {L : X 4 → E →L[ℝ] F} {u : X 4 → E} (hL : CAt 2 L x) (hu : CAt 2 u x)
    (a : Mat 4) (b : X 4) (ha : ∀ i j, a i j = a j i) :
    box a b (fun y => L y (u y)) x =
      box a b L x (u x) + L x (box a b u x) +
      ∑ i, (2 : ℝ) • ∑ j, a i j • pd j L x (pd i u x) := by
  have hs : (∑ i, ∑ j, a i j • pd i L x (pd j u x)) =
      ∑ i, ∑ j, a i j • pd j L x (pd i u x) := by
    rw [Finset.sum_comm]
    congr! 2
    rw [ha]
  unfold box
  pdiff
  simp only [smul_add, Finset.sum_add_distrib, add_apply,
    sum_apply, smul_apply, map_add, map_sum, map_smul,
    hs, two_smul]
  abel

end Inner

open Ribbon.Inner

/-- Circle field with uncurried arguments. -/
def Fields.total (Q : Fields) (z : CirclePt) := Q.q z.1 z.2

/-- Depth at a tube point. -/
abbrev Span.dep (s : Span) (x : X 4) := s.d (x 3)

lemma Span.dep_ne (s : Span) (x : X 4) : s.dep x ≠ 0 :=
  Real.exp_ne_zero _

namespace Tube

/-- Convenient exact assumptions for changes of coordinates.
We also budget one extra derivative for Bianchi.
-/
structure Regular (s : Span) (g : Tube) (x : X 4) : Prop where
  point_ev : ∀ᶠ y in 𝓝 x, PointOK s g y
  right : ∀ᶠ y in 𝓝 (g.emb x), g.emb (g.back y) = y
  emb : CAt 1 g.emb x
  back₃ : CAt 3 g.back (g.emb x)
  put : CAt 3 g.put x
  metric : CAt 3 g.base.G (g.emb x)
  coeff : CAt 3 g.base.a (g.emb x)

section
variable {g : Tube} {s : Span} {x : X 4} (h : Regular s g x)
include h

lemma Regular.point : PointOK s g x := h.point_ev.self_of_nhds

lemma Regular.back_tendsto : Tendsto g.back (𝓝 (g.emb x)) (𝓝 x) := by
  simpa only [ContinuousAt, h.point.back] using h.back₃.continuousAt

end

/-- Background constraint in ambient coordinates. -/
def background (g : Tube) := g.base.frozen.C g.base.G

lemma djFrame_eq (g : Tube) (s : Span) (x : X 4) (i : Fin 4) :
    g.djFrame s x i = (g.frm x).tp.mv (g.dj s x i) := by
  funext
  unfold djFrame Mat.mm Mat.tp Mat.mv
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-! ## Coefficient formulas for a general perturbation

Primes signal evaluation for the metric perturbed by a tensor `q`
given in frame components. In particular:
* `G'`, `U'`, `ν'` for the metric in ambient components, its inverse,
  normalization.
* `A'` second- and `bm'` first-order coefficients of the tube operator.
  The latter comprises
  * `wb'` from coordinate change for second derivatives;
  * `mix` from hitting the frame conversion with one derivative;
  * `first` from linearizing in metric gradients around `p'`.
-/

section
variable (g : Tube) (s : Span) (x : X 4) (q : Ten ℝ)

/-- Perturbed metric. -/
def G' := g.host x + g.put x q

def U' := invTen (g.G' x q)

def ν' := Mat.bil (unpack (g.U' x q)) (g.base.clock (g.emb x)) (g.base.clock (g.emb x))

def aux := g.base.a (g.emb x)
def daux := grad4 g.base.a (g.emb x)

/-- Ambient metric gradient, freezing the perturbation in frame components. -/
def p' : GradTen :=
  g.dh x + fun k => ∑ i, g.jacBack x i k • pd i g.put x q

/-- Tension with frozen metric perturbation. -/
def tensionPot := Raw.C (g.G' x q) (g.U' x q) (g.p' x q) (g.aux x)

def A' : Mat 4 :=
  fun i j => s.dep x * Mat.bil (unpack (g.U' x q)) (g.jacBack x i) (g.jacBack x j)

def wb' : X 4 :=
  s.dep x • Raw.wave (g.U' x q) (hes4 g.back (g.emb x))

def mix (i : Fin 4) (v : Ten ℝ) :=
  (2 : ℝ) • ∑ j, g.A' s x q i j • pd j g.put x v

def first (i : Fin 4) (v : Ten ℝ) :=
  eFirst (g.G' x q) (g.U' x q) (g.p' x q) (g.aux x) (fun k => g.dj s x i k • g.put x v)

/-- First-order coefficient applied to metric derivatives. -/
def bm' (i : Fin 4) (v : Ten ℝ) : Ten ℝ :=
  g.wb' s x q i • v + inFrame (g.frm x)
    (g.mix s x q i v + g.first s x q i v)

lemma G'_zero : g.G' x 0 = g.host x := by rw [G', map_zero, add_zero]
lemma U'_zero : g.U' x 0 = g.inv x := by rw [U', G'_zero]; rfl
lemma ν'_zero : g.ν' x 0 = g.ν x := by rw [ν', U'_zero]; rfl
lemma A'_zero : g.A' s x 0 = g.A s x := by unfold A'; rw [U'_zero]; rfl
lemma wb'_zero : g.wb' s x 0 = g.wb s x := by rw [wb', U'_zero]; rfl

lemma p'_zero : g.p' x 0 = g.dh x := by
  funext k
  simp only [p', Pi.add_apply, map_zero, smul_zero, Finset.sum_const_zero, add_zero]

lemma bm'_zero : g.bm' s x 0 = g.bm s x := by
  unfold bm' mix first
  rw [G'_zero, U'_zero, wb'_zero, A'_zero, p'_zero]
  rfl

lemma A'_symm (i j) : g.A' s x q i j = g.A' s x q j i :=
  congrArg (s.dep x * ·) (bil_comm (g.U' x q) _ _)

end

/-! ## Linearity of coefficients -/

section

private lemma rank_add {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ξ : X 4) (v w : F) :
    (fun i => ξ i • (v + w)) = (fun i => ξ i • v) + fun i => ξ i • w :=
  funext fun _ => smul_add ..

private lemma rank_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ξ : X 4) (r : ℝ) (v : F) :
    (fun i => ξ i • (r • v)) = r • fun i => ξ i • v :=
  funext fun _ => smul_comm _ r _

variable (g : Tube) (s : Span) (x : X 4) (i : Fin 4)

lemma bc_linear : IsLinearMap ℝ (g.bc s x i) where
  map_add v w := by
    unfold bc
    rw [rank_add, (cFirst_linear ..).map_add, smul_add, add_add_add_comm]
  map_smul r v := by
    unfold bc
    rw [rank_smul, (cFirst_linear ..).map_smul, smul_add, smul_comm _ r]

lemma cc_linear : IsLinearMap ℝ (g.cc s x) where
  map_add v w := by unfold cc; rw [(cPot_linear ..).map_add, smul_add]
  map_smul r v := by unfold cc; rw [(cPot_linear ..).map_smul, smul_comm _ r]

lemma bm'_linear (q : Ten ℝ) : IsLinearMap ℝ (g.bm' s x q i) where
  map_add v w := by
    unfold bm' mix first
    rw [map_add (g.put _), rank_add, (eFirst_linear ..).map_add]
    simp only [map_add, smul_add, Finset.sum_add_distrib, (inFrame_linear _).map_add]
    abel
  map_smul r v := by
    unfold bm' mix first
    rw [map_smul (g.put _), rank_smul, (eFirst_linear ..).map_smul]
    simp only [map_smul, smul_comm _ r, ← Finset.smul_sum, ← smul_add,
      (inFrame_linear _).map_smul]

lemma bm_linear : IsLinearMap ℝ (g.bm s x i) := by
  rw [← bm'_zero]
  exact bm'_linear ..

end

/-! ## Coefficient representations useful for estimating -/

section
variable (g : Tube) (s : Span) (x : X 4)

lemma wb'_scaled (q : Ten ℝ) :
    g.wb' s x q = (s.dep x)⁻¹ •
      Raw.wave (g.U' x q) ((s.dep x) ^ 2 • hes4 g.back (g.emb x)) := by
  rw [wave_smul, sq, mul_smul, inv_smul_smul₀ (s.dep_ne _)]
  rfl

lemma A'_scaled (q : Ten ℝ) (i j : Fin 4) :
    g.A' s x q i j = (s.dep x)⁻¹ * bil (g.U' x q) (g.dj s x i) (g.dj s x j) := by
  rw [eq_inv_mul_iff_mul_eq₀ (s.dep_ne _)]
  simp only [A', Mat.bil, bil, dj, Pi.smul_apply, Span.dep]
  tens_ring

lemma p'_scaled (q : Ten ℝ) :
    g.p' x q = g.dh x + (s.dep x)⁻¹ • fun k => ∑ i, g.dj s x i k • pd i g.put x q := by
  funext k
  simp only [p', dj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
    inv_mul_cancel_left₀ (s.dep_ne _)]

end

namespace PointOK

variable {g : Tube} {s : Span} {x : X 4} (h : PointOK s g x)
include h

lemma frameG (q : Ten ℝ) :
    inFrame (g.frm x) (g.G' x q) = nullTen + q := by
  rw [G', (inFrame_linear _).map_add, h.inFrame_host, h.inFrame_put]

lemma frameU (q : Ten ℝ) :
    inFrame (g.frm x).inv.tp (g.U' x q) = Uframe q := by
  rw [U', ← invTen_inFrame, h.frameG]
  rfl

lemma U'_frame (q : Ten ℝ) :
    g.U' x q = inFrame (g.frm x).tp (Uframe q) := by
  rw [← h.frameU, ← inFrame_mm, ← Mat.tp_mm, Mat.mm_inv h.frame_det, Mat.tp_one, inFrame_one]

lemma A'_frame (q : Ten ℝ) (i j : Fin 4) :
    g.A' s x q i j = (s.dep x)⁻¹ * bil (Uframe q) (g.djFrame s x i) (g.djFrame s x j) := by
  rw [A'_scaled, ← bil_dual_inFrame h.frame_det, h.frameU, djFrame_eq, djFrame_eq]

lemma A'_boost (q : Ten ℝ) (i j : Fin 4) {w : ℝ} (hw : w ≠ 0) :
    g.A' s x q i j =
      (s.dep x)⁻¹ * bil (Uframe (inFrame (Boost.frame w) q))
        ((Boost.frame w).tp.mv (g.djFrame s x i))
        ((Boost.frame w).tp.mv (g.djFrame s x j)) := by
  rw [h.A'_frame, ← bil_dual_inFrame (Boost.det hw), Boost.uframe hw]

/-- No ee→nn coupling for transverse indices. -/
lemma bm'_transverse
    (hr : CAt 1 (fun y => (g.frm y).inv) x) (hp : CAt 1 g.put x)
    (i : Fin 2) (r v : ℝ) :
    unpack (g.bm' s x (pureEE r) (tx i) (pureEE v)) 3 3 = 0 := by
  have hξ : (g.frm x).tp.mv (g.dj s x (tx i)) 3 = 0 := by
    rw [← djFrame_eq, h.n_tangent i]
  unfold bm' mix first
  have hl := inFrame_linear (g.frm x)
  simp only [hl.map_add, hl.map_smul, linear_sum hl, unpack_add, unpack_smul, unpack_sum,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, pd_put_pure h.frame_det hr hp,
    smul_zero, Finset.sum_const_zero, unpack_pureEE]
  rw [U', eFirst_put_pure h.frame_det _ r (h.frameG _) _ _ _ hξ]
  simp

end PointOK

/-! ## Reconstruction and ambient derivatives -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (g : Tube) (s : Span)

/-- A field in the ambient chart evaluated on the phase selected by `z`. -/
def realize (z : CirclePt) (f : CirclePt → E) (y : X 4) : E :=
  eval s z f (g.back y)

/-- Depth-scaled ambient coordinate gradient. -/
def dD (f : CirclePt → E) (z : CirclePt) : Four E :=
  fun k => ∑ i, g.dj s z.1 i k • cov s i f z

/-- Depth-scaled derivative in the frame directions. -/
def eD (f : CirclePt → E) (z : CirclePt) : Four E :=
  fun k => ∑ i, g.djFrame s z.1 i k • cov s i f z

/-- Perturbed metric as an ambient field. -/
def metricAt (z : CirclePt) (f : CirclePt → Ten ℝ) :=
  g.base.G + g.push (eval s z f)

lemma metricAt_total (z : CirclePt) (Q : Fields) :
    g.metricAt s z Q.total = g.wavemetric s Q (s.shift z) := rfl

lemma push_apply (q : TenF) (y : X 4) :
    g.push q y = g.put (g.back y) (q (g.back y)) := by
  rw [push, put_eq]

/-- Depth times metric gradient from perturbation derivatives. -/
def dp (f : CirclePt → Ten ℝ) (z : CirclePt) : GradTen :=
  fun k => g.put z.1 (g.dD s f z k)

def slope (f : CirclePt → Ten ℝ) (z : CirclePt) : GradTen :=
  g.p' z.1 (f z) + (s.dep z.1)⁻¹ • g.dp s f z

lemma dp_sum (f : CirclePt → Ten ℝ) (z : CirclePt) :
    g.dp s f z = ∑ i, fun k => g.dj s z.1 i k • g.put z.1 (cov s i f z) := by
  funext k
  simp only [dp, dD, map_sum, map_smul, Finset.sum_apply]

lemma applyCols (M N : Mat 4) (v : Four E) (j) :
    ∑ k, N k j • ∑ i, M i k • v i = ∑ i, M.mm N i j • v i := by
  simp only [Mat.mm, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  congr! 3
  rw [mul_comm]

namespace Regular

variable {g s} {z : CirclePt} {x : X 4}

lemma pd_back (h : Regular s g x) {f : X 4 → E}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    s.dep x • pd i (fun y => f (g.back y)) (g.emb x) =
      ∑ j, g.dj s x j i • pd j f x := by
  rw [pd_comp _ _ (h.back₃.diff (by decide)), h.point.back]
  · simp only [dj, jacBack, jac_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
      smul_smul, Axes.coord_pi]
  · rwa [h.point.back]

lemma wave_back (h : Regular s g x) {ι : Type} [Fintype ι] {f : X 4 → ι → ℝ}
    (hf : CAt 2 f x) (q : Ten ℝ) :
    s.dep x • Raw.wave (g.U' x q) (hes4 (fun y => f (g.back y)) (g.emb x)) =
      box (g.A' s x q) (g.wb' s x q) f x := by
  rw [wave_chain (h.back₃.lower (by decide)), h.point.back]
  · rfl
  · rwa [h.point.back]

lemma cat_push (h : Regular s g x) {k : ℕ∞} {f : TenF} (hf : CAt k f x) (hk : k ≤ 3) :
    CAt k (g.push f) (g.emb x) := by
  rw [funext (g.push_apply f)]
  refine CAt.chain (g := fun y => g.put y (f y)) ?_ (h.back₃.lower hk)
  rw [h.point.back]
  exact (h.put.lower hk).clm_apply hf

variable (h : Regular s g z.1)
include h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma value (f : CirclePt → E) : g.realize s z f (g.emb z.1) = f z := by
  rw [realize, h.point.back, eval_eq]

lemma cat_realize {k : ℕ∞} {f : CirclePt → E} (hf : CAt k f z) (hk : k ≤ 3) :
    CAt k (g.realize s z f) (g.emb z.1) :=
  CAt.chain (g := eval s z f) (by rw [h.point.back]; exact cat_eval s hf) (h.back₃.lower hk)

lemma grad {f : CirclePt → E} (hf : CAt 1 f z) :
    s.dep z.1 • grad4 (g.realize s z f) (g.emb z.1) = g.dD s f z := by
  funext k
  change s.dep z.1 • pd k (fun y => eval s z f (g.back y)) (g.emb z.1) = _
  rw [h.pd_back (cat_eval s hf).diff1]
  simp only [pd_eval_cov s _ hf.diff1, dD]

lemma metric_value (f : CirclePt → Ten ℝ) :
    g.metricAt s z f (g.emb z.1) = g.G' z.1 (f z) := by
  rw [metricAt, Pi.add_apply, push_apply, h.point.back, eval_eq]
  rfl

lemma norm (f : CirclePt → Ten ℝ) :
    g.base.normFactor (g.metricAt s z f) (g.emb z.1) = g.ν' z.1 (f z) := by
  rw [Ambient.normFactor, h.metric_value]; rfl

lemma cat_metric {k : ℕ∞} {f : CirclePt → Ten ℝ}
    (hf : CAt k f z) (hk : k ≤ 3) :
    CAt k (g.metricAt s z f) (g.emb z.1) :=
  (h.metric.lower hk).add (h.cat_push (cat_eval s hf) hk)

variable {f : CirclePt → Ten ℝ}

lemma gradient (hf : CAt 1 f z) :
    grad4 (g.metricAt s z f) (g.emb z.1) = g.slope s f z := by
  have hu := (cat_eval s hf).diff1
  have hp := h.put.diff (by decide)
  have hc := h.cat_push (cat_eval s hf) (by decide)
  rw [metricAt, grad4_add (h.metric.lower (by decide)) hc, funext (g.push_apply _)]
  funext k
  simp only [slope, g.p'_scaled s, dh, grad4, dp, dD, Pi.add_apply, Pi.smul_apply,
    add_assoc, add_right_inj, ← smul_add]
  rw [eq_inv_smul_iff₀ (s.dep_ne _), h.pd_back (hp.clm_apply hu)]
  simp only [pd_eval _ hp hu, pd_eval_cov s _ hf.diff1, eval_eq, map_sum, map_smul,
    smul_add, Finset.sum_add_distrib]

lemma dp_frame :
    gradFrame (g.frm z.1) (g.dp s f z) = g.eD s f z := by
  funext k
  simp only [gradFrame, dp, h.point.inFrame_put, dD]
  exact applyCols ..

end Regular
end

/-! ## Metric wave expansion -/

section
variable (g : Tube) (s : Span) (x : X 4) (q : Ten ℝ)

def low' (p : GradTen) :=
  low (g.G' x q) (g.U' x q) p (g.aux x) (g.daux x) 0 0

def high := Raw.wave (g.U' x q) (hes4 g.base.G (g.emb x))

def Fhost := g.base.F g.base.G (g.emb x)

/-- Depth-scaled wave after pulling back. -/
def box' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X 4 → E) : E :=
  box (g.A' s x q) (g.wb' s x q) f x

end

private lemma ambient_E (B : Ambient) (G : TenF) (y : X 4) :
    B.E G y = Raw.wave (invTen (G y)) (hes4 G y) +
      low (G y) (invTen (G y)) (grad4 G y) (B.a y) (grad4 B.a y) 0 0 := rfl

lemma box'_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Tube) (s : Span) {z : CirclePt} {f : CirclePt → E} (hf : CAt 2 f z) (q : Ten ℝ) :
    g.box' s z.1 q (eval s z f) = (∑ i, ∑ j, g.A' s z.1 q i j • cov s i (cov s j f) z) +
      ∑ i, g.wb' s z.1 q i • cov s i f z := by
  simp only [box', Inner.box, hes_eval s hf, pd_eval_cov s _ (hf.diff (by decide))]

/-- Nondegeneracy for the perturbed metric. -/
def ValidMetric (g : Tube) (x : X 4) (q : Ten ℝ) : Prop :=
  Mat.det (unpack (g.G' x q)) ≠ 0

lemma ValidMetric.isInv {g : Tube} {x : X 4} {q : Ten ℝ} (hv : g.ValidMetric x q) :
    IsInv (g.G' x q) (g.U' x q) := invTen_isInv hv

lemma cov_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Span) (i : Fin 4) (v : E) (z : CirclePt) :
    cov s i (fun _ => v) z = 0 := by
  simp only [cov, pd_const, smul_zero, add_zero]

lemma dD_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Tube) (s : Span) (v : E) (z : CirclePt) :
    g.dD s (fun _ => v) z = 0 := by
  funext k
  simp only [dD, cov_const, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

lemma slope_const (g : Tube) (s : Span) (q : Ten ℝ) (z : CirclePt) :
    g.slope s (fun _ => q) z = g.p' z.1 q := by
  funext k
  simp only [slope, dp, dD_const, Pi.zero_apply, map_zero, Pi.add_apply, Pi.smul_apply, smul_zero,
    add_zero]

lemma box'_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Tube) (s : Span) (x : X 4) (q : Ten ℝ) (v : E) :
    g.box' s x q (fun _ => v) = 0 := by
  simp only [box', Inner.box, show ∀ i, pd i (fun _ : X 4 => v) = fun _ => 0 from
    fun _ => funext fun _ => pd_const .., pd_const, smul_zero, Finset.sum_const_zero, add_zero]

namespace Regular
variable {g : Tube} {s : Span} {x : X 4} {z : CirclePt}

section
variable (h : Regular s g z.1) {f : CirclePt → Ten ℝ}
include h

-- Transform the second-order part: high (host Hessian), box hitting
-- the frame or perturbation, mixed term. Low (everything else)
-- sees the total metric gradient 'slope'.

private lemma main_E (hf : CAt 2 f z) :
    let x := z.1; let q := f z
    s.dep x • g.base.E (g.metricAt s z f) (g.emb x) =
      s.dep x • g.high x q +
      (g.box' s x q g.put q + g.put x (g.box' s x q (eval s z f)) +
       ∑ i, g.mix s x q i (cov s i f z)) +
      s.dep x • g.low' x q (g.slope s f z) := by
  have hu := cat_eval s hf
  have hp := h.put.lower (l := 2) (by decide)
  dsimp only
  rw [ambient_E, h.gradient (hf.lower (by decide)), h.metric_value, ← U', metricAt,
    hes4_add (h.metric.lower (by decide)) (h.cat_push hu (by decide)), wave_add,
    funext (g.push_apply _), smul_add, smul_add,
    h.wave_back (f := fun y => g.put y (eval s z f y)) (hp.clm_apply hu),
    box_clm hp hu _ _ (g.A'_symm s _ _), eval_eq]
  simp only [pd_eval_cov s _ (hf.diff (by decide))]
  rfl

end

/-- Freeze frame perturbation at depth times v; the mixed and other
derivative terms of the expansion then drop out. -/
lemma potential_eq (h : Regular s g x) (v : Ten ℝ) :
    let q := s.dep x • v
    g.potential s x v = inFrame (g.frm x)
      (g.high x q + g.box' s x q g.put v + g.low' x q (g.p' x q) - g.ν' x q • g.Fhost x) := by
  let z : CirclePt := (x, 0)
  let f : CirclePt → Ten ℝ := fun _ => s.dep x • v
  have hb : g.box' s x (f z) (eval s z f) = 0 := box'_const ..
  let G := g.metricAt s z f
  change inFrame _ (g.base.E G _ - g.base.normFactor G (g.emb x) • (g.Fhost x + 0)) = _
  rw [add_zero, Regular.norm (z := z) h f]
  congr 2
  apply smul_right_injective _ (s.dep_ne x)
  dsimp only
  rw [main_E (z := z) h (f := f) (.const _), smul_add, smul_add, ← map_smul]
  simp only [f, show z.1 = x from rfl, slope_const, cov_const, mix, hb, map_zero,
    smul_zero, Finset.sum_const_zero, add_zero]

lemma potential_zero (h : Regular s g x) :
    g.potential s x 0 = 0 := by
  have hpush : g.push (fun _ => (0 : Ten ℝ)) = 0 := by
    funext y
    rw [push_apply, map_zero]; rfl
  have he : g.ν x • g.Fhost x = g.base.E g.base.G (g.emb x) :=
    smul_inv_smul₀ h.point.accel _
  rw [potential, smul_zero, hpush, add_zero]
  change inFrame _ (_ - g.ν x • (g.Fhost x + 0)) = _
  rw [add_zero, he, sub_self, (inFrame_linear _).map_zero]

lemma scaled_potential (h : Regular s g x) (q : Ten ℝ) :
    s.dep x • g.potential s x ((s.dep x)⁻¹ • q) =
      inFrame (g.frm x) (s.dep x • g.high x q + g.box' s x q g.put q +
        s.dep x • g.low' x q (g.p' x q) - s.dep x • g.ν' x q • g.Fhost x) := by
  simp only [h.potential_eq, ← (inFrame_linear _).map_smul, smul_sub, smul_add, map_smul,
    smul_inv_smul₀ (s.dep_ne _)]

end Regular

/-- Quadratic in first derivatives. -/
def quad (g : Tube) (s : Span) (f : CirclePt → Ten ℝ) (z : CirclePt) :=
  (-2 : ℝ) • quadratic (Uframe (f z)) (g.eD s f z)

namespace Regular
variable {g : Tube} {s : Span} {z : CirclePt}
variable (h : Regular s g z.1) {f : CirclePt → Ten ℝ}
include h

-- Expand low in those gradient slots corresponding to derivatives
-- of the frame perturbation. Put the quadratic in frame components.

private lemma framed_low (hv : g.ValidMetric z.1 (f z)) :
    let x := z.1; let q := f z
    inFrame (g.frm x) (s.dep x • g.low' x q (g.slope s f z)) =
      inFrame (g.frm x) (s.dep x • g.low' x q (g.p' x q)) +
      (∑ i, inFrame (g.frm x) (g.first s x q i (cov s i f z))) +
      (s.dep x)⁻¹ • g.quad s f z := by
  dsimp only
  rw [low', slope, low_dP hv.isInv, quadratic_smul, (eFirst_linear ..).map_smul,
    smul_sub, smul_add, smul_inv_smul₀ (s.dep_ne _)]

  have hl := inFrame_linear (g.frm z.1)
  rw [smul_comm (s.dep z.1) (2 : ℝ), smul_inv_smul₀ (s.dep_ne _), hl.map_sub, hl.map_add]
  rw [sub_eq_add_neg]
  congr 1
  · congr 1
    rw [dp_sum, linear_sum (eFirst_linear ..), linear_sum hl]
    rfl
  · rw [hl.map_smul, hl.map_smul, ← quadratic_frame h.point.frame_det, h.point.frameU,
      h.dp_frame, quad, smul_comm _ (-2 : ℝ), neg_smul]

-- Collect by order of derivative falling on perturbation;
-- potential absorbs zeroth order.

private lemma metric_wave (hf : CAt 2 f z) (hv : g.ValidMetric z.1 (f z)) (η : TenF) :
    let x := z.1; let q := f z
    s.dep x • g.pull (g.base.left (g.metricAt s z f) (g.push η)) x =
      (∑ i, ∑ j, g.A' s x q i j • cov s i (cov s j f) z) +
      (∑ i, g.bm' s x q i (cov s i f z)) +
      s.dep x • g.potential s x ((s.dep x)⁻¹ • q) -
      s.dep x • g.ν' x q • η x +
      (s.dep x)⁻¹ • g.quad s f z := by
  have hl := inFrame_linear (g.frm z.1)
  dsimp only
  rw [pull, Ambient.left, Pi.sub_apply, Ambient.rhs, h.norm, push_apply, h.point.back,
    ← hl.map_smul, smul_sub, h.main_E hf, h.scaled_potential, ← Fhost]
  simp only [hl.map_sub, hl.map_add, h.framed_low hv, h.point.inFrame_put, linear_sum hl,
    bm', Finset.sum_add_distrib]

  simp only [box'_eval _ _ hf, hl.map_smul, hl.map_add, h.point.inFrame_put, smul_add]
  abel

end Regular

section
variable (g : Tube) (s : Span)

def principalDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : CirclePt → E) (z : CirclePt) (q : Ten ℝ) :=
  ∑ i, ∑ j, (g.A' s z.1 q i j - g.A s z.1 i j) • cov s i (cov s j f) z

def bmDiff (x : X 4) (q : Ten ℝ) (i : Fin 4) : Ten ℝ →L[ℝ] Ten ℝ :=
  asCLM (g.bm' s x q i) - asCLM (g.bm s x i)

lemma bmDiff_apply (x q i v) :
    g.bmDiff s x q i v = g.bm' s x q i v - g.bm s x i v := by
  rw [bmDiff, sub_apply, coe_asCLM (bm'_linear ..), coe_asCLM (bm_linear ..)]

def potError (x : X 4) (v : Ten ℝ) :=
  g.potential s x v - asCLM (g.potential s x) v

/-- Metric nonlinearity. -/
def nonlinear (Q : Fields) (z : CirclePt) : Ten ℝ :=
  let x := z.1; let q := Q.total z
  g.principalDiff s Q.total z q +
    (∑ i, g.bmDiff s x q i (cov s i Q.total z)) +
    s.dep x • g.potError s x ((s.dep x)⁻¹ • q) -
    s.dep x • (g.ν' x q - g.ν x) • Q.η x +
    (s.dep x)⁻¹ • g.quad s Q.total z

end

/-- Circle form of the reduced metric equation residual.
Linearization plus nonlinear terms. -/
lemma Regular.met_eq {g : Tube} {s : Span} {z : CirclePt}
    (h : Regular s g z.1) {Q : Fields}
    (hf : CAt 2 Q.total z) (hv : g.ValidMetric z.1 (Q.total z)) :
    g.met s Q z =
      (g.linM s).circle s Q.total z - (s.dep z.1 * g.ν z.1) • Q.η z.1 +
      g.nonlinear s Q z := by
  change s.dep z.1 • g.pull (g.base.left (g.metricAt s z Q.total) (g.push Q.η)) z.1 = _
  rw [h.metric_wave hf hv, lin_circle s _ hf]
  simp only [linM, coe_asCLM (bm_linear ..), nonlinear, principalDiff, bmDiff_apply,
    potError, sub_smul, smul_sub, Finset.sum_sub_distrib, map_smul, mul_smul,
    smul_inv_smul₀ (s.dep_ne _)]
  abel

lemma Regular.resid_eq {g : Tube} {s : Span} {z : CirclePt}
    (h : Regular s g z.1) {Q : Fields} (hn : g.ν' z.1 (Q.total z) ≠ 0) :
    g.resid s Q (s.shift z) (g.emb z.1) =
      (g.ν' z.1 (Q.total z))⁻¹ • (s.dep z.1)⁻¹ • g.put z.1 (g.met s Q z) := by
  rw [met]
  rw [map_smul, pull, h.point.put_inFrame, inv_smul_smul₀ (s.dep_ne z.1),
    Ambient.left, Pi.sub_apply, Ambient.rhs, ← metricAt_total, h.norm, smul_sub,
    inv_smul_smul₀ hn, ← h.norm, ← sub_sub]
  rfl

/-! ## Background constraint Hessian -/

/-- Depth-scaled background constraint Hessian. -/
def dHess (g : Tube) (s : Span) (x : X 4) :=
  s.dep x • hes4 g.background (g.emb x)

namespace Regular
variable {g : Tube} {s : Span} {x : X 4} (h : Regular s g x)
include h

lemma C : CAt 2 g.background (g.emb x) :=
  Frozen.C_cAt_det h.metric h.point.metric (h.coeff.lower (by decide))

lemma dHess_eq (i j : Fin 4) :
    g.dHess s x i j =
      ∑ k, g.dj s x k i • pd k (fun x => grad4 g.background (g.emb x) j) x := by
  have hu : CAt 1 (pd j g.background) (g.emb x) :=
    h.C.pd j (by decide)
  have he : pd j g.background =ᶠ[𝓝 (g.emb x)]
      fun y => pd j g.background (g.emb (g.back y)) :=
    h.right.mono fun _ hy => congrArg _ hy.symm
  change s.dep x • pd i (pd j g.background) (g.emb x) = _
  rw [pd_congr i he]
  exact h.pd_back (hu.chain h.emb).diff1 i

end Regular

/-! ## Periodicity of residuals -/

variable (g : Tube) (s : Span) {Q : Fields} {q : State}
local notation "turn" => 2 * Real.pi

lemma putC_phase {v : CirclePt → X 4} (hv : Cyc.Per v) (ψ : ℝ) :
    g.putC s v (ψ + turn) = g.putC s v ψ := by
  funext y
  simp only [putC, ← add_assoc, hv _ _]

lemma wave_phase (hp : Cyc.Per Q.h) (ψ : ℝ) : g.wave s Q (ψ + turn) = g.wave s Q ψ := by
  simp only [wave, Fields.q, ← add_assoc, hp _ _]

lemma wavemetric_phase (hp : Cyc.Per Q.h) (ψ : ℝ) :
    g.wavemetric s Q (ψ + turn) = g.wavemetric s Q ψ := by
  simp only [wavemetric, wave_phase g s hp]

lemma per_met (hp : Cyc.Per Q.h) : Cyc.Per (g.met s Q) := by
  intro x ψ
  simp only [met, Span.shift, add_sub_right_comm ψ (turn), wavemetric_phase g s hp]

lemma per_tension (hp : Cyc.Per Q.h) : Cyc.Per (g.tension s Q) := by
  intro x ψ
  simp only [tension, add_sub_right_comm ψ (turn), wave_phase g s hp]

lemma per_cAdd (hc : Cyc.Per q.c) : Cyc.Per (g.cAdd s q) := by
  intro x ψ
  simp only [cAdd, hc _ _]

lemma per_con (hp : Cyc.Per q.h) (hc : Cyc.Per q.c) : Cyc.Per (g.con s q) := by
  intro x ψ
  simp only [con, g.per_cAdd s hc x ψ, g.per_tension s hp x ψ]

lemma per_cw (hp : Cyc.Per q.h) (hc : Cyc.Per q.c) : Cyc.Per (g.cw s q) := by
  intro x ψ
  simp only [cw, Span.shift, add_sub_right_comm ψ (turn), wavemetric_phase g s hp, cTrial,
    g.putC_phase s (g.per_cAdd s hc)]

lemma per_opDiff (hp : Cyc.Per Q.h) {v : CirclePt → X 4} (hv : Cyc.Per v) :
    Cyc.Per (g.opDiff s Q v) := by
  intro x ψ
  simp only [opDiff, add_sub_right_comm ψ (turn), wave_phase g s hp, putC_phase g s hv]

end Tube

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
