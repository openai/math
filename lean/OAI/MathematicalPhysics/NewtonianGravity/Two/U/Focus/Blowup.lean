module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus.Zoom
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv

/-!
# The two-scale blow-up

Given the tuning hypotheses `ZoomLimit`, pass to the limit both at
unit scale (to get convergence to the model) and in the regime of
large growth steps (to get the step tests).

The same calculation works in both regimes. Recall that a step takes
scale X to X' (`X.next`), with physical widths D,E and D',E' respectively.
The position variables in the link are thus of different scales.
Each raw momentum splits (up to signs) as:

* frozen part (`G/2`), rescaled at **its own** scale;
* interaction part (`r • I`). Evaluate this first with **both** positions
  at scale X', in momentum units of scale X.

It's then just Taylor's formula with smoothly converging normalized
remainders; by working in link form until the last step, we don't need
estimates of inverse maps in these unequal units.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
open scoped FastNormed FastBox
open Stage (ext₂)
open Filter Set
open scoped Topology ContDiff

variable {ι : Type*} {l : Filter ι}

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quadratically normalized remainder at 0. -/
def rem2 (f : E → Q) (d : ℝ) (x : E) :=
  (d ^ 2)⁻¹ • (f (d • x) - f 0 - d • fderiv ℝ f 0 x)

theorem expand {d : ℝ} (hd : d ≠ 0) (f : E → Q) (x : E) :
    f (d • x) = f 0 + fderiv ℝ f 0 (d • x) + d ^ 2 • rem2 f d x := by
  rw [map_smul, rem2, smul_inv_smul₀ (pow_ne_zero _ hd), sub_sub, add_sub_cancel]

theorem cv_rem2 [FiniteDimensional ℝ E]
    {f : ι → E → Q} {g : E → Q} {d : ι → ℝ} (hf : CConv ω l 0 f g)
    (hd : Tendsto d l (𝓝 0)) (hne : ∀ i, d i ≠ 0) (x : E) :
    CConv ω l x (fun i => rem2 (f i) (d i))
      (fun y => (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ g) 0 y y) := by
  have h := hf.slope_sq (x := x) (A := fun _ => 0) (m := ω) le_top
    cConv_zero cConv_id (cConv_const hd) (.of_forall fun _ => hne _)
  simp only [zero_add] at h
  exact h

/-- Soft-soft quadratic coefficient. -/
def quadratic (g : Q → Q) := (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ g) 0 e₀ e₀

theorem cv_soft {f : ι → Q → Q} {g : Q → Q} {d a : ι → ℝ} (hf : CConv ω l 0 f g)
    (hd : Tendsto d l (𝓝 0)) (hne : ∀ i, d i ≠ 0) (ha : Tendsto a l (𝓝 0)) (x : Q) :
    CConv ω l x (fun i y => rem2 (f i) (d i) (diag 1 (a i) y))
      (fun y => y 0 ^ 2 • quadratic g) := by
  refine ((cv_diag tendsto_const_nhds ha cConv_id).post (cv_rem2 hf hd hne _)).congr
    (.of_forall fun _ => rfl) (.of_forall fun y => ?_)
  have hh : diag 1 0 y = y 0 • e₀ := by
    rw [diag, pair_eq, zero_mul, zero_smul, one_mul, add_zero]
  dsimp only
  rw [hh, quadratic, map_smul, map_smul, _root_.smul_apply, smul_smul (y 0),
    pow_two, smul_comm]

end Taylor

/-! ## Expansions -/

namespace Zoom
variable (Z : Zoom) (X : Scale)

private theorem pos_diag (x : Q) :
    X.D Z.r • diag 1 (X.a Z.r) x = Z.position X x := by
  rw [smul_diag, mul_one, mul_comm (X.D _), X.aD]
  rfl

private theorem tuned_F (h : Z.Tuned) (x : Q) :
    Z.F X x =
      pair (-Z.A * X.κ ^ 2 - 2 * X.κ * x 0) (x 1 * fderiv ℝ Z.G 0 e₁ 1) +
      diag 1 (X.b Z.r) (rem2 Z.G (X.D Z.r) (diag 1 (X.a Z.r) x)) := by
  rw [F, ← Z.pos_diag, expand (X.D_pos Z.pos).ne' Z.G, Z.pos_diag]
  refine (congrArg (Z.unscaleP X) ?_).trans (Z.unscale_scale X _)
  rw [scaleP, diag_add, diag_diag, mul_one, mul_comm (X.E _) (X.b _), X.bE]
  congr 1
  · rw [position, diag, pair_eq, map_add, map_smul, map_smul, h.gap, h.soft,
      show Z.r ^ 4 = (Z.r ^ 2) ^ 2 by rw [← pow_mul], ← X.κD Z.r]
    apply ext₂ <;>
      simp only [add_apply, smul_apply, pair₀, pair₁, diag₀, diag₁, h.stiff] <;> est
  · exact ext₂ rfl rfl

private theorem vanish (x : Q) : fderiv ℝ Z.I 0 (x, 0) = 0 := by
  by_cases h : DifferentiableAt ℝ Z.I 0
  · have h' : Dx 0 x (fun u => Z.I (u, 0)) (fderiv ℝ Z.I 0 (x, 0)) :=
      Dx.comp (f := fun u => (u, 0)) (.intro h.hasFDerivAt)
        ((Dx.id 0 x).prodMk (Dx.const ..))
    rw [← h'.eq, show (fun u => Z.I (u, 0)) = (fun _ => 0) from funext Z.I_zero, fderiv_fun_const]
    rfl
  · rw [fderiv_zero_of_not_differentiableAt h]
    rfl

private def two (a : ℝ) (x y : Q) : P4 := (diag 1 a x, diag 1 a y)

private def linear (y : Q) :=
  pair
    (X.t⁻¹ * Z.B * y 0 + (fderiv ℝ Z.I 0 (0, e₁)) 0 * y 1)
    (fderiv ℝ Z.I 0 (0, e₀) 1 * y 0 + X.next.a Z.r * fderiv ℝ Z.I 0 (0, e₁) 1 * y 1)

private theorem I_lin (h : Z.Tuned) (x y : Q) :
    fderiv ℝ Z.I 0 (x, Z.position X.next y) =
    diag (X.next.E Z.r) (X.next.D Z.r)
      (linear Z X y) := by
  unfold linear
  have hxy : (x, Z.position X.next y) = (x, 0) +
      ((X.next.D Z.r * y 0) • ((0, e₀) : P4) + (X.next.E Z.r * y 1) • (0, e₁)) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, position, diag]
    rw [pair_eq]
  rw [hxy, map_add, vanish, zero_add, map_add, map_smul, map_smul]
  apply ext₂ <;>
    simp only [add_apply, smul_apply, diag₀, diag₁, pair₀, pair₁, h.mix]
  · rw [mul_add, ← mul_assoc (X.next.E _) _ (y _), ← mul_assoc (X.next.E _),
      X.E_shrink, ← X.rD_next]
    est
  · rw [← X.next.aD]
    est

private theorem tuned_J (h : Z.Tuned) (x y : Q) :
    Z.J X x y = linear Z X y + diag (X.next.b Z.r) (X.next.D Z.r)
      (rem2 Z.I (X.next.D Z.r) (two (X.next.a Z.r) x y)) := by
  have e : X.next.D Z.r • two (X.next.a Z.r) x y =
      (Z.position X.next x, Z.position X.next y) := by
    rw [two, Prod.smul_mk, pos_diag, pos_diag]
  have z : Z.I 0 = 0 := Z.I_zero 0
  rw [J, ← e, expand (X.next.D_pos Z.pos).ne' Z.I, e, z, zero_add, Z.I_lin X h]
  refine (congrArg (Z.unscaleP X) ?_).trans (Z.unscale_scale X _)
  rw [scaleP, smul_add, smul_diag, X.rE_next, X.rD_next, diag_add]
  congr 1
  rw [diag_diag, smul_smul, ← X.rE_next, ← X.rD_next, mul_assoc Z.r, mul_assoc Z.r,
    mul_comm (X.next.E _), X.next.bE, ← sq]
  exact ext₂ rfl rfl

end Zoom

/-! ## Link limit -/

namespace ZoomLimit

private theorem entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ι → E → Q} {p : E → Q} {x : E}
    (hf : CConv ω l x f p) (v : E) (j : Fin 2) :
    Tendsto (fun i => fderiv ℝ (f i) x v j) l (𝓝 (fderiv ℝ p x v j)) :=
  (cv_proj ((hf.fderiv (k' := ω) le_top).clm_apply
    (cConv_const (tendsto_const_nhds (x := v)))) j).tendsto_center

variable {Z : ι → Zoom} {A B σ : ℝ} {X : ι → Scale}

theorem cv_F (h : ZoomLimit l Z A B)
    (hx : Scale.Tiny l X (fun i => (Z i).r) σ) (x : Q) :
    CConv ω l x (fun i => (Z i).F (X i)) (grad A (σ ^ 2)) := by
  obtain ⟨g, hg, he, hq⟩ := h.gap
  have hu := cv_soft hg hx.D (fun i => ((X i).D_pos (Z i).pos).ne') hx.a x
  have hv := (cv_diag (tendsto_const_nhds (x := 1)) hx.b hu)
  have hxid : CConv ω l x (fun _ x => x) (fun x => x) := cConv_id
  have h1 := cConv_const (k := ω) (x := x) (h.a.neg.mul (hx.κ.pow 2))
  have h1 := h1.sub ((cConv_const (hx.κ.const_mul 2)).mul (cv_proj hxid 0))
  have h2 := (cv_proj hxid 1).mul (cConv_const (entry hg e₁ 1))
  refine ((cv_pair h1 h2).add hv).congr ?_ ?_
  · exact (tendsto_fst.eventually h.tuned).mono fun _ hz => Zoom.tuned_F _ _ hz _
  · refine Eventually.of_forall fun y => ?_
    apply ext₂ <;>
      simp only [grad, add_apply, pair₀, pair₁, diag₀, diag₁, smul_apply, quadratic, hq, he] <;>
      est

theorem cv_J (h : ZoomLimit l Z A B)
    (hx : Scale.Tiny l X (fun i => (Z i).r) σ)
    (hy : Scale.Tiny l (fun i => (X i).next) (fun i => (Z i).r) σ) (z : P4) :
    CConv ω l z (fun i w => (Z i).J (X i) w.1 w.2) (fun w => mixed (σ * B) w.2) := by
  obtain ⟨g, hg, he, hf⟩ := h.interaction
  have id' : CConv ω l z (fun _ w => w) (fun w => w) := cConv_id
  have hone : Tendsto (fun _ => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hu := ((cv_diag hone hy.a id'.fst).prodMk (cv_diag hone hy.a id'.snd)).post
    (cv_rem2 hg hy.D (fun i => ((X i).next.D_pos (Z i).pos).ne') _)
  have h0 := cv_proj id'.snd 0
  have h1 := cv_proj id'.snd 1
  refine ((cv_pair
    (((cConv_const (hx.inv_t.mul h.b)).mul h0).add
      ((cConv_const (entry hg (0, e₁) 0)).mul h1))
    (((cConv_const (entry hg (0, e₀) 1)).mul h0).add
      ((cConv_const (hy.a.mul (entry hg (0, e₁) 1))).mul h1))).add
    (cv_diag hy.b hy.D hu)).congr ?_ ?_
  · exact (tendsto_fst.eventually h.tuned).mono fun _ hz => Zoom.tuned_J _ _ hz _ _
  · exact Eventually.of_forall fun y => by
      simp only [diag_null, he, hf, one_mul, zero_mul, add_zero, mixed_apply]

private theorem cv_grad (h : ZoomLimit l Z A B)
    (hx : Scale.Tiny l X (fun i => (Z i).r) σ) (x : Q) :
    CConv ω l x (fun i => grad (Z i).A (X i).κ) (grad A (σ ^ 2)) :=
  let id' : CConv ω l x (fun _ x => x) (fun x => x) := cConv_id
  let x0 := cv_proj id' 0
  cv_pair (((x0.pow 2).sub (cConv_const (h.a.mul (hx.κ.pow 2)))).sub
    ((cConv_const (hx.κ.const_mul 2)).mul x0)) (cv_proj id' 1).neg

private theorem two_halves (g : Q) :
    (1 / 2 : ℝ) • g + (1 / 2 : ℝ) • g = g := by
  rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

/-- Limiting relative-coordinate link. -/
theorem relative (h : ZoomLimit l Z A B)
    (hx : Scale.Tiny l X (fun i => (Z i).r) σ)
    (hy : Scale.Tiny l (fun i => (X i).next) (fun i => (Z i).r) σ) (z : P4) :
    CConv ω l z (fun i w => (Z i).incoming (X i) w.1 w.2)
      (fun w => grad A (σ ^ 2) w.1 + mixed (σ * B) w.2) ∧
    CConv ω l z (fun i w => (Z i).outgoing (X i) w.1 w.2)
      (fun w => -diag (σ ^ 2) σ (mixed (σ * B) (diag σ σ w.1))) ∧
    (∀ᶠ w in l ×ˢ 𝓝 z, (Z w.1).Spans (X w.1) w.2.1 w.2.2) := by
  have id' : CConv ω l z (fun _ w => w) (fun w => w) := cConv_id
  have x := id'.fst
  have y := id'.snd
  have sx := cv_diag hx.inv_s hx.inv_t x
  have hh : CConv ω l z (fun _ _ => (1 / 2 : ℝ)) (fun _ => 1 / 2) := cConv_const tendsto_const_nhds
  refine ⟨?_, ?_, ?_⟩
  · have hv := (hh.smul (x.post (h.cv_grad hx _))).add
      ((hh.smul (x.post (h.cv_F hx _))).add ((sx.prodMk y).post (h.cv_J hx hy _)))
    exact hv.congr (.of_forall fun _ => Zoom.incoming_eq ..)
      (.of_forall fun _ => by dsimp only; rw [← add_assoc, two_halves])
  · have hv := (hh.smul (y.post (h.cv_grad hy _))).sub
      ((hh.smul (y.post (h.cv_F hy _))).add
        (cv_diag (hx.inv_s.pow 2) hx.inv_t ((y.prodMk sx).post (h.cv_J hx hy _))))
    exact hv.congr (.of_forall fun _ => Zoom.outgoing_eq ..)
      (.of_forall fun _ => by dsimp only; rw [← sub_sub, sub_self, zero_sub])
  · have hv := ((cv_diag hx.D hx.E x).prodMk (cv_diag hy.D hy.E y)).tendsto_nhds
    simp only [diag_null] at hv
    exact hv.eventually h.links

end ZoomLimit

namespace ZoomLimit

variable {Z : ι → Zoom} {A B : ℝ}

/-! ## Unit scale -/

theorem model (h : ZoomLimit l Z A B) (z : P4) :
    CConv ω l z (fun i => (Z i).M) (H A B) := by
  let q (w : P4) := (mixed B).symm (w.2 - site A w.1)
  have hq : ContinuousAt q z :=
    (mixed B).symm.continuous.continuousAt.comp (continuousAt_snd.sub
      ((cd_site (k := ω) A).continuous.continuousAt.comp continuousAt_fst))
  have hx := Scale.tiny_unit h.r
  obtain ⟨hi, ho, hs⟩ := h.relative hx (by simpa only [Scale.next_unit]) (z.1, q z)
  simp only [one_pow, grad_one, one_mul, diag_one] at hi ho
  -- Solve for second position from given initial data.
  have aux : CConv ω l (z, q z) (fun _ y => y) (fun y => y) := cConv_id
  have he := ((aux.fst.fst.prodMk aux.snd).post hi).sub aux.fst.snd
  dsimp only at he
  have hg := he.implicit_graph le_top hq
    (.of_forall fun w => by
      dsimp only [q]
      rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, sub_self])
    (by
      dsimp only
      rw [fderiv_sub_const, fderiv_const_add, (mixed B).fderiv]
      exact ⟨_, rfl⟩)
  have cv := cConv_id.fst.prodMk hg.conv
  refine (hg.conv.prodMk (cv.post ho)).congr ?_ (.of_forall fun _ => H_apply ..)
  filter_upwards [cv.tendsto_nhds.eventually hs, hg.solves] with w hw hw'
  have hr := hw.unit_rule
  rw [sub_eq_zero] at hw'
  rw [hw'] at hr
  exact hr

/-! ## Large rectangle regime -/

private def pLim (z : P4) :=
  grad 0 0 (center z.1) + mixed 0 (center z.2)

private def c : ℝ := -√2 / 2

private theorem c_sq : c ^ 2 = 1 / 2 := by
  unfold c; est

private theorem c_ne : c ≠ 0 := by est [c_sq]

private def pre : Q →L[ℝ] Q :=
  LinearMap.toContinuousLinearMap
    { toFun := diag (-1 / 2) c
      map_add' := diag_add _ _
      map_smul' := diag_smul _ _ }

private theorem pre_apply (x : Q) : pre x = diag (-1 / 2) c x := rfl

private theorem pre_inj : Function.Injective pre :=
  (diagEquiv (by norm_num : (-1 / 2 : ℝ) ≠ 0) c_ne).injective

private theorem norm2 (x : Q) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Stage.innerQ, sq, sq]

private theorem pre_bound : ‖pre‖ ≤ 4 := by
  refine pre.opNorm_le_bound (by norm_num) fun x => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm2, mul_pow, norm2, pre_apply, diag₀, diag₁, mul_pow, mul_pow, c_sq]
  est

private theorem pre_zero : pre (pLim 0) = 0 := by
  suffices pLim 0 = 0 by rw [this, map_zero]
  apply ext₂ <;>
    simp only [pLim, grad, center, mixed_apply, Prod.fst_zero, Prod.snd_zero,
      add_apply, pair₀, pair₁, zero_apply] <;> est

private theorem error_formula :
    (fun z : P4 => pre (pLim z) - z.1) =
      fun z => pair ((-1 / 2) * z.1 0 ^ 2) 0 + c • pair (z.2 1) (z.2 0) := by
  funext z
  rw [pre_apply]
  have he : c * √2 = -1 := by unfold c; est
  apply ext₂
  · simp only [sub_apply, diag₀, pLim, grad, mixed_apply, center, add_apply, smul_apply,
      pair₀, pair₁, c]
    est
  · simp only [sub_apply, diag₁, pLim, grad, mixed_apply, center, add_apply, smul_apply,
      pair₀, pair₁]
    est [he]

private theorem error_deriv (z v : P4) :
    fderiv ℝ (fun z : P4 => pre (pLim z) - z.1) z v =
      pair (-(z.1 0 * v.1 0)) 0 + c • pair (v.2 1) (v.2 0) := by
  rw [error_formula]
  have h := Dx.id z v
  have hx := ((dx_proj h.fst 0).pow 2).const_mul (-1 / 2)
  have hx' : Dx z v (fun z => (-1 / 2) * z.1 0 ^ 2) (-(z.1 0 * v.1 0)) :=
    hx.congr (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; est)
  exact ((dx_pair hx' (Dx.const ..)).add
    ((dx_pair (dx_proj h.snd 1) (dx_proj h.snd 0)).const_smul c)).eq

private theorem error_bound (z : P4) (hz : z ∈ window) :
    ‖fderiv ℝ (fun z : P4 => pre (pLim z) - z.1) z‖ < 86 / 100 := by
  refine lt_of_le_of_lt (b := 0.8)
    (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_) (by norm_num)
  have swap : ‖pair (v.2 1) (v.2 0)‖ = ‖v.2‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [norm2, norm2, pair₀, pair₁, add_comm])
  have soft (s : ℝ) : ‖pair s 0‖ = ‖s‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [norm2, pair₀, pair₁]; est)
  rw [error_deriv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, swap, soft, norm_neg, norm_mul]
  have hc : ‖c‖ ≤ 0.72 := by est [c_sq]
  have hz' := (PiLp.norm_apply_le z.1 0).trans (mem_closedBall_zero_iff.mp hz.1)
  have hv := (PiLp.norm_apply_le v.1 0).trans (norm_fst_le v)
  refine (add_le_add (mul_le_mul hz' hv (norm_nonneg _) (by norm_num))
    (mul_le_mul hc (norm_snd_le v) (norm_nonneg _) (by norm_num))).trans ?_
  est

/-- In the admissible regime, the normalized step tests eventually hold. -/
theorem step (h : ZoomLimit l Z A B) {X : ι → Scale}
    (hx : Scale.Tiny l X (fun i => (Z i).r) 0)
    (hy : Scale.Tiny l (fun i => (X i).next) (fun i => (Z i).r) 0) :
    ∀ᶠ i in l, (Z i).StrongStep (X i) := by
  let f (z : P4) := (center z.1, center z.2)
  have hf (z : P4) : CConv ω l z (fun _ => f) f :=
    cConv_fixed (.of_forall fun _ =>
      ((cd_center.comp contDiff_fst).prodMk (cd_center.comp contDiff_snd)).contDiffAt)
  have rel := h.relative hx hy
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, diag_null, neg_zero] at rel
  have hs : ∀ᶠ w in l ×ˢ 𝓝ˢ window,
      (Z w.1).Spans (X w.1) (center w.2.1) (center w.2.2) :=
    compact_window.mem_prod_nhdsSet_of_forall fun z _ =>
      (hf z).tendsto_nhds.eventually (rel (f z)).2.2
  have hout : ∀ᶠ i in l, Small 1 window (hitTol / 2) ((Z i).pb (X i)) :=
    eventually_small (fun z _ => ((hf z).post (rel (f z)).2.1).of_le le_top)
      compact_window (by norm_num [hitTol])
  have hin : ∀ᶠ i in l, Incoming ((Z i).pa (X i)) := by
    refine eventually_incoming (p₀ := pLim) pre pre_inj pre_bound ?_ ?_ error_bound
    · intro z _
      have hg := (hf z).post (rel (f z)).1
      rw [show grad A 0 = grad 0 0 by ext; simp [grad]] at hg
      exact hg.of_le le_top
    · rw [pre_zero, norm_zero]
      norm_num
  filter_upwards [hs.curry, hin, hout] with i a b c using ⟨a, b, c⟩

end ZoomLimit

/-! ## Combining growth and synthesis

A family of tuned links, indexed by the two model parameters and
the dwell time, will be provided from the contact. The convergence
hypothesis is local in the parameters (tested on sequences);
below we extract a **uniform** threshold for successful steps.

Thus we can first choose a single successful model, including
access to sufficiently wide rectangles. We then fix a crossing
within the admissible threshold. Growth takes the access out
to this crossing. Along a sequence of dwell times increasing
to infinity we have both return success and access in the
form `Zoom.Launch`.
-/

structure Tuning (Z : ℝ → ℝ → ℕ → Zoom) : Prop where
  exact_A (A B n) : (Z A B n).A = A
  limit {a b : ℕ → ℝ} {A B : ℝ} {n : ℕ → ℕ} :
    Tendsto a atTop (𝓝 A) → Tendsto b atTop (𝓝 B) → Tendsto n atTop atTop →
    ZoomLimit atTop (fun i => Z (a i) (b i) (n i)) A B
  rate (A B : ℝ) : ∃ θ < 0,
    Tendsto (fun n => Real.log (Z A B n).r / n) atTop (𝓝 θ)

namespace Tuning
variable {Z : ℝ → ℝ → ℕ → Zoom}

private def Uniform (Z : ℝ → ℝ → ℕ → Zoom) (A₀ η : ℝ) (N : ℕ) : Prop :=
  ∀ A B n (X : Scale), |A - A₀| + |B| < η → N ≤ n →
    X.Admiss (Z A B n).r η → X.next.Admiss (Z A B n).r η →
    (Z A B n).StrongStep X

private theorem uniform (h : Tuning Z) (A₀ : ℝ) :
    ∃ η > 0, η ≤ 1 ∧ ∃ N, Uniform Z A₀ η N := by
  let η (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra! bad
  have bad' (i : ℕ) := bad (η i) (by unfold η; positivity) (by unfold η; est) i
  unfold Uniform at bad'
  push Not at bad'
  choose a b n X hab hn hx hy hf using bad'
  have ha : Tendsto a atTop (𝓝 A₀) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun i => norm_nonneg _) (fun i => by est [hab i]) hη)
  have hb : Tendsto b atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun i => norm_nonneg _) (fun i => by est [hab i]) hη)
  have hp (i) := (Z (a i) (b i) (n i)).pos
  obtain ⟨i, hi⟩ := ((h.limit ha hb (tendsto_atTop_mono hn tendsto_id)).step
    (Scale.tiny_admiss hp hη (.of_forall hx)) (Scale.tiny_admiss hp hη (.of_forall hy))).exists
  exact hf i hi

end Tuning

/-- Return and launch achieved through a sequence of zooms ending at
the specified scales. `X` is the penultimate scale. -/
structure Run (G : GateTest 2) (k : ℕ) (ε : ℝ) (C : PC 2 ≃ P4)
    (Z : ℕ → Zoom) (X : ℕ → Scale) (d e : ℝ) : Prop where
  d_final (p) : (X p).next.D (Z p).r = d
  e_final (p) : (X p).next.E (Z p).r = e
  d_small : Tendsto (fun p => (X p).D (Z p).r) atTop (𝓝 0)
  e_small : Tendsto (fun p => (X p).E (Z p).r) atTop (𝓝 0)
  success : ∀ᶠ p in atTop,
    G.Return k ε (Symp.canon Q) (Z p).M C ∧ (Z p).Launch (X p) G ε C

namespace Tuning
variable {Z : ℝ → ℝ → ℕ → Zoom}

theorem reach (h : Tuning Z) (hs : Stage.StaggeredSpec)
    (G : GateTest 2) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hA : Metric.closedBall 0 ε ⊆ G.A) :
    ∃ η > 0, ∃ A B C, ∀ d e : ℝ, 0 < d → 0 < e → e / d < η → d ^ 2 / e < η →
      ∃ (n : ℕ → ℕ) (X : ℕ → Scale), Tendsto n atTop atTop ∧
        Run G k ε C (fun p => Z A B (n p)) X d e := by
  obtain ⟨A₀, hm⟩ := model_gates hs G k hε hA
  obtain ⟨η, hη, hη', N, hN⟩ := uniform h A₀
  obtain ⟨u, hu, hu', A, B, C, hg⟩ :=
    ((eventually_gt_atTop 1).and
      ((tendsto_inv_atTop_zero.eventually (gt_mem_nhds hη)).and hm)).exists
  change u⁻¹ < η at hu'
  have hclose : |A - A₀| + |B| < η := lt_trans hg.close (by rwa [one_div])
  have hl {n} (hn : Tendsto n atTop atTop) :
      ZoomLimit atTop (fun p => Z A B (n p)) A B :=
    h.limit tendsto_const_nhds tendsto_const_nhds hn
  obtain ⟨θ, hθ, hθ'⟩ := h.rate A B
  refine ⟨η, hη, A, B, C, fun d e hd he ha hb => ?_⟩
  obtain ⟨n, Y, hn, hy⟩ := Scale.growth (fun i => (Z A B i).pos)
    (hl tendsto_id).r hθ' hθ hη' hu hu' hd he ha hb
  refine ⟨n, fun p => Y p 1, hn, ?_, ?_, hy.pen_D, hy.pen_E, ?_⟩
  · intro p; rw [hy.next p 0]; exact hy.final_D p
  · intro p; rw [hy.next p 0]; exact hy.final_E p
  · have ht := hg.eventually hA (one_pos.trans hu).ne' hy.initial_W hy.initial_V (hl hn).model
    filter_upwards [ht, hy.admiss, hn.eventually (eventually_ge_atTop N), eventually_gt_atTop 0]
      with p hr had hn' hp
    refine ⟨hr.1, Zoom.launch_chain (N := 2 * p) (by omega) (hy.next p) ?_ ?_⟩
    · rw [h.exact_A]
      exact hr.2
    · intro j hj
      exact hN _ _ _ _ hclose hn' (had _ hj) (by rw [hy.next]; exact had _ hj.le)

end Tuning

namespace Run

variable {G : GateTest 2} {k : ℕ} {ε : ℝ} {C : PC 2 ≃ P4}
    {Z : ℕ → Zoom} {X : ℕ → Scale} {d e : ℝ}

theorem targetQ (h : Run G k ε C Z X d e) (i : ℕ) (z : Q) :
    (Z i).targetQ (X i) z = diag d e (center z) := by
  rw [Zoom.targetQ, Zoom.position, h.d_final, h.e_final]

/-- Exact corner. -/
theorem corner (d e : ℝ) : diag d e (center 0) = pair (-d) (-e) := by
  simp [diag, center]

/-- Smooth convergence of the final momentum prescription near a crossing. -/
theorem targetP (h : Run G k ε C Z X d e) {v : Q → Q}
    (hL : CConv ω atTop (pair (-d) (-e), 0) (fun i => (Z i).L) (fun z => v z.1)) (x : Q) :
    CConv ω atTop (x, (0 : Q)) (fun i z => (Z i).targetP (X i) z.1 z.2)
      (fun z => v (diag d e (center z.2))) := by
  have cx : CConv ω (atTop (α := ℕ)) (x, (0 : Q)) (fun _ z => center z.1) (fun z => center z.1) :=
    cConv_fixed (.of_forall fun _ => (cd_center.comp contDiff_fst).contDiffAt)
  have cy : CConv ω (atTop (α := ℕ)) (x, (0 : Q)) (fun _ z => center z.2) (fun z => center z.2) :=
    cConv_fixed (.of_forall fun _ => (cd_center.comp contDiff_snd).contDiffAt)
  simp only [Zoom.targetP, h.targetQ]
  refine ((cv_diag tendsto_const_nhds tendsto_const_nhds cy).prodMk
    (cv_diag h.d_small h.e_small cx)).post (q := fun z => v z.1) ?_
  simpa only [diag_null, corner] using hL

end Run

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
