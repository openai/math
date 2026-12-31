module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar.Extension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# The affine-length test: estimates at the optical edge

We measure speed by S(v) = −h(L,v), and angle essentially by
α(v) = −h(X,v)/y = y Y(v), where Y(v) = −g(X,v) is a physical
momentum. We use special properties of

B(v,w) = h(∇^{(h)}_v X,w).

In particular B is bounded even though first derivatives in general
need not be, and B(v,X)=0. Along a physical geodesic (physical affine
parameter) and for parallel w,

Y(w)′ = −B(V,w),   V the conformal velocity.

* This allows control of α during the generator-shadowing launch.
* On a ray ending transversely, a parallel light w with fixed
  negative pairing has size O(1+y²Y(w)), since (X+V) is uniformly
  timelike. Thus Y grows at most linearly (y decays like 1/t), so w
  tends to a multiple of the generator. Then Y has *sub*linear
  growth since Y′ tends to zero, giving α → 0 as needed.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar

set_option autoImplicit false

@[expose] public section

noncomputable section
open Collar.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set _root_.Filter Asymptotics
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {N : Mfd 4}

namespace Optical

open Edge
variable {h : Lor N} {E : Edge h} {x : V 4} {C : ℝ} {ι : Type*} {l : Filter ι}

/-- B = contraction with the conformal covariant derivative of X. -/
def B (E : Edge h) (x v w : V 4) :=
  bil (E.H x) w (fderiv ℝ E.X x v) + koszul (fderiv ℝ E.H x) w v (E.X x)

lemma B_sub_r (E : Edge h) (x v w v' : V 4) (r : ℝ) :
    B E x v (w - r • v') = B E x v w - r * B E x v v' := by
  simp only [B, koszul, map_sub, map_smul, bil_sub_left, bil_smul_left, sub_bil, smul_bil]
  rarith

lemma B_sub_l (E : Edge h) (x v w v' : V 4) (r : ℝ) :
    B E x (v - r • v') w = B E x v w - r * B E x v' w := by
  simp only [B, koszul, map_sub, map_smul, bil_sub_left, bil_sub_right, bil_smul_left,
    bil_smul_right, sub_bil, smul_bil]
  rarith

lemma B_smul (E : Edge h) (x v w : V 4) (r : ℝ) :
    B E x (r • v) w = r * B E x v w := by
  simp only [B, koszul, map_smul, bil_smul_left, bil_smul_right, smul_bil]
  rarith

abbrev D (E : Edge h) (x : V 4) := fderiv ℝ E.H x
abbrev df (E : Edge h) (x v : V 4) := D E x v 1 0

lemma one (E : Edge h) : IsChart N 1 E.chart := E.isChart.of_le (by decide)

lemma good (hx : x ∈ E.chart.target) : (E.k.cone x).Good :=
  (E.goodOn.inChart (one E) Subset.rfl (fun _ hx => E.chart.map_target hx)).good _ hx

lemma symm (hx : x ∈ E.chart.target) : (E.H x).IsSymm := (good hx).isSymm

lemma dual (hx : x ∈ E.chart.target) (w : V 4) :
    bil (E.H x) w (E.X x) = E.f x * w 1 := by
  rw [bil_comm (symm hx), (E.rules _ hx).pair_X]

section

variable (hx : x ∈ E.chart.target) (hd : BoundsAt E.X E.H x C)
include hx hd

lemma D_dual (v w : V 4) :
    bil (D E x v) w (E.X x) = df E x v * w 1 - bil (E.H x) w (fderiv ℝ E.X x v) := by
  have he := (((entryL (1 : Fin 4) 0).hasFDerivAt.comp x hd.diff.hasFDerivAt).mul_const (w 1))
    |>.congr_of_eventuallyEq (f₁ := fun z => bil (E.H z) w (E.X z))
      ((E.chart.open_target.eventually_mem hx).mono (fun _ hz => dual hz w))
  have hb := fderiv_bil hd.diff (differentiableAt_const w) hd.diff_X v
  rw [he.fderiv, fderiv_const_apply, zero_apply, bil_zero_left, add_zero] at hb
  rw [mul_comm]
  exact eq_sub_of_add_eq hb.symm

lemma D_symm (v : V 4) : (D E x v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have a (i j) := (entryL i j).hasFDerivAt.comp x hd.diff.hasFDerivAt
  exact DFunLike.congr_fun ((a j i).unique ((a i j).congr_of_eventuallyEq
    ((E.chart.open_target.eventually_mem hx).mono (fun _ hz => (symm hz).apply i j)))) v

lemma dX_perp (v : V 4) : bil (E.H x) (E.X x) (fderiv ℝ E.X x v) = 0 := by
  rw [(E.rules _ hx).pair_X]
  have d := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt.comp x
    hd.diff_X.hasFDerivAt
  have hz : (fderiv ℝ E.X x v) 1 = 0 :=
    DFunLike.congr_fun (d.unique ((hasFDerivAt_const (𝕜 := ℝ) 0 x).congr_of_eventuallyEq
      ((E.chart.open_target.eventually_mem hx).mono fun _ hz => (E.rules _ hz).X_y))) v
  rw [hz, mul_zero]

lemma D_zero (v : V 4) : bil (D E x v) (E.X x) (E.X x) = 0 := by
  rw [D_dual hx hd, (E.rules _ hx).X_y, dX_perp hx hd]
  simp only [mul_zero, sub_self]

lemma B_right (v : V 4) : B E x v (E.X x) = 0 := by
  rw [B, koszul, dX_perp hx hd, ← D, D_zero hx hd,
    bil_comm (D_symm hx hd _)]
  rarith

lemma B_left (v : V 4) : B E x (E.X x) v = df E x (E.X x) * v 1 := by
  rw [B, koszul, ← D, D_zero hx hd, D_dual hx hd]
  rarith

lemma B_formula (v w : V 4) :
    B E x v w = (bil (E.H x) w (fderiv ℝ E.X x v) +
      bil (E.H x) v (fderiv ℝ E.X x w) +
      bil (D E x (E.X x)) w v +
      df E x (v + v 1 • L) * w 1 - df E x (w + w 1 • L) * v 1) / 2 := by
  rw [B, koszul, ← D, D_dual hx hd, D_dual hx hd]
  simp only [df, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rarith

end

/-! ## Estimates under local control -/

open Est

structure Zone (E : Edge h) (z : ι → V 4) (l : Filter ι) (C : ℝ) : Prop where
  ev : ∀ᶠ i in l, E.Control (z i) C ∧ 0 < z i 1

variable {z v w : ι → V 4} {a b : ι → ℝ}

lemma compO (hv : v =O[l] a) (j : Fin 4) : (fun i => v i j) =O[l] a :=
  (IsBigO.of_norm_le (fun _ => norm_le_pi_norm _ _)).trans hv.norm_left

lemma bd {A : Type*} [Norm A] {f : ι → A} (he : ∀ᶠ i in l, ‖f i‖ ≤ C) : Bd l f :=
  (isBigO_one_iff ℝ).mpr ⟨C, he⟩

lemma constBd {A : Type*} [Norm A] (v : A) : Bd l (fun _ => v) :=
  bd (Eventually.of_forall (fun _ => le_rfl))

lemma bilO {g : ι → Mat 4 4} (hg : Bd l g) (hv : v =O[l] a) (hw : w =O[l] b) :
    (fun i => bil (g i) (v i) (w i)) =O[l] fun i => a i * b i :=
  dot hv (one_l (mv hg hw))

lemma swapO {u : ι → ℝ} (he : u =O[l] fun i => b i * a i) :
    u =O[l] fun i => a i * b i :=
  he.congr_right (fun _ => mul_comm _ _)

lemma entryO {g : ι → Mat 4 4} (hg : g =O[l] a) :
    (fun i => g i 1 0) =O[l] a :=
  (IsBigO.of_norm_le (fun _ => Matrix.norm_entry_le_entrywise_sup_norm _)).trans hg.norm_left

namespace Zone
variable (s : Zone E z l C)
include s

lemma data :
    ∀ᶠ i in l, E.Control (z i) C ∧ 0 < z i 1 ∧ z i ∈ E.chart.target ∧ BoundsAt E.X E.H (z i) C :=
  s.ev.mono (fun _ h => ⟨h.1, h.2, h.1.target, h.1.bounds h.2.ne'⟩)

lemma H : Bd l (fun i => E.H (z i)) := bd (s.ev.mono (fun _ h => h.1.H))
lemma X : Bd l (fun i => E.X (z i)) := bd (s.ev.mono (fun _ h => h.1.X))

lemma D_tan (hv : v =O[l] a) (ht : ∀ᶠ i in l, v i 1 = 0) :
    (fun i => D E (z i) (v i)) =O[l] a := by
  apply IsBigO.trans _ hv
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [s.data, ht] with i h ht using h.2.2.2.tang _ ht

lemma DX : Bd l (fun i => D E (z i) (E.X (z i))) :=
  s.D_tan s.X (s.ev.mono (fun _ h => (E.rules _ h.1.target).X_y))

lemma tan (hv : v =O[l] a) : (fun i => df E (z i) (v i + v i 1 • L)) =O[l] a := by
  refine entryO (s.D_tan (hv.add (one_r ((compO hv 1).smul (constBd L)))) ?_)
  exact Eventually.of_forall (fun i => by simp [L])

lemma dX (hv : v =O[l] a) : (fun i => fderiv ℝ E.X (z i) (v i)) =O[l] a := by
  apply IsBigO.trans _ hv
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [s.data] with i h
  exact (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_right h.2.2.2.dX (norm_nonneg _))

lemma BO (hv : v =O[l] a) (hw : w =O[l] b) :
    (fun i => B E (z i) (v i) (w i)) =O[l] fun i => a i * b i := by
  have h1 := (swapO (bilO s.H hw (s.dX hv))).add (bilO s.H hv (s.dX hw))
  have h2 := h1.add (swapO (bilO s.DX hw hv))
  have h3 := (h2.add ((s.tan hv).mul (compO hw 1))).sub (swapO ((s.tan hw).mul (compO hv 1)))
  refine congr (h3.const_mul_left (2:ℝ)⁻¹) ?_
  filter_upwards [s.data] with i h
  rw [B_formula h.2.2.1 h.2.2.2, div_eq_inv_mul]

lemma D_L : Bd l (fun i => √(z i 1) • D E (z i) L) := by
  refine bd (C := C * ‖L‖) ?_
  filter_upwards [s.data] with i h
  have hb := h.2.2.2.d L
  rw [abs_of_pos h.2.1] at hb
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact hb

end Zone

structure Beam (E : Edge h) (z v : ι → V 4) (l : Filter ι) (C : ℝ) : Prop
    extends Zone E z l C where
  bd : Bd l v
  causal : ∀ᶠ i in l, E.k.causal (z i) (v i)

namespace Beam
variable (s : Beam E z v l C)
include s

lemma nonneg : ∀ᶠ i in l, 0 ≤ -v i 1 := by
  filter_upwards [s.ev, s.causal] with i h hc using neg_nonneg.mpr (h.1.causal hc).2.1

lemma root {f : ι → ℝ} (hf : (fun i => f i ^ 2) =O[l] fun i => -v i 1) :
    f =O[l] fun i => √(-v i 1) :=
  IsBigO.of_pow two_ne_zero (hf.congr' .rfl (s.nonneg.mono fun _ hi => (Real.sq_sqrt hi).symm))

lemma off :
    (fun i => v i - v i 0 • E.X (z i)) =O[l] fun i => √(-v i 1) := by
  have h1 : (fun i => v i 1) =O[l] fun i => -v i 1 := by
    simpa only [isBigO_neg_right] using isBigO_refl (fun i => v i 1) l
  have h2 : (fun i => v i 1) =O[l] fun i => √(-v i 1) :=
    s.root ((one_l ((compO s.bd 1).mul h1)).congr_left (fun i => (sq _).symm))
  have h3 : (fun i => E.screen (z i) (v i)) =O[l] fun i => √(-v i 1) := by
    rw [← isBigO_norm_left]
    apply s.root
    apply IsBigO.trans _ (one_l (((compO s.bd 0).const_mul_left C).mul (isBigO_refl ..)))
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [s.ev, s.causal] with i h hc
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
    exact (h.1.causal hc).2.2.trans (le_abs_self _)
  exact (h3.sub (one_r (h2.smul (constBd L)))).congr_left
    (fun i => by rw [Edge.screen, add_sub_cancel_right])

lemma cross (hw : Bd l w) :
    (fun i => B E (z i) (w i) (v i)) =O[l] fun i => √(-v i 1) := by
  refine congr (one_l (s.BO hw s.off)) ?_
  filter_upwards [s.data] with i h
  rw [B_sub_r, B_right h.2.2.1 h.2.2.2, mul_zero, sub_zero]

lemma diag :
    (fun i => B E (z i) (v i) (v i)) =O[l] fun i => v i 1 := by
  have hd : (fun i => df E (z i) (E.X (z i)) * v i 1) =O[l] fun i => v i 1 :=
    one_l ((entryO s.DX).mul (isBigO_refl ..))
  have ho : (fun i => √(-v i 1) * √(-v i 1)) =O[l] fun i => v i 1 := by
    rw [← isBigO_neg_right]
    exact congr (isBigO_refl ..) (s.nonneg.mono (fun _ hi => Real.mul_self_sqrt hi))
  refine congr (((s.BO s.off s.off).trans ho).add (one_l ((compO s.bd 0).mul hd))) ?_
  filter_upwards [s.data] with i h
  rw [B_sub_r, B_right h.2.2.1 h.2.2.2, mul_zero, sub_zero,
    B_sub_l, B_left h.2.2.1 h.2.2.2, sub_add_cancel]

lemma singular :
    (fun i => √(z i 1) * bil (D E (z i) L) (v i) (v i)) =O[l] fun i => √(-v i 1) := by
  refine congr ((bil2 s.D_L s.off s.bd).add
    (one_l ((compO s.bd 0).mul (bil3 s.D_L s.X s.off)))) ?_
  filter_upwards [s.data] with i h
  rw [bil_sub_right, bil_sub_left, bil_smul_left, bil_smul_right,
    smul_bil _ _ (E.X _) (E.X _), D_zero h.2.2.1 h.2.2.2]
  rw [← smul_bil]
  rarith

end Beam
end Optical

open Edge Optical

variable {a : Collar N} {E : Edge a.h} {p q : Tangent N}

/-- Compatible edge patch for launch estimates. -/
structure Window (a : Collar N) (E : Edge a.h) : Prop extends a.Good where
  omega : ∀ ⦃x⦄, x ∈ E.chart.source → a.Ω x = E.chart x 1

abbrev z {h : Lor N} (E : Edge h) := loc E.chart
abbrev v {h : Lor N} (E : Edge h) := vel E.chart
abbrev lapse {h : Lor N} (E : Edge h) (p : Tangent N) := E.f (z E p)

def tilt (a : Collar N) (p : Tangent N) : ℝ := -a.dy p / a.y p

/-- Speed, −h(v,L). -/
def speed {h : Lor N} (E : Edge h) (p : Tangent N) := lapse E p * v E p 0

/-- Momentum, −g(v,X). -/
def Y (a : Collar N) (E : Edge a.h) (p : Tangent N) :=
  -bil (a.G E.chart (z E p)) (v E p) (E.X (z E p))

/-- Angle variable. -/
def angle (a : Collar N) (E : Edge a.h) (p : Tangent N) := lapse E p * a.tilt p

lemma lapse_pos {h : Lor N} {E : Edge h} (hb : p.base ∈ E.chart.source) : 0 < lapse E p :=
  (E.rules _ (E.chart.map_source hb)).pos

lemma lapse_cont {h : Lor N} {E : Edge h} (hb : p.base ∈ E.chart.source) :
    ContinuousAt (lapse E) p :=
  ((entryL (1 : Fin 4) 0).continuous.continuousAt.comp
    (E.cont.continuousAt (E.chart.open_target.mem_nhds (E.chart.map_source hb)))).comp (f := loc E.chart)
    (continuousAt_loc hb)

lemma speed_cont {h : Lor N} {E : Edge h} (hb : p.base ∈ E.chart.source) :
    ContinuousAt (speed E) p :=
  (lapse_cont hb).mul ((continuous_apply 0).continuousAt.comp (continuousAt_vel (one E) hb))

lemma Good.cont_tilt (h : a.Good) (hp : p.base ∈ a.P) : ContinuousAt a.tilt p := by
  refine ContinuousAt.div (ContinuousAt.neg ?_) (h.cont_y (h.subset hp)) (h.y_pos hp).ne'
  refine h.tendsto_dy (h.subset hp) tendsto_id ?_
  exact (Tangent.continuous_base.continuousAt.tendsto.eventually
    (h.regular.isOpen.eventually_mem hp)).mono (fun _ h' => h.subset h')

namespace Window

variable (e : a.Window E)
include e

lemma y (hb : p.base ∈ E.chart.source) : a.y p = z E p 1 := e.omega hb

lemma dh (hb : p.base ∈ E.chart.source) (w : V 4) :
    fderiv ℝ (a.height E.chart) (z E p) w = w 1 := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
  have he : a.height E.chart =ᶠ[𝓝 (z E p)] ⇑L := by
    filter_upwards [E.chart.open_target.eventually_mem (E.chart.map_source hb)] with x hx
    change a.Ω _ = x 1
    rw [e.omega (E.chart.map_target hx), E.chart.right_inv hx]
  rw [he.fderiv_eq, L.fderiv]
  rfl

lemma dy (hb : p.base ∈ E.chart.source) (hp : p.base ∈ a.D) : a.dy p = v E p 1 :=
  (e.dy_eq (one E) hp hb).trans (e.dh hb _)

lemma conformal_pair (hb : p.base ∈ E.chart.source) (hp : p.base ∈ a.P) (w d : V 4) :
    a.y p ^ 2 * bil (a.G E.chart (z E p)) w d = bil (E.H (z E p)) w d :=
  (smul_bil ..).symm.trans (congrArg (fun H => bil H w d) (e.H_eq hp hb).symm)

lemma y_sq_Y (hb : p.base ∈ E.chart.source) (hp : p.base ∈ a.P) :
    a.y p ^ 2 * a.Y E p = lapse E p * -a.dy p := by
  rw [Y, mul_neg, e.conformal_pair hb hp, dual (E.chart.map_source hb),
    e.dy hb (e.subset hp), mul_neg]

lemma angle_eq (hb : p.base ∈ E.chart.source) (hp : p.base ∈ a.P) :
    a.angle E p = a.y p * a.Y E p := by
  rw [angle, tilt, ← mul_div_assoc, ← e.y_sq_Y hb hp, sq,
    mul_assoc, mul_div_cancel_left₀ _ (e.y_pos hp).ne']

lemma pair_deriv (hb : p.base ∈ E.chart.source) (hp : p.base ∈ a.P) (u w d : V 4) :
    bil (Optical.D E (z E p) u) w d =
      a.y p ^ 2 * bil (fderiv ℝ (a.G E.chart) (z E p) u) w d +
        (2 * u 1 / a.y p) * bil (E.H (z E p)) w d := by
  have hd := e.dH_eq E.isChart hp hb u
  change Optical.D E (z E p) u = a.y p ^ 2 • _ +
    (2 * a.y p * fderiv ℝ (a.height E.chart) (z E p) u) • _ at hd
  rw [hd, add_bil, smul_bil, smul_bil, e.dh hb, ← e.conformal_pair hb hp,
    ← mul_assoc (_ / _) (_ ^ 2)]
  rw [show (2 * u 1 / a.y p) * a.y p ^ 2 = 2 * a.y p * u 1 from by
    have hn := (e.y_pos hp).ne'
    field_simp]

lemma koszul_X (hb : p.base ∈ E.chart.source) (hp : p.base ∈ a.P) (u w : V 4) :
    B E (z E p) u w =
      a.y p ^ 2 * (bil (a.G E.chart (z E p)) w (fderiv ℝ E.X (z E p) u) +
        koszul (fderiv ℝ (a.G E.chart) (z E p)) w u (E.X (z E p))) := by
  have hx : z E p ∈ E.chart.target := E.chart.map_source hb
  rw [mul_add, e.conformal_pair hb hp, B]
  congr 1
  rw [koszul, koszul, ← Optical.D, e.pair_deriv hb hp,
    e.pair_deriv hb hp, e.pair_deriv hb hp, dual hx, dual hx, (E.rules _ hx).X_y,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  rarith

variable [ConnectAPI] [CurvatureAPI] [Lor.GeoAPI]
variable {t : ℝ}

lemma deriv_Y (ht : a.live p t) (hb : (a.go p t).base ∈ E.chart.source)
    {w : ℝ → V 4}
    (hw : N.HasCovAt a.g.mat (fun s => (a.go p s).base) w (a.go p t).vec 0 t) :
    let W (s) : Tangent N := ⟨(a.go p s).base, w s⟩
    HasDerivAt (fun s => a.Y E (W s))
      (-(B E (z E (a.go p t)) (v E (a.go p t)) (v E (W t)) / a.y (a.go p t) ^ 2)) t := by
  intro W
  have hy := (e.y_pos ht.pos_mem).ne'
  rw [e.koszul_X hb ht.pos_mem, mul_div_cancel_left₀ _ (pow_ne_zero _ hy)]
  have hX := (E.bounds.choose_spec.2 _ (E.chart.map_source hb) ((e.y hb).symm.trans_ne hy)).diff_X
  have hd := hX.hasFDerivAt.comp_hasDerivAt t (e.deriv_loc (one E) ht hb)
  exact (e.momentum E.isChart ht hb hw hd).neg

lemma deriv_Y_lift (ht : a.live p t) (hb : (a.go p t).base ∈ E.chart.source)
    {w : ℝ → V 4}
    (hw : N.HasCovAt a.g.mat (fun s => (a.go p s).base) w (a.go p t).vec 0 t) :
    let W (s) : Tangent N := ⟨(a.go p s).base, w s⟩
    HasDerivAt (fun s => a.Y E (W s))
      (-B E (z E (a.go p t)) (v E (a.lift p t)) (v E (W t))) t := by
  intro W
  have hd := e.deriv_Y ht hb hw
  dsimp only at hd
  rw [v, e.vel_go _ ht, B_smul, show a.y (a.lift p t) = a.y (a.go p t) from rfl,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (e.y_pos ht.pos_mem).ne')] at hd
  exact hd

end Window

def angleD (a : Collar N) (E : Edge a.h) (p : Tangent N) :=
  -(a.tilt p * a.angle E p) - B E (z E p) (v E p) (v E p) / a.y p

def speedD (a : Collar N) (E : Edge a.h) (p : Tangent N) :=
  -(2 * a.tilt p * speed E p) - bil (Optical.D E (z E p) L) (v E p) (v E p) / 2

namespace Window

variable (e : a.Window E)
include e

lemma speed_eq (hb : p.base ∈ E.chart.source) (hp : p.base ∈ a.P) :
    speed E p = -(a.y p ^ 2 * bil (a.G E.chart (z E p)) (v E p) L) := by
  have hx := E.chart.map_source hb
  rw [e.conformal_pair hb hp, bil_comm (Optical.symm hx), (E.rules _ hx).pair_L,
    neg_mul, neg_neg]
  rfl

section

variable [ConnectAPI] [CurvatureAPI] [Lor.GeoAPI] {t : ℝ}

omit [ConnectAPI] [CurvatureAPI] in
lemma interior (ht : a.live p t) (hb : (a.go p t).base ∈ E.chart.source) :
    ∀ᶠ s in 𝓝 t, (a.go p s).base ∈ E.chart.source ∧ (a.go p s).base ∈ a.P :=
  (ht.continuousAt_path e.regular).tendsto.eventually
    ((E.chart.open_source.eventually_mem hb).and (e.regular.isOpen.eventually_mem ht.pos_mem))

lemma deriv_angle (ht : a.live p t) (hb : (a.go p t).base ∈ E.chart.source) :
    HasDerivAt (fun s => a.angle E (a.go p s)) (a.angleD E (a.go p t)) t := by
  have hd := (e.deriv_y ht).mul (e.deriv_Y ht hb (e.cov ht))
  let r := a.go p t
  have hn : a.y r ≠ 0 := (e.y_pos ht.pos_mem).ne'
  have eq : a.angleD E r = a.dy r * a.Y E r +
      a.y r * -(B E (z E r) (v E r) (v E r) / a.y r ^ 2) := by
    rw [angleD, e.angle_eq hb ht.pos_mem, tilt]
    field_simp
    rarith
  rw [eq]
  exact hd.congr_of_eventuallyEq ((e.interior ht hb).mono fun _ h => e.angle_eq h.1 h.2)

lemma deriv_speed (hp : p ∈ a.rays) (ht : a.live p t)
    (hb : (a.go p t).base ∈ E.chart.source) :
    HasDerivAt (fun s => speed E (a.go p s)) (a.speedD E (a.go p t)) t := by
  have hd := (((e.deriv_y ht).fun_pow 2).mul (e.deriv_momentum E.isChart ht hb L)).neg
  let r := a.go p t
  have hn : a.y r ≠ 0 := (e.y_pos ht.pos_mem).ne'
  have hr : r ∈ a.sky := e.rays_sky (e.go_mem hp ht)
  have hz : bil (E.H (z E r)) (v E r) (v E r) = 0 :=
    (hr.2.inChart (one E) hb).null
  have eq : a.speedD E r =
      -(2 * a.y r * a.dy r * bil (a.G E.chart (z E r)) (v E r) L +
        a.y r ^ 2 * (bil (fderiv ℝ (a.G E.chart) (z E r) L) (v E r) (v E r) / 2)) := by
    rw [speedD, tilt, e.speed_eq (p := r) hb ht.pos_mem, e.pair_deriv (p := r) hb ht.pos_mem, hz, mul_zero, add_zero]
    field_simp
    rarith
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  rw [eq]
  exact hd.congr_of_eventuallyEq ((e.interior ht hb).mono fun _ h => e.speed_eq h.1 h.2)

end

open Est
variable [EdgeAPI] {ι : Type*} {l : Filter ι} {P : ι → Tangent N}

lemma zone (ht : Tendsto P l (𝓝 p)) (hp : ∀ᶠ i in l, (P i).base ∈ a.P)
    (hb : p.base ∈ E.chart.source) :
    ∃ C, Zone E (fun i => z E (P i)) l C := by
  obtain ⟨C, h⟩ := EdgeAPI.control E _ (E.chart.map_source hb)
  refine ⟨C, ⟨?_⟩⟩
  filter_upwards [((continuousAt_loc hb).tendsto.comp ht).eventually h, hp,
    ht.skyBase (E.chart.open_source.mem_nhds hb)] with i h hp hb
  exact ⟨h, (e.y hb) ▸ e.y_pos hp⟩

lemma beam (ht : Tendsto P l (𝓝 p)) (hp : ∀ᶠ i in l, P i ∈ a.rays)
    (hb : p.base ∈ E.chart.source) :
    ∃ C, Beam E (fun i => z E (P i)) (fun i => v E (P i)) l C := by
  obtain ⟨C, s⟩ := e.zone ht (hp.mono (fun _ h => h.1)) hb
  refine ⟨C, s, ((continuousAt_vel (one E) hb).tendsto.comp ht).isBigO_one ℝ, ?_⟩
  filter_upwards [hp, ht.skyBase (E.chart.open_source.mem_nhds hb)] with i hp hb
  exact ((e.rays_sky hp).2.inChart (one E) hb).causal

lemma tilt_nonneg (hp : p ∈ a.rays) (hb : p.base ∈ E.chart.source) :
    0 ≤ a.tilt p := by
  obtain ⟨_, s⟩ := EdgeAPI.control E _ (E.chart.map_source hb)
  rw [tilt, e.dy hb (e.rays_sky hp).1]
  exact div_nonneg (neg_nonneg.mpr (s.self_of_nhds.causal
    ((e.rays_sky hp).2.inChart (one E) hb).causal).2.1) (e.y_pos hp.1).le

lemma angle_nonneg (hp : p ∈ a.rays) (hb : p.base ∈ E.chart.source) :
    0 ≤ a.angle E p :=
  mul_nonneg (lapse_pos hb).le (e.tilt_nonneg hp hb)

lemma angle_bound (ht : Tendsto P l (𝓝 p)) (hp : ∀ᶠ i in l, P i ∈ a.rays)
    (hb : p.base ∈ E.chart.source) (hβ : Bd l (fun i => a.tilt (P i))) :
    (fun i => a.angleD E (P i)) =O[l] fun i => a.angle E (P i) := by
  obtain ⟨C, s⟩ := e.beam ht hp hb
  have h1 : (fun i => a.tilt (P i)) =O[l] fun i => a.angle E (P i) :=
    cancel (isBigO_refl ..) ((lapse_cont hb).tendsto.comp ht) (lapse_pos hb).ne'
  unfold angleD
  refine ((one_l (hβ.mul (isBigO_refl ..))).neg_left).sub (IsBigO.trans ?_ h1)
  simp only [div_eq_mul_inv]
  refine (s.diag.neg_right.mul (isBigO_refl ..)).congr' .rfl ?_
  filter_upwards [hp, ht.skyBase (E.chart.open_source.mem_nhds hb)] with i hp hb
  rw [tilt, e.dy hb (e.rays_sky hp).1, div_eq_mul_inv]

lemma speed_limit (ht : Tendsto P l (𝓝 p)) (hp : ∀ᶠ i in l, P i ∈ a.rays)
    (hb : p.base ∈ E.chart.source) (hβ : Tendsto (fun i => a.tilt (P i)) l (𝓝 0)) :
    Tendsto (fun i => a.speedD E (P i)) l (𝓝 0) := by
  obtain ⟨C, s⟩ := e.beam ht hp hb
  have h : (fun i => bil (Optical.D E (z E (P i)) L) (v E (P i)) (v E (P i))) =O[l]
      fun i => √(a.tilt (P i)) := by
    refine (s.singular.mul (isBigO_refl (fun i => (√(z E (P i) 1))⁻¹) l)).congr' ?_ ?_
    · filter_upwards [s.ev] with i hx
      rw [mul_right_comm, mul_inv_cancel₀ (Real.sqrt_pos.mpr hx.2).ne', one_mul]
    · filter_upwards [hp, ht.skyBase (E.chart.open_source.mem_nhds hb)] with i hp hb
      rw [tilt, Real.sqrt_div' _ (e.y_pos hp.1).le, e.y hb, e.dy hb (e.rays_sky hp).1, div_eq_mul_inv]
  have t := (((hβ.const_mul 2).mul ((speed_cont hb).tendsto.comp ht)).neg).sub
    ((h.trans_tendsto (by simpa only [Real.sqrt_zero] using hβ.sqrt)).div_const 2)
  rw [mul_zero, zero_mul, neg_zero, zero_div, sub_zero] at t
  exact t

end Window

/-- Tangent along the generator in affine normalization (speed b). -/
def pole (a : Collar N) (x : N) (b : ℝ) : Tangent N := ⟨x, b • a.normal x⟩

namespace Window

variable (e : a.Window E) {x : N}
include e

lemma pole_v (hx : x ∈ a.D) (hb : x ∈ E.chart.source) (b : ℝ) :
    v E (a.pole x b) = (b / E.f (E.chart x)) • E.X (E.chart x) := by
  have hq := E.chart.map_source hb
  refine ext_bil_left (g := E.H (E.chart x)) (good hq).det_ne ?_
  intro w
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_det_ne.mpr ((one E).det_jac_ne hb) w
  rw [bil_smul_left, (E.rules _ hq).pair_X, ← mul_assoc,
    div_mul_cancel₀ _ (E.rules _ hq).pos.ne']
  have hd := e.dy (p := ⟨x, u⟩) hb hx
  have hv := e.bil_normal (p := ⟨x, u⟩) hx
  exact ((a.h.isoEmb_chart₁ (one E)).bil hb (b • _) u).trans
    ((bil_smul_left ..).trans (congrArg (b * ·) (hv.trans hd)))

lemma pole_speed (hx : x ∈ a.D) (hb : x ∈ E.chart.source) (b : ℝ) :
    speed E (a.pole x b) = b := by
  have hr := E.rules _ (E.chart.map_source hb)
  rw [speed, e.pole_v hx hb, Pi.smul_apply, smul_eq_mul, hr.X_u, mul_one]
  exact mul_div_cancel₀ _ hr.pos.ne'

lemma dual_neg (hq : a.Target q) (hb : q.base ∈ E.chart.source) :
    bil (E.H (z E q)) (v E q) (E.X (z E q)) < 0 := by
  rw [dual (E.chart.map_source hb), ← e.dy hb hq.mem.1]
  exact mul_neg_of_pos_of_neg (lapse_pos hb) hq.neg

end Window

/-! ## The parallel test field -/

namespace Damping

/-- Y′ = O(1+y²Y), Y ≥ 0, implies y²Y → 0, given the
inverse-linear decay of y. -/
lemma decay {y y' Y Y' : ℝ → ℝ} {d δ : ℝ}
    (t : Tendsto y atTop (𝓝 0))
    (t' : Tendsto (fun t => t * y t) atTop (𝓝 d))
    (hδ : 0 < δ)
    (he : ∀ᶠ t in atTop, HasDerivAt y (y' t) t ∧ HasDerivAt Y (Y' t) t ∧
      y' t ≤ -(δ * y t ^ 2) ∧ 0 ≤ Y t)
    (ho : Y' =O[atTop] fun t => 1 + y t ^ 2 * Y t) :
    Tendsto (fun t => y t ^ 2 * Y t) atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := ho.exists_pos
  let r := C / δ
  have hr : 0 < r := div_pos hC hδ
  let Z t := Real.exp (r * y t) * Y t
  have tx : Tendsto (fun t => Real.exp (r * y t)) atTop (𝓝 1) := by
    exact (Real.continuous_exp.continuousAt.tendsto.comp (t.const_mul r)).trans_eq
      (by rw [mul_zero, Real.exp_zero])
  let Z' t := Real.exp (r * y t) * (r * y' t * Y t + Y' t)
  have h : ∀ᶠ t in atTop, HasDerivAt Z (Z' t) t ∧ Z' t ≤ 2 * C := by
    filter_upwards [he, hc.bound, tx.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
      with s hs hc hx
    obtain ⟨hy, hY, hy', hY'⟩ := hs
    constructor
    · unfold Z'
      rw [mul_add, ← mul_assoc]
      exact (hy.const_mul r).exp.mul hY
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hY'))] at hc
    have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy' hr.le) hY'
    rw [mul_neg, ← mul_assoc r δ, show r * δ = C from div_mul_cancel₀ _ hδ.ne'] at hi
    have hk : r * y' s * Y s + Y' s ≤ C := by rarith [hi, (abs_le.mp hc).2]
    exact (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hx.le hC.le)
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  have tb : Tendsto (fun t => y t ^ 2 * (Z b + 2 * C * (t-b)) / Real.exp (r * y t)) atTop (𝓝 0) := by
    have tn := ((t.pow 2).mul_const (Z b - 2*C*b)).add ((t'.mul t).const_mul (2*C))
    have tq := tn.div tx one_ne_zero
    simp only [sq, mul_zero, zero_mul, add_zero, div_one] at tq
    apply tq.congr
    intro s
    rw [Pi.div_apply]
    congr 1
    rarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tb
    (he.mono (fun _ h => mul_nonneg (sq_nonneg _) h.2.2.2)) ?_
  filter_upwards [eventually_ge_atTop b] with s hs
  rw [le_div_iff₀ (Real.exp_pos _), mul_assoc, mul_comm (Y s)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change Z s ≤ _
  obtain ⟨_, hx, eq⟩ := mvt_le Z Z' hs (fun _ hx => (hb _ hx.1).1)
  rarith [eq, mul_le_mul_of_nonneg_right (hb _ hx.1).2 (sub_nonneg.mpr hs)]

lemma sublinear {Y Y' : ℝ → ℝ}
    (he : ∀ᶠ t in atTop, HasDerivAt Y (Y' t) t)
    (ht : Tendsto Y' atTop (𝓝 0)) :
    Tendsto (fun t => Y t / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (he.and
    (ht.eventually (Ioo_mem_nhds (neg_neg_of_pos (half_pos hε)) (half_pos hε))))
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0,
    eventually_gt_atTop ((Y T - ε/2*T)/(ε/2)), eventually_gt_atTop ((-Y T - ε/2*T)/(ε/2))]
    with t ht hp h1 h2
  obtain ⟨s, hs, eq⟩ := mvt_le Y Y' ht (fun _ h => (hT _ h.1).1)
  rw [div_lt_iff₀ (half_pos hε)] at h1 h2
  obtain ⟨hl, hu⟩ := (hT s hs.1).2
  rw [Real.dist_eq, sub_zero, abs_lt, div_lt_iff₀ hp, lt_div_iff₀ hp]
  exact ⟨by rarith [h2, eq, mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr ht)],
    by rarith [h1, eq, mul_le_mul_of_nonneg_right hu.le (sub_nonneg.mpr ht)]⟩

end Damping

/-- The field along a blazing ray; we will only need tail conditions. -/
structure TestField (a : Collar N) (p q : Tangent N) (w : ℝ → V 4) (c : ℝ) : Prop
    extends a.Blaze p q where
  neg : c < 0
  field : ∀ᶠ t in atTop,
    Light a.g ⟨(a.go p t).base, w t⟩ ∧
    bil (a.g.mat (a.go p t).base) (a.go p t).vec (w t) = c ∧
    N.HasCovAt a.g.mat (fun s => (a.go p s).base) w (a.go p t).vec 0 t

def field (a : Collar N) (p : Tangent N) (w : ℝ → V 4) (t : ℝ) : Tangent N :=
  ⟨(a.go p t).base, w t⟩

namespace TestField
open SmoothBranching.Extensions
variable {w : ℝ → V 4} {c : ℝ}
variable (f : a.TestField p q w c) (e : a.Window E) (hb : q.base ∈ E.chart.source)
local notation "W" => a.field p w
local notation "P" => a.lift p
local notation "k" t:max => (a.y (P t) ^ 2 * a.Y E (W t))

include f

lemma live_tail : ∀ᶠ t in atTop, a.live p t := (eventually_ge_atTop 0).mono (fun _ h => f.live h)

lemma rays : ∀ᶠ t in atTop, W t ∈ a.rays :=
  (f.live_tail.and f.field).mono fun _ h => ⟨h.1.pos_mem, h.2.1⟩

lemma base : Tendsto (fun t => (W t).base) atTop (𝓝 q.base) := f.tendsto.skyBase

include hb

lemma source : ∀ᶠ t in atTop, (W t).base ∈ E.chart.source :=
  f.base.eventually (E.chart.open_source.eventually_mem hb)

lemma tm_v : Tendsto (fun t => v E (P t)) atTop (𝓝 (v E q)) :=
  (continuousAt_vel (one E) hb).tendsto.comp f.tendsto

lemma tm_X : Tendsto (fun t => E.X (z E (P t))) atTop (𝓝 (E.X (z E q))) :=
  (E.cont_X.continuousAt (E.chart.open_target.mem_nhds
    (E.chart.map_source hb))).tendsto.comp ((continuousAt_loc hb).tendsto.comp f.tendsto)

include e

lemma tm_cone : Tendsto (fun t => E.k.cone (z E (P t))) atTop (𝓝 (E.k.cone (z E q))) :=
  e.tendsto_cone (one E) f.target.mem.1 hb f.base
    (f.live_tail.mono (fun _ h => e.subset h.pos_mem))

lemma tm_H : Tendsto (fun t => E.H (z E (P t))) atTop (𝓝 (E.H (z E q))) :=
  Cone.continuous_g.continuousAt.tendsto.comp (f.tm_cone e hb)

lemma tm_neg : Tendsto (fun t => bil (E.H (z E (P t))) (v E (P t)) (E.X (z E (P t)))) atTop
    (𝓝 (lapse E q * a.dy q)) := by
  rw [e.dy hb f.target.mem.1, lapse, ← dual (E.chart.map_source hb)]
  exact (f.tm_H e hb).bil (f.tm_v hb) (f.tm_X hb)

lemma pair : ∀ᶠ t in atTop, bil (E.H (z E (P t))) (v E (P t)) (v E (W t)) = c := by
  filter_upwards [f.source hb, f.live_tail, f.field] with t hb ht hw
  rw [← e.conformal_pair (p := P t) hb ht.pos_mem, ← bil_smul_left, v, ← e.vel_go _ ht]
  exact ((a.g.isoEmb_chart₁ (one E)).bil hb (a.go p t).vec (w t)).trans hw.2.1

lemma X_pair : ∀ᶠ t in atTop,
    bil (E.H (z E (P t))) (E.X (z E (P t))) (v E (W t)) = -(k t) := by
  filter_upwards [f.source hb, f.rays] with t hb hw
  change bil (E.H (z E (W t))) (E.X (z E (W t))) _ = -(a.y (W t)^2 * _)
  rw [(E.rules _ (E.chart.map_source hb)).pair_X, e.y_sq_Y hb hw.1, e.dy hb (e.subset hw.1),
    mul_neg, neg_neg]

variable [EdgeAPI]

lemma k_nonneg : ∀ᶠ t in atTop, 0 ≤ k t := by
  filter_upwards [f.source hb, f.rays] with t hb hw
  rw [show a.y (P t) = a.y (W t) from rfl, sq, mul_assoc, ← e.angle_eq hb hw.1]
  exact mul_nonneg (e.y_pos hw.1).le (e.angle_nonneg hw hb)

lemma v_bound : (fun t => v E (W t)) =O[atTop] fun t => 1 + k t := by
  have hx := E.chart.map_source hb
  have hg := good hx
  have ht := hg.temporal_lower.mpr (hg.time_add_of_bil_neg
    (f.target.light.inChart (one E) hb).causal (E.rules _ hx).causal_X (e.dual_neg f.target hb))
  obtain ⟨K, hK, hev⟩ := ht.eventually_speed
  have he := (f.tm_cone e hb).prodMk_nhds (((f.tm_H e hb).matrix_mulVec
    ((f.tm_v hb).add (f.tm_X hb))).neg)
  refine isBigO_iff.mpr ⟨K * (1-c), ?_⟩
  filter_upwards [he.eventually hev, f.rays, f.source hb, f.pair e hb, f.X_pair e hb,
    f.k_nonneg e hb] with t hev hw hbw he1 he2 hn
  apply (hev _ ((e.rays_sky hw).2.inChart (one E) hbw).causal).trans
  have hx : z E (P t) ∈ E.chart.target := E.chart.map_source hbw
  dsimp only
  rw [neg_dotProduct, ← bil_eq_dot (Optical.symm hx), bil_add_left, he1, he2,
    Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one hn), mul_assoc K]
  exact mul_le_mul_of_nonneg_left (by rarith [mul_nonpos_of_nonpos_of_nonneg f.neg.le hn]) hK.le

variable [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI]

local notation "rhs" t:max => (-Optical.B E (z E (P t)) (v E (P t)) (v E (W t)))

omit [EdgeAPI] in
lemma momentum :
    ∀ᶠ t in atTop, HasDerivAt (fun t => a.Y E (W t)) (rhs t) t := by
  filter_upwards [f.live_tail, f.field, f.source hb] with t ht hw hb
  exact e.deriv_Y_lift ht hb hw.2.2

omit hb [EdgeAPI] in
lemma rate : Tendsto (fun t => t * a.y (P t)) atTop (𝓝 (-a.dy q)⁻¹) :=
  f.toBlaze.rate e.toGood (tendsto_const_nhdsWithin f.ray) tendsto_id

lemma k_decay : Tendsto (fun t => k t) atTop (𝓝 0) := by
  have hy := (e.cont_y f.target.mem.1).tendsto.comp f.tendsto
  rw [show a.y q = 0 from e.zero f.target.face] at hy
  obtain ⟨δ, hδ, hn⟩ := exists_between (neg_pos.mpr f.target.neg)
  have hm : ∀ᶠ t in atTop, (P t).base ∈ a.P := f.live_tail.mono (fun _ h => h.pos_mem)
  have td := e.tendsto_dy f.target.mem.1 f.tendsto (hm.mono (fun _ h => e.subset h))
  refine Damping.decay (y' := fun t => a.y (P t)^2 * a.dy (P t))
    (Y' := fun t => rhs t) hy (f.rate e) hδ ?_ ?_
  · filter_upwards [f.live_tail, td.neg.eventually (lt_mem_nhds hn),
      f.momentum e hb, f.k_nonneg e hb, hm] with t ht hd he hk hp
    refine ⟨e.deriv_y_lift ht, he, ?_, nonneg_of_mul_nonneg_right hk (pow_pos (e.y_pos hp) _)⟩
    rw [mul_comm δ, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (le_neg_of_le_neg (le_of_lt hd)) (sq_nonneg _)
  · obtain ⟨_, s⟩ := e.zone f.tendsto hm hb
    exact (Est.one_l (s.BO ((f.tm_v hb).isBigO_one ℝ) (f.v_bound e hb))).neg_left

lemma off_and_force :
    Tendsto (fun t => v E (W t) - v E (W t) 0 • E.X (z E (P t))) atTop (𝓝 0) ∧
    Tendsto (fun t => rhs t) atTop (𝓝 0) := by
  obtain ⟨C, s⟩ := e.zone f.tendsto (f.live_tail.mono (fun _ h => h.pos_mem)) hb
  have tk := f.k_decay e hb
  have tm : Beam E (fun t => z E (P t)) (fun t => v E (W t)) atTop C := by
    refine ⟨s, (f.v_bound e hb).trans ((tk.const_add 1).isBigO_one ℝ), ?_⟩
    filter_upwards [f.rays, f.source hb] with t ht hb
    exact ((e.rays_sky ht).2.inChart (one E) hb).causal
  have td : Tendsto (fun t => -v E (W t) 1) atTop (𝓝 0) := by
    have t := tk.div ((lapse_cont hb).tendsto.comp f.tendsto) (lapse_pos hb).ne'
    rw [zero_div] at t
    refine t.congr' ?_
    filter_upwards [f.source hb, f.rays] with t hb ht
    change a.y (W t) ^ 2 * _ / lapse E (W t) = _
    rw [e.y_sq_Y hb ht.1, e.dy hb (e.subset ht.1), mul_div_cancel_left₀ _ (lapse_pos hb).ne']
  have tr := td.sqrt
  rw [Real.sqrt_zero] at tr
  exact ⟨tm.off.trans_tendsto tr,
    (tm.cross ((f.tm_v hb).isBigO_one ℝ)).neg_left.trans_tendsto tr⟩

lemma field_limit :
    Tendsto (W) atTop (𝓝 (a.pole q.base (c / a.dy q))) := by
  have off := (f.off_and_force e hb).1
  have t1 := ((f.tm_H e hb).bil (f.tm_v hb) off).const_sub c
  rw [bil_zero_right, sub_zero] at t1
  have hn := mul_ne_zero (lapse_pos hb).ne' f.target.neg.ne
  have tu : Tendsto (fun t => v E (W t) 0) atTop (𝓝 (c / (lapse E q * a.dy q))) := by
    refine (t1.div (f.tm_neg e hb) hn).congr' ?_
    filter_upwards [f.pair e hb, (f.tm_neg e hb).eventually (eventually_ne_nhds hn)]
      with t ht hn
    rw [Pi.div_apply, bil_sub_right, ht, sub_sub_cancel, bil_smul_right, mul_div_cancel_right₀ _ hn]
  rw [mul_comm, ← div_div] at tu
  rw [Tangent.tendsto_iff_chart (one E) (by exact hb)]
  refine ⟨f.base, ?_⟩
  change Tendsto _ _ (𝓝 (v E _))
  rw [e.pole_v f.target.mem.1 hb]
  have t := off.add (tu.smul (f.tm_X hb))
  rw [zero_add] at t
  exact t.congr (fun _ => sub_add_cancel _ _)

lemma tilt_limit :
    Tendsto (fun t => a.tilt (W t)) atTop (𝓝 0) := by
  have t := ((f.rate e).mul
    (Damping.sublinear (f.momentum e hb) (f.off_and_force e hb).2)).div
    ((lapse_cont hb).tendsto.comp f.tendsto) (lapse_pos hb).ne'
  rw [mul_zero, zero_div] at t
  refine t.congr' ?_
  filter_upwards [f.rays, f.source hb, eventually_gt_atTop 0] with t ht hb hp
  change t * a.y (W t) * (a.Y E (W t) / t) / lapse E (W t) = _
  rw [← mul_div_assoc, mul_assoc, mul_div_cancel_left₀ _ hp.ne',
    ← e.angle_eq hb ht.1, angle, mul_div_cancel_left₀ _ (lapse_pos hb).ne']

end TestField

namespace Setting
variable [ConnectAPI] [Lor.GeoAPI] {M B : Set N} {F : Sky N} {w : ℝ → V 4} {c : ℝ}
variable (s : a.Setting M B F)
include s

lemma testField (bl : a.Blaze p q) (hl : Ici 0 ⊆ a.g.life M p)
    (hw : Light a.g ⟨p.base, w 0⟩) (hn : c < 0)
    (hc : bil (a.g.mat p.base) p.vec (w 0) = c)
    (hp : N.ParallelOn a.g.mat (a.g.pos M p) w (Ici 0)) :
    a.TestField p q w c := by
  let x t := (a.go p t).base
  let v t := (a.go p t).vec
  let par (u : ℝ → V 4) := ∀ t ∈ Ici (0:ℝ),
    N.HasCovWithinAt a.g.mat x u (v t) 0 (Ici 0) t
  have pv : par v := fun t ht => (s.good.cov (bl.live ht)).within
  have pw : par w := by
    have eq : EqOn x (a.g.pos M p) (Ici 0) :=
      fun _ ht => Lor.Lives.pos_mono (hl ht) s.good.regular s.subset
    intro t ht
    obtain ⟨u, hu⟩ := hp _ ht
    have hw := hu.congr eq (z := w) (fun _ _ => rfl) ht
    obtain rfl := hw.hasVel.unique (uniqueDiffOn_Ici 0 t ht) (pv t ht).hasVel
    exact hw
  refine ⟨bl, hn, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have pair (u) (hu : par u) :
      bil (a.g.mat (x t)) (u t) (w t) = bil (a.g.mat p.base) (u 0) (w 0) := by
    let k r := bil (a.g.mat (x r)) (u r) (w r)
    have hd {r} (hr : 0 ≤ r) : HasDerivWithinAt k 0 (Ici 0) r := by
      have hk := (hu _ hr).hasDeriv_bil (pw _ hr) (s.good.metric (bl.live hr).pos_mem)
      rw [bil_zero_left, bil_zero_right, zero_add] at hk
      exact hk
    obtain ⟨_, _, eq⟩ := exists_hasDerivAt_eq_slope k (fun _ => 0) ht
      (fun _ hr => (hd hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun _ hr => (hd hr.1.le).hasDerivAt (Ici_mem_nhds hr.1))
    rw [← show x 0 = p.base from congrArg Tangent.base (Lor.flow_zero ..)]
    exact sub_eq_zero.mp (((div_eq_iff (sub_pos.mpr ht).ne').mp eq.symm).trans (zero_mul _))
  have e1 : bil (a.g.mat (x t)) (v t) (w t) = c := by
    rw [pair v pv, show v 0 = p.vec from congrArg Tangent.vec (Lor.flow_zero ..), hc]
  have e2 := (pair w pw).trans hw.null
  have hv := s.good.go_mem bl.ray (bl.live ht.le)
  have hh := e1.trans_lt hn
  refine ⟨⟨(s.good.regular.good _ hv.1).causal_of_bil_neg hv.2.causal e2.le hh,
    e2, ?_⟩, e1, (pw t ht.le).hasCovAt (Ici_mem_nhds ht)⟩
  change w t ≠ 0
  intro he
  exact hh.ne (by rw [he, bil_zero_right])

end Setting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar
