module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Jensen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Shutter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-! # Vertical modes for optical cusps

Some algebra for ADS hgeo. Write a bracket evaluated on an axial orbit as
two modes. We need the first variation of their power imbalance on the
source side; in launch coordinates, when the imbalance vanishes, the
variation is a transverse quadrature up to roll momentum.
We also evaluate the circular average of the logarithms, and expand both
on and off the crease in this average.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Pack Wave.Mem ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- Pairs, in order of axial weight (the + weight has phase exp(−iθ/2)). -/
abbrev Modes := KC × KC

def total (b : Modes) : K := b.1.normSq + b.2.normSq
def defect (b : Modes) : K := b.1.normSq - b.2.normSq
def beat (b : Modes) : KC := conj b.1 * b.2

/-- z₊, z₋ are coefficients in basis (1,i), (1,−i). -/
def modes (z : Sp) : Modes :=
  let w := KSpin.asSpin z
  ((w 0 - KC.I * w 1)/2, (w 0 + KC.I * w 1)/2)

private theorem half (z : KC) : z/2 = (1/2:K) • z := by
  rw [Algebra.smul_def, map_div₀, map_one, map_ofNat]; karith

theorem half_re (z : KC) : (z/2).re = z.re / 2 := by rw [half, KC.smul_re]; karith
theorem half_im (z : KC) : (z/2).im = z.im / 2 := by rw [half, KC.smul_im]; karith

/-- Split algebraic goals about the spinor components. -/
scoped macro "sp_cut" " [" hs:Lean.Parser.Tactic.simpLemma,+ "]" : tactic =>
  `(tactic|
    ((repeat' first | apply KC.ext | apply Prod.ext) <;>
      simp (failIfUnchanged := false) only [$hs,*, KC.add_re, KC.add_im, KC.neg_re, KC.neg_im,
        KC.sub_re, KC.sub_im, KC.zero_re, KC.zero_im, KC.one_re, KC.one_im, KC.ofNat_re,
        KC.ofNat_im, KC.mul_re, KC.mul_im, KC.I_re, KC.I_im, KC.conj_re, KC.conj_im,
        KC.ofK_re, KC.ofK_im, KC.smul_re, KC.smul_im, half_re, half_im, KC.star_def,
        KC.normSq_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_mul, Prod.snd_mul, Prod.smul_fst, Prod.smul_snd, zero_mul, mul_zero, add_zero,
        arr2_0, arr2_1, arr4_0, arr4_1, arr4_2, arr4_3, KC.mk_re, KC.mk_im,
        zero_add, sub_zero, one_mul, mul_one, neg_zero]))

theorem modes_add (z w : Sp) : modes (z+w) = modes z + modes w := by
  sp_cut [modes, KSpin.asSpin_add, Pi.add_apply] <;> karith

theorem modes_smul (r : K) (z : Sp) : modes (r • z) = r • modes z := by
  sp_cut [modes, KSpin.asSpin_smul, Pi.smul_apply] <;> karith

def toModes : Sp →ₗ[K] Modes where
  toFun := modes
  map_add' := modes_add
  map_smul' := modes_smul

theorem modes_sub (z w : Sp) : modes (z-w) = modes z - modes w := map_sub toModes z w

theorem modes_eq (z : Sp) :
    modes z = (KC.mk ((z 0+z 3)/2) ((z 2-z 1)/2), KC.mk ((z 0-z 3)/2) ((z 2+z 1)/2)) := by
  sp_cut [modes, KSpin.asSpin] <;> karith

theorem price_modes {z : Sp} {r : ℝ} : Price r (modes z) ↔ Price r z := by
  rw [modes_eq]
  constructor
  · intro h i
    rcases h with ⟨⟨h₀,h₁⟩,h₂,h₃⟩
    simp only [KC.mk_re, KC.mk_im] at h₀ h₁ h₂ h₃
    have d (a b : K) (p : Price r ((a+b)/2)) (q : Price r ((a-b)/2)) : Price r a ∧ Price r b := by
      rw [show a = (a+b)/2+(a-b)/2 by karith]
      refine ⟨p.add q, ?_⟩
      rw [show b = (a+b)/2-(a-b)/2 by karith]
      exact p.sub q
    obtain ⟨p₀,p₃⟩ := d _ _ h₀ h₂
    obtain ⟨p₂,p₁⟩ := d _ _ h₃ h₁
    fin_cases i <;> assumption
  · intro h; zprice [h]

theorem valZ_modes (z : Sp) : valZ (modes z) = valZ z :=
  valZ_eq_valZ.mpr fun _ => price_modes

theorem modes_injective : Function.Injective modes := by
  intro z w h
  have : modes (z-w) = 0 := by rw [modes_sub, h, sub_self]
  exact sub_eq_zero.mp (valZ_top_iff.mp ((valZ_modes _).symm.trans (valZ_top_iff.mpr this)))

theorem az_coords (θ : K) :
    (KS3.az θ).1 = arr4 0 0 (K.sin (θ/2)) (K.cos (θ/2)) := by
  have h := (Reads.rep θ).div (.ofNat 2) (by exact two_ne_zero)
  refine (KSph.reads_val_of _).uniq ?_
  intro i
  fin_cases i
  · exact Reads.zero
  · exact Reads.zero
  · exact h.sin
  · exact h.cos

open KSpin

theorem psigma_eq (a : Fin 3 → K) :
    psigma a = mat2 (a 0) (KC.mk (a 1) (-a 2)) (KC.mk (a 1) (a 2)) (-↑(a 0)) := by
  apply Matrix.ext
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_,?_⟩,Fin.forall_fin_two.mpr ⟨?_,?_⟩⟩
  all_goals
    simp only [psigma, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, pauli, arr3_0,
      arr3_1, arr3_2, mat2, Matrix.of_apply, arr2_0, arr2_1, smul_eq_mul, mul_zero, mul_one,
      mul_neg, zero_add, add_zero]
  all_goals sp_cut [zero_sub]

def tint (θ : K) : Modes := (KC.phase (-(θ/2)), KC.phase (θ/2))

theorem modes_spin_az (θ : K) (z : Sp) :
    modes (spin (KS3.az θ) z) = tint θ * modes z := by
  rw [modes, spin, az_coords, qmat_eq, asSpin_asReal]
  sp_cut [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat2, Matrix.of_apply, tint,
    K.cos_neg, K.sin_neg, KC.phase_re, KC.phase_im, modes, qa, qb, zero_sub]
  all_goals karith

theorem modes_J (z : Sp) :
    modes (uprightJ 1 z) = (-KC.I, KC.I) * modes z := by
  simp only [uprightJ, spin_one, inv_one, modes_eq]
  sp_cut [zero_sub]
  all_goals karith

/-! ## Brackets in modes -/

abbrev Form := Modes × Modes

def bar (b : Modes) : Modes := (conj b.1, conj b.2)
def fuse (b : Modes) : KC := b.1 + b.2

namespace Beacon

variable (p : Beacon)

/-- Frame multipliers on the graph. -/
def color : Modes := (KC.mk (p.τ/2) (-p.β/2), KC.mk (p.τ/2) (p.β/2))

/-- Mode pair of a linear form, given by coefficients (on momentum minus
graph, on position). -/
def sound (b : Form) (W : Zond) : Modes :=
  b.1 * (modes W.2 - p.color * modes W.1) + b.2 * modes W.1

def tw (Y : Zond) : Form :=
  (bar (modes Y.1), p.color * bar (modes Y.1) - bar (modes Y.2))

def det (z : Sp) : Form := (0, (KC.I * (modes z).2, -KC.I * (modes z).1))

def residual (b : Form) : Modes :=
  b.2 + p.β • ((KC.I, -KC.I) * b.1)

theorem modes_graph (z : Sp) : modes (p.line.graph z) = p.color * modes z := by
  rw [Line.graph, line, modes_add, modes_smul, modes_smul, modes_J]
  sp_cut [color]
  all_goals karith

theorem sound_add (b : Form) (W W' : Zond) :
    p.sound b (W + W') = p.sound b W + p.sound b W' := by
  simp only [sound, Prod.fst_add, Prod.snd_add, modes_add, mul_add, add_sub_add_comm]
  rw [add_add_add_comm]

theorem sound_smul (b : Form) (t : K) (W : Zond) :
    p.sound b (t • W) = t • p.sound b W := by
  simp only [sound, Prod.smul_fst, Prod.smul_snd, modes_smul, mul_smul_comm, ← smul_sub,
    ← smul_add]

theorem sound_axis (b : Form) (θ : K) (W : Zond) :
    p.sound b (axis θ W) = tint θ * p.sound b W := by
  simp only [sound, axis, twSpin, modes_spin_az]
  rw [mul_left_comm p.color, ← mul_sub, mul_left_comm b.1, mul_left_comm b.2, ← mul_add]

theorem sound_tw (Y W : Zond) :
    p.sound (p.tw Y) W =
      bar (modes Y.1) * modes W.2 - bar (modes Y.2) * modes W.1 := by
  simp only [sound, tw, mul_sub, sub_mul]
  rw [mul_left_comm _ p.color, mul_assoc p.color, ← add_sub_assoc, sub_add_cancel]

theorem twX_eq (Y W : Zond) : twX Y W = fuse (p.sound (p.tw Y) W) := by
  suffices h : ∀ z w : Sp, (star (asSpin z) ⬝ᵥ asSpin w) / 2 =
      fuse (bar (modes z) * modes w) by
    rw [twX, sub_div, h, h, sound_tw]
    exact add_sub_add_comm ..
  intro z w
  sp_cut [dotProduct, Fin.sum_univ_two, Pi.star_apply, modes, fuse, bar] <;> karith

theorem spdet_eq (z : Sp) (W : Zond) :
    spdet z W.1 / 2 = fuse (p.sound (det z) W) := by
  simp only [sound, det, zero_mul, zero_add]
  sp_cut [spdet, fuse, modes] <;> karith

theorem residual_tw (Y : Zond) :
    p.residual (p.tw Y) = -bar (modes (Y.2 - p.line.graph Y.1)) := by
  rw [modes_sub, modes_graph]
  sp_cut [residual, tw, bar, Prod.fst_neg, Prod.snd_neg, color] <;> karith

theorem post_v : p.post.V = arr4 1 0 0 0 := by
  change spin 1 (lonSp 0 0) = _
  rw [spin_one]
  simp only [lonSp, max_eq_right (show (-1:K) ≤ 0 by karith), min_eq_right zero_le_one,
    sq, zero_mul, sub_zero, K.sqrt_one, one_add_one_eq_two, div_self (two_ne_zero : (2:K) ≠ 0), zero_div,
    K.cos_zero, K.sin_zero, one_mul, neg_zero]

theorem ext4 {x y : Sp} (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2)
    (d : x 3 = y 3) : x = y := by
  funext i
  fin_cases i
  exact a
  exact b
  exact c
  exact d

theorem axis_eq (a b c d : K) :
    p.post.axis a b c d = arr4 a b c d := by
  have hw : p.post.W = arr4 0 1 0 0 := by
    change uprightJ 1 p.post.V = _
    simp only [uprightJ, spin_one, inv_one, post_v, arr4_0, arr4_1, arr4_2, arr4_3, neg_zero]
  simp only [Post.axis, Post.iV, Post.iW, hw, post_v, phase, KC.phase_pi_div_two]
  apply ext4
  all_goals sp_cut [Pi.add_apply, Pi.smul_apply, smul_eq_mul, asReal, asSpin, zero_sub]

theorem sound_graph (b : Form) (x o : Sp) :
    p.sound b (x, p.line.graph x + o) = b.1 * modes o + b.2 * modes x := by
  simp only [sound, modes_add, modes_graph, add_sub_cancel_left]

abbrev c : K := K.sqrt p.f

theorem sound_center (b : Form) : p.sound b p.post.center = p.c • b.2 := by
  change p.sound _ (_, p.line.graph _) = _
  simp only [sound, modes_graph, sub_self, mul_zero, zero_add, Post.Z, modes_smul, post_v]
  change b.2 * ((2*p.c) • _) = _
  sp_cut [modes_eq] <;> karith

end Beacon

/-! ## Defect variation -/

def mix (b x : Modes) : K :=
  2 * ((conj b.1 * x.1).re - (conj b.2 * x.2).re)

theorem defect_move (b x : Modes) (ℓ : K) :
    defect (b + ℓ • x) = defect b + ℓ * mix b x + ℓ^2 * defect x := by
  sp_cut [defect, mix]
  karith

theorem defect_smul (t : K) (b : Modes) : defect (t • b) = t^2 * defect b := by
  sp_cut [defect]
  karith

theorem mix_smul (t : K) (b x : Modes) : mix (t • b) x = t * mix b x := by
  sp_cut [mix]
  karith

theorem mix_add (b x y : Modes) : mix b (x + y) = mix b x + mix b y := by
  sp_cut [mix]
  karith

theorem mix_self (b : Modes) (x : Sp) :
    mix b (b * modes x) = defect b * x 0 + total b * x 3 := by
  sp_cut [mix, defect, total, modes_eq]
  karith

def avg (b : Form) : KC := fuse (bar b.2 * b.1)

def hop (b : Form) : KC :=
  conj b.2.1 * b.1.1 - conj b.2.2 * b.1.2

theorem mix_other (b : Form) (o : Sp) :
    mix b.2 (b.1 * modes o) = (hop b).re * o 0 + (avg b).im * o 1 -
      (hop b).im * o 2 + (avg b).re * o 3 := by
  sp_cut [mix, modes_eq, hop, avg, bar, fuse]
  karith

namespace Beacon

variable (p : Beacon)

/-- Linearized defect, dropping a term proportional to defect. -/
def tip (b : Form) (W : Zond) : K :=
  p.c * (mix b.2 (p.sound b W) - defect b.2 * W.1 0)

def q (b : Form) : Y × Y :=
  (arr2 (-p.f * |p.β| * (hop b).re)
    (p.f * (total b.2 - p.β * (hop b).im)),
   arr2 (-p.line.σ * (avg b).im)
    (avg b).re)

theorem tip_launch (hf : 0 < p.f) (b : Form) (s t : K) (y : Y) (ν k : K) (ξ : Y) :
    p.tip b (p.post.launch ((s,t,y),(ν,k,ξ))) = pairZ (p.q b) (y,ξ) + (-(hop b).im/2)*ν := by
  simp only [tip, Post.launch]
  change p.c * (mix _ (p.sound b (_, p.line.graph _ + _)) - _) = _
  rw [sound_graph, mix_add, mix_other, mix_self, Post.point, axis_eq, axis_eq]
  simp only [arr4_0, arr4_1, arr4_2, arr4_3, q, pairZ_prod, pairZ_pi, Fin.sum_univ_two, pairZ_k,
    arr2_0, arr2_1]
  simp only [Post.g, post, c]
  rw [show p.line.β = p.β from rfl, ← div_div]
  karith [mul_inv_cancel₀ (K.sqrt_pos.mpr hf).ne' *
    ((avg b).re * ξ 1 - (avg b).im * p.line.σ * ξ 0 -
      (hop b).im * (ν / 2 + p.β * p.f * y 1)),
    K.sq_sqrt hf.le * (total b.2 * y 1 - (hop b).re * |p.β| * y 0)]

end Beacon

/-! ## Pricing -/

section

variable {r : ℝ} {A B : Type} [Prices A] [Prices B]

section
omit [Zoom]
theorem pml [Mul A] [PriceMul A] {x y : A} (h : Price 0 x) (g : Price r y) :
    Price r (x * y) :=
  zero_add r ▸ h.mul g

theorem pmr [Mul A] [PriceMul A] {x y : A} (h : Price r x) (g : Price 0 y) :
    Price r (x * y) :=
  add_zero r ▸ h.mul g

theorem psl [SMul A B] [PriceSMul A B] {x : A} {y : B} (h : Price 0 x) (g : Price r y) :
    Price r (x • y) :=
  zero_add r ▸ h.smul g

theorem psr [SMul A B] [PriceSMul A B] {x : A} {y : B} (h : Price r x) (g : Price 0 y) :
    Price r (x • y) :=
  add_zero r ▸ h.smul g

end

theorem pnorm {x : KC} (h : Price 0 x) : Price 0 x.normSq :=
  zero_add (0:ℝ) ▸ h.normSq

theorem phalf {x : K} (h : Price r x) : Price r (x / 2) := by
  simpa only [sub_zero] using h.div (show Low 0 (2:K) by zprice [])

end

section

variable {r : ℝ} {b x : Modes}

theorem price_bar (h : Price r b) : Price r (bar b) := .pair h.fst.conj h.snd.conj
theorem price_total (h : Price 0 b) : Price 0 (total b) := (pnorm h.fst).add (pnorm h.snd)
theorem price_defect (h : Price 0 b) : Price 0 (defect b) := (pnorm h.fst).sub (pnorm h.snd)

theorem price_mix (hb : Price 0 b) (hx : Price r x) : Price r (mix b x) :=
  pml (.ofNat 2) ((pml hb.fst.conj hx.fst).re.sub (pml hb.snd.conj hx.snd).re)

theorem low_total (h : Low r b) : Low (2*r) (total b) := by
  unfold total
  zprice +sign [h]

end

theorem price_avg {b : Form} (h : Price 0 b) : Price 0 (avg b) :=
  let u := pml (price_bar h.snd) h.fst
  u.fst.add u.snd

theorem price_hop {b : Form} (h : Price 0 b) : Price 0 (hop b) :=
  let u := pml (price_bar h.snd) h.fst
  u.fst.sub u.snd

theorem price_arr {x y : K} {r} (h : Price r x) (g : Price r y) : Price r (arr2 x y) :=
  Fin.forall_fin_two.mpr ⟨h,g⟩

namespace Beacon.Valid

variable {p : Beacon} {ℓ : K} (h : p.Valid ℓ)

include h

theorem c_sq : p.c ^ 2 = p.f := K.sq_sqrt h.pos.le

theorem c_exact : ExactPrice 0 p.c := by zprice [h.freq, h.c_sq]

theorem σ_exact : ExactPrice 0 p.line.σ := by
  change ExactPrice 0 (p.β / |p.β|)
  zprice [h.radius]

theorem color : Price 0 p.color :=
  .pair (.mk (phalf h.time) (phalf h.radius.price.neg))
    (.mk (phalf h.time) (phalf h.radius.price))

theorem center : Price 0 p.post.center := by
  have pv : Price 0 p.post.V := by
    rw [post_v]; intro i; fin_cases i
    exact Price.one
    all_goals exact Price.zero
  have pz := psl (pml (.ofNat 2) h.c_exact.price) pv
  refine Price.pair pz ?_
  change Price 0 (p.line.graph _)
  rw [← price_modes, modes_graph]
  exact pml h.color (price_modes.mpr pz)

theorem q {b : Form} (hb : Price 0 b) : Price 0 (p.q b) :=
  let a := price_avg hb; let e := price_hop hb
  let v := h.radius.price; let f := h.freq.price
  .pair (price_arr (pml (pml f.neg v.abs) e.re)
      (pml f ((price_total hb.snd).sub (pml v e.im))))
    (price_arr (pml h.σ_exact.price.neg a.im) a.re)

variable {b : Form} {r s : ℝ} {W : Zond}

theorem sound (hb : Price r b) (hw : Price s W) : Price (r+s) (p.sound b W) :=
  let x := price_modes.mpr hw.fst
  (hb.fst.mul ((price_modes.mpr hw.snd).sub (pml h.color x))).add (hb.snd.mul x)

theorem sound₀ (hb : Price 0 b) (hw : Price s W) : Price s (p.sound b W) :=
  zero_add s ▸ h.sound hb hw

theorem tw (hw : Price s W) : Price s (p.tw W) :=
  let x := price_bar (price_modes.mpr hw.fst)
  .pair x ((pml h.color x).sub (price_bar (price_modes.mpr hw.snd)))

theorem tip (hb : Price 0 b) (hw : Price s W) : Price s (p.tip b W) :=
  pml h.c_exact.price ((price_mix hb.snd (h.sound₀ hb hw)).sub
    (pml (price_defect hb.snd) (hw.fst.apply 0)))

end Beacon.Valid

/-! ## Transverse rank

If the defect is tiny and we keep away from both graphs
(`b.2` and `residual b` substantial), q doesn't vanish. Indeed both components
of `b.2` are substantial then; and if q vanishes so does
`bar b.2 * residual b`, by adding and subtracting components.
-/

namespace Beacon

private theorem fuse_eq (p : Beacon) (b : Form) :
    fuse (bar b.2 * p.residual b) =
      KC.mk (total b.2 - p.β * (hop b).im) (p.β * (hop b).re) := by
  sp_cut [fuse, total, hop, residual, bar] <;> karith

private theorem diff_eq (p : Beacon) (b : Form) :
    (bar b.2 * p.residual b).1 - (bar b.2 * p.residual b).2 =
      KC.mk (defect b.2 - p.β * (avg b).im) (p.β * (avg b).re) := by
  sp_cut [defect, avg, fuse, residual, bar] <;> karith

structure Clear (p : Beacon) (b : Form) : Prop where
  price : Price 0 b
  center : Low 0 b.2
  away : Low 0 (p.residual b)

private theorem either_low {x : Modes} (h : Low 0 x) (e : High 0 (defect x)) :
    Low 0 x.1 ∧ Low 0 x.2 := by
  unfold defect at e
  zprice [h,e]

private theorem not_small {x y : Modes} (h : Low 0 x) (e : High 0 (defect x))
    (g : Low 0 y) : Low 0 (bar x * y) := by
  obtain ⟨u,v⟩ := either_low h e
  change Low 0 (conj x.1 * y.1, conj x.2 * y.2)
  zprice [u,v,g]

private theorem split_small {w : Modes} (h : High 0 (fuse w)) (e : High 0 (w.1 - w.2)) :
    High 0 w := by
  zprice [h,e, show fuse w + (w.1 - w.2) = 2*w.1 by unfold fuse; karith]

theorem Valid.exact_q {p : Beacon} {ℓ : K} (h : p.Valid ℓ) {b : Form}
    (hb : p.Clear b) (e : High 0 (defect b.2)) : ExactPrice 0 (p.q b) := by
  refine ⟨h.q hb.price, fun he => not_small hb.center e hb.away (split_small ?_ ?_)⟩
  · rw [fuse_eq]
    have x := he.fst.apply 0
    have y := he.fst.apply 1
    simp only [Beacon.q, arr2_0, arr2_1] at x y
    zprice [x,y,h.freq,h.radius]
  · rw [diff_eq]
    have x := he.snd.apply 0
    have y := he.snd.apply 1
    simp only [Beacon.q, arr2_0, arr2_1] at x y
    zprice [x,y,h.radius,h.σ_exact,e]

end Beacon

/-! ## Analytic calculus at unit scale -/

/-- Local analytic function of price zero at scale zero. -/
structure Roll {A B : Type} [AddCommGroup A] [Prices A] [Arcs A] [Prices B] [Arcs B]
    (x : A) (f : A → B) : Prop where
  hol : Hol f (disc 0 x)
  price : ∀ y ∈ disc 0 x, Price 0 (f y)

namespace Roll

variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] {x : A}
  {B C : Type} [Prices B] [Arcs B] [Prices C] [Arcs C]
  {f g : A → B}

theorem const {y : B} (h : Price 0 y) : Roll x (fun _ => y) :=
  ⟨fun _ _ _ => .const _, fun _ _ => h⟩

theorem pair {g : A → C} (hf : Roll x f) (hg : Roll x g) : Roll x (fun y => (f y, g y)) :=
  ⟨hf.hol.pair hg.hol, fun y h => .pair (hf.price y h) (hg.price y h)⟩

theorem fst {f : A → B × C} (hf : Roll x f) : Roll x (fun y => (f y).1) :=
  ⟨hf.hol.fst, fun y h => (hf.price y h).fst⟩

theorem snd {f : A → B × C} (hf : Roll x f) : Roll x (fun y => (f y).2) :=
  ⟨hf.hol.snd, fun y h => (hf.price y h).snd⟩

theorem mul [Ring B] [Module K B] [Cart B] [IsScalarTower K B B] [SMulCommClass K B B]
    [PriceMul B] (hf : Roll x f) (hg : Roll x g) : Roll x (fun y => f y * g y) :=
  ⟨hf.hol.mul hg.hol, fun y h => pml (hf.price y h) (hg.price y h)⟩

section

variable [AddCommGroup B] [Module K B] [Cart B]

theorem add (hf : Roll x f) (hg : Roll x g) : Roll x (fun y => f y + g y) :=
  ⟨hf.hol.add hg.hol, fun y h => (hf.price y h).add (hg.price y h)⟩

theorem sub (hf : Roll x f) (hg : Roll x g) : Roll x (fun y => f y - g y) :=
  ⟨hf.hol.sub hg.hol, fun y h => (hf.price y h).sub (hg.price y h)⟩

theorem neg (hf : Roll x f) : Roll x (fun y => -f y) :=
  ⟨hf.hol.neg, fun y h => (hf.price y h).neg⟩

theorem smul {f : A → K} (hf : Roll x f) (hg : Roll x g) :
    Roll x (fun y => f y • g y) :=
  ⟨hf.hol.smul hg.hol, fun y h => psl (hf.price y h) (hg.price y h)⟩

end

section

variable {f : A → KC}

theorem re (hf : Roll x f) : Roll x (fun y => (f y).re) :=
  ⟨fun _ h d => (hf.hol h d).re, fun y h => (hf.price y h).re⟩

theorem im (hf : Roll x f) : Roll x (fun y => (f y).im) :=
  ⟨fun _ h d => (hf.hol h d).im, fun y h => (hf.price y h).im⟩

theorem complex {a b : A → K} (ha : Roll x a) (hb : Roll x b) :
    Roll x (fun y => KC.mk (a y) (b y)) :=
  ⟨fun _ h d => (ha.hol h d).mk (hb.hol h d), fun y h => (ha.price y h).mk (hb.price y h)⟩

theorem conjZ (hf : Roll x f) : Roll x (fun y => conj (f y)) := by
  rw [show (fun y => conj (f y)) = fun y => KC.mk (f y).re (-(f y).im) by
    funext; sp_cut [zero_sub]]
  exact hf.re.complex hf.im.neg

theorem normSq (hf : Roll x f) : Roll x (fun y => (f y).normSq) := by
  simp only [KC.normSq_apply, sq]
  exact (hf.re.mul hf.re).add (hf.im.mul hf.im)

end

theorem total {f : A → Modes} (hf : Roll x f) : Roll x (fun y => total (f y)) :=
  hf.fst.normSq.add hf.snd.normSq

theorem defect {f : A → Modes} (hf : Roll x f) : Roll x (fun y => defect (f y)) :=
  hf.fst.normSq.sub hf.snd.normSq

theorem beat {f : A → Modes} (hf : Roll x f) : Roll x (fun y => beat (f y)) :=
  hf.fst.conjZ.mul hf.snd

theorem bar {f : A → Modes} (hf : Roll x f) : Roll x (fun y => bar (f y)) :=
  hf.fst.conjZ.pair hf.snd.conjZ

theorem modes {f : A → Sp} (hf : Roll x f) : Roll x (fun y => modes (f y)) :=
  ⟨hf.hol.linear toModes, fun _ h => price_modes.mpr (hf.price _ h)⟩

theorem sound {p : Beacon} {ℓ : K} (h : p.Valid ℓ)
    {b : A → Form} {w : A → Zond} (hb : Roll x b) (hw : Roll x w) :
    Roll x (fun y => p.sound (b y) (w y)) :=
  (hb.fst.mul (hw.snd.modes.sub ((const h.color).mul hw.fst.modes))).add
    (hb.snd.mul hw.fst.modes)

variable [Module K A] [Cart A]

theorem start (hf : Roll x f) : Price 0 (f x) := hf.price x mem_disc_self

theorem id (hx : Price 0 x) : Roll x (fun y => y) := by
  refine ⟨fun _ h _ => h, fun y h => ?_⟩
  exact sub_add_cancel y x ▸ (High.price h).add hx

theorem move {y : A} (hf : Roll x f) (hy : High 0 (y-x)) : Roll y f :=
  ⟨by rw [disc_eq hy]; exact hf.hol, by rw [disc_eq hy]; exact hf.price⟩

variable [ArcTheory]

section

variable [AddCommGroup B] [Module K B] [Cart B] {y z : A} {r : ℝ}

theorem near (hf : Roll x f) (hy : y ∈ disc 0 x) : High 0 (f y - f x) := by
  simpa only [zero_add, sub_zero] using hf.hol.high_sub_disc hf.price hy mem_disc_self hy

theorem comp {g : B → C} (hg : Roll (f x) g) (hf : Roll x f) : Roll x (fun y => g (f y)) :=
  ⟨fun _ hy h => hg.hol (hf.hol hy h) (fun _ ht => hf.near (h ht)),
    fun _ hy => hg.price _ (hf.near hy)⟩

theorem low (hf : Roll x f) (h : Low 0 (f x)) (hy : y ∈ disc 0 x) : Low 0 (f y) :=
  fun e => h (sub_sub_cancel (f y) (f x) ▸ e.sub (hf.near hy))

theorem lip (hf : Roll x f) (hr : 0 < r) (hy : Price r (y - x)) : Price r (f y - f x) := by
  simpa only [zero_add, sub_zero] using hf.hol.price_sub_disc hf.price (hy.high hr) mem_disc_self hy

theorem grad (hf : Roll x f) (hy : Price r y) : Price r (difZ f x y) := by
  simpa only [zero_add, sub_zero] using hf.hol.price_difZ_disc hf.price mem_disc_self hy

theorem quad (hf : Roll x f) (hr : 0 < r) (hy : Price r (y - x)) :
    Price (2*r) (f y - f x - difZ f x (y-x)) := by
  simpa only [zero_add, sub_zero] using hf.hol.price_sub_difZ_disc hf.price (hy.high hr) hy

theorem quad₂ (hf : Roll x f) (hr : 0 < r) (hy : Price r (y-x)) (hz : Price r (z-x)) :
    Price (2*r) (f z - f y - difZ f x (z-y)) := by
  have h := (hf.quad hr hz).sub (hf.quad hr hy)
  have ha : HolAt f x := ⟨_,hf.hol⟩
  rwa [sub_sub_sub_comm, ← ha.difZ_dir_sub, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right] at h

theorem square {w : A} (hf : Roll x f) (hr : 0 < r)
    (hy : Price r (y-x)) (hz : Price r (z-x)) (h : w-z = y-x) :
    Price (2*r) (f w - f z - (f y - f x)) := by
  have hw := hf.quad₂ hr hz ((h.symm ▸ hy).sub_trans hz : Price r (w-x))
  rw [h] at hw
  rw [← sub_sub_sub_cancel_right _ _ (difZ f x (y-x))]
  exact hw.sub (hf.quad hr hy)

end

variable {f g : A → K}

theorem inv (hf : Roll x f) (h : Low 0 (f x)) : Roll x (fun y => (f y)⁻¹) := by
  refine ⟨hf.hol.inv (fun y hy => ⟨hf.price y hy, hf.low h hy⟩), fun _ hy => ?_⟩
  simpa only [neg_zero] using (hf.low h hy).inv

theorem div (hf : Roll x f) (hg : Roll x g) (h : Low 0 (g x)) :
    Roll x (fun y => f y / g y) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem half (hf : Roll x f) : Roll x (fun y => f y / 2) :=
  hf.div (const (.ofNat _)) (show Low 0 (2:K) by zprice [])

variable [ElemTheory]

theorem log (hf : Roll x f) (h : Low 0 (f x)) : Roll x (fun y => K.log (f y)) :=
  ⟨fun _ hy hd => (hf.hol hy hd).log (hf.low h (hd zero_mem_delta))
    (fun _ ht => (hf.price _ (hd ht)).sub (hf.price _ (hd zero_mem_delta))),
   fun _ _ => .log _⟩

end Roll

/-! ## Circular average -/

def tintSq (d : Modes) (θ : K) : K := (fuse (tint θ * d)).normSq

/-- Regularized circular integrand. -/
def ticket (ε L : K) (d b : Modes) (θ : K) : K :=
  tintSq d θ / 2 * (L + K.log (ε^2 + tintSq b θ) / 2)

/-- Square radial denominator, with formal defect slot. -/
def amp (b : Modes) (e : K) : K := (total b + e) / 2

def pulse (d b : Modes) : K := (conj (beat d) * beat b).re

/-- The unregularized average, formally smooth in the *absolute defect*
slot `e`. -/
def mean (L : K) (d b : Modes) (e : K) : K :=
  total d/2 * (L + K.log (amp b e) / 2) + pulse d b / amp b e / 2

theorem tintSq_eq (d : Modes) (θ : K) :
    tintSq d θ = (d.1 + KC.phase θ * d.2).normSq := by
  have : fuse (tint θ * d) = KC.phase (-(θ/2)) * (d.1 + KC.phase θ * d.2) := by
    rw [mul_add, ← mul_assoc, ← KC.phase_add, show -(θ/2) + θ = θ/2 by karith]
    rfl
  rw [tintSq, this, KC.normSq_mul, KC.normSq_phase, one_mul]

theorem tintSq_half (d : Modes) (θ : K) :
    tintSq d θ / 2 = total d/2 + (conj (beat d) * KC.phase (-θ)).re := by
  have h := KC.normSq_phase θ
  rw [tintSq_eq]
  sp_cut [beat, total, KC.phase_re, KC.phase_im, K.cos_neg, K.sin_neg]
  simp only [KC.normSq_apply, KC.phase_re, KC.phase_im] at h
  karith [h * ((d.2.re^2 + d.2.im^2)/2)]

theorem re_integralZ {α : Type} (μ : MeasureZ α) (f : α → KC) :
    (integralZ μ f).re = ∫ᶻ x, (f x).re ∂μ := by
  let L : KC →ₗ[K] K :=
    { toFun := KC.re, map_add' := KC.add_re, map_smul' := fun a x => KC.smul_re x a }
  exact map_integralZ _ _ L

theorem tintSq_integral (d : Modes) (f : K → K) :
    (∫ᶻ θ, tintSq d θ / 2 * f θ ∂circleZ) =
      total d/2 * (modeZ (fun θ => KC.ofK (f θ)) 0).re +
      (conj (beat d) • (modeZ (fun θ => KC.ofK (f θ)) 1)).re := by
  rw [modeZ_at_zero, modeZ, ← circleZ_smul, re_integralZ, re_integralZ, ← integralZ_const_mul,
    ← integralZ_add]
  refine integralZ_congr fun θ _ => ?_
  rw [tintSq_half, smul_eq_mul, smul_eq_mul, one_mul, ← mul_assoc,
    KC.mul_re _ (KC.ofK _),
    KC.ofK_im, KC.ofK_re, mul_zero, sub_zero, add_mul]

def meanReg (ε L : K) (d b : Modes) : K :=
  total d/2 * (L + (ringCoef b.1 b.2 ε 0).re) +
    (conj (beat d) * ringCoef b.1 b.2 ε 1).re

section

variable [Jensen]

theorem ticket_mean [IntegrationTheory] {ε : K} (h : 0 < ε) (L : K) (d b : Modes) :
    (∫ᶻ θ, ticket ε L d b θ ∂circleZ) = meanReg ε L d b := by
  have : ticket ε L d b = fun θ => tintSq d θ / 2 * (L + logRing b.1 b.2 ε θ) :=
    funext fun θ => by rw [ticket, tintSq_eq b, logRing]
  rw [this, tintSq_integral,
     show (fun θ => KC.ofK (L + logRing b.1 b.2 ε θ)) =
       (fun _ => KC.ofK L) + (fun θ => KC.ofK (logRing b.1 b.2 ε θ)) from
       funext fun _ => KC.ofK_add ..]

  rw [modeZ_add, modeZ_add, modeZ_at_zero, circleZ_const,
    modeZ_const_of_ne IntK.one one_ne_zero, zero_add,
    Jensen.modeZ_logRing _ _ h IntK.zero, Jensen.modeZ_logRing _ _ h IntK.one,
    KC.add_re, KC.ofK_re, smul_eq_mul, meanReg]

theorem amp_eq (b : Modes) :
    amp b |defect b| = ringRadius b.1 b.2 0 ^ 2 := by
  rw [Jensen.ringRadius_zero]
  rcases le_total b.1.abs b.2.abs with h|h
  · have := pow_le_pow_left₀ (KC.abs_nonneg _) h 2
    rw [KC.sq_abs, KC.sq_abs] at this
    rw [amp, defect, total, abs_of_nonpos (sub_nonpos.mpr this), max_eq_right h, KC.sq_abs]; karith
  · have := pow_le_pow_left₀ (KC.abs_nonneg _) h 2
    rw [KC.sq_abs, KC.sq_abs] at this
    rw [amp, defect, total, abs_of_nonneg (sub_nonneg.mpr this), max_eq_left h, KC.sq_abs]; karith

theorem meanReg_zero (L : K) (d b : Modes) :
    meanReg 0 L d b = mean L d b |defect b| := by
  rw [meanReg, mean, amp_eq, K.log_pow, ringCoef, ite_eq_left rfl, KC.ofK_re, ringCoef,
    ite_eq_right one_ne_zero, Jensen.discMode_one (Jensen.ringPoint_le ..), ringPoint, ← beat,
    div_eq_mul_inv (-_), ← KC.ofK_inv, abs_one, mul_one, mul_smul_comm,
    KC.smul_re, ← mul_assoc, mul_neg, KC.mul_re, KC.ofK_re, KC.ofK_im, mul_zero, sub_zero,
    KC.neg_re, pulse, Nat.cast_ofNat]
  karith

omit [Jensen] in
theorem low_amp {b : Modes} (hb : Low 0 b) : Low 0 (amp b |defect b|) := by
  unfold amp total
  zprice +sign [hb]

theorem coef_error {b : Modes} (hb : Low 0 b) {r : ℝ} {ε k : K} (h : Price r ε) (hk : IntK k) :
    Price r (ringCoef b.1 b.2 ε k - ringCoef b.1 b.2 0 k) := by
  have u := low_amp hb
  rw [amp_eq, Jensen.ringRadius_zero] at u
  have g := h.abs.of_le (mul_nonneg (le_max_of_le_left (KC.abs_nonneg _)) (KC.abs_nonneg _))
    (Jensen.ringCoef_error b.1 b.2 ε hk)
  zprice [u,g]

theorem ticket_error [IntegrationTheory] {ε : K} {r : ℝ} (h : 0 < ε) (hp : Price r ε) (L : K)
    {d b : Modes} (hd : Price 0 d) (hb : Low 0 b) :
    Price r ((∫ᶻ θ, ticket ε L d b θ ∂circleZ) - mean L d b |defect b|) := by
  rw [ticket_mean h, ← meanReg_zero, meanReg, meanReg, add_sub_add_comm, ← mul_sub,
    add_sub_add_left_eq_sub, ← KC.sub_re, ← KC.sub_re, ← mul_sub]
  exact (pml (phalf (price_total hd)) (coef_error hb hp IntK.zero).re).add
    (pml (pml hd.fst.conj hd.snd).conj (coef_error hb hp IntK.one)).re

end

/-! ## Linearizing a kink across the crease -/

theorem pabs {r : ℝ} {x y : K} (h : Price r (x-y)) : Price r (|x|-|y|) :=
  h.of_abs_le (abs_abs_sub_abs_le_abs_sub x y)

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [ArcTheory]
  {x y z w : A} {f : A × K → K} {r : ℝ}

theorem Roll.crease {a b c d e : K}
    (hf : Roll (x,e) f) (hr : 0 < r)
    (hy : Price r (y-x)) (hz : Price r (z-x)) (h : w-z = y-x)
    (ha : Price r (a-e)) (hb : Price r (b-e))
    (hc : Price r (c-e)) (hd : Price r (d-e)) :
    Price (2*r) (f (w,d) - f (z,c) - (f (y,b) - f (x,a) +
      difZ (fun t => f (x,t)) e 1 * ((d-c)-(b-a)))) := by
  have hw : Price r (w-x) := (h.symm ▸ hy).sub_trans hz
  have u := hf.quad₂ (y := (z,c)) (z := (w,d)) hr (.pair hz hc) (.pair hw hd)
  have v := hf.quad₂ (y := (x,a)) (z := (y,b)) hr
    (.pair (sub_self x ▸ Price.zero) ha) (.pair hy hb)
  have F : HolAt f (x,e) := ⟨_,hf.hol⟩
  rw [F.difZ_comp ((HolAt.const x).pair HolAt.id),
    (HolAt.const x).difZ_pair HolAt.id, difZ_const, difZ_id,
    mul_comm _ (d-c-(b-a)), ← smul_eq_mul (d-c-(b-a)), ← F.difZ_dir_smul]

  have ht : (d-c-(b-a)) • ((0:A),(1:K)) =
      ((w,d)-(z,c)) - ((y,b)-(x,a)) :=
    Prod.ext (by change _ • 0 = (w-z)-(y-x); rw [h, sub_self, smul_zero])
      (mul_one _)
  have hv := u.sub v
  rw [sub_sub_sub_comm, sub_sub] at hv
  rw [ht, F.difZ_dir_sub]
  exact hv

end

section

variable [ArcTheory] [ElemTheory]

theorem Roll.mean {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {x : A} {L e : A → K} {d b : A → Modes}
    (hl : Roll x L) (hd : Roll x d) (hb : Roll x b) (he : Roll x e)
    (h : Low 0 (amp (b x) (e x))) :
    Roll x (fun y => mean (L y) (d y) (b y) (e y)) :=
  let g := (hb.total.add he).half
  (hd.total.half.mul (hl.add (g.log h).half)).add
    ((hd.beat.conjZ.mul hb.beat).re.div g h).half

omit [ArcTheory] in
theorem difZ_mean (L : K) (d b : Modes) (e : K) (h : amp b e ≠ 0) :
    difZ (mean L d b) e 1 =
      total d / amp b e / 8 - pulse d b / amp b e ^ 2 / 4 := by
  have a := (@HasDifZ.id _ K _ _ e 1 _ _)
  have g := ((HasDifZ.const (total b)).add a).div (.const (2:K)) two_ne_zero
  change HasDifZ (amp b) _ _ _ at g
  have u := ((HasDifZ.const (total d/2)).mul ((HasDifZ.const L).add
    ((g.log h).div (.const (2:K)) two_ne_zero))).add
    (((HasDifZ.const (pulse d b)).div g h).div (.const (2:K)) two_ne_zero)
  change HasDifZ (mean L d b) _ _ _ at u
  rw [u.difZ]
  karith

end

/-! ## Launch score

A `Toss` fixes one summand of the circular kernel: scalar L and two
brackets (weight, log slot). Score treats a Toss and a source point jointly.
-/

abbrev Toss := K × Form × Form
abbrev Site := Toss × Zond

namespace Beacon

section

variable (p : Beacon)

def base (t : Toss) : Site := (t, p.post.center)
def patch (ℓ : K) (t : Toss) (W : Zond) : Site := (t, p.post.center + ℓ • W)

def D (x : Site) : Modes := p.sound x.1.2.1 x.2
def B (x : Site) : Modes := p.sound x.1.2.2 x.2
def δ (x : Site) : K := defect (p.B x)
def face (x : Site × K) : K := mean x.1.1.1 (p.D x.1) (p.B x.1) x.2
def score (x : Site) : K := p.face (x, |p.δ x|)
def side (σ : K) (x : Site) : K := p.face (x, σ * p.δ x)
def kick (x : Site) : K := difZ (fun e => p.face (x,e)) |p.δ x| 1

structure Safe (ℓ : K) (x : Site) : Prop where
  valid : p.Valid ℓ
  price : Price 0 x
  low : Low 0 (p.B x)

structure Fair (ℓ : K) (t : Toss) : Prop where
  valid : p.Valid ℓ
  price : Price 0 t
  clear : p.Clear t.2.2

end

variable {p : Beacon} {ℓ : K} {t u : Toss}

theorem Fair.safe (h : p.Fair ℓ t) : p.Safe ℓ (p.base t) := by
  refine ⟨h.valid, .pair h.price h.valid.center, ?_⟩
  rw [B, base, sound_center]
  change Low 0 (p.c • t.2.2.2)
  zprice [h.clear.center, h.valid.c_exact]

theorem base_sub {r : ℝ} (h : Price r (u-t)) : Price r (p.base u - p.base t) :=
  Price.pair h (by change Price _ (_ - p.post.center); simp only [base, sub_self]; exact Price.zero)

namespace Safe

variable {x : Site} (h : p.Safe ℓ x)
include h

theorem roll_D : Roll x p.D :=
  let u := Roll.id h.price
  Roll.sound h.valid u.fst.snd.fst u.snd

theorem roll_B : Roll x p.B :=
  let u := Roll.id h.price
  Roll.sound h.valid u.fst.snd.snd u.snd

theorem roll_δ : Roll x p.δ := h.roll_B.defect

theorem price_pair : Price 0 (x, |p.δ x|) := .pair h.price h.roll_δ.start.abs

variable [ArcTheory]

theorem move {y : Site} (hy : High 0 (y-x)) : p.Safe ℓ y :=
  ⟨h.valid, (Roll.id h.price).price _ hy, h.roll_B.low h.low hy⟩

variable [ElemTheory]

theorem roll_face : Roll (x, |p.δ x|) p.face :=
  let u := Roll.id h.price_pair
  u.fst.fst.fst.mean (h.roll_D.comp u.fst) (h.roll_B.comp u.fst) u.snd (low_amp h.low)

theorem score : Price 0 (p.score x) := h.roll_face.start

theorem kick : Price 0 (p.kick x) :=
  (h.roll_face.comp ((Roll.const h.price).pair (Roll.id h.price_pair.snd))).grad .one

theorem lip {r : ℝ} {y : Site} (hr : 0 < r) (hy : Price r (y-x)) :
    Price r (p.score y - p.score x) :=
  h.roll_face.lip hr (.pair hy (pabs (h.roll_δ.lip hr hy)))

theorem roll_side {σ : K} (hs : Price 0 σ) (ha : High 0 (σ * p.δ x - |p.δ x|)) :
    Roll x (p.side σ) := by
  have e : High 0 ((x, σ * p.δ x) - (x, |p.δ x|)) :=
    .pair (by rw [sub_self]; exact High.zero) ha
  exact (h.roll_face.move e).comp (f := fun y => (y, σ*p.δ y))
    ((Roll.id h.price).pair ((Roll.const hs).mul h.roll_δ))

theorem crease {r : ℝ} (hr : 0 < r) {σ : K} (hs : Price 0 σ)
    (ha : Price r (σ * p.δ x - |p.δ x|))
    {y z w : Site} (hy : Price r (y-x)) (hz : Price r (z-x)) (hw : w-z = y-x) :
    Price (2*r) (p.score w - p.score z -
      (p.side σ y - p.side σ x +
        p.kick x * (|p.δ w| - |p.δ z| - (σ*p.δ y - σ*p.δ x)))) := by
  have b := pml hs (h.roll_δ.lip hr hy)
  rw [mul_sub] at b
  exact h.roll_face.crease hr hy hz hw ha (b.sub_trans ha)
    (pabs (h.roll_δ.lip hr hz))
    (pabs (h.roll_δ.lip hr ((hw.symm ▸ hy).sub_trans hz)))

end Safe

theorem patch_cross (p : Beacon) (ℓ : K) (u t : Toss) (W : Zond) :
    p.patch ℓ u W - p.patch ℓ t W = p.base u - p.base t := by
  refine Prod.ext rfl ?_
  simp only [patch, base, Prod.snd_sub, sub_self]

variable {s : ℝ} {W : Zond}

theorem patch_price (hw : Price s (ℓ • W)) :
    Price s (p.patch ℓ t W - p.base t) :=
  Price.pair (by simp only [patch, base, sub_self]; exact Price.zero)
    (by simp only [patch, base, add_sub_cancel_left]; exact hw)

theorem Fair.price_defect (h : p.Fair ℓ t) (hx : Price s (p.δ (p.base t))) :
    Price s (defect t.2.2.2) := by
  simp only [δ, base, B, sound_center, defect_smul, h.valid.c_sq] at hx
  zprice [hx, h.valid.freq]

theorem patch_expansion (p : Beacon) (ℓ : K) (t : Toss) (W : Zond) :
    p.δ (p.patch ℓ t W) - (p.δ (p.base t) + ℓ * p.tip t.2.2 W) =
      p.c * (defect t.2.2.2 * (ℓ • W).1 0) + defect (p.sound t.2.2 (ℓ • W)) := by
  simp only [δ, patch, base, B, sound_add, sound_smul, sound_center, defect_move, mix_smul,
    defect_smul, tip, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  karith

theorem Fair.price_expansion (h : p.Fair ℓ t)
    (hx : Price s (p.δ (p.base t))) (hw : Price s (ℓ • W)) :
    Price (2*s) (p.δ (p.patch ℓ t W) - (p.δ (p.base t) + ℓ * p.tip t.2.2 W)) := by
  rw [patch_expansion, two_mul]
  have u := h.valid.sound₀ h.clear.price hw
  exact (pml h.valid.c_exact.price ((h.price_defect hx).mul (hw.fst.apply 0))).add
    (u.fst.normSq.sub u.snd.normSq)

/-- Signed residual of the face after removing the linear crease. -/
def intercept (p : Beacon) (σ : K) (t u : Toss) : K :=
  p.side σ (p.base u) - p.kick (p.base t) * (σ * p.δ (p.base u))

def wedge (p : Beacon) (ℓ : K) (t u : Toss) (W : Zond) : K :=
  |p.δ (p.base u) / ℓ + p.tip t.2.2 W|

theorem wedge_eq (hl : 0 < ℓ) :
    ℓ * p.wedge ℓ t u W = |p.δ (p.base u) + ℓ * p.tip t.2.2 W| := by
  rw [wedge, ← abs_of_pos hl, ← abs_mul, abs_of_pos hl, mul_add, mul_div_cancel₀ _ hl.ne']

theorem pvia {r : ℝ} {x y : K} (h : Price r x) (he : y = x) : Price r y := he ▸ h

theorem Fair.interior [ArcTheory] [ElemTheory] (h : p.Fair ℓ t) (hs : 0 < s)
    (hl : 0 < ℓ) {σ : K} (hp : Price 0 σ)
    (hx : Price s (p.δ (p.base t))) (hy : Price s (u-t)) (hw : Price s (ℓ • W)) :
    Price (2*s) (p.score (p.patch ℓ u W) - p.score (p.patch ℓ t W) -
      (p.intercept σ t u - p.intercept σ t t +
        (p.kick (p.base t) * ℓ) * (p.wedge ℓ t u W - p.wedge ℓ t t W))) := by
  have cross := p.patch_cross ℓ u t W
  have e := h.safe.crease hs hp ((pml hp hx).sub hx.abs) (base_sub hy) (patch_price hw) cross
  have g := h.safe.roll_δ.square hs (base_sub hy) (patch_price hw) cross
  have a := h.price_expansion hx hw
  have b : Price (2*s) (p.δ (p.patch ℓ u W) - (p.δ (p.base u) + ℓ * p.tip t.2.2 W)) := by
    rw [sub_sub_sub_comm] at g
    rw [← sub_sub] at a ⊢
    exact g.sub_trans a
  have v := (pabs b).sub (pabs a)
  rw [sub_sub_sub_comm] at v
  apply e.sub_trans
  rw [mul_assoc, mul_sub ℓ, wedge_eq hl, wedge_eq hl, intercept, intercept]

  exact pvia (pml h.safe.kick v) (by karith)

end Beacon

structure Tilt (r : ℝ) (σ x : K) : Prop where
  bound : |σ| ≤ 1
  eq_abs : ¬Price r x → σ * x = |x|

theorem exists_tilt (r : ℝ) (x : K) : ∃ σ, Tilt r σ x := by
  rcases le_total x 0 with h|h
  · exact ⟨-1, by rw [abs_neg, abs_one], fun _ => by rw [neg_one_mul, abs_of_nonpos h]⟩
  · exact ⟨1, by rw [abs_one], fun _ => by rw [one_mul, abs_of_nonneg h]⟩

namespace Tilt

variable {r s : ℝ} {σ x : K} (h : Tilt r σ x)

include h

theorem mono (g : s ≤ r) : Tilt s σ x :=
  ⟨h.bound, fun e => h.eq_abs (fun p => e (p.mono g))⟩

theorem price : Price 0 σ :=
  Price.one.of_abs_le (by rw [abs_one]; exact h.bound)

theorem error : Price r (σ * x - |x|) := by
  by_cases hx : Price r x
  · exact (pml h.price hx).sub hx.abs
  rw [h.eq_abs hx, sub_self]; exact Price.zero

theorem move (hx : ¬Price r x) {y : K} (hy : Price r (y-x)) : σ * y = |y| := by
  have lt : |y-x| < |x| := lt_of_not_ge fun e => hx (hy.of_abs_le e)
  have e := h.eq_abs hx
  rcases lt_or_ge x 0 with u|u
  · rw [abs_of_neg u] at e lt
    have v : σ = -1 := mul_right_cancel₀ u.ne (by rwa [neg_one_mul])
    rw [v, neg_one_mul, abs_of_neg (by karith [lt, le_abs_self (y-x)])]

  · rw [abs_of_nonneg u] at e lt
    have ne := ((abs_nonneg _).trans_lt lt).ne'
    have v : σ = 1 := mul_right_cancel₀ ne (by rwa [one_mul])
    rw [v, one_mul, abs_of_pos (by karith [lt, neg_le_abs (y-x)])]

end Tilt

namespace Beacon

variable [ArcTheory] {p : Beacon} {ℓ σ : K} {s : ℝ}

theorem Safe.score_side {x y : Site} (h : p.Safe ℓ x) (hs : 0 < s)
    (ht : Tilt s σ (p.δ x)) (hx : ¬Price s (p.δ x))
    (hy : Price s (y-x)) : p.score y = p.side σ y := by
  rw [Beacon.score, side, ht.move hx (h.roll_δ.lip hs hy)]

namespace Fair

variable [ElemTheory] {t u : Toss} (h : p.Fair ℓ t)
  (hs : 0 < s) (ht : Tilt s σ (p.δ (p.base t)))

include h hs ht

theorem roll : Roll (p.base t) (p.side σ) :=
  h.safe.roll_side ht.price (ht.error.high hs)

theorem lip (hy : Price s (u-t)) :
    Price s (p.side σ (p.base u) - p.side σ (p.base t)) :=
  (h.roll hs ht).lip hs (base_sub hy)

theorem lip_intercept (hy : Price s (u-t)) :
    Price s (p.intercept σ t u - p.intercept σ t t) := by
  rw [intercept, intercept, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  exact (h.lip hs ht hy).sub
    (pml h.safe.kick (pml ht.price (h.safe.roll_δ.lip hs (base_sub hy))))

theorem exterior (hx : ¬Price s (p.δ (p.base t))) (hy : Price s (u-t))
    {W : Zond} (hw : Price s (ℓ • W)) :
    Price (2*s) (p.score (p.patch ℓ u W) - p.score (p.patch ℓ t W) -
      (p.side σ (p.base u) - p.side σ (p.base t))) := by
  rw [h.safe.score_side hs ht hx ((patch_price hw).sub_trans (base_sub hy)),
      h.safe.score_side hs ht hx (patch_price hw)]
  exact (h.roll hs ht).square hs (base_sub hy) (patch_price hw) (p.patch_cross ..)

end Fair

end Beacon

/-! ## Liftability -/

section

variable {A R : Type} [Reps A R] {s : Set A}

theorem lifts_half {f : A → K} (h : LiftsOn f s) : LiftsOn (fun x => f x / 2) s :=
  h.div (.const _) (fun _ _ => two_ne_zero)

theorem lifts_ticket {d b : A → Modes} {ε θ : A → K}
    (hd : LiftsOn d s) (hb : LiftsOn b s)
    (he : LiftsOn ε s) (hp : ∀ x ∈ s, 0 < ε x)
    (ht : LiftsOn θ s) (L : K) :
    LiftsOn (fun x => ticket (ε x) L (d x) (b x) (θ x)) s := by
  have sq (g : A → Modes) (h : LiftsOn g s) : LiftsOn (fun x => tintSq (g x) (θ x)) s := by
    simp only [tintSq_eq]
    exact (h.fst.add (ht.phase.mul h.snd)).normSq
  refine (lifts_half (sq d hd)).mul
    (.add (.const L) (lifts_half (((he.pow 2).add (sq b hb)).log fun x hx => ?_)))
  exact (add_pos_of_pos_of_nonneg (pow_pos (hp x hx) _) (KC.normSq_nonneg _)).ne'

theorem lifts_avg [IntegrationTheory] [GenericTheory]
    {d b : A → Modes} {ε : A → K}
    (hd : LiftsOn d s) (hb : LiftsOn b s)
    (he : LiftsOn ε s) (hp : ∀ x ∈ s, 0 < ε x) (L : K) :
    LiftsOn (fun x => ∫ᶻ θ, ticket (ε x) L (d x) (b x) θ ∂circleZ) s := by
  apply LiftsOn.integralZ_finite
  exact lifts_ticket (hd.comp (.fst .id) (fun _ h => h.1)) (hb.comp (.fst .id) (fun _ h => h.1))
    (he.comp (.fst .id) (fun _ h => h.1)) (fun _ h => hp _ h.1) (.snd .id) _

namespace Beacon

variable (p : Beacon)

theorem lifts_sound {b : A → Form} {W : A → Zond}
    (hb : LiftsOn b s) (hw : LiftsOn W s) :
    LiftsOn (fun x => p.sound (b x) (W x)) s :=
  let u := hw.fst.linear toModes
  (hb.fst.mul ((hw.snd.linear toModes).sub (.mul (.const _) u))).add (hb.snd.mul u)

variable {f : A → Site}

theorem lifts_D (hf : LiftsOn f s) : LiftsOn (fun x => p.D (f x)) s :=
  p.lifts_sound hf.fst.snd.fst hf.snd

theorem lifts_B (hf : LiftsOn f s) : LiftsOn (fun x => p.B (f x)) s :=
  p.lifts_sound hf.fst.snd.snd hf.snd

theorem lifts_score {ℓ : K} (hf : LiftsOn f s) (h : ∀ x ∈ s, p.Safe ℓ (f x)) :
    LiftsOn (fun x => p.score (f x)) s :=
  let d := p.lifts_D hf
  let b := p.lifts_B hf
  let a := lifts_half ((b.fst.normSq.add b.snd.normSq).add
    (b.fst.normSq.sub b.snd.normSq).abs)
  let n := fun x hx => (low_amp (h x hx).low).ne_zero
  ((lifts_half (d.fst.normSq.add d.snd.normSq)).mul
    (hf.fst.fst.add (lifts_half (a.log n)))).add
    (lifts_half ((((d.fst.conj.mul d.snd).conj.mul (b.fst.conj.mul b.snd)).re).div a n))

theorem lifts_patch {S : Set Zond} (ℓ : K) (t : Toss) : LiftsOn (p.patch ℓ t) S :=
  .pair (.const _) (.add (.const _) (.smul (.const _) .id))

theorem lifts_wedge {S : Set Zond} (ℓ : K) (t u : Toss) : LiftsOn (p.wedge ℓ t u) S :=
  let g : LiftsOn (p.sound t.2.2) S := p.lifts_sound (.const _) .id
  .abs (.add (.const _) (.mul (.const _) (.sub
    (.mul (.const _) ((LiftsOn.mul (.const _) g.fst).re.sub
      (LiftsOn.mul (.const _) g.snd).re))
    (.mul (.const _) ((LiftsOn.id.fst).apply 0)))))

end Beacon

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
