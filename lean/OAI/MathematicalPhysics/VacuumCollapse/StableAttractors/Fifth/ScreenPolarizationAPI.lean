module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenPolarization
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Trio.ScreenTrioAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Exact dust polarization (Canon.6)

We work with
the explicit leading column of the reduced system.

* Homogeneity and the key identity. Normalize the incoming covectors
  to `e₀±e₃` of the trio; thus the frequency parts are
  `(e₀±e₃)/2 + transverse`.
  Algebraically decompose the dust column: gauge plus a TT tensor in
  `e₂,e₃` with coordinates
  `(Y, X²-X+Y²)`
  times a scalar weight (`Good.decomposition`). Thus Lorenz
  constraint; TT inner products agree in different screens.
* Estimates. `columnDust` is tame in regular arguments. On our boxes the
  weight is a unit, and we show independence of polarizations along
  horizontal segments in a box. Here we measure polarization `pol` in
  the downstream branch coordinates (so a possibly different screen,
  and a flux factor).
* Selection. Given three boxes of splits (for three trios with common
  target), choose sub-boxes such that any two yield independent
  polarizations: `chosen_select`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

noncomputable section

open scoped Dominance

open ER Packet PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate FastAdditive

open ER.Raw

/-! ## Homogeneity -/

-- begin internal

namespace DustCalc

lemma bil_mat (u : Ten ℝ) (v w : X 4) :
    bil u v w = Mat.bil (unpack u) v w := rfl

lemma bil_scale (u : Ten ℝ) (r s : ℝ) (v w : X 4) :
    bil u (r • v) (s • w) = (r*s) * bil u v w := by
  rw [bil_mat, bil_mat, Mat.bil_smul_left, Mat.bil_smul_right, mul_assoc]
  rfl

lemma unpack_smul (r : ℝ) (u : Ten ℝ) (i j : Fin 4) :
    unpack (r • u) i j = r * unpack u i j := rfl

lemma sym_scale (r s : ℝ) (v w : X 4) :
    symMul (r • v) (s • w) = (r*s) • symMul v w := by
  apply ext_ten
  intro i j
  simp only [unpack_smul, symMul, unpack_pack, Pi.smul_apply, smul_eq_mul]
  ring

/- Factor out coefficients of the six symmetric products in
`columnDust` (so `column` is rfl). Now we can scale `core` when
(a) dilating the two carrier lines independently and scaling the split
by a third factor; (b) scaling just the dot products. -/

def alpha (U V c d e j : ℝ) :=
  d^2 + U/e * (d*c - c^2*(V+j)/(2*e))

def beta (U c d e : ℝ) :=
  2*d*c + U*c^2/e

def gamma (c d e j : ℝ) :=
  -2*(d*e - c*j)

/-- Dust numerator with dot products given. -/
def core (U V c d e j : ℝ) (n m a b : X 4) : Ten ℝ :=
  alpha U V c d e j • symMul n n + alpha V U c e d j • symMul m m +
  beta V c e d • symMul a m + beta U c d e • symMul b n +
  gamma c d e j • symMul n m - (c^2) • symMul a b

lemma column (u : Ten ℝ) (n m a b : X 4) :
    Canon.columnDust u n m a b =
      (-1 / (unpack u 0 0 * bil u a a * bil u b b)) •
      core (bil u a a) (bil u b b) (bil u n m) (bil u a m)
        (bil u b n) (bil u a b) n m a b := rfl

section

variable {r s t : ℝ}

lemma alpha_scale (hr : r ≠ 0) (ht : t ≠ 0) (U V c d e j : ℝ) :
    alpha (t*t*U) (t*t*V) (r*s*c) (t*s*d) (t*r*e) (t*t*j) =
    (t*s)^2 * alpha U V c d e j := by
  unfold alpha
  field_simp

lemma beta_scale (hr : r ≠ 0) (ht : t ≠ 0) (U c d e : ℝ) :
    beta (t*t*U) (r*s*c) (t*s*d) (t*r*e) =
    (t*r*s^2) * beta U c d e := by
  unfold beta
  field_simp

lemma gamma_scale (c d e j : ℝ) :
    gamma (r*s*c) (t*s*d) (t*r*e) (t*t*j) =
    (r*s*t^2) * gamma c d e j := by
  unfold gamma; ring

lemma core_scale (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (U V c d e j : ℝ) (n m a b : X 4) :
    core (t*t*U) (t*t*V) (r*s*c) (t*s*d) (t*r*e) (t*t*j)
        (r • n) (s • m) (t • a) (t • b) =
    ((t*r*s)^2) • core U V c d e j n m a b := by
  rw [core, core, alpha_scale hr ht, beta_scale hr ht, gamma_scale, mul_comm r s,
    alpha_scale hs ht, beta_scale hs ht]
  simp only [sym_scale]
  module

lemma scale (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (u : Ten ℝ) (n m a b : X 4) :
    Canon.columnDust u (r • n) (s • m) (t • a) (t • b) =
    ((r*s)^2 / t^2) • Canon.columnDust u n m a b := by
  rw [column, column]
  simp only [bil_scale]
  rw [core_scale hr hs ht, smul_smul, smul_smul]
  congr 1
  field_simp

end

lemma core_dilate {C : ℝ} (hC : 0 < C)
    (U V c d e j : ℝ) (n m a b : X 4) :
    core (C*U) (C*V) (C*c) (C*d) (C*e) (C*j) n m a b =
    (C^2) • core U V c d e j n m a b := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, t ≠ 0 ∧ C = t*t :=
    ⟨_, (Real.sqrt_pos.2 hC).ne', (Real.mul_self_sqrt hC.le).symm⟩
  simp only [core, alpha_scale ht ht, beta_scale ht ht, gamma_scale]
  module

end DustCalc

-- end internal

namespace Canon

public theorem columnDust_beam (u : Ten ℝ) (n m a b : X 4) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    columnDust u (r • n) (s • m) a b = ((r * s)^2) • columnDust u n m a b := /-impl-/ by
  simpa using DustCalc.scale hr hs one_ne_zero u n m a b

public theorem columnDust_radial (u : Ten ℝ) (n m a b : X 4) (r : ℝ) :
    columnDust u n m (r • a) (r • b) = (r^2)⁻¹ • columnDust u n m a b := /-impl-/ by
  by_cases hr : r = 0
  · rw [DustCalc.column, DustCalc.bil_scale, hr]
    simp
  · simpa using DustCalc.scale one_ne_zero one_ne_zero hr u n m a b

end Canon

/-! ## Canonical-frame identity -/

-- begin internal

namespace DustCalc

lemma unpack_add (g h : Ten ℝ) (i j : Fin 4) :
    unpack (g+h) i j = unpack g i j + unpack h i j := rfl

lemma unpack_sub (g h : Ten ℝ) (i j : Fin 4) :
    unpack (g-h) i j = unpack g i j - unpack h i j := rfl

def H (x y : ℝ) := x^2-x+y^2

/-- The gauge part of the numerator is twice the symmetric product
of `k` with this covector. -/
def gauge (x y : ℝ) (k i j l : X 4) : X 4 :=
  (1 - 2*y^2) • k + (2*H x y-1) • i +
  (2*y*(2*x-1)) • j + ((2*x-1)*(2*H x y-1)) • l

/-- Dust numerator in adapted frame (`i, j, l` the spatial axes). -/
lemma core_formula (x y : ℝ) (k i j l : X 4) :
    let n := k - i + l
    let m := k - i - l
    let a := (1/2 : ℝ) • n + x • i + y • j
    let b := (1/2 : ℝ) • m + (1-x) • i + (-y) • j
    core (x*x+y*y) ((1-x)*(1-x)+(-y)*(-y)) (-2) (-1) (-1) (-H x y-1/2) n m a b =
      (2 : ℝ) • symMul k (gauge x y k i j l) +
      (4*y) • (y • (symMul j j - symMul l l) + (2*H x y) • symMul j l) := by
  apply ext_ten
  intro a b
  simp only [core, gauge, alpha, beta, gamma, H, unpack_add, unpack_sub, unpack_smul,
    symMul, unpack_pack, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end DustCalc

-- end internal

namespace Trio

-- begin internal

open DustCalc

def pattern (xy : X 2) : X 2 := ![xy 1, H (xy 0) (xy 1)]

section

variable (T : Trio)

def screen : Basis2 ℝ :=
  fun i => T.g.inv.mv ((√T.C)⁻¹ • (![T.e2, T.e3] i))

def boost := (2*T.factor false) * (2*T.factor true)

/-- Overall factor against the normalized numerator. -/
def pref (xy : X 2) :=
  -1 / (T.g.inv 0 0 * Q xy false * Q xy true * T.boost^2)

def weight (xy : X 2) :=
  T.pref xy * (4*xy 1) * T.C

end

-- end internal

namespace Good

variable {T : Trio} (hg : T.Good)
include hg

-- begin internal

lemma unpack_u : unpack (pack T.g.inv) = T.g.inv :=
  unpack_pack_eq hg.lorentz.symm.inv

lemma unpack_g : unpack (pack T.g) = T.g :=
  unpack_pack_eq hg.lorentz.symm

lemma bil_dot (v w : X 4) : bil (pack T.g.inv) v w = T.dot v w := by
  rw [bil_mat, hg.unpack_u]

lemma quad_k : quad (pack T.g.inv) T.k = 0 := (hg.bil_dot ..).trans hg.k

lemma isInv : IsInv (pack T.g) (pack T.g.inv) := by
  unfold IsInv
  rw [hg.unpack_g, hg.unpack_u]
  exact Mat.mm_inv_sum hg.lorentz.det

/-- Use the homogeneities to reduce to the normalized numerator. -/
lemma dust_pref_core (xy : X 2) :
    T.dust xy = T.pref xy • core (Q xy false) (Q xy true)
      (-2) (-1) (-1) (-H (xy 0) (xy 1) - 1/2)
      ((2 : ℝ) • T.axisPart false) ((2 : ℝ) • T.axisPart true) (T.part xy false) (T.part xy true) := by
  let a := T.part xy false
  let b := T.part xy true
  let U := pack T.g.inv
  have hn (i) : 2*T.factor i ≠ 0 := mul_ne_zero (by norm_num) (hg.factor_ne i)
  have hs := Canon.columnDust_beam U (T.beam false) (T.beam true) a b (hn false) (hn true)
  rw [mul_smul, mul_smul, T.mul_beam, T.mul_beam] at hs
  have hb : T.boost ≠ 0 := mul_ne_zero (hn _) (hn _)
  apply smul_right_injective _ (pow_ne_zero 2 hb)
  change _ • Canon.columnDust U (T.beam false) (T.beam true) a b = _
  refine hs.symm.trans ?_
  have aa : T.dot a a = T.C * Q xy false := hg.dot_part ..
  have bb : T.dot b b = T.C * Q xy true := hg.dot_part ..
  have cc : T.dot ((2 : ℝ) • T.axisPart false) ((2 : ℝ) • T.axisPart true) = T.C * (-2) := by
    rw [smul_l, smul_r, hg.ax_cross]; ring
  have dd : T.dot a ((2 : ℝ) • T.axisPart true) = T.C * (-1) := by
    rw [hg.swap, smul_l, hg.ax_part, hg.ax_cross']; ring
  have ee : T.dot b ((2 : ℝ) • T.axisPart false) = T.C * (-1) := by
    rw [hg.swap, smul_l, hg.ax_part, hg.ax_cross]; ring
  have jj : T.dot a b = T.C * (-H (xy 0) (xy 1) - 1/2) := by
    rw [hg.dot_parts, hg.ax_cross]
    simp only [H, Xcoord, Ycoord]; ring
  simp only [column, U, hg.unpack_u, hg.bil_dot, aa, bb, cc, dd, ee, jj]
  rw [core_dilate hg.pos, smul_smul, smul_smul]
  congr 1
  unfold pref
  field_simp [hb, hg.pos.ne']

lemma mv_lower (v : X 4) :
    mv (pack T.g) (T.g.inv.mv v) = v := by
  change Mat.mv (unpack _) _ = _
  rw [hg.unpack_g, Mat.mv_inv_mv hg.lorentz.det]

/-- Transverse trace-free lift in these axes (lengths scaled back up). -/
lemma tt (p : X 2) :
    T.C • liftTT (pack T.g) T.screen p =
    p 0 • (symMul T.e2 T.e2 - symMul T.e3 T.e3) + (2*p 1) • symMul T.e2 T.e3 := by
  simp only [liftTT, screen, Matrix.cons_val_zero, Matrix.cons_val_one, hg.mv_lower, sym_scale]
  rw [← mul_inv, Real.mul_self_sqrt hg.pos.le, ← smul_sub, smul_comm (p 0), smul_comm (2*p 1),
    ← smul_add, smul_inv_smul₀ hg.pos.ne']

lemma decomposition (xy : X 2) :
    ∃ v, T.dust xy = symJ (pack T.g) T.k v +
      liftTT (pack T.g) T.screen (T.weight xy • pattern xy) := by
  refine ⟨T.pref xy • T.g.inv.mv (gauge (xy 0) (xy 1) T.k T.e1 T.e2 T.e3), ?_⟩
  have n : (2 : ℝ) • T.axisPart false = T.k - T.e1 + T.e3 := by
    unfold e1 e3 e0; module
  have m : (2 : ℝ) • T.axisPart true = T.k - T.e1 - T.e3 := by
    unfold e1 e3 e0; module
  have a : T.part xy false =
      (1/2 : ℝ) • (T.k - T.e1 + T.e3) + xy 0 • T.e1 + xy 1 • T.e2 := by
    rw [← n, smul_smul]; norm_num only [one_smul]; rfl
  have b : T.part xy true =
      (1/2 : ℝ) • (T.k - T.e1 - T.e3) + (1-xy 0) • T.e1 + (-xy 1) • T.e2 := by
    rw [← m, smul_smul]; norm_num only [one_smul]; rfl
  rw [hg.dust_pref_core, n, m, a, b]
  simp only [Q, Xcoord, Ycoord]
  -- Identity of tensors, then undo normalizations on the RHS.
  rw [core_formula, smul_add]
  rw [(Raw.symJ_linear ..).map_smul, symJ, hg.mv_lower]
  rw [(liftTT_linear ..).map_smul, weight, mul_smul _ T.C, hg.tt, mul_smul (T.pref xy)]
  rfl

lemma screen_ok : Screen (pack T.g) T.k T.screen := by
  constructor
  · have a (i) : T.dot T.k (T.axisPart i) = -T.C/2 := (hg.swap ..).trans (ax_k T i)
    intro i
    rw [screen, ← Mat.bil_eq_dot]
    change T.dot _ _ = _
    rw [smul_r]
    suffices T.dot T.k (![T.e2, T.e3] i) = 0 by rw [this, mul_zero]
    fin_cases i
    · have hk : T.k = T.e1 + T.e0 := by rw [e1, sub_add_cancel]
      change T.dot T.k T.e2 = 0
      rw [hk, add_l, hg.e1_e2, e0, add_l, hg.ax_e2, hg.ax_e2, add_zero, add_zero]
    · change T.dot T.k T.e3 = 0
      rw [e3, sub_r, a, a, sub_self]
  · intro i j
    have e : T.dot (![T.e2, T.e3] i) (![T.e2, T.e3] j) = T.C * (if i = j then 1 else 0) := by
      fin_cases i <;> fin_cases j
      · exact hg.frame 2 2
      · exact hg.frame 2 3
      · exact hg.frame 3 2
      · exact hg.frame 3 3
    rw [bil_mat, hg.unpack_g, screen, screen, hg.lorentz.isMetric.bil_inv_mv]
    change T.dot _ _ = _
    rw [smul_l, smul_r, e, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hg.pos.le,
      inv_mul_cancel_left₀ hg.pos.ne']

-- end internal

/-- Lorenz condition for leading mixed residual. -/
public theorem lorenz (xy : X 2) :
    symC (pack T.g.inv) T.k (T.dust xy) = 0 := /-impl-/ by
  obtain ⟨v, hv⟩ := hg.decomposition xy
  rw [hv, (symC_linear ..).map_add, symC_symJ hg.isInv, hg.quad_k, zero_smul,
    symC_lift hg.isInv hg.screen_ok, add_zero]

-- begin internal

/-- Canon.6 slope formula in the adapted screen of the Trio. -/
lemma read_formula (xy : X 2) : readTT T.screen (T.dust xy) = T.weight xy • pattern xy := by
  obtain ⟨v, hv⟩ := hg.decomposition xy
  rw [hv, (readTT_linear ..).map_add, readTT_symJ hg.screen_ok, readTT_lift hg.screen_ok, zero_add]

variable {G : Glass} {z : Z4} (hz : G.Good z)
    (hm : T.g = tensor G.g z.1) (hc : T.k = G.cov z)

omit hg in
lemma pol_read (x : X 2) :
    T.pol x G z = G.flux z • readTT (G.axes z) (T.dust x) := by
  funext i
  change (G.topB z *ᵥ T.dust x) (BIndex.y i) = _
  rw [Glass.topB, Matrix.smul_mulVec, Glass.split_mulVec]
  rfl

include hz hm hc

lemma pol_dot (x y : X 2) :
    T.pol x G z ⬝ᵥ T.pol y G z =
    ((G.flux z * T.weight x) • pattern x) ⬝ᵥ ((G.flux z * T.weight y) • pattern y) := by
  rw [mul_smul, mul_smul, ← hg.read_formula, ← hg.read_formula, pol_read, pol_read]
  simp only [smul_dotProduct, dotProduct_smul]
  have gs : Screen (pack T.g) T.k (G.axes z) := by
    rw [hm, tensor, pack_unpack, hc]; exact hz.screen
  have p : PairNull (pack T.g.inv) T.k (G.partner z) := by
    rw [hm, tensor, ← invTen_unpack, pack_unpack, hc]; exact hz.pair
  apply congrArg (fun v : ℝ => G.flux z • (G.flux z • v))
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← deWitt_screen hg.isInv p gs (hg.lorenz x) (hg.lorenz y),
    ← deWitt_screen hg.isInv p hg.screen_ok (hg.lorenz x) (hg.lorenz y)]

omit hg hz hm hc in
lemma wedge_sq (x y : X 2) :
    wedge x y ^ 2 = (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y)^2 := by
  simp only [wedge, dotProduct, Fin.sum_univ_two]; ring

lemma pol_wedge (x y : X 2) (hs : x 1 = y 1) :
    wedge (T.pol x G z) (T.pol y G z) ^ 2 =
    ((G.flux z * T.weight x) * (G.flux z * T.weight y) *
      x 1 * (x 0 - y 0) * (1 - x 0 - y 0)) ^ 2 := by
  rw [wedge_sq, hg.pol_dot hz hm hc, hg.pol_dot hz hm hc, hg.pol_dot hz hm hc, ← wedge_sq]
  congr 1
  generalize G.flux z * T.weight x = a
  generalize G.flux z * T.weight y = b
  simp only [wedge, pattern, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, H, hs]
  ring

-- end internal

end Good
end Trio

/-! ## Dust column estimates -/

variable {K : Scale}

-- begin internal

namespace Trio.Flat

variable {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α] {x : ℋ E}

lemma unpack_ten {f : ℋ (E → Ten ℝ)} (hf : Flat K x f) :
    Flat K x (fun y => unpack (f y)) :=
  pi fun _ => pi fun _ => hf.apply _

lemma symMul_ten {f g : ℋ (E → X 4)} (hf : Flat K x f) (hg : Flat K x g) :
    Flat K x (fun y => symMul (f y) (g y)) := by
  refine pi (fun k => ?_)
  induction k using Sym2.inductionOn with
  | _ i j =>
    exact (const half).mul (((hf.apply i).mul (hg.apply j)).add ((hf.apply j).mul (hg.apply i)))

open DustCalc

variable [Fintype α] {U V c d e j : ℋ (E → ℝ)}

lemma alpha_flat (hU : Flat K x U) (hV : Flat K x V)
    (hc : Flat K x c) (hd : Flat K x d) (he : Flat K x e) (hj : Flat K x j)
    (le : K.Lo 0 (e x)) :
    Flat K x (fun y => alpha (U y) (V y) (c y) (d y) (e y) (j y)) :=
  hd.sq.add ((hU.div he le).mul ((hd.mul hc).sub
    ((hc.sq.mul (hV.add hj)).div ((const 2).mul he) (by dominance))))

lemma beta_flat (hU : Flat K x U)
    (hc : Flat K x c) (hd : Flat K x d) (he : Flat K x e) (le : K.Lo 0 (e x)) :
    Flat K x (fun y => beta (U y) (c y) (d y) (e y)) :=
  (((const 2).mul hd).mul hc).add ((hU.mul hc.sq).div he le)

lemma core_flat {n m a b : ℋ (E → X 4)} (hU : Flat K x U) (hV : Flat K x V)
    (hc : Flat K x c) (hd : Flat K x d) (he : Flat K x e) (hj : Flat K x j)
    (hn : Flat K x n) (hm : Flat K x m) (ha : Flat K x a) (hb : Flat K x b)
    (ld : K.Lo 0 (d x)) (le : K.Lo 0 (e x)) :
    Flat K x (fun y => core (U y) (V y) (c y) (d y) (e y) (j y) (n y) (m y) (a y) (b y)) := by
  have A := (alpha_flat hU hV hc hd he hj le).smul (hn.symMul_ten hn)
  have B := (alpha_flat hV hU hc he hd hj ld).smul (hm.symMul_ten hm)
  have M := (beta_flat hV hc he hd ld).smul (ha.symMul_ten hm)
  have N := (beta_flat hU hc hd he le).smul (hb.symMul_ten hn)
  have T := ((const (-2 : ℝ)).mul ((hd.mul he).sub (hc.mul hj))).smul (hn.symMul_ten hm)
  exact ((((A.add B).add M).add N).add T).sub (hc.sq.smul (ha.symMul_ten hb))

end Trio.Flat

-- end internal

namespace DustArgs.Regular

-- begin internal

open Trio (Flat)

lemma flat {v : ℋ DustArgs} (h : Regular K v) : Flat K v column := by
  have w := Flat.id h.bd
  have u := w.fst.unpack_ten
  have n := w.snd.fst
  have m := w.snd.snd.fst
  have a := w.snd.snd.snd.fst
  have b := w.snd.snd.snd.snd
  have U := u.bil a a
  have V := u.bil b b
  have H := Trio.Flat.core_flat U V (u.bil n m) (u.bil a m) (u.bil b n) (u.bil a b)
    n m a b h.d h.e
  have lo : K.Lo 0 (unpack v.u 0 0 * bil v.u v.a v.a * bil v.u v.b v.b) := by
    dominance only [h.u00, h.U, h.V]
  exact ((Flat.const (-1 : ℝ)).div ((((u.apply 0).apply 0).mul U).mul V) lo).smul H

-- end internal

public theorem asym {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
    {f : ℋ (E → DustArgs)} {x : ℋ E} {c : α → ℝ}
    (hg : Regular K (f x)) (hf : K.ASym c 0 f x) :
    K.ASym c 0 (fun y => (f y).column) x := /-impl-/
  hg.flat.asym (g := f) hf

public theorem bd_column {v : ℋ DustArgs} (hg : Regular K v) : K.Bd 0 v.column := /-impl-/
  hg.flat.val

/-- Stability of regularity and of the column. -/
public theorem close {v w : ℋ DustArgs} (hg : Regular K v)
    {d : ℝ} (hd : d < 0) (h : K.Bd d (w - v)) :
    Regular K w ∧ K.Bd d (w.column - v.column) := /-impl-/ by
  have hf : K.Fine 0 (w-v) := by dominance
  refine ⟨?_, hg.flat.close hd h⟩
  have I := Flat.id hg.bd
  have u := I.fst.unpack_ten
  have a := I.snd.snd.snd.fst
  have b := I.snd.snd.snd.snd
  exact ⟨by dominance only [hd, h, hg.bd],
    ((u.apply 0).apply 0).lo hg.u00 hf,
    (u.bil a a).lo hg.U hf, (u.bil b b).lo hg.V hf,
    (u.bil a I.snd.snd.fst).lo hg.d hf, (u.bil b I.snd.fst).lo hg.e hf⟩

end DustArgs.Regular

namespace Trio

-- begin internal

lemma Good.cross (T : Trio) (h : T.Good) (x : X 2) :
    T.dot (T.part x false) T.B = T.dot T.B T.k ∧
    T.dot (T.part x true) T.A = T.dot T.A T.k := by
  rw [h.swap (T.part x false), h.swap (T.part x true), ← total T x, add_r, add_r,
    show T.dot T.A (T.part x false) = 0 from h.ortho x false,
    show T.dot T.B (T.part x true) = 0 from h.ortho x true, zero_add, add_zero]
  exact ⟨rfl, rfl⟩

-- end internal

public theorem Regular.dustArgs {T : ℋ Trio} (hg : Regular K T) (h : K.Lo 0 (T.g.inv 0 0))
    {xy : ℋ (X 2)} (hx : Ev (Box xy)) :
    DustArgs.Regular K (T.dustArgs xy) := /-impl-/ by
  have hu := hg.magnitudes.1
  have hap := hg.bd_part (bd_xy K hx)
  have hc : K.Bd 0 (pack T.g.inv) := by
    apply Scale.Bd.pi
    intro k
    induction k using Sym2.inductionOn with
    | _ i j =>
      change K.Bd 0 (unpack (pack T.g.inv) i j)
      have eq : Ev (unpack (pack T.g.inv) i j = T.g.inv i j) :=
        hg.good.mono fun h => by rw [h.unpack_u]
      dominance only [eq, (hu.coord i).coord j]
  have hb := hg.bd.snd
  refine ⟨hc.prodMk (hb.fst.prodMk (hb.snd.fst.prodMk ((hap _).prodMk (hap _)))), ?_, ?_, ?_, ?_, ?_⟩
  · exact h.congr (hg.good.mono fun q => by rw [← q.unpack_u]; rfl)
  · exact (hg.mag_part hx false).lo.congr (hg.good.mono fun q => (q.bil_dot ..).symm)
  · exact (hg.mag_part hx true).lo.congr (hg.good.mono fun q => (q.bil_dot ..).symm)
  · exact hg.Bk.congr (hg.good.mono fun q => ((q.bil_dot ..).trans (q.cross _ xy).1).symm)
  · exact hg.Ak.congr (hg.good.mono fun q => ((q.bil_dot ..).trans (q.cross _ xy).2).symm)

namespace Fits

variable {T : ℋ Trio} {G : ℋ Glass} {z : ℋ Z4} (hg : Fits K T G z)
include hg

-- begin internal

lemma inv_mag : K.Mag 0 (T.g.inv 0 0) := by
  obtain ⟨s, hs, hg'⟩ := hg.valid
  let g : Mat 4 := unpack s.1.1
  have gm : Temporal g := hg'.metric
  have h1 : Cv T.g g := by
    have u := (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hs
    have v : Cv (tensor G.g z.1) g :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        tendsto_pi_nhds.mp u s(i, j)
    exact v.congr' (hg.metric.mono fun q => q.symm)
  have h2 : Cv T.g.inv g.inv :=
    (Mat.continuousAt_inv gm.lorentz.det).tendsto.comp h1
  have h3 : Cv (T.g.inv 0 0) (g.inv 0 0) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h2 0) 0
  have ng : g.inv 0 0 < 0 := by
    rw [← Mat.bil_axis_axis g.inv 0 0]; exact gm.neg
  exact .of_tendsto h3 ng.ne

lemma weight_mag {x : ℋ (X 2)} (hx : Ev (Box x)) : K.Mag 0 (T.weight x) := by
  have boost : K.Mag 0 T.boost := by
    unfold Trio.boost
    dominance only [hg.mag_factor false, hg.mag_factor true]
  have pref : K.Mag 0 (T.pref x) := by
    unfold Trio.pref
    dominance! only [boost, mag_Q K hx false, mag_Q K hx true, hg.inv_mag]
  unfold weight
  dominance! only [pref, hg.mag_C, mag_coord K hx 1]

lemma flux_mag : K.Mag 0 (G.flux z) := by
  simpa using hg.valid.flux_mag hg.time hg.freq

-- end internal

public theorem dustArgs {xy : ℋ (X 2)} (hx : Ev (Box xy)) :
    DustArgs.Regular K (T.dustArgs xy) := /-impl-/
  hg.toRegular.dustArgs hg.inv_mag.lo hx

/-- Unit polarization. -/
public theorem mag_pol {xy : ℋ (X 2)} (hx : Ev (Box xy)) :
    K.Mag 0 (T.pol xy G z) := /-impl-/ by
  have hpat : K.Mag 0 (pattern xy) := by
    constructor
    · apply Scale.Bd.pi
      intro i; fin_cases i
      · exact (mag_coord K hx 1).bd
      · change K.Bd 0 (xy 0 ^ 2 - xy 0 + xy 1 ^ 2)
        dominance only [mag_coord K hx 1, mag_coord K hx 0]
    · exact (mag_coord K hx 1).lo.mono_left (Ev.all (norm_le_pi_norm (pattern xy) 0))
  have hp : K.Mag 0 ((G.flux z * T.weight xy) • pattern xy) := by
    dominance only [hg.flux_mag, hg.weight_mag hx, hpat]
  have e : Ev (len (T.pol xy G z) ^ 2 = len ((G.flux z * T.weight xy) • pattern xy) ^ 2) := by
    filter_upwards [hg.good, hg.valid.good_ev hg.time, hg.metric, hg.cov] with _ hg' hz hm hc
    rw [len_sq_dot, len_sq_dot, hg'.pol_dot hz hm hc]
  apply Scale.Mag.of_len
  dominance only [e, hp.len]

/-- Independent polarizations by varying the split along a horizontal line. -/
public theorem mag_wedge_pol {x y : ℋ (X 2)} (hx : Ev (Box x)) (hy : Ev (Box y))
    (hs : Ev (x 1 = y 1)) (hl : K.Lo 0 (x 0 - y 0)) :
    K.Mag 0 (wedge (T.pol x G z) (T.pol y G z)) := /-impl-/ by
  have t : K.Mag 0 (1-x 0-y 0) := by
    apply mag_Icc K (a := 0.95) (b := 1) (by norm_num)
    filter_upwards [hx, hy] with _ hx hy
    constructor <;> linarith only [(hx 0).1, (hx 0).2, (hy 0).1, (hy 0).2]
  have eq := (((hg.good.and (hg.valid.good_ev hg.time)).and (hg.metric.and hg.cov)).and hs).mono
    (fun ⟨⟨⟨hg', hz⟩, hm, hc⟩, hs⟩ => hg'.pol_wedge hz hm hc x y hs)
  dominance only [eq, hg.flux_mag, hg.weight_mag hx, hg.weight_mag hy, mag_coord K hx 1, t,
    mag_coord K hx 0, mag_coord K hy 0, hl]

-- begin internal

lemma pol_close {x y : ℋ (X 2)} (hx : Ev (Box x))
    {d : ℝ} (hd : d < 0) (hy : K.Bd d (y - x)) :
    K.Bd d (T.pol y G z - T.pol x G z) := by
  have parts (i) : K.Bd d (T.part y i - T.part x i) :=
    hg.part_close_both (bd_xy K hx) i hd (by simp only [sub_self]; dominance) hy
  have args : K.Bd d (T.dustArgs y - T.dustArgs x) := by
    simp only [Trio.dustArgs, Prod.mk_sub_mk, sub_self]
    refine Scale.Bd.prodMk ?_ (.prodMk ?_ (.prodMk ?_ ((parts false).prodMk (parts true))))
    all_goals dominance
  have dust : K.Bd d (T.dust y - T.dust x) := ((hg.dustArgs hx).close hd args).2
  have top : K.Bd 0 (fun i j => G.topB z i j) := by
    have b := hg.valid.bd hg.time hg.freq Glass.topB_ofPoint
    rw [mul_zero] at b
    exact b
  simp only [pol, ← Matrix.mulVec_sub]
  apply Scale.Bd.pi
  intro i
  have b := (top.coord (BIndex.y i)).dot dust
  rw [zero_add] at b
  exact b

-- end internal

end Fits

/-! ## Selecting mutually independent lines

Greedily choose in the smaller concentric balls, avoiding up to two
previous lines modulo positive-power closeness. Then seek balls on which
independence persists. A common radius can serve both for these balls and
as a lower bound on determinants. Maximizing this radius (up to a factor)
gives an internal choice with no power loss, because every power-small
radius works.
-/

-- begin internal

section

lemma bd_wedge {x y : ℋ (X 2)} {a b : ℝ}
    (hx : K.Bd a x) (hy : K.Bd b y) :
    K.Bd (a+b) (wedge x y) := by
  unfold wedge
  exact ((hx.coord 0).mul (hy.coord 1)).sub ((hx.coord 1).mul (hy.coord 0))

lemma flip {x y : ℋ (X 2)} (h : K.Lo 0 (wedge x y)) : K.Lo 0 (wedge y x) := by
  have e : Ev (wedge y x = -wedge x y) := Ev.all (by intro; unfold wedge; ring)
  dominance only [h, e]

/-- Two distinct lines can't both have power-small wedge with the same line. -/
lemma avoid {x y v : ℋ (X 2)}
    (hx : K.Bd 0 x) (hy : K.Bd 0 y) (hv : K.Lo 0 v) (h : K.Lo 0 (wedge x y)) :
    K.Lo 0 (wedge v x) ∨ K.Lo 0 (wedge v y) := by
  have e : Ev (wedge x y • v = wedge v y • x - wedge v x • y) :=
    Ev.all (by
      intro
      funext i
      simp only [wedge, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rcases show i = 0 ∨ i = 1 from (by fin_cases i <;> simp) with rfl | rfl <;> ring)
  by_contra! hh
  dominance only [hx, hy, hv, h, e, hh.1, hh.2]

lemma avoid_two (P Q : ℝ → Prop)
    (h : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → a < b → (P a ∨ P b) ∧ (Q a ∨ Q b)) :
    ∃ a : ℝ, |a| ≤ 1 ∧ P a ∧ Q a := by
  -- Pick two P-points (one in each half), then use Q between those.
  have pair (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : a < b) :
      ∃ x, a ≤ x ∧ x ≤ b ∧ |x| ≤ 1 ∧ P x := by
    rcases (h a b ha hb hab).1 with h | h
    · exact ⟨a, le_rfl, hab.le, ha, h⟩
    · exact ⟨b, hab.le, le_rfl, hb, h⟩
  obtain ⟨a, _, ha, ba, pa⟩ := pair (-1) (-1/2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b, hb, _, bb, pb⟩ := pair 0 1 (by norm_num) (by norm_num) (by norm_num)
  rcases (h a b ba bb (lt_of_le_of_lt ha (lt_of_lt_of_le (by norm_num) hb))).2 with qa | qb
  · exact ⟨a, ba, pa, qa⟩
  · exact ⟨b, bb, pb, qb⟩

variable {G : ℋ Glass} {z : ℋ Z4}

def Centered (p : ℋ Tile) (x : ℋ (X 2)) :=
  Ev (dist x p.1 ≤ p.2 / 2)

lemma mid {p : ℋ Tile} (hp : Tile.Wide K p) : Centered p p.1 :=
  hp.pos.mono fun h => by rw [dist_self]; positivity

lemma Centered.box {p : ℋ Tile} {x : ℋ (X 2)} (hx : Centered p x)
    (hp : Tile.Wide K p) : Ev (Box x) := by
  unfold Centered at hx
  filter_upwards [hx, hp.box, hp.pos] with _ hx hb hp
  exact hb (Metric.mem_closedBall.mpr (hx.trans (half_le_self hp.le)))

/-- Avoid two given directions from the center half of the box. -/
lemma choose_one {T : ℋ Trio} {p : ℋ Tile}
    (h : Fits K T G z) (hp : Tile.Wide K p) {u v : ℋ (X 2)}
    (hu : K.Lo 0 u) (hv : K.Lo 0 v) :
    ∃ x : ℋ (X 2), Centered p x ∧
      K.Lo 0 (wedge u (T.pol x G z)) ∧ K.Lo 0 (wedge v (T.pol x G z)) := by
  let x (a : ℝ) : ℋ (X 2) := p.1 + Pi.single 0 (a*(p.2/2))
  have c {a : ℝ} (ha : |a| ≤ 1) : Centered p (x a) :=
    hp.pos.mono fun h => by
      rw [dist_eq_norm]
      dsimp only [x]
      rw [add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, abs_mul,
        abs_of_pos (half_pos h)]
      exact mul_le_of_le_one_left (by positivity) ha
  let P (w : ℋ (X 2)) (a : ℝ) := K.Lo 0 (wedge w (T.pol (x a) G z))
  obtain ⟨a, ha, pu, pv⟩ := avoid_two (P u) (P v) (by
    intro a b ha hb hab
    have A := (c ha).box hp
    have B := (c hb).box hp
    have m := h.mag_wedge_pol A B
      (Ev.all (by intro; simp [x])) (by
        simp only [x, Pi.add_apply, Pi.single_eq_same, add_sub_add_left_eq_sub, ← sub_mul]
        have hh := sub_pos.mpr hab
        rw [← neg_sub]
        dominance only [hh, hp.mag])
    exact ⟨avoid (h.mag_pol A).bd (h.mag_pol B).bd hu m.lo,
      avoid (h.mag_pol A).bd (h.mag_pol B).bd hv m.lo⟩)
  exact ⟨_, c ha, pu, pv⟩

variable {T : ℋ (Fin 3 → Trio)} {p : ℋ (Fin 3 → Tile)}

lemma three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

lemma centers (h : ∀ i, Fits K (T i) G z) (hp : ∀ i, Tile.Wide K (p i)) :
    ∃ c : ℋ (Fin 3 → X 2), (∀ i, Centered (p i) (c i)) ∧
      ∀ i j, i ≠ j → K.Lo 0 (wedge ((T i).pol (c i) G z) ((T j).pol (c j) G z)) := by
  have cx := mid (hp 0)
  have hx := (h 0).mag_pol (cx.box (hp 0))
  obtain ⟨y, cy, hxy, _⟩ := choose_one (h 1) (hp 1) hx.lo hx.lo
  obtain ⟨w, cw, hxw, hyw⟩ := choose_one (h 2) (hp 2) hx.lo
    ((h 1).mag_pol (cy.box (hp 1))).lo
  refine ⟨![(p 0).1, y, w], fun i => ?_, fun i j hij => ?_⟩
  · rcases three_cases i with rfl | rfl | rfl
    · exact cx
    · exact cy
    · exact cw
  · rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
      try exact (hij rfl).elim
    · exact hxy
    · exact hxw
    · exact flip hxy
    · exact hyw
    · exact flip hxw
    · exact flip hyw

/-- Single radius witnessing robust independence. -/
structure Certificate (T : Fin 3 → Trio) (G : Glass) (z : Z4) (p : Fin 3 → Tile)
    (r : ℝ) (c : Fin 3 → X 2) : Prop where
  pos : 0 < r
  le : r ≤ 1
  sub (i) : Metric.closedBall (c i) r ⊆ (p i).ball
  sep (i j) (hne : i ≠ j) (x y : X 2) :
    x ∈ Metric.closedBall (c i) r → y ∈ Metric.closedBall (c j) r →
    r ≤ ‖wedge ((T i).pol x G z) ((T j).pol y G z)‖

lemma wedge_close {x y x' y' : ℋ (X 2)}
    (hx : K.Bd 0 x) (hy : K.Bd 0 y) (h : K.Lo 0 (wedge x y))
    {d : ℝ} (hd : d < 0) (hx' : K.Bd d (x'-x)) (hy' : K.Bd d (y'-y)) :
    K.Lo 0 (wedge x' y') := by
  have e : Ev (wedge x' y' - wedge x y = wedge (x'-x) y' + wedge x (y'-y)) :=
    Ev.all (by intro; simp only [wedge, Pi.sub_apply]; ring)
  have b : K.Bd 0 y' := by dominance
  dominance only [hd, h, e, bd_wedge hx' b, bd_wedge hx hy']

lemma all_three {P : ℋ (Fin 3 → Prop)} (h : ∀ i, Ev (P i)) : Ev (∀ i, P i) :=
  Filter.eventually_all.mpr h

lemma cert_ev (h : ∀ i, Fits K (T i) G z) (hp : ∀ i, Tile.Wide K (p i))
    {d : ℝ} (hd : d < 0) :
    Ev (∃ c, Certificate T G z p (K.val ^ d) c) := by
  obtain ⟨c, hc, hw⟩ := centers h hp
  let r : ℋ ℝ := K.val ^ d
  have rmag : K.Mag d r := by unfold r; dominance
  have rp : Ev (0 < r) := Ev.all (Real.rpow_pos_of_pos K.pos _)
  have sub : Ev (∀ i, Metric.closedBall (c i) r ⊆ (p i).ball) := by
    refine all_three (fun i => ?_)
    have small : Ev (r ≤ (p i).2 / 2) := by
      dominance only [hd, rmag, (hp i).mag, (hp i).pos]
    filter_upwards [small, hc i] with _ small hc
    apply Metric.closedBall_subset_closedBall'
    linarith only [small, hc]
  have close (i : Fin 3) {x : ℋ (X 2)} (hx : Ev (x ∈ Metric.closedBall (c i) r)) :
      K.Bd d ((T i).pol x G z - (T i).pol (c i) G z) := by
    apply (h i).pol_close ((hc i).box (hp i)) hd
    simp only [Metric.mem_closedBall, dist_eq_norm] at hx
    dominance only [hx, rmag]
  have sep : Ev (∀ i j, i ≠ j → ∀ x y, x ∈ Metric.closedBall (c i) r →
      y ∈ Metric.closedBall (c j) r →
      r ≤ ‖wedge ((T i).pol x G z) ((T j).pol y G z)‖) := by
    refine all_three (fun i => all_three (fun j => Ev.imp_iff.mpr (fun hij => ?_)))
    rw [Ev.forall_iff]; intro x
    rw [Ev.forall_iff]; intro y
    rw [Ev.imp_iff]; intro hx
    rw [Ev.imp_iff]; intro hy
    have b (k) := ((h k).mag_pol ((hc k).box (hp k))).bd
    -- Now the wedge is at least unit size, so in particular bigger than the radius.
    exact wedge_close (b i) (b j) (hw i j (Ev.const_iff.mp hij)) hd (close i hx) (close j hy) d hd
  have le : Ev (r ≤ 1) := by dominance only [rmag, hd]
  filter_upwards [rp, le, sub, sep] with _ a b u v
  exact ⟨c, a, b, u, v⟩

def Winner (T : Fin 3 → Trio) (G : Glass) (z : Z4) (p : Fin 3 → Tile)
    (w : ℝ × (Fin 3 → X 2)) : Prop :=
  Certificate T G z p w.1 w.2 ∧ ∀ r c, Certificate T G z p r c → r ≤ 2 * w.1

def pick (T : Fin 3 → Trio) (G : Glass) (z : Z4) (p : Fin 3 → Tile) : ℝ × (Fin 3 → X 2) :=
  Classical.epsilon (Winner T G z p)

lemma pick_ok {T : Fin 3 → Trio} {G : Glass} {z : Z4} {p : Fin 3 → Tile}
    {r : ℝ} (h : ∃ c, Certificate T G z p r c) : Winner T G z p (pick T G z p) := by
  let S := {r | ∃ c, Certificate T G z p r c}
  have B : BddAbove S := ⟨1, fun r hr => hr.choose_spec.le⟩
  have pos : 0 < sSup S := lt_of_lt_of_le h.choose_spec.pos (le_csSup B h)
  obtain ⟨t, ⟨c, hc⟩, ht⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_, h⟩) (half_lt_self pos)
  apply Classical.epsilon_spec
  exact ⟨(t, c), hc, fun r c h => (le_csSup B ⟨c, h⟩).trans (show _ ≤ 2*t by linarith only [ht])⟩

end

-- end internal

/-- Choose smaller balls with pairwise independent polarizations. -/
public def select (T : Fin 3 → Trio) (G : Glass) (z : Z4) (p : Fin 3 → Tile) : Fin 3 → Tile := /-impl-/
  let w := pick T G z p
  fun i => (w.2 i, w.1)

public theorem chosen_select {T : ℋ (Fin 3 → Trio)} {G : ℋ Glass} {z : ℋ Z4}
    {p : ℋ (Fin 3 → Tile)} (hg : ∀ i, Fits K (T i) G z) (hp : ∀ i, Tile.Wide K (p i)) :
    Chosen K T G z p (select T G z p) := /-impl-/ by
  let w : ℋ (ℝ × (Fin 3 → X 2)) := pick T G z p
  have hw : Ev (Winner T G z p w) :=
    (cert_ev hg hp (show (-1 : ℝ) < 0 by norm_num)).mono fun q => pick_ok q
  -- Radius is therefore a unit.
  have pos := hw.mono fun q => q.1.pos
  have hi := hw.mono fun q => q.1.le
  have lo : K.Lo 0 (2 * w.1) := by
    intro d hd
    filter_upwards [cert_ev hg hp hd, hw] with _ hg hw
    exact (hw.2 _ _ hg.choose_spec).trans (le_abs_self _)
  have mag : K.Mag 0 w.1 := by dominance only [pos, hi, lo]
  let q : ℋ (Fin 3 → Tile) := select T G z p
  have sub (i) : Ev ((q i).ball ⊆ (p i).ball) := hw.mono fun e => e.1.sub i
  have wide (i) : Tile.Wide K (q i) :=
    ⟨pos, mag, ((sub i).and (hp i).box).mono fun ⟨a, b⟩ => a.trans b⟩
  have bd (i) {x : ℋ (X 2)} (hx : Ev (x ∈ (q i).ball)) :
      K.Bd 0 ((T i).pol x G z) :=
    ((hg i).mag_pol (((wide i).box.and hx).mono fun ⟨a, b⟩ => a b)).bd
  refine ⟨wide, sub, Ev.all (by intros; rfl), ?_⟩
  intro i j hij x y hx hy
  constructor
  · simpa only [add_zero] using bd_wedge (bd i hx) (bd j hy)
  · have ge : Ev (w.1 ≤ ‖wedge ((T i).pol x G z) ((T j).pol y G z)‖) := by
      filter_upwards [hw, hx, hy] with _ e a b
      exact e.1.sep i j hij _ _ a b
    dominance only [pos, mag, ge]

end Trio

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
