module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pins
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra

/-!
# Sideband emission to the full oscillator

Reflecting proof, stability transfer (ADS hstable). Basic transforms and their
algebra, in particular the Bessel identity. We work with signed sideband number,
so summation has a redundancy by 2. The synthesis map on each block is `emitWall`
and its adjoint is `hear`; the algebra is real-linear.

Then construct the global metric and establish the splice. Main result
`Bank.good`; see below, Sideband comparison of energy growth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Transfer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Use a common battery of base calculus and packet theories on internal lemmas

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZRead KArith
open WGeo Pack Mem Fan Fan.FanTheory ZoomCalc
open scoped ComplexConjugate Matrix

/-! ## Block index -/

section
open Pins

variable [Request] [Design] [Block] [IntegrationTheory]

abbrev blocks : Pins := (interval cut_int.neg cut_int).tint Bool

abbrev Index := blocks.Pin

namespace Index

def k (i : Index) : K := num (plain i)
abbrev b (i : Index) : Bool := color i

theorem good (i : Index) : GoodK i.k :=
  ⟨(num_spec _).1, abs_le.mpr (num_spec _).2⟩

theorem lifts_k : Lifts k := by
  unfold k; zread

theorem ext {i j : Index} (h : i.k = j.k) (h' : i.b = j.b) : i = j :=
  (paint_plain i).symm.trans ((paint_eq_paint.mpr ⟨h', num_injective h⟩).trans (paint_plain j))

def mk {k₀ : K} (h : GoodK k₀) (b : Bool) : Index :=
  paint b (point _ _ (mem_gridBoxZ_set_k.mpr ⟨h.1, abs_le.mp h.2⟩))

theorem k_mk {k₀ : K} (h : GoodK k₀) (b₀ : Bool) : (mk h b₀).k = k₀ := by
  rw [mk,k,plain_paint,num_point]

theorem b_mk {k₀ : K} (h : GoodK k₀) (b₀ : Bool) : (mk h b₀).b = b₀ :=
  color_paint ..

def opp (i : Index) : Index := mk i.good.neg i.b

theorem k_opp (i : Index) : i.opp.k = -i.k := k_mk ..
theorem b_opp (i : Index) : i.opp.b = i.b := b_mk ..

theorem opp_opp (i : Index) : i.opp.opp = i :=
  ext (by rw [k_opp,k_opp,neg_neg]) (by rw [b_opp,b_opp])

end Index

/-- Block carrying expanding coordinates. -/
def ex : Index := .mk .zero false

theorem k_ex : ex.k = 0 := Index.k_mk ..
theorem b_ex : ex.b = false := Index.b_mk ..
theorem opp_ex : ex.opp = ex :=
  Index.ext (by rw [Index.k_opp,k_ex,neg_zero]) ex.b_opp

variable [GenericTheory]

theorem price_mass : Price (-2) blocks.pinZ.mass := by
  change Price _ (integralZ _ (fun _ : Index => (1 : K)))
  rw [tint_integral (by zread), Fintype.sum_bool]
  rw [interval_integral (f := fun _ => (1 : K)) _ _ (by zread)]
  change Price _ ((gridBoxZ _ _).mass + (gridBoxZ _ _).mass)
  have e := le_antisymm Fan.cut.floor_le (cut_int.le_floor_iff.mpr le_rfl)
  rw [gridBoxZ_mass_k, neg_neg, e,
    max_eq_right (by karith [cut_pos])]
  zprice [cut_price]

end

/-! ## Inner product algebra -/

section
variable [Zoom]

theorem ipR_add (x y z) :
    ipR (x + y) z = ipR x z + ipR y z := by
  rw [ipR, kip2_add_left, KC.add_re]; rfl

theorem ipR_add' (x y z) :
    ipR x (y + z) = ipR x y + ipR x z := by
  rw [ipR, kip2_add_right, KC.add_re]; rfl

theorem ipR_sub (x y z) :
    ipR (x - y) z = ipR x z - ipR y z := by
  rw [ipR, kip2_sub_left, KC.sub_re]; rfl

theorem ipR_sub' (x y z) :
    ipR x (y - z) = ipR x y - ipR x z := by
  rw [ipR, kip2_sub_right, KC.sub_re]; rfl

theorem ipR_comm (x y) : ipR x y = ipR y x := by
  rw [ipR, ← kip2_conj_symm, KC.conj_re]; rfl

theorem ipR_smul (a : K) (x y) : ipR (a • x) y = a * ipR x y := by
  rw [ipR, kip2_real_left, KC.smul_re]; rfl

theorem ipR_smul' (a : K) (x y) : ipR x (a • y) = a * ipR x y := by
  rw [ipR_comm, ipR_smul, ipR_comm]

theorem ipR_I (x y) : ipR (KC.I • x) y = -ipR x (KC.I • y) := by
  rw [ipR, kip2_smul_left, KC.conj_I, neg_mul, KC.neg_re, ← kip2_smul_right]; rfl

theorem ipR_II (x y) : ipR (KC.I • x) (KC.I • y) = ipR x y := by
  rw [ipR, kip2_smul_left, kip2_smul_right, ← mul_assoc, KC.conj_I, neg_mul, KC.I_mul_I,
    neg_neg, one_mul]; rfl

variable [IntegrationTheory] [KIPTheory] {x y : WallOsc}

theorem ipR_self (hx : Pos x) : ipR x x = knorm2 x ^ 2 := by
  rw [ipR, hx.1.integrableZ.kip2_self, KC.ofK_re]

theorem ipR_cs (hx : Pos x) (hy : Pos y) : |ipR x y| ≤ knorm2 x * knorm2 y :=
  (KC.abs_re_le_abs _).trans (hx.1.integrableZ.kip2_abs_le hy.1.integrableZ)

theorem ipR_ext (hx : Pos x) (hy : Pos y)
    (h : ∀ z, Pos z → ipR z x = ipR z y) : x = y := by
  apply sub_eq_zero.mp
  rw [← (hx.sub hy).1.integrableZ.knorm2_eq_zero, ← sq_eq_zero_iff, ← ipR_self (hx.sub hy),
    ipR_sub', h _ (hx.sub hy), sub_self]

end

section
open scoped Ultra.Auction
open Pins
variable [Zoom] {p : Pins}

@[price_def] def dot (v w : p.V) := (v.ip w).re

theorem dot_comm (v w : p.V) : dot v w = dot w v := v.ip_re w

theorem dot_add (x y z : p.V) :
    dot (x + y) z = dot x z + dot y z := by
  rw [dot, Pins.V.add_ip, KC.add_re]; rfl

theorem dot_add' (x y z : p.V) :
    dot x (y + z) = dot x y + dot x z := by
  rw [dot, Pins.V.ip_add, KC.add_re]; rfl

theorem dot_sub (x y z : p.V) :
    dot (x - y) z = dot x z - dot y z := by
  rw [dot, Pins.V.sub_ip, KC.sub_re]; rfl

theorem dot_sub' (x y z : p.V) :
    dot x (y - z) = dot x y - dot x z := by
  rw [dot, Pins.V.ip_sub, KC.sub_re]; rfl

theorem dot_smul (a : K) (v w : p.V) : dot (a • v) w = a * dot v w := by
  rw [dot, V.ksmul_ip, ← KC.smul_def, KC.smul_re]; rfl

theorem dot_smul' (a : K) (v w : p.V) : dot v (a • w) = a * dot v w := by
  rw [dot_comm, dot_smul, dot_comm]

variable [GenericTheory]

theorem dot_cs (v w : p.V) : |dot v w| ≤ v.size * w.size :=
  (KC.abs_re_le_abs _).trans (v.cs w)

theorem dot_self (v : p.V) : dot v v = v.size ^ 2 := v.sq_size.symm

theorem dot_ext {v w : p.V} (h : ∀ u, dot u v = dot u w) : v = w := by
  rw [← sub_eq_zero, ← V.size_eq_zero, ← sq_eq_zero_iff, ← dot_self, dot_sub', h, sub_self]

theorem lifts_dot : Lifts (fun u : p.V × p.V => dot u.1 u.2) := by
  unfold dot; zread

end

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through] [FanTheory]
  [IntegrationTheory] [GenericTheory] [KIPTheory] [InstallTheory]

/-! ## Block algebra -/

/-- Complex structure on doubled coordinates. -/
def ii (v : pins.V) : pins.V := KC.I • Fan.J v

theorem proto_good : (Fan.band 0 0 0 false).Good :=
  FanTheory.good (by zprice []) (by zprice []) .zero _

theorem herm_J : Herm Fan.J := proto_good.J
theorem JJ (v : pins.V) : Fan.J (Fan.J v) = v := proto_good.JJ v

theorem ii_sq (v) : ii (ii v) = -v := by
  rw [ii,ii, herm_J.map_smul, JJ, smul_smul, KC.I_mul_I, neg_one_smul]

theorem dot_ii (v w) : dot (ii v) w = -dot v (ii w) := by
  rw [dot, ii, Pins.V.smul_ip, KC.conj_I, neg_mul, KC.neg_re, herm_J.ip,
    ← Pins.V.ip_smul]; rfl

theorem price_ii {q} {v} (hv : Price q v) : Price q (ii v) := by
  have h : Price q (Fan.J v) := proto_good.J_price hv
  unfold ii; zprice [h]

theorem dot_sharp (v w) : dot (sharp v) w = dot v (sharp w) := by
  conv => lhs; arg 2; rw [← sharp_sharp w]
  rw [dot, ip_sharp, KC.conj_re]; rfl

/-! ## Emission and reception -/

abbrev Colors := Side → KC

def Pure (θ : Colors) := ∀ i, (θ i).abs = 1

theorem join_band (θ) (j : Index) (v) : RadBand 20 (Fan.join θ j.k j.b v) :=
  .sum fun _ _ => ((emit_band j.good _ _ _).add (echo_band j.good _ _ _)).smul _

def hue (j : Index) : K := shade j.b * (KC.phase (K.pi * j.k)).re

theorem hue_ex : hue ex = -1 := by
  rw [hue, b_ex, k_ex, mul_zero, KC.phase_zero, KC.one_re, mul_one]; rfl

theorem phase_sign (j : Index) : KC.phase (K.pi * j.k) = 1 ∨ KC.phase (K.pi * j.k) = -1 := by
  rw [← mul_self_eq_one_iff, ← KC.phase_add,
    show K.pi * j.k + K.pi * j.k = 0 + 2 * K.pi * j.k by karith,
    PeriodicAngle.phase 0 j.good.1, KC.phase_zero]

theorem hue_mul (j) : hue j * hue j = 1 := by
  unfold hue
  rw [mul_mul_mul_comm]
  have h : shade j.b * shade j.b = 1 := by unfold shade; split <;> simp
  rw [h, one_mul]
  rcases phase_sign j with h|h <;> simp [h]

def mirrorLin : Rad →ₗ[KC] Rad := ⟨⟨rflip, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem flip_join (θ) (j : Index) (v) :
    rflip (Fan.join θ j.k j.b v) = hue j • Fan.join θ j.k j.b v := by
  change mirrorLin (Fan.join θ j.k j.b v) = _
  rw [Fan.join, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (hue j), map_smul]
  congr 1
  rw [map_add]
  change rflip (emit _ _ _ _) + rflip (echo _ _ _ _) = _
  rw [rflip_emit j.good, echo, rflip_emit j.good.neg,
    mul_neg, KC.phase_neg, hue, mul_smul]
  rcases phase_sign j with h|h <;> simp [h, smul_add]

/-- A narrow primary cell. -/
structure Focus where
  u : K
  U : ℝ
  narrow : Narrow (10^6 * 20) U u
  budget : 20 + |U|/2 ≤ c 170

namespace Focus

variable (f : Focus)

def emitWall (θ : Colors) (j : Index) (v : pins.V) : WallOsc :=
  inst 0 f.u (Fan.join θ j.k j.b v)

def hear (θ : Colors) (j : Index) (x : WallOsc) : pins.V :=
  let g i := conj (θ i) • instAdj 0 f.u x
  recv j.k j.b g g

theorem put : Install 0 f.u := install 0 f.narrow.pos

theorem pos_emit (θ j v) : Pos (f.emitWall θ j v) :=
  f.put.pos (join_band θ j v).ess

theorem band_inst {x} (hx : RadBand 20 x) : Band (c 170) (inst 0 f.u x) :=
  (f.put.band (by norm_num) f.narrow.exactPrice hx.band).mono f.budget f.budget

theorem band_emit (θ j v) : Band (c 170) (f.emitWall θ j v) :=
  f.band_inst (join_band θ j v)

variable {x y : WallOsc}

section
variable (θ : Colors) (j : Index)

theorem inv_emit (v) : winvert (f.emitWall θ j v) = hue j • f.emitWall θ j v := by
  rw [emitWall, ← f.put.inst_rflip (join_band _ _ _).ess, flip_join,
    f.put.lin.smulK (join_band _ _ _).ess.1]

theorem emit_opp (v) : f.emitWall θ j.opp v = f.emitWall θ j (sharp v) := by
  rw [emitWall, emitWall, j.k_opp, j.b_opp, join_sharp]

theorem emit_ii (v) : f.emitWall θ j (ii v) = KC.I • f.emitWall θ j v := by
  rw [emitWall, ii, join_I_J j.good, f.put.lin.smul (join_band _ _ _).ess.1]; rfl

theorem adj (v) (hx : Pos x) : dot v (f.hear θ j x) = ipR (f.emitWall θ j v) x := by
  have h (i) : SoftZ (conj (θ i) • instAdj 0 f.u x) := ((f.put.adj_ess hx).smul _).1
  rw [dot, hear, ip_recv j.good _ _ h h,
    ipR_comm, ipR, emitWall, f.put.adj (join_band _ _ _).ess.1 hx.1,
    ← kip2_conj_symm, KC.conj_re, Fan.join, kip2_sum_left, KC.re_sum, KC.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kip2_smul_left, kip2_add_left, mul_add, kip2_smul_right, kip2_smul_right,
    KC.add_re, KC.conj_re, KC.add_re]

theorem hear_add (hx : Pos x) (hy : Pos y) :
    f.hear θ j (x + y) = f.hear θ j x + f.hear θ j y :=
  dot_ext fun v => by
    rw [dot_add', f.adj _ _ _ (hx.add hy), f.adj _ _ _ hx, f.adj _ _ _ hy, ipR_add']

theorem hear_sub (hx : Pos x) (hy : Pos y) :
    f.hear θ j (x - y) = f.hear θ j x - f.hear θ j y :=
  dot_ext fun v => by
    rw [dot_sub', f.adj _ _ _ (hx.sub hy), f.adj _ _ _ hx, f.adj _ _ _ hy, ipR_sub']

theorem hear_smul (hx : Pos x) (a : K) : f.hear θ j (a • x) = a • f.hear θ j x :=
  dot_ext fun v => by
    rw [dot_smul', f.adj _ _ _ (hx.smulK _), f.adj _ _ _ hx, ipR_smul']

theorem hear_opp (hx : Pos x) : f.hear θ j.opp x = sharp (f.hear θ j x) :=
  dot_ext fun v => by
    rw [← dot_sharp, f.adj _ _ _ hx, f.adj _ _ _ hx, f.emit_opp]

theorem hear_inv (hx : Pos x) : f.hear θ j (winvert x) = hue j • f.hear θ j x :=
  dot_ext fun v => by
    rw [f.adj _ _ _ (osc_laws.inversion.pos hx), dot_smul', f.adj _ _ _ hx]
    have h := congrArg KC.re (osc_laws.inversion.kip (f.pos_emit θ j v).1 hx.1)
    change ipR (winvert (f.emitWall θ j v)) (winvert x) = ipR (f.emitWall θ j v) x at h
    rw [← h, f.inv_emit, ipR_smul, ← mul_assoc, hue_mul, one_mul]

theorem emit_hue_add (η : Colors) (v) :
    f.emitWall (θ + η) j v = f.emitWall θ j v + f.emitWall η j v := by
  have h : Fan.join (θ + η) j.k j.b v = Fan.join θ j.k j.b v + Fan.join η j.k j.b v := by
    simp only [Fan.join, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [emitWall, h, f.put.lin.add (join_band _ _ _).ess.1 (join_band _ _ _).ess.1]; rfl

theorem emit_hue_smul (a : K) (v) : f.emitWall (a • θ) j v = a • f.emitWall θ j v := by
  have h : Fan.join (a • θ) j.k j.b v = a • Fan.join θ j.k j.b v := by
    simp only [Fan.join, Pi.smul_apply, smul_assoc, Finset.smul_sum]
  rw [emitWall, h, f.put.lin.smulK (join_band _ _ _).ess.1]; rfl

theorem hear_hue_add (η : Colors) (hx : Pos x) :
    f.hear (θ + η) j x = f.hear θ j x + f.hear η j x :=
  dot_ext fun v => by
    rw [dot_add', f.adj _ _ _ hx, f.adj _ _ _ hx, f.adj _ _ _ hx, f.emit_hue_add, ipR_add]

theorem hear_hue_smul (a : K) (hx : Pos x) :
    f.hear (a • θ) j x = a • f.hear θ j x :=
  dot_ext fun v => by
    rw [dot_smul', f.adj _ _ _ hx, f.adj _ _ _ hx, f.emit_hue_smul, ipR_smul]

end

/-! ## Redundant isometry -/

open Pins (pinInd pinInd_self pinInd_zero)

variable {θ : Colors}

def half (θ : Colors) (j : Index) (v : pins.V) := ∑ i, θ i • emit j.k j.b v i

theorem split (θ : Colors) (j : Index) (v) :
    Fan.join θ j.k j.b v = half θ j v + half θ j.opp (sharp v) := by
  simp only [Fan.join, half, smul_add, Finset.sum_add_distrib, j.k_opp, j.b_opp, echo]

theorem kip_half_diag (ht : Pure θ) (j : Index) (v w) :
    kip2 (half θ j v) (half θ j w) = ∑ i, kip2 (emit j.k j.b v i) (emit j.k j.b w i) := by
  rw [half,half,kip2_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [kip2_sum_right, Finset.sum_eq_single_of_mem i hi]
  · rw [kip2_smul_left, kip2_smul_right, ← mul_assoc, mul_comm (conj _), KC.mul_conj,
      ← KC.sq_abs, ht, one_pow, KC.ofK_one, one_mul]
  · intro k _ h
    rw [kip2_smul_left, kip2_smul_right, kip2_ortho j.good j.good, mul_zero, mul_zero]
    simp [Ne.symm h]

theorem kip_half_off (θ : Colors) {j l : Index} (hne : j ≠ l) (v w) :
    kip2 (half θ j v) (half θ l w) = 0 := by
  rw [half,half,kip2_sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [kip2_sum_right]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [kip2_smul_left, kip2_smul_right, kip2_ortho j.good l.good, mul_zero, mul_zero]
  simp only [ne_eq, Prod.mk.injEq]
  exact fun h => hne (Index.ext h.1 h.2.1)

theorem pair_half (ht : Pure θ) (j l : Index) (v w) :
    (kip2 (half θ j v) (half θ l w)).re +
      (kip2 (half θ j.opp (sharp v)) (half θ l.opp (sharp w))).re =
      pinInd l j * dot v w := by
  by_cases e : l = j
  · subst l
    rw [kip_half_diag ht, kip_half_diag ht, pinInd_self, one_mul, dot,
      ip_eq j.good j.b, j.k_opp, j.b_opp]
    simp only [KC.re_sum, KC.add_re, KC.conj_re, echo, Finset.sum_add_distrib]
  · rw [kip_half_off θ (Ne.symm e), kip_half_off, pinInd_zero e, KC.zero_re, add_zero, zero_mul]
    intro h
    apply e; rw [← j.opp_opp, h, l.opp_opp]

theorem ip_emit (ht : Pure θ) (j l : Index) (v w) :
    ipR (f.emitWall θ j v) (f.emitWall θ l w) =
    pinInd l j * dot v w + pinInd l j.opp * dot (sharp v) w := by
  rw [ipR,emitWall,emitWall,
    kip2_inst (by norm_num) (join_band θ l w).band (join_band θ j v) f.narrow,
    split θ j, split θ l, ← pair_half ht, ← pair_half ht, j.opp_opp, sharp_sharp]
  rw [kip2_add_left, kip2_add_right, kip2_add_right, KC.add_re, KC.add_re, KC.add_re]
  abel

theorem size_sharp (v) : (sharp v).size = v.size := (respects 0 0 false).size v

theorem norm_emit (ht : Pure θ) (j : Index) (v) :
    knorm2 (f.emitWall θ j v) ≤ 2 * v.size := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) v.size_nonneg)
  rw [← ipR_self (f.pos_emit ..), f.ip_emit ht, pinInd_self, dot_self]
  have h : dot (sharp v) v ≤ v.size * v.size := by
    simpa only [size_sharp] using (le_abs_self _).trans (dot_cs (sharp v) v)
  rcases eq_or_ne j j.opp with he|he
  · rw [show pinInd j j.opp = 1 from by rw [← he, pinInd_self]]
    karith [h, sq_nonneg v.size]
  · rw [pinInd_zero he]; karith [sq_nonneg v.size]

theorem norm_hear (ht : Pure θ) (j : Index) (hx : Pos x) :
    (f.hear θ j x).size ≤ 2 * knorm2 x := by
  have h := (le_abs_self _).trans ((ipR_cs (f.pos_emit θ j (f.hear θ j x)) hx).trans
    (mul_le_mul_of_nonneg_right (f.norm_emit ht _ _) (knorm2_nonneg _)))
  rw [← f.adj _ _ _ hx, dot_self] at h
  by_contra! e
  have hh := (mul_nonneg (by norm_num) (knorm2_nonneg x)).trans_lt e
  karith [h, e * hh]

theorem price_emit (ht : Pure θ) (j : Index) {r v} (hv : Price r v) :
    Price r (knorm2 (f.emitWall θ j v)) :=
  Price.of_le (by zprice [hv]) (knorm2_nonneg _) (f.norm_emit ht j v)

theorem price_hear (ht : Pure θ) (j : Index) (hx : Pos x) {r} (hp : Price r (knorm2 x)) :
    Price r (f.hear θ j x) :=
  Pins.V.price_size_iff.mp (Price.of_le (by zprice [hp]) (Pins.V.size_nonneg _)
    (f.norm_hear ht j hx))

/-! ## Liftability -/

variable {α R : Type} [Reps α R]

/-- Select by parity in a liftable family. -/
theorem select {B S : Type} [Reps B S] {g : α → Bool → B} {j : α → Index}
    (hg : ∀ b, Lifts (fun a => g a b)) (hj : Lifts j) :
    Lifts (fun a => g a (j a).b) := by
  have h : Lifts g := LiftsOn.pi hg
  show Lifts (fun a => Pins.byColor (g a) (j a))
  zread [h, hj]

theorem lifts_pair (i : Side) : Lifts (fun p : Index × pins.V × Sp =>
    emit p.1.k p.1.b p.2.1 i p.2.2 + echo p.1.k p.1.b p.2.1 i p.2.2) := by
  refine select (α := Index × pins.V × Sp)
    (g := fun p b => emit p.1.k b p.2.1 i p.2.2 + echo p.1.k b p.2.1 i p.2.2)
    (j := Prod.fst) (fun b => ?_) (by zread)
  have h := emit_lifts b i
  unfold LiftPacket Function.uncurry at h
  unfold echo
  zread [Index.lifts_k, h, sharp_lifts]
  · exact fun p _ => p.1.good
  · exact fun p _ => p.1.good.neg

theorem lifts_join : Lifts (fun p : Colors × Index × pins.V × Sp =>
    Fan.join p.1 p.2.1.k p.2.1.b p.2.2.1 p.2.2.2) := by
  simp only [Fan.join, Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
  zread [lifts_pair]

theorem lifts_send {v : α → Rad} (bv : ∀ i, RadBand 20 (v i))
    (lv : Lifts (fun p : α × Sp => v p.1 p.2)) :
    Lifts (fun p : α × Sp => inst 0 f.u (v p.1) p.2) := by
  have bu : 0 < f.u ∧ Price (-f.U) f.u ∧ Price (-f.U) f.u⁻¹ :=
    ⟨f.narrow.pos, by zprice [f.narrow.exactPrice, f.narrow.width]⟩
  exact lifts_inst (x := v) (u := fun _ => f.u) (s := Set.univ) (q := fun _ => 0) (fun _ _ => bu)
    (fun i _ => (bv i).band) (by zread) (by zread) lv

theorem lifts_emit : Lifts (fun p : (Colors × Index × pins.V) × Sp =>
    f.emitWall p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  f.lifts_send (v := fun p : Colors × Index × pins.V =>
      Fan.join p.1 p.2.1.k p.2.1.b p.2.2) (fun _ => join_band ..) (by zread [lifts_join])

theorem lifts_by_testing {u : α → pins.V}
    (hu : Lifts (fun p : α × pins.V => dot p.2 (u p.1))) : Lifts u := by
  have eq (w : pins.V) (i) :
      KC.mk (dot (pins.e i) w) (dot (KC.I • pins.e i) w) = w i := by
    rw [dot,dot,Pins.V.smul_ip,Pins.V.e_ip,KC.conj_I]
    simp
  have hc : Lifts (fun p : α × pins.Pin => u p.1 p.2) := by
    simp only [← eq]
    zread [hu]
  obtain ⟨g,hg⟩ := hc
  refine ⟨fun x j => g (x,j), ?_⟩
  intro a ha x hx i hi j hj
  exact hg (Set.mem_univ (a,i)) (hx.pair hj)

theorem lifts_hear {c₀ : α → Colors} {j : α → Index} {w : α → WallOsc}
    (lc : Lifts c₀) (lj : Lifts j) (lw : Lifts (fun p : α × Sp => w p.1 p.2))
    (hw : ∀ a, Pos (w a)) :
    Lifts (fun a => f.hear (c₀ a) (j a) (w a)) := by
  have h : Lifts (fun p : α × pins.V => kip2 (f.emitWall (c₀ p.1) (j p.1) p.2) (w p.1)) := by
    refine liftsOn_kip2 ?_ ?_ (fun _ _ z hz _ => (f.band_emit ..).support z hz)
    · unfold Function.uncurry; zread [f.lifts_emit, lc, lj]
    · unfold Function.uncurry; zread [lw]
  apply lifts_by_testing
  simp only [f.adj _ _ _ (hw _), ipR]
  zread [h]

theorem lifts_hear_index (θ : Colors) (hx : Pos x) :
    Lifts (fun j => f.hear θ j x) :=
  f.lifts_hear (c₀ := fun _ => θ) (j := fun j => j) (w := fun _ => x)
    (by zread) (by zread) (by zread [hx.1.lifts]) (fun _ => hx)

/-! ## Synthesis -/

def blend (θ : Colors) (v : Index → pins.V) : Rad :=
  fun z => ∫ᶻ j, Fan.join θ (Index.k j) (Index.b j) (v j) z ∂blocks.pinZ

def synth (θ : Colors) (v : Index → pins.V) : WallOsc :=
  (2⁻¹ : K) • inst 0 f.u (blend θ v)

variable {v : Index → pins.V}

theorem blend_band (θ) (lv : Lifts v) : RadBand 20 (blend θ v) :=
  integral_radBand blocks.pinZ (x := fun j : Index => Fan.join θ j.k j.b (v j))
    (fun _ _ => join_band ..)
    (by unfold LiftPacket Function.uncurry; zread [lv, lifts_join])

theorem pos_synth (θ) (lv : Lifts v) : Pos (f.synth θ v) :=
  (f.put.pos (blend_band θ lv).ess).smulK _

theorem band_synth (θ) (lv : Lifts v) : Band (c 170) (f.synth θ v) :=
  (f.band_inst (blend_band θ lv)).const_smul (2⁻¹ : K)

theorem ip_synth (θ) (lv : Lifts v) (hx : Pos x) :
    ipR x (f.synth θ v) = 2⁻¹ * ∫ᶻ j, ipR x (f.emitWall θ j (v j)) ∂blocks.pinZ := by
  rw [synth, ipR_smul', ipR, f.put.adj (blend_band θ lv).ess.1 hx.1]
  unfold blend
  rw [kip2_integralZ (μ := blocks.pinZ) (g := fun j : Index => Fan.join θ j.k j.b (v j))
      (f.put.adj_ess hx).1.lifts, re_integralZ]
  · simp only [emitWall, ipR, f.put.adj (join_band _ _ _).ess.1 hx.1]
  · unfold Function.uncurry
    zread [lifts_join, lv]
  · apply SupportFamilyZ.uncurry_of_compact _ MeasureZ.Finite.compact_set
    exact supportFamilyZ_of_phaseBand (fun _ _ => (join_band ..).band)

theorem adj_synth (θ) (lv : Lifts v) (hx : Pos x) :
    ipR x (f.synth θ v) = 2⁻¹ * ∫ᶻ j, dot (f.hear θ j x) (v j) ∂blocks.pinZ := by
  rw [f.ip_synth _ lv hx]
  congr 1
  refine integralZ_congr fun j _ => ?_
  rw [dot_comm, f.adj _ _ _ hx, ipR_comm]

theorem hear_synth (ht : Pure θ) (lv : Lifts v)
    (e : ∀ j, v j.opp = sharp (v j)) (j : Index) :
    f.hear θ j (f.synth θ v) = v j := by
  refine dot_ext fun u => ?_
  rw [f.adj _ _ _ (f.pos_synth _ lv), f.ip_synth _ lv (f.pos_emit ..)]
  simp only [f.ip_emit ht]
  rw [integralZ_add, Pins.integral_single j, Pins.integral_single j.opp]
  · rw [e j, dot_sharp, sharp_sharp, pinInd_self, pinInd_self]
    karith
  · intro k h; rw [pinInd_zero h, zero_mul]
  · intro k h; rw [pinInd_zero h, zero_mul]

theorem inv_synth (θ) (lv : Lifts v) :
    winvert (f.synth θ v) = f.synth θ (fun j => hue j • v j) := by
  have eq : rflip (blend θ v) = blend θ (fun j => hue j • v j) := by
    funext z r
    rw [rflip, blend, blend, integralZ_apply, integralZ_apply]
    refine integralZ_congr fun (j : Index) _ => ?_
    rw [join_smul j.good, ← flip_join]; rfl
  have h := (blend_band θ lv).ess
  rw [synth, synth, osc_laws.inversion.lin.smulK (f.put.pos h).1, ← f.put.inst_rflip h, eq]

theorem lifts_synth {θ₀ : α → Colors} {v₀ : α → Index → pins.V}
    (lt : Lifts θ₀) (lv : Lifts (fun p : α × Index => v₀ p.1 p.2)) :
    Lifts (fun p : α × Sp => f.synth (θ₀ p.1) (v₀ p.1) p.2) := by
  have lj : Lifts (fun p : α × Sp => blend (θ₀ p.1) (v₀ p.1) p.2) := by
    refine LiftsOn.integralZ_finite (μ := blocks.pinZ)
      (f := fun (p : α × Sp) (j : Index) =>
        Fan.join (θ₀ p.1) j.k j.b (v₀ p.1 j) p.2) ?_
    unfold Function.uncurry
    zread [lifts_join, lt, lv]
  have lb := f.lifts_send (v := fun a => blend (θ₀ a) (v₀ a))
    (fun a => blend_band _ (by change Lifts (fun j => v₀ a j); zread [lv])) lj
  simp only [synth, Pi.smul_apply]
  zread [lb]

end Focus

/-! ## Tail and core projectors -/

open Pins (V)

def far (v : pins.V) : pins.V := pins.diag Fan.tail v
def project (v : pins.V) : pins.V := v - far v

theorem core_project (v) : Core (project v) := by
  intro j h
  rw [project,V.sub_apply, far, Pins.diag_apply, h, one_mul, sub_self]

theorem far_core {v} (h : Core v) : far v = 0 := by
  refine V.ext fun j => ?_
  rw [far, Pins.diag_apply, V.zero_apply]
  have : Fan.tail j = 0 ∨ Fan.tail j = 1 := proto_good.tail j
  rcases this with e|e
  · rw [e, zero_mul]
  · rw [h j e, mul_zero]

theorem project_core {v} (h : Core v) : project v = v := by rw [project, far_core h, sub_zero]

theorem project_idem (v) : project (project v) = project v := project_core (core_project _)

theorem core_of_far {v} (h : far v = 0) : Core v := by
  simpa only [project, h, sub_zero] using core_project v

theorem far_herm : Herm far := proto_good.tail_herm

theorem project_herm : Herm project := (CoOp.id _).sub far_herm

theorem ip_far {v} (h : Core v) (w) : v.ip (far w) = 0 := by
  rw [← far_herm.ip, far_core h, V.zero_ip]

theorem dot_far {v} (h : Core v) (w) : dot v (far w) = 0 := by rw [dot, ip_far h, KC.zero_re]

theorem project_sharp (v) : project (sharp v) = sharp (project v) := by
  have h (v) : project (sharp (project v)) = sharp (project v) :=
    project_core (core_sharp.mpr (core_project v))
  have d (w z) : dot w (project z) = dot (project w) z :=
    congrArg KC.re (project_herm.ip ..).symm
  refine dot_ext fun u => ?_
  rw [← h v, d u, d u, ← dot_sharp, ← dot_sharp (project u), d, h u]

theorem size_split (v : pins.V) :
    v.size ^ 2 = (project v).size ^ 2 + (far v).size ^ 2 := by
  rw [← V.pythagoras (ip_far (core_project _) _), project, sub_add_cancel]

theorem price_project {v : pins.V} (h : Price 0 v) : Price 0 (project v) :=
  project_herm.idem_bound project_idem v h

/-! ## Exterior remainder and Bessel -/

namespace Focus
variable (f : Focus) {θ : Colors} {x : WallOsc}

/-- Orthogonal complement of what's emitted from block cores. -/
def outside (θ : Colors) (x : WallOsc) : WallOsc :=
  x - f.synth θ (fun j => project (f.hear θ j x))

theorem lifts_out_arg (θ) (hx : Pos x) : Lifts (fun j => project (f.hear θ j x)) := by
  zread [project_herm.lifts, f.lifts_hear_index θ hx]

theorem pos_out (θ) (hx : Pos x) : Pos (f.outside θ x) :=
  hx.sub (f.pos_synth θ (f.lifts_out_arg θ hx))

theorem hear_out (ht : Pure θ) (hx : Pos x) (j) :
    f.hear θ j (f.outside θ x) = far (f.hear θ j x) := by
  rw [outside, f.hear_sub θ j hx (f.pos_synth θ (f.lifts_out_arg θ hx)),
    f.hear_synth ht (f.lifts_out_arg θ hx), project, sub_sub_cancel]
  exact fun j => by rw [f.hear_opp θ j hx, project_sharp]

theorem out_perp (ht : Pure θ) (hx : Pos x) (j) {v} (hv : Core v) :
    ipR (f.emitWall θ j v) (f.outside θ x) = 0 := by
  rw [← f.adj _ _ _ (f.pos_out θ hx), f.hear_out ht hx, dot_far hv]

/-- Parseval with remainder. -/
theorem partition (ht : Pure θ) (hx : Pos x) {v : Index → pins.V} (lv : Lifts v)
    (ev : ∀ j, v j.opp = sharp (v j))
    (pv : ∀ j, dot (f.hear θ j x) (v j) = dot (v j) (v j)) :
    knorm2 x ^ 2 = knorm2 (x - f.synth θ v) ^ 2 + 2⁻¹ * ∫ᶻ j, (v j).size ^ 2 ∂blocks.pinZ := by
  have ps := f.pos_synth θ lv
  rw [← ipR_self (hx.sub ps), ← ipR_self hx, ipR_sub, ipR_sub', ipR_sub',
    ipR_comm (f.synth θ v) x, f.adj_synth θ lv hx, f.adj_synth θ lv ps]
  simp only [f.hear_synth ht lv ev, pv, dot_self]
  karith

theorem bessel (ht : Pure θ) (hx : Pos x) :
    2⁻¹ * (∫ᶻ j, (f.hear θ j x).size ^ 2 ∂blocks.pinZ) ≤ knorm2 x ^ 2 := by
  rw [f.partition ht hx (f.lifts_hear_index θ hx) (fun j => f.hear_opp θ j hx) (fun _ => rfl)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem partition_core (ht : Pure θ) (hx : Pos x) :
    knorm2 x ^ 2 = knorm2 (f.outside θ x) ^ 2 +
      2⁻¹ * ∫ᶻ j, (project (f.hear θ j x)).size ^ 2 ∂blocks.pinZ := by
  refine f.partition ht hx (f.lifts_out_arg θ hx)
    (fun j => by rw [f.hear_opp θ j hx, project_sharp]) ?_
  intro j
  rw [dot,dot, project_herm.ip, project_idem]

end Focus

/-! ## Summation estimates -/

theorem block_mono {f g : Index → K} (lf : Lifts f) (lg : Lifts g) (h : ∀ j, f j ≤ g j) :
    integralZ blocks.pinZ f ≤ integralZ blocks.pinZ g :=
  integralZ_mono_finite blocks.mass_nonneg lf lg fun j _ => h j

theorem block_nonneg {f : Index → K} (lf : Lifts f) (h : ∀ j, 0 ≤ f j) :
    0 ≤ integralZ blocks.pinZ f := by
  simpa only [integralZ_zero] using block_mono (f := fun _ => 0) (by zread) lf h

theorem block_price {f : Index → K} (lf : Lifts f) {p : ℝ} (h : ∀ j, Price p (f j)) :
    Price (-2 + p) (integralZ blocks.pinZ f) :=
  price_integralZ_finite price_mass lf fun j _ => h j

theorem Focus.price_out (f : Focus) {θ} (ht : Pure θ) {x} (hx : Pos x) (hp : Price 0 (knorm2 x)) :
    Price 0 (knorm2 (f.outside θ x)) := by
  refine hp.of_le (knorm2_nonneg _) (le_of_sq_le_sq ?_ (knorm2_nonneg _))
  rw [f.partition_core ht hx]
  refine le_add_of_nonneg_right (mul_nonneg (by norm_num) (block_nonneg ?_ (fun _ => sq_nonneg _)))
  zread [f.lifts_out_arg θ hx]

/-! ## Static splicing -/

/-- A pump, time normalization, phase motion and band parameters. -/
structure PumpData extends Focus where
  L : K
  priceL : Price 0 L
  priceCursor : Price (-2) cursor
  staff : Staff
  pos : 0 < staff.σ
  θ : K → Colors
  pure (t) : Pure (θ t)
  lifts : Lifts θ
  hol (t) : Hol θ (disc Score.discFee t)
  dθ : K → Colors
  dif (t) : HasDifZ θ t 1 (staff.σ • dθ t)

namespace PumpData
variable (p : PumpData)

def band (j : Index) := Fan.band p.L cursor j.k j.b

def A (j : Index) : pins.V → pins.V := (p.band j).rhs

theorem good (j) : (p.band j).Good := FanTheory.good p.priceL p.priceCursor j.good _

variable [OptNorm] [SecNorm]

/-- Generator in rate units. -/
def B (t) (x : WallOsc) := p.staff.σ⁻¹ • p.staff.rhs t x

/-- Covariance and energy hypotheses to be supplied by the cell dynamics.
All tests are weak (even covariance on emissions is tested in the Hilbert space). -/
structure Motion : Prop where
  pos (t) {x} : Pos x → Pos (p.B t x)
  hamilton (t) {x y} (hx : Pos x) (hy : Pos y) :
    ipR (KC.I • p.B t x) y = ipR x (KC.I • p.B t y)
  covary (t j) {v} (hv : Core v) (pv : Price (-(c 22 : ℝ)) v)
      {x} (hx : Pos x) (px : Price 0 (knorm2 x)) :
    Price (c 74) (ipR x (p.B t (p.emitWall (p.θ t) j v)) -
      ipR x (p.emitWall (p.θ t) j (p.A j v)) - ipR x (p.emitWall (p.dθ t) j v))
  outer (t) {x} (hx : Pos x) (px : Price 0 (knorm2 x))
      (perp : ∀ j v, Core v → ipR (p.emitWall (p.θ t) j v) x = 0) :
    High 0 (ipR x (p.B t x))

end PumpData

-- Avoid eager grid expansion during structure elaboration.

attribute [local irreducible] Pins.interval
/-- Family of metrics on bands and expanding rows on the exceptional band. -/
structure Bank (p : PumpData) where
  d : TrackDial pins
  exc : (p.band ex).Exception (c 19) sharp d
  Q : Index → pins.V → pins.V
  stable {j} : j ≠ ex → (p.band j).StableWeak (c 19) (Q j)
  Qex : Q ex = d.G
  liftsQ : Lifts (fun i : Index × pins.V => Q i.1 i.2)

namespace Bank

variable {p : PumpData} (r : Bank p) {x y : WallOsc}

def lo : K := K.real r.d.γlo
def hi : K := K.real r.d.γhi
def gamma : K := (r.lo + r.hi) / 2

theorem gap : r.lo < r.hi := by
  exact (K.real_strictMono r.exc.gap)

theorem lo_bound : 0.901 < r.lo := by
  have h := K.real_strictMono r.exc.lo
  norm_num [map_ofNat] at h ⊢
  exact h

theorem hi_bound : r.hi < 0.939 := by
  have h := K.real_strictMono r.exc.hi
  norm_num [map_ofNat] at h ⊢
  exact h

theorem range : 0.900 ≤ r.gamma ∧ r.gamma ≤ 0.949 := by
  unfold gamma
  constructor <;> karith [r.lo_bound, r.gap, r.hi_bound]

theorem herm (j) : Herm (r.Q j) := by
  rcases eq_or_ne j ex with rfl|h
  · rw [r.Qex]; exact r.exc.herm
  exact (r.stable h).herm

theorem far_Q (j) (v) : r.Q j (far v) = far v := by
  have ht := (p.good j).atTail v
  rcases eq_or_ne j ex with rfl|h
  · rw [r.Qex]; exact r.exc.tail _ ht
  exact (r.stable h).tail _ ht

def patch (j) (v) := r.Q j v - v

theorem patch_herm (j) : Herm (r.patch j) := (r.herm j).sub (CoOp.id _)

theorem lifts_patch : Lifts (fun i : Index × pins.V => r.patch i.1 i.2) := by
  unfold patch; zread [r.liftsQ]

theorem core_patch (j) (v) : Core (r.patch j v) := by
  refine core_of_far (V.ext_ip fun w => ?_)
  rw [← far_herm.ip, ← (r.patch_herm j).ip, patch, r.far_Q, sub_self, V.zero_ip, V.ip_zero]

theorem nonneg (j) (v) : 0 ≤ dot v (r.Q j v) := by
  rcases eq_or_ne j ex with rfl|h
  · rw [r.Qex]; exact r.exc.nonneg _
  exact (r.stable h).nonneg _

theorem dominate (j) (v) : (far v).size ^ 2 ≤ dot v (r.Q j v) := by
  rcases eq_or_ne j ex with rfl|h
  · rw [r.Qex]; exact r.exc.dominate (p.good _) _
  exact (r.stable h).dominate (p.good _) _

theorem growth (j) (v) : dot (r.Q j v) (p.A j v) ≤ r.lo * dot v (r.Q j v) := by
  rcases eq_or_ne j ex with rfl|h
  · rw [r.Qex]; exact r.exc.growth _
  exact le_trans ((r.stable h).growth _) (mul_le_mul_of_nonneg_right
    (by karith [r.lo_bound]) (r.nonneg j v))

theorem price_patch (j) {v} (hv : Price 0 v) : Price (-(c 22 : ℝ)) (r.patch j v) := by
  have h : Price (-(c 19 : ℝ)) (r.Q j v) := by
    rcases eq_or_ne j ex with rfl|h
    · rw [r.Qex]; exact r.exc.bound _ hv
    exact (r.stable h).bound _ hv
  unfold patch; zprice [h, hv]

/-- Score with energy correction and row coordinates. -/
def score : Score r.d.m where
  gamma := r.gamma
  G t x := x + p.synth (p.θ t) (fun j => r.patch j (p.hear (p.θ t) j x))
  row t i := p.emitWall (p.θ t) ex (r.d.y i)
  seed i := (2⁻¹ : K) • p.emitWall (p.θ 0) ex (r.d.seed i)
  A := r.d.A

variable (t : K)

theorem l_eq (hx : Pos x) (i) :
    r.score.l t x i = dot (r.d.y i) (p.hear (p.θ t) ex x) :=
  (p.adj _ _ _ hx).symm

theorem row_real (hx : Pos x) (i) :
    r.d.row (p.hear (p.θ t) ex x) i = r.score.l t x i := by
  rw [r.l_eq t hx]
  let z := (r.d.y i).ip (p.hear (p.θ t) ex x)
  change z = z.re
  have h : z = conj z := by
    unfold z
    rw [← ip_sharp, r.exc.y_real, ← p.hear_opp _ _ hx, opp_ex]
  refine KC.ext (KC.ofK_re _).symm ?_
  rw [KC.ofK_im]
  exact neg_eq_self.mp (by rw [← KC.conj_im, ← h])

theorem l_seed (i k) : r.score.l 0 (r.score.seed i) k = if i = k then 1 else 0 := by
  change ipR (p.emitWall _ _ _) (_ • p.emitWall _ _ _) = _
  rw [ipR_smul', p.ip_emit (p.pure _), opp_ex, Pins.pinInd_self, r.exc.y_real]
  rw [one_mul, ← two_mul, inv_mul_cancel_left₀ (by norm_num)]
  change (r.d.row (r.d.seed i) k).re = _
  simp only [r.exc.dual, @eq_comm _ i k]
  split <;> simp

theorem lifts_echo (hx : Pos x) :
    Lifts (fun j => r.patch j (p.hear (p.θ t) j x)) := by
  zread [r.lifts_patch, p.lifts_hear_index (p.θ t) hx]

theorem pos_G (hx : Pos x) : Pos (r.score.G t x) :=
  hx.add (p.pos_synth _ (r.lifts_echo t hx))

theorem band_G (hx : Pos x) : Band (c 170) (r.score.G t x - x) := by
  change Band _ (x + p.synth _ _ - _)
  rw [add_sub_cancel_left]
  exact p.band_synth _ (r.lifts_echo t hx)

theorem inv_G (hx : Pos x) : winvert (r.score.G t x) = r.score.G t (winvert x) := by
  change winvert (x + p.synth _ _) = winvert x + p.synth _ _
  rw [osc_laws.inversion.lin.add hx.1 (p.pos_synth _ (r.lifts_echo t hx)).1,
    p.inv_synth _ (r.lifts_echo t hx)]
  congr 2
  funext j
  rw [p.hear_inv _ _ hx, (r.patch_herm _).map_ksmul]

def corr (x y : WallOsc) (a b : Colors) : K :=
  ∫ᶻ j, dot (p.hear a j x) (r.patch j (p.hear b j y)) ∂blocks.pinZ

theorem corr_comm (x y) (a b) : r.corr x y a b = r.corr y x b a := by
  refine integralZ_congr fun j _ => ?_
  rw [dot_comm,dot,dot,(r.patch_herm _).ip]

theorem ip_G (hx : Pos x) (hy : Pos y) :
    ipR x (r.score.G t y) = ipR x y + 2⁻¹ * r.corr x y (p.θ t) (p.θ t) := by
  change ipR x (y + p.synth _ _) = _
  rw [ipR_add', p.adj_synth _ (r.lifts_echo t hy) hx]
  rfl

theorem self_G (hx : Pos x) (hy : Pos y) :
    ipR x (r.score.G t y) = ipR (r.score.G t x) y := by
  rw [r.ip_G t hx hy, ipR_comm _ y, ipR_comm (r.score.G t x), r.ip_G t hy hx, r.corr_comm]

theorem corr_add (hx : Pos x) (y a b c) :
    r.corr x y (a+b) c = r.corr x y a c + r.corr x y b c := by
  simp only [corr, p.hear_hue_add _ _ _ hx, dot_add, integralZ_add]

theorem corr_smul (hx : Pos x) (y k a b) :
    r.corr x y (k • a) b = (k : K) * r.corr x y a b := by
  simp only [corr, p.hear_hue_smul _ _ _ hx, dot_smul, integralZ_const_mul]

def corrLin (hx : Pos x) (hy : Pos y) : Colors →ₗ[K] Colors →ₗ[K] K :=
  LinearMap.mk₂ K (r.corr x y) (r.corr_add hx y) (r.corr_smul hx y)
    (fun _ _ _ => by rw [r.corr_comm, r.corr_add hy, r.corr_comm y, r.corr_comm y])
    (fun _ _ _ => by rw [r.corr_comm, r.corr_smul hy, r.corr_comm y, smul_eq_mul])

theorem hol_G (hx : Pos x) (hy : Pos y) :
    Hol (fun u => ipR x (r.score.G u y)) (disc Score.discFee t) := by
  simp only [r.ip_G _ hx hy]
  exact (Hol.const _).add ((Hol.const _).mul ((p.hol t).bilinear (p.hol t) (r.corrLin hx hy)))

theorem dif_energy (hx : Pos x) :
    difZ (fun u => r.score.energy u x) t 1 = p.staff.σ * r.corr x x (p.dθ t) (p.θ t) := by
  have hc : HasDifZ (fun u => r.corr x x (p.θ u) (p.θ u)) t 1
      (r.corr x x (p.staff.σ • p.dθ t) (p.θ t) + r.corr x x (p.θ t) (p.staff.σ • p.dθ t)) :=
    (p.dif t).bilinear (p.dif t) (r.corrLin hx hx)
  simp only [Score.energy, r.ip_G _ hx hx]
  rw [((HasDifZ.const (ipR x x)).add ((HasDifZ.const 2⁻¹).mul hc)).difZ,
    r.corr_comm x x (p.θ t) (p.staff.σ • _), r.corr_smul hx]
  karith

def rowLin (x : WallOsc) (i : Fin r.d.m) : Colors →ₗ[K] K where
  toFun θ := ipR (p.emitWall θ ex (r.d.y i)) x
  map_add' _ _ := by rw [p.emit_hue_add, ipR_add]
  map_smul' k a := by
    change ipR (p.emitWall (k • a) ex (r.d.y i)) x = _
    rw [p.emit_hue_smul, ipR_smul]; rfl

theorem dif_l (hx : Pos x) (i) :
    difZ (fun u => r.score.l u x i) t 1 =
      p.staff.σ * dot (r.d.y i) (p.hear (p.dθ t) ex x) := by
  change difZ (fun u => r.rowLin x i (p.θ u)) t 1 = _
  rw [((p.dif t).linear (r.rowLin x i)).difZ, map_smul, p.adj _ _ _ hx]
  rfl

theorem register : r.score.Register where
  row_note u i := by
    change Score.Note (p.emitWall (p.θ u) ex (r.d.y i))
    refine ⟨p.pos_emit .., ?_, p.band_emit .., ?_⟩
    · rw [p.inv_emit, hue_ex, neg_one_smul]
    · zprice +sign [p.price_emit (p.pure u) ex (r.exc.y_price i)]
  lifts_row i := by
    change Lifts (fun a : K × Sp => p.emitWall (p.θ a.1) ex (r.d.y i) a.2)
    zread [p.lifts_emit, p.lifts]
  hol_l u i x _ := (p.hol u).linear (r.rowLin x i)
  seed_note i := by
    change Score.Note ((2⁻¹ : K) • p.emitWall (p.θ 0) ex (r.d.seed i))
    refine ⟨(p.pos_emit ..).smulK _, ?_, (p.band_emit ..).const_smul (2⁻¹ : K), ?_⟩
    · rw [osc_laws.inversion.lin.smulK (p.pos_emit ..).1, p.inv_emit, hue_ex,
        neg_one_smul, smul_neg]
    · rw [knorm2_smulK]
      zprice +sign [p.price_emit (p.pure 0) ex (r.exc.seed_price i)]
  right_inv := r.l_seed
  norm_A i j := by
    change |r.d.A i j| ≤ _
    zprice +sign [r.exc.price_A]
  gamma_range := r.range
  expansion {u} hu := by
    have hp : 0 < u ⬝ᵥ u :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (Ne.symm (mt dotProduct_self_eq_zero.mp hu))
    have h : r.score.gamma < r.hi := by
      change r.gamma < _
      unfold gamma
      karith [r.gap]
    exact (mul_lt_mul_of_pos_right h hp).trans_le (r.exc.expanding u)

def cell (x : WallOsc) (j : Index) : K :=
  dot (p.hear (p.θ t) j x) (r.Q j (p.hear (p.θ t) j x))

theorem lifts_cell (hx : Pos x) : Lifts (r.cell t x) := by
  unfold cell dot
  zread [p.lifts_hear_index (p.θ t) hx, r.liftsQ]

theorem energy_eq (hx : Pos x) :
    r.score.energy t x = knorm2 x ^ 2 + 2⁻¹ *
      (integralZ blocks.pinZ (r.cell t x) -
        ∫ᶻ j, (p.hear (p.θ t) j x).size ^ 2 ∂blocks.pinZ) := by
  rw [Score.energy, r.ip_G t hx hx, ipR_self hx]
  simp only [corr, patch, dot_sub', dot_self, integralZ_sub]
  rfl

theorem cell_bound (hx : Pos x) : integralZ blocks.pinZ (r.cell t x) ≤ 2 * r.score.energy t x := by
  rw [r.energy_eq t hx]
  karith [p.bessel (p.pure t) hx]

theorem out_bound (hx : Pos x) :
    knorm2 (p.outside (p.θ t) x) ^ 2 ≤ r.score.energy t x := by
  have h : (∫ᶻ j, (far (p.hear (p.θ t) j x)).size ^ 2 ∂blocks.pinZ) ≤
      integralZ blocks.pinZ (r.cell t x) := by
    refine block_mono ?_ (r.lifts_cell t hx) fun _ => r.dominate _ _
    zread [p.lifts_hear_index (p.θ t) hx, far_herm.lifts]
  rw [r.energy_eq t hx, p.partition_core (p.pure t) hx]
  simp only [size_split (p.hear ..), integralZ_add]
  karith [h]

theorem psd (hx : Pos x) : 0 ≤ r.score.energy t x :=
  (sq_nonneg _).trans (r.out_bound t hx)

theorem cell_lower (hx : Pos x) (j) :
    mon (c 19) * (p.hear (p.θ t) j x).size ^ 2 ≤
      r.cell t x j + Pins.pinInd j ex * (r.score.l t x ⬝ᵥ r.score.l t x) := by
  rcases eq_or_ne j ex with rfl|h
  · have g := r.exc.lower (p.hear (p.θ t) ex x)
    simp only [r.row_real t hx, KC.abs_ofK, sq_abs] at g
    simp only [pow_two] at g
    rw [cell, dot, Pins.pinInd_self, one_mul, r.Qex, pow_two]
    exact g
  · rw [Pins.pinInd_zero h, zero_mul, add_zero]
    exact (r.stable h).lower _

theorem lower (hx : Pos x) :
    mon (c 60) * knorm2 x ^ 2 ≤ r.score.energy t x + r.score.l t x ⬝ᵥ r.score.l t x := by
  have h := block_mono (by zread [p.lifts_hear_index (p.θ t) hx])
    (by zread [r.lifts_cell t hx]) (r.cell_lower t hx)
  rw [integralZ_const_mul, integralZ_add, integralZ_mul_const, Pins.integral_pinInd, one_mul] at h
  have h0 : 0 ≤ r.score.l t x ⬝ᵥ r.score.l t x :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 : mon (c 60) ≤ mon (c 19) := by zprice +sign []
  have h2 : mon (c 19) ≤ (1 : K) := by zprice +sign []
  rw [r.energy_eq t hx]
  karith [h1 * sq_nonneg (knorm2 x), h2 * p.bessel (p.pure t) hx, h, h0]

theorem G_smul (hx : Pos x) (a : K) : r.score.G t (a • x) = a • r.score.G t x :=
  ipR_ext (r.pos_G t (hx.smulK _)) ((r.pos_G t hx).smulK _) fun z hz => by
    rw [r.self_G t hz (hx.smulK _), ipR_smul', ipR_smul', r.self_G t hz hx]

end Bank

theorem scale_pos {x : WallOsc} (hx : Pos x) :
    ∃ y, Pos y ∧ Price 0 (knorm2 y) ∧ knorm2 y ≤ 1 ∧ knorm2 x • y = x := by
  by_cases h : knorm2 x = 0
  · refine ⟨x, hx, by zprice [h], by karith [h], ?_⟩
    rw [h, zero_smul, hx.1.integrableZ.knorm2_eq_zero.mp h]
  have e : knorm2 ((knorm2 x)⁻¹ • x) = 1 := by
    rw [knorm2_smulK, abs_inv, abs_of_nonneg (knorm2_nonneg _), inv_mul_cancel₀ h]
  exact ⟨_, hx.smulK _, by zprice [e], e.le, by rw [smul_smul, mul_inv_cancel₀ h, one_smul]⟩

theorem price_of_ipR {x : WallOsc} (hx : Pos x) {a}
    (h : ∀ y, Pos y → Price 0 (knorm2 y) → Price a (ipR y x)) :
    Price a (knorm2 x) := by
  by_cases he : knorm2 x = 0
  · zprice [he]
  obtain ⟨y,hy,py,_,e⟩ := scale_pos hx
  have g : ipR y x = knorm2 x := by
    apply mul_left_cancel₀ he
    rw [← ipR_smul, e, ipR_self hx, pow_two]
  rw [← g]
  exact h _ hy py
namespace Bank
variable {p : PumpData} (r : Bank p) (t : K) {x y : WallOsc}

theorem norm_G_small (hx : Pos x) (px : Price 0 (knorm2 x)) :
    knorm2 (r.score.G t x) ≤ mon (-(c 60 : ℝ)) := by
  have hb : Price (-(c 23 : ℝ)) (knorm2 (r.score.G t x)) := by
    refine price_of_ipR (r.pos_G t hx) fun y hy py => ?_
    rw [r.ip_G t hy hx]
    have ha : Price 0 (ipR y x) :=
      Price.of_abs_le (by zprice [px, py]) ((ipR_cs hy hx).trans (le_abs_self _))
    have hc : Price (-2 + -(c 22 : ℝ)) (r.corr y x (p.θ t) (p.θ t)) := by
      refine block_price ?_ fun j => ?_
      · unfold dot
        zread [r.lifts_echo t hx, p.lifts_hear_index (p.θ t) hy]
      · zprice [r.price_patch j (p.price_hear (p.pure t) j hx px),
          p.price_hear (p.pure t) j hy py]
    zprice [ha,hc]
  zprice +sign [hb]

theorem norm_G (hx : Pos x) : knorm2 (r.score.G t x) ≤ mon (-(c 60 : ℝ)) * knorm2 x := by
  obtain ⟨y,hy,py,_,e⟩ := scale_pos hx
  conv => lhs; rw [← e]
  rw [r.G_smul t hy, knorm2_smulK, abs_of_nonneg (knorm2_nonneg x), mul_comm]
  exact mul_le_mul_of_nonneg_right (r.norm_G_small t hy py) (knorm2_nonneg _)

theorem backbone : r.score.Backbone where
  pos_G u := r.pos_G u
  self_G u := r.self_G u
  inv_G u := r.inv_G u
  band_G u := r.band_G u
  norm_G u := r.norm_G u
  hol_G u := r.hol_G u
  psd u := r.psd u
  lifts_G {α R _ _ w} lw hw _ := by
    unfold Function.uncurry at lw
    have lh := p.lifts_hear
      (c₀ := fun a : (K × α) × Index => p.θ a.1.1) (j := Prod.snd)
      (w := fun a => w a.1.2)
      (by zread [p.lifts]) (by zread) (by zread [lw]) (fun _ => hw _)
    have ls := p.lifts_synth (θ₀ := fun a : K × α => p.θ a.1)
      (v₀ := fun a j => r.patch j (p.hear (p.θ a.1) j (w a.2)))
      (by zread [p.lifts]) (by zread [r.lifts_patch, lh])
    simp only [score, Pi.add_apply]
    zread [lw,ls]

end Bank

namespace PumpData
variable (p : PumpData)

theorem lifts_A : Lifts (fun z : Index × pins.V => p.A z.1 z.2) := by
  change Lifts (fun z : Index × pins.V =>
    (KC.I * cursor) • Fan.J (Fan.H p.L z.1.k z.1.b z.2))
  refine Focus.select (j := Prod.fst)
    (g := fun (z : Index × pins.V) b => (KC.I * cursor) • Fan.J (Fan.H p.L z.1.k b z.2))
    (fun b => ?_) (by zread)
  zread [herm_J.lifts, H_lifts p.L b, Index.lifts_k]
  exact fun z _ => z.1.good

open Pins (pinInd)

theorem bank [TrackTheory] (stable : ∀ j, j ≠ ex → (p.band j).Stable (c 19))
    {d} (exc : (p.band ex).Exception (c 19) sharp d) :
    ∃ r : Bank p, r.d = d := by
  let m : blocks.V := ⟨fun j => 1 - (pinInd j ex : KC), by zread⟩
  have me : m ex = 0 := by
    change 1 - (pinInd ex ex : KC) = _
    rw [Pins.pinInd_self, KC.ofK_one, sub_self]
  have ms {j} (h : j ≠ ex) : m j = 1 := by
    change 1 - (pinInd j ex : KC) = _
    rw [Pins.pinInd_zero h, KC.ofK_zero, sub_zero]
  have hm (j) : m j = 0 ∨ m j = 1 := by
    rcases eq_or_ne j ex with rfl|h
    · exact .inl me
    exact .inr (ms h)
  obtain ⟨g, lg, sg⟩ := TrackTheory.simultaneous p.band m hm
    (by change LiftsOn (fun _ => Fan.tail) _; zread)
    (p.lifts_A.mono (Set.subset_univ _))
    (fun _ _ => p.good _) (fun j h => stable j (by rintro rfl; exact zero_ne_one (me.symm.trans h)))
  let q := fun j v => g j v + pinInd j ex • (d.G v - g j v)
  refine ⟨⟨d, exc, q, ?_, ?_, ?_⟩, rfl⟩
  · intro j hj
    have e : q j = g j := by funext v; unfold q; rw [Pins.pinInd_zero hj, zero_smul, add_zero]
    rw [e]
    exact sg j (ms hj)
  · funext v
    unfold q
    rw [Pins.pinInd_self, one_smul, add_sub_cancel]
  · unfold q; zread [lg, exc.herm.lifts]

end PumpData

/-!
# Sideband comparison of energy growth

Reflecting proof, stability transfer (ADS hstable). Working with an abstract
covariance on emissions and small growth in the outer space, verify the two
splice growth bounds for the Score constructed from local band metrics.

The main obstacle is that we have covariance only on the core while using
metrics on wider bands. Modified energy costs only inner-core coefficients;
thanks to the Hamiltonian structure, their dynamics are controlled against
arbitrary waves. But original energy can grow, and we need to compare that
growth too: the calculation in `discrepancy`. Polarize to compare the wave
with its component outside the emitted core. Every pairing with an emitted
core state has the correct residue (rates minus rates on individual bands);
the outside component on its own can be handled using weak growth estimates
in both spaces. The calculation requires no smallness estimate on cross-tail
terms.
-/

variable [TrackTheory] [OptNorm] [SecNorm]

namespace PumpData
variable (p : PumpData)

/-- Block generator flux relation. -/
theorem flux (j) (v w) : dot v (p.A j w) = dot (ii (p.A j (ii v))) w := by
  rw [dot_ii]
  let b := p.band j
  have h := p.good j
  change (v.ip (b.rhs w)).re = -((b.rhs (KC.I • b.J v)).ip (KC.I • b.J w)).re
  change b.Good at h
  rw [h.rhs.map_smul, V.smul_ip, V.ip_smul, h.flux, h.J_ip, ← mul_assoc, KC.conj_I,
    neg_mul, KC.I_mul_I, neg_neg, one_mul, KC.neg_re, neg_neg]

theorem A_add (j) (v w) : p.A j (v+w) = p.A j v + p.A j w := (p.good j).rhs.map_add ..
theorem A_sub (j) (v w) : p.A j (v-w) = p.A j v - p.A j w := (p.good j).rhs.map_sub ..
theorem A_smul (j) (a : K) (v) : p.A j (a • v) = a • p.A j v := (p.good j).rhs.map_ksmul ..

theorem symmetric_part (j) (v) :
    let b := p.band j
    p.A j v + ii (p.A j (ii v)) = (-KC.I) • b.u • (b.g (b.J v) - b.J (b.g v)) := by
  intro b
  have h : b.Good := p.good j
  have e : b.J (b.rhs (b.J v)) = (KC.I * b.u) • b.g (b.J v) := by
    rw [TrackBand.rhs, h.J.map_smul, h.JJ]
  change b.rhs v + KC.I • b.J (b.rhs (KC.I • b.J v)) = _
  rw [h.rhs.map_smul, h.J.map_smul, smul_smul, KC.I_mul_I, e, TrackBand.rhs, V.ksmul,
    neg_one_smul, smul_smul, neg_mul, neg_smul, smul_sub, neg_sub, sub_eq_add_neg]

theorem tail_high (j) {v} (hv : (p.band j).AtTail v) (pv : Price 0 v) :
    High 0 (dot v (p.A j v)) := by
  obtain ⟨β,hβ,g⟩ := TrackTheory.tail_comm (p.good j)
  have h : Price β (p.A j v + ii (p.A j (ii v))) := by
    rw [p.symmetric_part j]
    zprice [g v hv pv]
  have hs : Price β (dot v (p.A j v + ii (p.A j (ii v)))) := by zprice [pv, h]
  rw [dot_add', dot_comm v (ii _), ← p.flux, ← two_mul] at hs
  zprice [hs,hβ]

theorem tail_bound (δ : K) (hδ : 0 < δ) (low : Low 0 δ)
    (j) {v} (hv : (p.band j).AtTail v) :
    -dot v (p.A j v) ≤ δ * v.size ^ 2 := by
  by_cases he : v = 0
  · rw [he, dot, V.zero_ip, KC.zero_re, neg_zero]
    exact mul_nonneg hδ.le (sq_nonneg _)
  have hn := (v.size_pos.mpr he).ne'
  let w := v.size⁻¹ • v
  have ew : w.size = 1 := by
    unfold w
    rw [V.size_ksmul, abs_inv, abs_of_nonneg v.size_nonneg, inv_mul_cancel₀ hn]
  have h : -dot w (p.A j w) ≤ δ := by
    have hh := p.tail_high j (v := w) (hv.ksmul _) (by zprice [ew])
    zprice +sign [hh,hδ,low]
  have e : v.size • w = v := smul_inv_smul₀ hn v
  conv => lhs; rw [← e]
  rw [dot_smul,p.A_smul,dot_smul']
  karith [h * sq_nonneg v.size]

/-- Polarization of the unmodified energy growth rate. -/
def cross (t) (x y : WallOsc) := ipR (p.B t x) y + ipR x (p.B t y)

/-- The same for a band. -/
def localCross (j) (v w) := dot (p.A j v) w + dot v (p.A j w)

theorem localPolar (j) (v w) :
    p.localCross j (v+w) (v-w) = 2 * (dot v (p.A j v) - dot w (p.A j w)) := by
  rw [localCross,p.A_add,p.A_sub]
  rw [dot_add,dot_sub',dot_sub',dot_add,dot_sub',dot_sub']
  rw [dot_comm (p.A j v),dot_comm (p.A j v),dot_comm (p.A j w),dot_comm (p.A j w)]
  karith

namespace Motion
variable {p : PumpData} (m : p.Motion) (t : K) {x y : WallOsc}
include m

theorem transpose (hx : Pos x) (hy : Pos y) :
    ipR x (p.B t y) = ipR (KC.I • p.B t (KC.I • x)) y := by
  rw [m.hamilton t (hx.smul _) hy, ipR_II]

theorem add (hx : Pos x) (hy : Pos y) :
    p.B t (x+y) = p.B t x + p.B t y :=
  ipR_ext (m.pos t (hx.add hy)) ((m.pos t hx).add (m.pos t hy)) fun z hz => by
    rw [ipR_add', m.transpose t hz (hx.add hy), m.transpose t hz hx, m.transpose t hz hy,
      ipR_add']

theorem sub (hx : Pos x) (hy : Pos y) : p.B t (x-y) = p.B t x - p.B t y :=
  eq_sub_of_add_eq (by rw [← m.add t (hx.sub hy) hy, sub_add_cancel])

theorem smul (hx : Pos x) (a : K) : p.B t (a • x) = a • p.B t x :=
  ipR_ext (m.pos t (hx.smulK _)) ((m.pos t hx).smulK _) fun z hz => by
    rw [ipR_smul', m.transpose t hz hx, m.transpose t hz (hx.smulK _), ipR_smul']

theorem polar (hx : Pos x) (hy : Pos y) :
    p.cross t (x+y) (x-y) = 2 * (ipR x (p.B t x) - ipR y (p.B t y)) := by
  rw [cross,m.add t hx hy,m.sub t hx hy]
  rw [ipR_add, ipR_sub', ipR_sub', ipR_add, ipR_sub', ipR_sub']
  rw [ipR_comm (p.B t x), ipR_comm (p.B t x), ipR_comm (p.B t y), ipR_comm (p.B t y)]
  karith

theorem outer_bound (δ : K) (hδ : 0 < δ) (low : Low 0 δ)
    (hx : Pos x) (perp : ∀ j v, Core v → ipR (p.emitWall (p.θ t) j v) x = 0) :
    ipR x (p.B t x) ≤ δ * knorm2 x ^ 2 := by
  by_cases he : knorm2 x = 0
  · rw [hx.1.integrableZ.knorm2_eq_zero.mp he, ipR, kip2_zero_left, KC.zero_re]
    exact mul_nonneg hδ.le (sq_nonneg _)
  obtain ⟨y,hy,py,-,e⟩ := scale_pos hx
  have h := m.outer t hy py (fun j v hv => by
    apply mul_left_cancel₀ he
    rw [← ipR_smul', e, perp j v hv, mul_zero])
  have g : ipR y (p.B t y) ≤ δ := by zprice +sign [h,hδ,low]
  conv => lhs; rw [← e]
  rw [m.smul t hy, ipR_smul, ipR_smul']
  karith [g * sq_nonneg (knorm2 x)]

/-- Covariant derivative of a coefficient. The identity holds to high
precision when tested in the core. -/
theorem adjoint (hx : Pos x) (px : Price 0 (knorm2 x))
    (j) {v} (hv : Core v) (pv : Price (-(c 22 : ℝ)) v) :
    Price (c 74) (dot v (p.hear (p.θ t) j (p.B t x)) +
      dot v (p.hear (p.dθ t) j x) - dot v (p.A j (p.hear (p.θ t) j x))) := by
  have h := m.covary t j (v := ii v) (hv.J.smul _) (price_ii pv) (hx.smul KC.I)
    (by rw [knorm2_smul,KC.abs_I,one_mul]; exact px)
  rw [p.emit_ii, p.emit_ii (p.dθ t), ipR_II, ipR_I, ipR_I,
    ← p.emit_ii _ _ (p.A ..)] at h
  rw [p.flux, p.adj _ _ _ (m.pos t hx), p.adj _ _ _ hx, p.adj _ _ _ hx,
    m.transpose t (p.pos_emit ..) hx,
    ipR_comm _ x, ipR_comm _ x, ipR_comm _ x]
  convert h.neg using 1
  karith

theorem mixed (hx : Pos x) (px : Price 0 (knorm2 x))
    (j) {v} (hv : Core v) (pv : Price (-(c 22 : ℝ)) v) :
    Price (c 74) (p.cross t x (p.emitWall (p.θ t) j v) -
      p.localCross j (p.hear (p.θ t) j x) v) := by
  have h := m.adjoint t hx px j hv pv
  rw [p.adj _ _ _ (m.pos t hx), p.adj _ _ _ hx,
    ipR_comm _ x, ipR_comm _ (p.B t x),
    dot_comm] at h
  rw [cross, localCross, dot_comm _ (p.A j v), p.adj _ _ _ hx, ipR_comm _ x]
  convert h.add (m.covary t j hv pv hx px) using 1
  karith

theorem mixed_total (hx : Pos x) (px : Price 0 (knorm2 x))
    {v} (lv : Lifts v) (cv : ∀ j, Core (v j)) (pv : ∀ j, Price (-(c 22 : ℝ)) (v j)) :
    Price (c 73) (p.cross t x (p.synth (p.θ t) v) -
      2⁻¹ * ∫ᶻ j, p.localCross j (p.hear (p.θ t) j x) (v j) ∂blocks.pinZ) := by
  let z := p.B t x + KC.I • p.B t (KC.I • x)
  have hz : Pos z := (m.pos t hx).add ((m.pos t (hx.smul _)).smul _)
  have e {w} (hw : Pos w) : p.cross t x w = ipR z w := by
    unfold z; rw [ipR_add, ← m.transpose t hx hw]; rfl
  rw [e (p.pos_synth _ lv), p.adj_synth _ lv hz, ← mul_sub, ← integralZ_sub]
  have hp : Price (-2 + (c 74 : ℝ)) (∫ᶻ j, dot (p.hear (p.θ t) j z) (v j) -
      p.localCross j (p.hear (p.θ t) j x) (v j) ∂blocks.pinZ) := by
    refine block_price ?_ fun j => ?_
    · unfold localCross dot
      zread [lv, p.lifts_hear_index (p.θ t) hx, p.lifts_hear_index (p.θ t) hz, p.lifts_A]
    rw [dot_comm, p.adj _ _ _ hz, ipR_comm, ← e (p.pos_emit ..)]
    exact m.mixed t hx px j (cv j) (pv j)
  exact ((show Price 0 (2⁻¹ : K) by zprice []).mul hp).mono (by price [])

end Motion

def raw (t) (x) (j) := dot (p.hear (p.θ t) j x) (p.A j (p.hear (p.θ t) j x))

theorem lifts_raw (t) {x} (hx : Pos x) : Lifts (p.raw t x) := by
  unfold raw dot
  zread [p.lifts_hear_index (p.θ t) hx, p.lifts_A]

/-- Compare growth of unmodified energy, leaving out the exterior
and the tails. -/
theorem Motion.discrepancy {p : PumpData} (m : p.Motion) (t) {x}
    (hx : Pos x) (px : Price 0 (knorm2 x)) :
    let o := p.outside (p.θ t) x
    Price (c 73) (2 * (ipR x (p.B t x) - ipR o (p.B t o)) -
      (integralZ blocks.pinZ (p.raw t x) - integralZ blocks.pinZ (p.raw t o))) := by
  intro o
  have ho : Pos o := p.pos_out _ hx
  let v := fun j => project (p.hear (p.θ t) j x)
  have eo (j) : v j = p.hear (p.θ t) j x - p.hear (p.θ t) j o := by
    unfold o; rw [ p.hear_out (p.pure t) hx]
    rfl
  have exo : p.synth (p.θ t) v = x - o := (sub_sub_cancel ..).symm
  have el (j) : p.localCross j (p.hear (p.θ t) j (x+o)) (v j) =
      2 * (p.raw t x j - p.raw t o j) := by
    rw [eo, p.hear_add _ _ hx ho, p.localPolar]; rfl
  have h := m.mixed_total t (hx.add ho)
    (hx.1.integrableZ.price_knorm2_add ho.1.integrableZ px (p.price_out (p.pure t) hx px))
    (v := v) (p.lifts_out_arg _ hx) (fun _ => core_project _) (fun _ =>
      (price_project (p.price_hear (p.pure t) _ hx px)).mono (by price []))
  rwa [exo, m.polar t hx ho, integralZ_congr (fun j _ => el j),
    integralZ_const_mul, integralZ_sub, inv_mul_cancel_left₀ (by norm_num)] at h

theorem rhs_eq (t x) : p.staff.rhs t x = p.staff.σ • p.B t x :=
  (smul_inv_smul₀ p.pos.ne' _).symm

end PumpData

namespace Bank
variable {p : PumpData} (r : Bank p) (t : K) {x : WallOsc}

/-- Total derivative of energy along generator, in breath units. -/
def power (x : WallOsc) : K :=
  r.corr x x (p.dθ t) (p.θ t) + 2 * ipR (r.score.G t x) (p.B t x)

/-- Growth in a block (half the derivative). -/
def localPower (x) (j) := dot (r.Q j (p.hear (p.θ t) j x)) (p.A j (p.hear (p.θ t) j x))

theorem lifts_localPower (hx : Pos x) : Lifts (r.localPower t x) := by
  unfold localPower dot
  zread [r.liftsQ, p.lifts_A, p.lifts_hear_index (p.θ t) hx]

theorem local_bound (hx : Pos x) :
    integralZ blocks.pinZ (r.localPower t x) ≤ 2 * r.lo * r.score.energy t x := by
  have h := block_mono (g := fun j => r.lo * r.cell t x j)
    (r.lifts_localPower t hx) (by zread [r.lifts_cell t hx]) (fun j => r.growth j _)
  rw [integralZ_const_mul] at h
  have hlo : 0 ≤ r.lo := by karith [r.lo_bound]
  karith [h, hlo * r.cell_bound t hx]

theorem patch_growth (m : p.Motion) (hx : Pos x) (px : Price 0 (knorm2 x)) :
    Price (c 73) (r.power t x - 2 * ipR x (p.B t x) -
      (integralZ blocks.pinZ (r.localPower t x) - integralZ blocks.pinZ (p.raw t x))) := by
  have cmain : r.power t x - 2 * ipR x (p.B t x) =
      r.corr (p.B t x) x (p.θ t) (p.θ t) + r.corr x x (p.dθ t) (p.θ t) := by
    rw [power, ipR_comm, r.ip_G t (m.pos t hx) hx, ipR_comm]
    karith
  rw [cmain,corr,corr, ← integralZ_add, ← integralZ_sub, ← integralZ_sub]
  refine (block_price (p := c 74) ?_ ?_).mono (by price [])
  · unfold dot
    zread [p.lifts_hear_index (p.θ t) (m.pos t hx), r.lifts_echo t hx,
      p.lifts_hear_index (p.dθ t) hx, r.lifts_localPower t hx, p.lifts_raw t hx]
  · intro j
    rw [dot_comm, dot_comm (p.hear (p.dθ t) ..),
      localPower, PumpData.raw, ← dot_sub]
    exact m.adjoint t hx px j (r.core_patch _ _)
      (r.price_patch j (p.price_hear (p.pure t) j hx px))

/-- Reserve a fixed standard fraction of the rate gap for leakage through
the exterior and the tails. -/
def slack := (r.hi - r.lo) / 4

theorem slack_pos : 0 < r.slack := by
  unfold slack; karith [r.gap]

theorem slack_low : Low 0 r.slack := by
  unfold slack hi lo
  rw [← map_sub]
  zprice [r.exc.gap]

theorem tail_charge (hx : Pos x) :
    -integralZ blocks.pinZ (p.raw t (p.outside (p.θ t) x)) ≤
      2 * r.slack * r.score.energy t x := by
  rw [← integralZ_neg]
  calc
    _ ≤ ∫ᶻ j, r.slack * r.cell t x j ∂blocks.pinZ := by
      refine block_mono (by zread [p.lifts_raw t (p.pos_out (p.θ t) hx)])
        (by zread [r.lifts_cell t hx]) fun j => ?_
      rw [PumpData.raw, p.hear_out (p.pure t) hx]
      exact (p.tail_bound _ r.slack_pos r.slack_low j ((p.good j).atTail _)).trans
        (mul_le_mul_of_nonneg_left (r.dominate j _) r.slack_pos.le)
    _ ≤ _ := by
      rw [integralZ_const_mul]
      karith [r.slack_pos * r.cell_bound t hx]

theorem outer_charge (m : p.Motion) (hx : Pos x) :
    let o := p.outside (p.θ t) x
    ipR o (p.B t o) ≤ r.slack * r.score.energy t x :=
  (m.outer_bound t _ r.slack_pos r.slack_low (p.pos_out _ hx)
    (fun j _ => p.out_perp (p.pure t) hx j)).trans
      (mul_le_mul_of_nonneg_left (r.out_bound t hx) r.slack_pos.le)

theorem power_bound_small (m : p.Motion) (hx : Pos x) (px : Price 0 (knorm2 x)) :
    r.power t x ≤ 2 * r.gamma * r.score.energy t x + mon (c 72) := by
  have tiny {z : K} (h : Price (c 73) z) : z ≤ mon (c 72) := by zprice +sign [h]
  have err := tiny ((r.patch_growth t m hx px).add (m.discrepancy t hx px))
  have g : r.gamma = r.lo + 2 * r.slack := by
    unfold gamma slack; karith
  have ho := r.outer_charge t m hx
  dsimp only at ho
  rw [g]
  karith [r.tail_charge t hx, ho, r.local_bound t hx, err]

theorem power_smul (m : p.Motion) (hx : Pos x) (a : K) :
    r.power t (a • x) = a^2 * r.power t x := by
  rw [power, power, r.G_smul t hx, m.smul t hx, ipR_smul, ipR_smul']
  simp only [corr, p.hear_smul _ _ hx, (r.patch_herm _).map_ksmul,
    dot_smul, dot_smul', integralZ_const_mul]
  karith

theorem power_bound (m : p.Motion) (hx : Pos x) :
    r.power t x ≤ 2 * r.gamma * r.score.energy t x + mon (c 72) * knorm2 x ^ 2 := by
  obtain ⟨y,hy,py,-,e⟩ := scale_pos hx
  have g : r.score.energy t x = knorm2 x ^ 2 * r.score.energy t y := by
    conv => lhs; rw [← e]
    rw [Score.energy, r.G_smul t hy, ipR_smul, ipR_smul', Score.energy]
    karith
  conv => lhs; rw [← e]
  rw [r.power_smul t m hy, g]
  karith [r.power_bound_small t m hy py * sq_nonneg (knorm2 x)]

theorem growth_G (m : p.Motion) (hx : Pos x) :
    difZ (fun s => r.score.energy s x) t 1 + 2 * ipR (r.score.G t x) (p.staff.rhs t x) ≤
      2 * r.score.gamma * p.staff.σ * r.score.energy t x + p.staff.σ * mon (c 72) * knorm2 x ^ 2 := by
  have h := r.power_bound t m hx
  unfold power at h
  rw [r.dif_energy t hx, p.rhs_eq, ipR_smul', show r.score.gamma = r.gamma from rfl]
  karith [p.pos * h]

/-! ## Row dynamics -/

theorem row_evolve (hx : Pos x) (i) :
    dot (r.d.y i) (p.A ex (p.hear (p.θ t) ex x)) = (r.score.A *ᵥ r.score.l t x) i := by
  change (r.d.row ((p.band ex).rhs _) i).re = (r.d.A *ᵥ _) i
  rw [r.exc.evolve]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, r.row_real t hx, ← KC.ofK_mul,
    KC.re_sum, KC.ofK_re]

def leak (t : K) (x : WallOsc) (i : Fin r.d.m) : K :=
  dot (r.d.y i) (p.hear (p.θ t) ex (p.B t x)) + dot (r.d.y i) (p.hear (p.dθ t) ex x)
  - dot (r.d.y i) (p.A ex (p.hear (p.θ t) ex x))

theorem leak_smul (m : p.Motion) (hx : Pos x) (i) (a : K) :
    r.leak t (a • x) i = a * r.leak t x i := by
  simp only [leak, m.smul t hx, p.hear_smul _ _ (m.pos t hx), p.hear_smul _ _ hx, p.A_smul,
    dot_smul']
  karith

theorem leak_bound (m : p.Motion) (hx : Pos x) (i) : |r.leak t x i| ≤ mon (c 72) * knorm2 x := by
  obtain ⟨y,hy,py,-,e⟩ := scale_pos hx
  conv => lhs; rw [← e, r.leak_smul t m hy]
  rw [abs_mul, abs_of_nonneg (knorm2_nonneg _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (knorm2_nonneg _)
  have h : Price (c 74) (r.leak t y i) :=
    m.adjoint t hy py ex (core_of_thin (r.exc.y_narrow i))
      (by zprice [r.exc.y_price i])
  zprice +sign [h]

theorem growth_l (m : p.Motion) (hx : Pos x) (i) :
    |difZ (fun s => r.score.l s x i) t 1 + r.score.l t (p.staff.rhs t x) i -
      p.staff.σ * (r.score.A *ᵥ r.score.l t x) i| ≤ p.staff.σ * mon (c 72) * knorm2 x := by
  rw [r.dif_l t hx, p.rhs_eq, r.l_eq t ((m.pos t hx).smulK _),
    p.hear_smul _ _ (m.pos t hx), dot_smul', ← r.row_evolve t hx, add_comm, ← mul_add,
    ← mul_sub, abs_mul, abs_of_pos p.pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (r.leak_bound t m hx i) p.pos.le

theorem good (m : p.Motion) : r.score.Good p.staff :=
  ⟨r.backbone, r.register, fun _ => r.lower _, fun t => r.growth_G t m,
    fun t i _ hx => r.growth_l t m hx i⟩

end Bank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Transfer
