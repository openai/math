module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Vane.Clear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Booth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Hallway
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Surface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CivicSunTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Legacy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Optical estimates at the upper exposure

At the top of the bridge we relate the energy graph from renewal to
the field from above (ADS roptic). The wide reading in this comparison
uses aperture estimates for the wide sweep. This is where we assess
its optical costs. We especially need the *probes* condition up there —
look at contact with a characteristic, allowing small arcs of positions,
momenta and even corrections to the energy. Glass apertures see the
relevant momentum along such arcs. The implicit energy can be traced
through the WKB call and recovered on these arcs.

`Iris.Portrait.clear`: criterion with a wide reading.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Iris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
noncomputable section

open scoped KArith

open ZoomCalc OpticK
open scoped Matrix

/-! ## Energy near the contact -/

section
variable [Zoom]

def diag : KMat 4 4 := Matrix.diagonal ![-3,1/9,1/3,1/9]

theorem dot {x y : KV 4} {a b : K} (hx : ∀ i, |x i| ≤ a) (hy : ∀ i, |y i| ≤ b) :
    |x ⬝ᵥ y| ≤ 4 * (a * b) := by
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  refine le_trans (Finset.sum_le_sum (g := fun _ => a*b) ?_) (by simp)
  intro i _
  rw [abs_mul]
  exact mul_le_mul (hx i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))

theorem radical {x t lo hi : K} (e : t^2 = x) (p : 0 ≤ t)
    (q : 0 ≤ hi) (a : lo^2 ≤ x) (b : x ≤ hi^2) : lo ≤ t ∧ t ≤ hi := by
  exact ⟨le_of_sq_le_sq (by rw [e]; exact a) p, le_of_sq_le_sq (by rw [e]; exact b) q⟩

theorem sq_diff {x y : K} (d : |x - y| ≤ 1e-4) (s : |y| ≤ 1) :
    |x^2 - y^2| ≤ 1e-4 * 3 ∧ |x| ≤ 1.01 := by
  have a := abs_le.mp d
  have b := abs_le.mp s
  rw [sq_sub_sq, abs_mul]
  have : |x+y| ≤ 3 := abs_le.mpr ⟨by karith [a.1, b.1], by karith [a.2, b.2]⟩
  exact ⟨(mul_le_mul this d (abs_nonneg _) (by karith)).trans (by karith),
    abs_le.mpr ⟨by karith [a.1, b.1], by karith [a.2, b.2]⟩⟩

theorem momentum {p : KV 3}
    (hφ : |p 0 + 0.24| ≤ 1e-4) (hr : |p 1| ≤ 1e-4)
    (hy : |(|p 2|) - K.sqrt (1 - 0.24^2)| ≤ 1e-4) :
    (∀ i, |ktx 0 p i| ≤ 1.01) ∧
    |(ktx 0 p) ⬝ᵥ (diag *ᵥ ktx 0 p) - 1/9| ≤ 8e-5 := by
  have ha := sq_diff (x := p 0) (y := -0.24)
    (by rw [sub_neg_eq_add]; exact hφ) (by rw [abs_le]; constructor <;> karith)
  have hb := mul_le_mul hr hr (abs_nonneg _) (by karith)
  rw [abs_mul_abs_self] at hb
  have hs := K.sq_sqrt (a := 1-0.24^2) (by karith)
  have hc := sq_diff hy (by
    rw [abs_of_nonneg (K.sqrt_nonneg _)]
    exact le_of_sq_le_sq (by karith [hs]) (by karith))
  rw [sq_abs, abs_abs, hs] at hc
  constructor
  · intro i
    refine Fin.cases ?_ ?_ i
    · rw [ktx_zero, abs_zero]
      karith
    · intro j
      rw [ktx_succ]
      fin_cases j
      · exact ha.2
      · exact hr.trans (by karith)
      · exact hc.2
  simp only [diag, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ, ktx_zero,
    ktx_succ, zero_mul, zero_add, Fin.sum_univ_zero]

  change |p 0 * (1/9 * p 0) + (p 1 * (1/3 * p 1) + (p 2 * (1/9 * p 2) + 0)) - 1/9| ≤ _
  rw [abs_le]
  constructor
  · karith [(abs_le.mp ha.1).1, sq_nonneg (p 1), (abs_le.mp hc.1).1]
  · karith [(abs_le.mp ha.1).2, hb, (abs_le.mp hc.1).2]

theorem energy {a b c : K} (A : |a + 3| ≤ 1e-6)
    (B : |b| ≤ 1e-5) (C : |c - 1/9| ≤ 1e-4) :
    |(b - K.sqrt (b^2 - a*c)) / a - 1 / K.sqrt 27| ≤ 3e-4 := by
  rw [abs_le] at A B C
  have d : (0.5770:K)^2 ≤ b^2 - a*c := by
    karith [A.2*C.1, A.2, C.1, sq_nonneg b]
  have e : b^2 - a*c ≤ (0.5777:K)^2 := by
    karith [A.1*(show (0:K) ≤ c by karith [C.1]), C.2, B.1*B.2]
  have r := radical (K.sq_sqrt ((sq_nonneg _).trans d)) (K.sqrt_nonneg _)
    (by karith) d e
  have a0 : a < 0 := by karith [A.2]
  have lo : (0.19232:K) ≤ (b - K.sqrt (b^2 - a*c)) / a :=
    (le_div_iff_of_neg a0).mpr (by karith [B.2, A.1, r.1])
  have hi : (b - K.sqrt (b^2 - a*c)) / a ≤ (0.19258:K) :=
    (div_le_iff_of_neg a0).mpr (by karith [B.1, A.2, r.2])

  have c27 := radical (lo := 0.1924) (hi := 0.1925) (x := (1/27:K))
    (t := 1/K.sqrt 27)
    (by rw [div_pow, one_pow, K.sq_sqrt (by karith)])
    (div_nonneg (by karith) (K.sqrt_nonneg _)) (by karith) (by karith) (by karith)
  rw [abs_le]
  exact ⟨by karith [lo,c27.2], by karith [hi,c27.1]⟩

theorem contact {p : KV 3} {g : KMat 4 4}
    (hφ : |p 0 + 0.24| ≤ 1e-4) (hr : |p 1| ≤ 1e-4)
    (hy : |(|p 2|) - K.sqrt (1 - 0.24^2)| ≤ 1e-4)
    (hg : ∀ i j, |(g⁻¹ - diag) i j| ≤ 1e-6) :
    |root g p - 1 / K.sqrt 27| ≤ 3e-4 := by
  obtain ⟨s,t⟩ := momentum hφ hr hy
  have diff (i : Fin 4) :
      |(g⁻¹ *ᵥ ktx 0 p - diag *ᵥ ktx 0 p) i| ≤ 4 * (1e-6 * 1.01) := by
    rw [← Matrix.sub_mulVec]
    exact dot (hg i) s
  apply energy
  · have : diag 0 0 = -3 := by simp [diag]
    simpa only [Matrix.sub_apply, this, sub_neg_eq_add] using hg 0 0
  · have := diff 0
    rw [Pi.sub_apply, diag, Matrix.mulVec_diagonal, ktx_zero, mul_zero, sub_zero] at this
    exact this.trans (by karith)

  · have := dot s diff
    rw [dotProduct_sub] at this
    exact (abs_sub_le _ _ _).trans ((add_le_add this t).trans (by karith))

def standard : KMat 4 4 := Matrix.diagonal ![-1/3,9,3,9]

theorem product : diag * standard = (1 : KMat 4 4) := by
  rw [diag, standard, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> norm_num

theorem size (i j : Fin 4) : |diag i j| ≤ 3 := by
  by_cases e : i = j
  · rw [e, diag, Matrix.diagonal_apply_eq]
    fin_cases j <;> norm_num
  · rw [diag, Matrix.diagonal_apply_ne _ e, abs_zero]
    karith

theorem bmul {x y : KMat 4 4} {a b : K} (hx : ∀ i j, |x i j| ≤ a)
    (hy : ∀ i j, |y i j| ≤ b) (i j) :
    |(x*y) i j| ≤ 4 * (a*b) :=
  dot (hx i) (fun k => hy k j)

theorem inverse {g : KMat 4 4} (u : IsUnit g.det)
    (h : ∀ i j, |(g - standard) i j| ≤ 1e-9) (i j) :
    |(g⁻¹ - diag) i j| ≤ 1e-6 := by
  obtain ⟨⟨a,b⟩,top⟩ := Finite.exists_max
    (fun p : Fin 4 × Fin 4 => |g⁻¹ p.1 p.2|)
  have E := bmul (bmul size h) (y := g⁻¹) (fun i j => top (i,j))
  rw [mul_sub, product, sub_mul, one_mul, mul_assoc, g.mul_nonsing_inv u, mul_one] at E

  simp only [Matrix.sub_apply] at E
  rw [Matrix.sub_apply, abs_sub_comm]
  have t := abs_sub_abs_le_abs_sub (g⁻¹ a b) (diag a b)
  rw [abs_sub_comm] at t
  karith [E a b, E i j, size a b, t]

open AxK

theorem sch [KerrK.Theory] {p : KV 4} (h : 2 < srad p) :
    Screen.schwarz 1 p = KerrK.bl 0 p := by
  have k : 2 * (srad p)⁻¹ / (1 - 2 * (srad p)⁻¹) = 2 / (srad p - 2) := by
    have t : 1 - 2 * (srad p)⁻¹ = (srad p - 2) / srad p := by
      rw [sub_div, div_self (by karith [h])]
      rw [div_eq_mul_inv]
    rw [t, div_div_eq_mul_div, mul_assoc, inv_mul_cancel₀ (by karith [h]), mul_one]
  rw [Screen.schwarz, Screen.schwarzFar, mul_one, KerrK.bl_zero h, k,
    div_eq_mul_inv 2 (srad p)]
  rfl

theorem cos_sq {y : K} (h : |y| ≤ 1e-14) :
    |K.cos y ^ 2 - 1| ≤ 1e-14 := by
  have a := K.abs_sin_sub_sin_le y 0
  rw [K.sin_zero, sub_zero, sub_zero] at a
  have b := mul_le_mul (a.trans h) y.abs_sin_le_one (abs_nonneg _) (by karith)
  rw [abs_mul_abs_self] at b
  rw [abs_le]
  exact ⟨by karith [b,y.sin_sq_add_cos_sq],
    by karith [sq_nonneg (K.sin y),y.sin_sq_add_cos_sq]⟩

theorem table {A B C D : K}
    (a : |A - -1/3| ≤ 1e-10) (b : |B - 9| ≤ 1e-10)
    (c : |C - 3| ≤ 1e-10) (d : |D - 9| ≤ 1e-10)
    (i j) : |(KerrK.polarMatrix A 0 B C D - standard) i j| ≤ 1e-10 := by

  have z : |(0:K) - 0| ≤ 1e-10 := by rw [sub_zero,abs_zero]; karith
  fin_cases i <;> fin_cases j <;> assumption

theorem ratio {a b c : K} (e : 1 ≤ b) (h : |a - c*b| ≤ 1e-10) :
    |a/b - c| ≤ 1e-10 := by
  have hb : 0 < b := by karith [e]
  rw [div_sub' (by exact hb.ne'), abs_div, abs_of_pos hb, div_le_iff₀ hb, mul_comm b c]
  karith [e,h]

theorem polar_sq {q : KV 4} (hy : |q 3| ≤ 1e-14)
    (hr : |q 2 - 3| ≤ 1e-14) :
    ∀ i j, |(KerrK.polarBL 0 q - standard) i j| ≤ 1e-10 := by
  have r := abs_le.mp hr
  have r2 : -(7e-14) ≤ q 2 ^ 2 - 9 ∧ q 2 ^ 2 - 9 ≤ 7e-14 :=
    ⟨by karith [r.1, sq_nonneg (q 2 - 3)],
      by karith [r.1*r.2, r.2]⟩
  simp only [KerrK.polarBL, KerrK.delta, KerrK.sigmaPolar, zero_pow (by decide : 2 ≠ 0),
    zero_mul, mul_zero, add_zero]
  apply table
  · rw [show (-1 : K) + 2*q 2 / q 2^2 - -1/3 =
      2*q 2 / q 2^2 - 2/3 by karith]
    exact ratio (by karith [r2.1]) (abs_le.mpr
      ⟨by karith [r.1,r2.2], by karith [r.2,r2.1]⟩)

  · have C := abs_le.mp (cos_sq hy)
    exact abs_le.mpr
      ⟨by karith [C.1*sq_nonneg (q 2), r2.1], by karith [C.2*sq_nonneg (q 2), r2.2]⟩
  · exact ratio (by karith [r2.1,r.2]) (abs_le.mpr
      ⟨by karith [r.1,r2.2], by karith [r.2,r2.1]⟩)
  · exact (abs_le.mpr r2).trans (by karith)

theorem vec {a b c d k : K} (ha : |a| ≤ k) (hb : |b| ≤ k)
    (hc : |c| ≤ k) (hd : |d| ≤ k) : ∀ i, |vec4 a b c d i| ≤ k := by
  intro i
  fin_cases i <;> assumption

theorem jac {q : KV 4} (r : |q 2| ≤ 4) (i j) :
    |polarJac q i j| ≤ 4 := by
  have z : |(0:K)| ≤ 4 := by rw [abs_zero]; karith
  have o : |(1:K)| ≤ 4 := by rw [abs_one]; karith
  have t : (1:K) ≤ 4 := by karith
  have m {x y : K} (hx : |x| ≤ 4) (hy : |y| ≤ 1) : |x*y| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) (by karith)).trans (by karith)
  have c := (q 3).abs_cos_le_one
  have s := (q 3).abs_sin_le_one
  have a := (q 1).abs_cos_le_one
  have b := (q 1).abs_sin_le_one
  have n : |-q 2| ≤ 4 := by rwa [abs_neg]
  fin_cases i
  · exact vec o z z z j
  · exact vec z (m (m n c) b) (m (c.trans t) a) (m (m n s) a) j
  · exact vec z (m (m r c) a) (m (c.trans t) b) (m (m n s) b) j
  · exact vec z z (s.trans t) (m r c) j

theorem aligned [KerrK.Theory] [AxK.Theory] {q : KV 4} {g : KMat 4 4}
    (hq : q ∈ polarDom) (hy : |q 3| ≤ 1e-14) (hr : |q 2 - 3| ≤ 1e-14)
    (u : IsUnit g.det)
    (close : ∀ i j, |(g - Screen.schwarz 1 (polar q)) i j| ≤ 1e-13) :
    ∀ i j, |(((polarJac q)ᵀ * g * polarJac q)⁻¹ - diag) i j| ≤ 1e-6 := by
  have w : IsUnit (polarJac q).det := by
    rw [det_polarJac]
    exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ hq.1.ne') (cos_pos hq).ne')))
  apply inverse (by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (w.mul u).mul w)
  have r := abs_le.mp hr
  have r' : |q 2| ≤ 4 := abs_le.mpr ⟨by karith [r.1], by karith [r.2]⟩
  have e := bmul (bmul (x := (polarJac q)ᵀ) (fun i j => jac r' j i) close) (jac r')
  have w0 : KerrK.rplus 0 < q 2 := by
    rw [KerrK.rplus, zero_pow (by decide), sub_zero, K.sqrt_one]
    karith [r.1]
  rw [mul_sub, sub_mul, sch (by rw [srad_polar hq]; karith [r.1]),
    KerrK.polar_bl (by rw [abs_zero]; karith) hq w0] at e
  intro i j
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (e i j) (polar_sq hy hr i j)).trans (by karith))

end

section
open Ultra RSky Stage Stage.Scenario Harbor AxK
variable [Request] [Design] [Forecast] [Block]
variable [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
open Calendar (slip)

/-! ## Orders of the thicknesses -/

local notation "D" => scenario.d

theorem pow_pos' (r : ℝ) : 0 < scenario.pow r := (Calendar.read_power r).2.pos

theorem sum (u v : ℝ) : scenario.pow (u+v) = scenario.pow u * scenario.pow v := by

  exact (Calendar.read_power _).1.eq
    ((Calendar.read_power u).1.mul (Calendar.read_power v).1)
    (.of_forall (Real.rpow_add Calendar.visit_d_pos ..))

theorem dpow (n : ℕ) : D ^ n = scenario.pow n :=
  (Calendar.scale_read.pow n).eq (Calendar.read_power _).1
    (.of_forall (Real.rpow_natCast _ _).symm)

theorem margin {u v : ℝ} (h : u + 10 ≤ v) :
    scenario.pow v ≤ 0.001 * scenario.pow u := by
  rw [← sub_add_cancel v u, sum]
  exact mul_le_mul_of_nonneg_right (pow_small (by linarith only [h])).2 (pow_pos' u).le

theorem tiny {u : ℝ} (h : 60 ≤ u) : scenario.pow u ≤ 1e-16 := by
  karith [margin (u := 50) (v := u) (by linarith only [h]),
          margin (u := 40) (v := 50) (by norm_num),
          margin (u := 30) (v := 40) (by norm_num),
          margin (u := 20) (v := 30) (by norm_num),
          margin (u := 10) (v := 20) (by norm_num),
          (pow_small (r := 10) le_rfl).2]

theorem tiny_spin : scenario.s ≤ 1e-16 :=
  spin.trans_le (tiny (by price []))

theorem gap : scenario.gap = scenario.s * scenario.pow (s 271) := by
  rw [spin]
  exact sum ..

theorem margin271 : scenario.pow (s 271) ≤ 0.001 * scenario.pow (s 270) :=
  margin (by price [])

/-! ## Positions at the top -/

public abbrev world (z : KV 4) := polar (Vane.full scenario z)
public abbrev spot (z : KV 4) := Vane.worldPt scenario z

local notation "Q" => Vane.full scenario

structure Place (z : KV 4) : Prop where
  lo : 0.24 - scenario.pow (s 271) ≤ z 2
  hi : z 2 ≤ 1.3
  north : |z 3| ≤ 1.52

variable {b : Vane} {z : KV 4}

theorem place (d : b.d = D) (h : b.Top z) : Place z := by
  have h₂ := h.1
  rw [d, dpow] at h₂
  exact ⟨by karith [margin (u := s 271) (v := s 273) (by price []),
    pow_pos' (s 271), h₂], h.2.1,h.2.2⟩

namespace Place

variable (p : Place z)
include p

theorem top : (0.2395:K) ≤ z 2 := by
  karith [p.lo,tiny (u := s 271) (by price [])]

theorem gap16 : |Q z 2 - 3| ≤ 1e-14 := by
  change |3 + scenario.s * z 2 - 3| ≤ _
  rw [abs_le]
  exact ⟨by karith [spin_small.1,p.top * spin_small.1], by karith [p.hi*spin_small.1,tiny_spin]⟩

theorem rad : Q z 2 ∈ Set.Icc (2.9:K) 3.1 :=
  ⟨by karith [(abs_le.mp p.gap16).1], by karith [(abs_le.mp p.gap16).2]⟩

theorem lat : |Q z 3| ≤ 1.52 := p.north

theorem dom : Q z ∈ polarDom := by
  have e : 157/50 < K.pi := by
    have h : (157:ℝ)/50 < Real.pi := by karith [Real.pi_gt_d2]
    simpa only [K.pi,map_div₀,map_ofNat] using K.real_strictMono h
  exact ⟨by karith [p.rad.1], by karith [p.lat,e]⟩

theorem belt (k) : (Q z,k) ∈ phaseBelt :=
  ⟨⟨by karith [p.rad.1],by karith [p.rad.2]⟩, by karith [p.lat]⟩

theorem band [CartTheory] {k} (hk : ExactPrice 0 k) :
    spot z k ∈ Plate.band :=
  (CartTheory.laws.band _ (p.belt k)).mpr hk

variable [AxK.Theory]

open Silo
theorem R [Aperture] [Vista] : hall.R (world z) = z 2 := by
  change (srad (polar (Q z)) - 3) / scenario.s = _
  rw [srad_polar p.dom, div_eq_iff spin_small.1.ne']
  change 3 + scenario.s * z 2 - 3 = _
  ring

variable [Bell] [AlmanacTables] [Morn] [Shed]

omit [AxK.Theory] in
theorem high {x} (s : scenario.Safe) (h : srad x = Q z 2) :
    3 + scenario.height (sdir x) + 20 * scenario.gap ≤ srad x := by
  have r : srad x ≠ 0 := by karith [h,p.rad.1]
  have rr : srad x ^ 2 = ksp x ⬝ᵥ ksp x :=
    K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have u : sdir x ⬝ᵥ sdir x = 1 := by
    unfold sdir
    rw [smul_dotProduct, dotProduct_smul, ← rr, sq, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel_left₀ r, inv_mul_cancel₀ r]
  rw [gap,h]
  change _ ≤ 3 + scenario.s * z 2
  karith [(s.height_size _ u).2,p.lo*spin_small.1,
    margin271*spin_small.1, pow_pos' (ADS.s 270) * spin_small.1]

theorem bay (s : scenario.Safe) (t) : shiftT t (world z) ∈ scenario.bay := by
  have r := (srad_shiftT t (world z)).trans (srad_polar p.dom)
  exact ⟨by karith [r,p.rad.1],
    by karith [p.high s r,inlet.1], by karith [r,p.rad.2]⟩

variable [Vista]

theorem entry (s : scenario.Safe) (v) :
    sun v (world z) = scenario.shed (shiftT (advance v) (world z)) :=
  sun_eq inlet.1 _ _ (p.high s (srad_polar p.dom))
    (by rw [srad_polar p.dom]; exact p.gap16.trans (by karith))

theorem day (s : scenario.Safe) (v) :
    Vane.sun scenario (slip 0) v (Q z) =
      (polarJac (Q z))ᵀ * sun v (world z) * polarJac (Q z) := by
  have a : Vane.phase (slip 0) v / scenario.slow = advance v := by
    by_cases zero : (slip 0).age = 0 <;> simp [Vane.phase,advance,zero]
  simp only [Vane.sun,chart,a,jac_polar,polar_shiftT,p.entry s]
  rfl

theorem energy [CartTheory] (s : scenario.Safe) (v k) :
    Vane.energy scenario (slip 0) v z k =
      root (sun v (world z)) (spot z k).2 := by
  rw [Vane.energy,p.day s]
  exact (CartTheory.laws.root (Q z,k) p.dom _).symm

theorem healthy (s : scenario.Safe) (t : Sun.Usable) (v) :
    Healthy (sun v (world z)) := by
  rw [p.entry s]
  refine t.shedHealthy (p.bay s _) ?_
  rw [srad_shiftT, srad_polar p.dom]
  karith [p.rad.2]

theorem close [GenericTheory] (s : scenario.Safe) (v i j) :
    |(sun v (world z) - Screen.schwarz 1 (world z)) i j| ≤ 1e-13 := by
  have e := s.close _ (p.bay s (advance v)) 0 (by decide) 0 (by rw [Cart.size_zero]; exact zero_le_one)
  rw [iterZ_zero,Pi.sub_apply,←p.entry s] at e
  have same (x t) : Screen.schwarz 1 (shiftT t x) = Screen.schwarz 1 x := by
    simp only [Screen.schwarz,sdir,srad,shiftT,ksp_ktx]
  rw [same] at e
  exact (BigZ.abs_entry_le_size _ i j).trans (e.trans ((tiny (by price [])).trans (by karith)))

theorem charge [CartTheory] [GenericTheory] [KerrK.Theory]
    (s : scenario.Safe) (t : Sun.Usable) (v) (w : |z 3| ≤ 1e-14)
    {k} (hk : Vane.Halo k) :
    |root (sun v (world z)) (spot z k).2 - 1 / K.sqrt 27| ≤ 3e-4 := by
  unfold spot Vane.worldPt
  rw [CartTheory.laws.root (Q z,k) p.dom]
  exact contact hk.1 hk.2.1 hk.2.2
    (aligned p.dom w p.gap16 (isUnit_iff_ne_zero.mpr (p.healthy s t v).det_neg.ne) (p.close s v))

end Place

theorem collar_y (d : b.d = D) (h : b.Collar z) : |z 3| ≤ 1e-14 := by
  have h₂ := h.2
  rw [d, dpow] at h₂
  karith [h₂, tiny (u := s 271) (by price [])]

omit [Request] [Design] [Forecast] [Block] [Script] [Desk] [Desk.Compact] [Scenario] in
theorem ktx_back [AxK.Theory] {q} (hq : q ∈ polarDom) (k : KV 3) (t : K) :
    (polarJac q)ᵀ *ᵥ ktx t (Plate.toCart (q,k)).2 = ktx t k := by
  let v := (polarJac q)⁻¹ᵀ *ᵥ ktx 0 k
  have e : (polarJac q)ᵀ *ᵥ v = ktx 0 k := by
    have u : IsUnit (polarJac q).det := by
      rw [det_polarJac]
      exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr
        (mul_ne_zero (pow_ne_zero _ hq.1.ne') (cos_pos hq).ne')))
    unfold v
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ u,
      Matrix.transpose_one, Matrix.one_mulVec]
  funext i
  cases i using Fin.cases with
  | zero =>
    have u : (polarJac q)ᵀ 0 = Pi.single 0 1 := by funext j; fin_cases j <;> rfl
    rw [Matrix.mulVec,u,single_dotProduct,one_mul,ktx_zero,ktx_zero]
  | succ i =>
    rw [ktx_succ,←ktx_succ 0 k,←e]
    have z : (polarJac q)ᵀ i.succ 0 = 0 := by fin_cases i <;> rfl

    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Fin.sum_univ_succ (n := 3)]
    simp only [z,zero_mul,ktx_succ]
    rfl

/-! ## Converting probe momenta -/

def stop (z : KV 4) := Function.update (Q z) 0 0

theorem arc_stop {f : K → KV 4} (hf : Arc f) :
    Arc (fun t => stop (f t)) := by
  intro i
  fin_cases i
  · exact Arc.const 0
  · exact hf.apply 1
  · exact (Arc.const 3).add ((Arc.const scenario.s).mul (hf.apply 2))
  · exact hf.apply 3

theorem high_stop (fee : 0 ≤ b.angularFee) {v w z'}
    (h : b.Wind v w z z') : High 0 (stop z' - stop z) := by
  have g : 0 ≤ b.fee := fee.trans (le_max_right ..)
  rw [high_pi_iff]
  intro i
  fin_cases i
  · change High _ (0-0 : K)
    rw [sub_self]
    exact .zero
  · exact h.1.2.2.1.mono fee
  · change High _ ((3+scenario.s * z' 2) - (3+scenario.s * z 2))
    rw [add_sub_add_left_eq_sub,←mul_sub]
    have s : Price 0 scenario.s := Price.one.of_abs_le
      (by rw [abs_one,abs_of_pos spin_small.1]; karith [spin_small.2])
    simpa using s.mul_high (h.1.2.2.2.1.mono g)
  · exact h.1.2.2.2.2.mono g

theorem arc_k [CartTheory] (d : b.d = D) (fee : 0 ≤ b.angularFee)
    {v : K → K} {f : K → KV 4} {k : K → KV 3}
    (g : (fun t => (v t,f t)) ∈ b.probes) (h : Arc k)
    (hz : ∀ t ∈ delta, High b.fee (k t - k 0)) :
    Arc (fun t => (spot (f t) (k t)).2) := by
  have belt : (stop (f 0),k 0) ∈ phaseBelt :=
    (place d (g.2 0 High.zero).1.1).belt (k 0)
  refine (CartTheory.laws.hol _ belt ((arc_stop g.1.snd).pair h) ?_).snd
  intro t ht
  rw [disc_prod]
  exact ⟨mem_disc.mpr (high_stop fee (g.2 t ht).2.2.2),
    mem_disc.mpr ((hz t ht).mono (fee.trans (le_max_right ..)))⟩

public theorem scenario_dw : scenario.dw = Calendar.dw := by
  dsimp only [scenario]
  split
  · exact (Calendar.dw_late (by assumption)).symm
  · exact (Calendar.dw_early (by assumption)).symm

variable [Bell] [AlmanacTables]

theorem fee [Forecast.Ready] (dw : b.dw = scenario.dw) (n : b.now = slip 0)
    (m : lane = .main) : 0 ≤ b.angularFee := by
  unfold Vane.angularFee Vane.hubFee
  split
  · rw [dw,scenario_dw]
    exact mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)
  · rw [n]
    exact mul_nonneg (by norm_num) (Calendar.wide_pos m Calendar.today.next).le

theorem needed (n : b.now = slip 0) (m : lane = .main)
    {l l' v} (le : l ≤ l') (h : b.Needed l v z) : b.Needed l' v z := by
  refine ⟨h.1,fun c => (h.2 c).trans (mul_le_mul_of_nonneg_right le ?_)⟩
  rw [n]
  exact (Calendar.stamp_wide m Calendar.today.next).pos.le

public theorem tick {j} (hj : IntK j) :
    scenario.Time (j * Vane.tick scenario (slip 0)) := by
  refine ⟨j,hj,?_⟩
  unfold Vane.tick
  split
  · exact .inr ⟨by rw [scenario_dw, Calendar.dw_early (Calendar.today.early (by omega))], rfl⟩
  · exact .inl rfl

open Silo
variable [Vista] [Morn] [Shed]

/-- Rule from the chamber's sun. -/
public theorem rule [Aperture] [AxK.Theory] (d : b.d = D)
    {g : K → Cloth K} (r : b.Rule scenario.s (fun v => chart polar (g v)))
    (same : ∀ v x, 0.2395 ≤ hall.R x → g v x = sun v x)
    (s : scenario.Safe) :
    b.Rule scenario.s (Vane.sun scenario (slip 0)) := by
  intro v z hr hy
  have p : Place z := by
    rw [d,dpow] at hr
    have hz := abs_le.mp hr
    exact ⟨by karith [hz.1], by karith [hz.2,tiny (u := ADS.s 271) (by price [])],
      by rw [hy,abs_zero]; karith⟩
  have c : Vane.sun scenario (slip 0) v (Q z) = chart polar (g v) (Q z) := by
    rw [p.day s,chart,jac_polar,same v _ (show 0.2395 ≤ hall.R (world z) from p.R.symm ▸ p.top)]
  unfold Vane.full at c
  rw [c]
  exact r v z hr hy

end

/-! ## Using the reading through upper probes -/

open RSky Stage Stage.Scenario Harbor AxK Silo Plate Radial Marshal

section
variable [Zoom]

/-- A through-probe condition on glass. -/
@[expose] public def Cone (x p : KV 4) : Prop :=
  ∃ q ∈ polarDom, ∃ p' : KV 4,
    High 0 (x - polar q) ∧ High 0 (p - p') ∧
      let k := (polarJac q)ᵀ *ᵥ p'
      |k 0 + 1 / K.sqrt 27| ≤ 0.001 ∧
        |k 1 + 0.24| ≤ 0.001 ∧ |k 2| ≤ 0.001 ∧
        |(|k 3|) - K.sqrt (1 - 0.24^2)| ≤ 0.001

end

variable [Request] [Design] [Forecast] [Zoom]

public structure Clearing (d : Docket) (v : K) (x : KV 4) : Prop where
  black : ∃ U, x ∈ U ∧ Avg.Wide d.top U ∧
    ∀ s, ∀ a ∈ d.cells s, Black (d.stave s a v) U

public structure Wind [Pen.Press] [Pen.Chief] (a : Booth) (f : K → K × KV 4) : Prop where
  probe : Arc (fun t => a.g (f t))
  breeze : ∃ P, f ∈ P ∧ a.d.Breeze a.i a.patched P
  glides (p : K → KV 4) : Arc p →
    (∀ t ∈ delta, ExactPrice 0 (p t) ∧ Cone (f t).2 (p t)) → a.d.Glides f p

variable [Block] [Script] [Desk] [Desk.Compact] [Scenario]

public abbrev image (f : K → K × KV 4) : K → K × KV 4 :=
  fun t => ((f t).1,world (f t).2)

variable [Aperture] [Vista]

/-- At the top one can use the upper graph directly. -/
public theorem needed_radius [AxK.Theory] {b : Vane} (d : b.d = scenario.d)
    {v z l} (h : b.Needed l v z) : hall.R (world z) ∈ Set.Icc 0.2395 1.3 :=
  let p := place d h.1
  p.R.symm ▸ And.intro p.top p.hi

variable [Pen.Press] [Pen.Chief] [Bell] [AlmanacTables] [Lamp] [Morn] [Shed]

attribute [local instance] Scenario.calendar
open Calendar (slip)
local notation "Y" => slip 0

public structure Portrait (b : Vane) (a : Booth) (H : Family K) : Prop
    extends b.Launches scenario Y (slip 1) where
  main : lane = .main
  eligible : ∃ w, a.Eligible w
  year : a.y = (Y).year
  close : Price a.y.sweepStart (a.g - Function.uncurry sun)
  see {v z} : b.Needed 53.6 v z → a.d.alpha (v,world z) = 1 ∧
    ∀ t, scenario.Time t → ∀ k, ExactPrice 0 k →
      H v (shiftT t (world z),k) = a.light v (world z,k)
  vacant {v z} : b.Needed 0 v z →
    a.g (v,world z) = sun v (world z) ∧ Clearing a.d v (world z)
  wind : ∀ f ∈ b.probes, Wind a (image f)

omit [Aperture]

abbrev N (a : Booth) (v : K) := Prize.N (a.roll v).bed

namespace Portrait
variable {b : Vane} {a : Booth} {H : Family K} {z : KV 4} {v : K} {k : KV 3}
  (p : Portrait b a H)
include p

local notation "E" => Vane.energy scenario Y

theorem unpatch (h : b.Needed 53.6 v z) :
    a.patched (v,world z) = a.g (v,world z) :=
  Docket.patch_eq (p.see h).1 _

variable [CartTheory]

theorem band (h : b.Needed 53.6 v z) (hk : ExactPrice 0 k) :
    spot z k ∈ Plate.band :=
  (place p.d h.1).band hk

variable [AxK.Theory]

theorem exact (h : b.Needed 53.6 v z) (hk : ExactPrice 0 k) :
    H v (spot z k) = a.light v (spot z k) := by
  have e := (p.see h).2 0 ⟨0,IntK.zero,.inl (zero_mul _).symm⟩ _ (p.band h hk)
  rw [shiftT_zero] at e
  exact e

theorem shift (h : b.Needed 53.6 v z) (hk : ExactPrice 0 k) {j} (hj : IntK j) :
    H v (spot (shiftT (j*b.τ) z) k) = H v (spot z k) := by
  rw [p.exact h hk]
  let t := j*b.τ
  suffices f : world (shiftT t z) = shiftT t (world z) by
    have per : scenario.Time t := by dsimp [t]; rw [p.τ]; exact tick hj
    have e := (p.see h).2 t per _ (p.band h hk)
    rw [← f] at e
    exact e
  rw [world,world,←polar_shiftT]
  congr 1
  funext i; fin_cases i <;> rfl

variable [Warden.LowTheory] [Legacy] [Stable] [SunTheory]

theorem bare (h : b.Needed 53.6 v z) (hk : ExactPrice 0 k) :
    Price a.y.sweepStart
      (N a v (spot z k) - root (sun v (world z)) (spot z k).2) := by
  have pc := place p.d h.1
  obtain ⟨w,e⟩ := p.eligible
  refine (pc.healthy (Stable.safe p.main) (SunTheory.main p.main) _).root_lip
    (e.healthy _) (p.band h hk) ?_
  change Price _ (a.patched (v,world z) - _)
  rw [p.unpatch h]
  exact p.close (v,world z)

section
variable [Foyer.FrameTheory] [ShellTheory] [Marshal.Theory]

theorem nearer (h : b.Needed 53.6 v z) (hk : ExactPrice 0 k) :
    Price ((Y).f * c 135) (H v (spot z k) - E v z k) := by
  rw [p.exact h hk,(place p.d h.1).energy (Stable.safe p.main)]
  obtain ⟨w,e⟩ := p.eligible
  exact (((e.clear.film.frame v).price_read (p.band h hk)).mono
    (by rw [p.year]; eprice [(slip 0).pos])).sub_trans
      ((p.bare h hk).mono (by rw [p.year]; eprice [(slip 0).pos]))

omit [SunTheory] in
theorem sunlit (h₀ : b.Needed 0 v z) (hk : ExactPrice 0 k) :
    H v (spot z k) = E v z k := by
  have h := needed p.now p.main (show (0:K) ≤ 53.6 by karith) h₀
  obtain ⟨eq, ⟨U,xu,wide,dark⟩⟩ := p.vacant h₀
  obtain ⟨w,e⟩ := p.eligible
  rw [p.exact h hk,(place p.d h.1).energy (Stable.safe p.main),←eq,←p.unpatch h]
  exact (e.good v).blank (p.band h hk) ((e.paid.blackout v U wide dark).2 _ xu)

end

theorem cone [KerrK.Theory] [GenericTheory] (h : b.Needed 53.6 v z) (col : b.Collar z)
    (hk : ExactPrice 0 k) (small : Vane.Halo k) {c : K} (hc : High 0 c) :
    Cone (world z) (ktx (-N a v (spot z k) + c) (spot z k).2) := by
  have pc := place p.d h.1
  refine ⟨_,pc.dom,ktx (-root (sun v (world z)) (spot z k).2) (spot z k).2,?_,?_,?_⟩
  · rw [world,sub_self]
    exact .zero
  · rw [← ktx_sub, sub_self, neg_add_eq_sub]
    refine High.ktx ?_ .zero
    rw [sub_sub,←sub_eq_add_neg]
    exact hc.sub ((p.bare h hk).high (by eprice [a.y.pos]))
  · dsimp only
    unfold spot Vane.worldPt
    rw [ktx_back pc.dom, ktx_zero]

    rw [neg_add_eq_sub,abs_sub_comm]
    exact ⟨(pc.charge (Stable.safe p.main) (SunTheory.main p.main) _ (collar_y p.d col)
      small).trans (by karith),
      small.1.trans (by karith), small.2.1.trans (by karith), small.2.2.trans (by karith)⟩

variable [KerrK.Theory] [GenericTheory] [ArcTheory] [Marshal.Theory] [Foyer.FrameTheory]
  [Forecast.Ready]

theorem probes {f : K → K × KV 4} {q : K → KV 3}
    (hf : f ∈ b.probes) (hq : Arc q)
    (h : ∀ t ∈ delta, ExactPrice 0 (q t) ∧ Vane.Halo (q t) ∧ High b.fee (q t - q 0)) :
    Arc (fun t => H (f t).1 (spot (f t).2 (q t))) := by
  let z t := spot (f t).2 (q t)
  have need t (ht : t ∈ delta) := (hf.2 t ht).1
  have k : Arc (fun t => (z t).2) :=
    arc_k p.d (fee p.dw p.now p.main) hf hq (fun t ht => (h t ht).2.2)
  have hz t (ht : t ∈ delta) : z t ∈ Plate.band := p.band (need t ht) (h t ht).1
  have wind := p.wind _ hf
  obtain ⟨w,e⟩ := p.eligible
  have n : Arc (fun t => N a (f t).1 (z t)) := by
    have g : Arc (fun t => a.patched (image f t)) :=
      wind.probe.congr (fun _ ht => (p.unpatch (need _ ht)).symm)
    exact g.opticRoot k (fun _ _ => e.healthy _) hz
  let frame t := e.clear.film.frame (f t).1
  refine (top_arc (fun t _ => (frame t).shell) hz n ?_).congr
    (fun _ ht => (p.exact (need _ ht) (h _ ht).1).symm)
  intro c hc high
  have pos : 0 < 10 * a.gauge w := mul_pos (by norm_num) (frame 0).width_pos

  let u t := ktx (-N a (f t).1 (z t) + c t) (z t).2
  have a' : Arc u := (n.neg.add hc).ktx k
  have au t (ht : t ∈ delta) : ExactPrice 0 (u t) :=
    Prize.hang_band (hz t ht)
      (((frame t).exact_N (hz t ht)).price.neg.add ((high t ht).mono pos.le))
  obtain ⟨P,mem,br⟩ := wind.breeze
  refine br.energy mem a' au (wind.glides _ a' (fun t ht => ⟨au t ht,?_⟩))
  exact p.cone (need t ht) (hf.2 t ht).2.1 (h t ht).1 (h t ht).2.1 ((high t ht).high pos)

/-- From the image of the wide reading to optical exposure. -/
public theorem clear [ShellTheory] {h : Hall K} :
    b.Clear scenario Y (slip 1) h H where
  toLaunches := p.toLaunches
  close _ _ _ n hk := (p.nearer n hk.1).mono (by eprice [(slip 0).pos])
  closer _ _ _ n hk := p.nearer (needed p.now p.main (by karith) n) hk.1
  pure _ _ _ n hk := p.sunlit n hk.1
  period _ _ _ _ n hk := p.shift n hk.1
  probes _ _ _ g q f := p.probes g q (fun t ht => ⟨(f t ht).1.1,(f t ht).2⟩)

end Portrait

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Iris
