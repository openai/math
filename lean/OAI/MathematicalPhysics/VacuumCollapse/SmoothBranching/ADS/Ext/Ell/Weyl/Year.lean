module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Normal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Cartesian ascent

A smooth Cartesian germ, through axis and both sides of infinity.
We lift the *error* left after the two-term expansion, by expressing
it in elementary tensor forms with even coefficients on the meridian.
We also deduce the actual vacuum equation in the physical region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Ultra
open scoped _root_.ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open _root_.Filter Topology
open scoped FastInstances.Normed

open Drum Egg Post Sight Basecoat Ax
open scoped Matrix

abbrev Face := ℝ × X
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {k : WithTop ℕ∞}

/-! ### Forms and rotations -/

namespace Loom
open Matrix (vecMulVec)

def sqr (v : Z) : Quad := vecMulVec v v
def cross (v w : Z) : Quad := vecMulVec v w + vecMulVec w v
def floor : Quad := 1 - sqr dt

lemma symm_sqr (v) : (sqr v).IsSymm := Matrix.transpose_vecMulVec ..
lemma symm_cross (v w) : (cross v w).IsSymm := by
  simp [Matrix.IsSymm, cross, Matrix.transpose_vecMulVec, add_comm]

lemma symm_floor : floor.IsSymm :=
  (show (1:Quad).IsSymm from Matrix.transpose_one).sub (symm_sqr _)

def dz : Z := vec4 0 0 0 1
def ray (n : X) : Z := tx 0 n
def H (n : X) := ray n - n 2 • dz
def az (n : X) := axis (ray n)

lemma cd_outer {v w : E → Z}
    (hv : ContDiffAt ℝ k v x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun y => vecMulVec (v y) (w y)) x :=
  contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hw j)

lemma cd_sqr {v : E → Z} (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun y => sqr (v y)) x :=
  cd_outer hv hv

lemma cd_cross {v w : E → Z} (hv : ContDiffAt ℝ k v x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun y => cross (v y) (w y)) x :=
  (cd_outer hv hw).add (cd_outer hw hv)

variable {n : E → X} (hn : ContDiffAt ℝ k n x)

include hn in
lemma cd_ray : ContDiffAt ℝ k (fun y => ray (n y)) x :=
  contDiffAt_const.tx hn

include hn in
lemma cd_H : ContDiffAt ℝ k (fun y => H (n y)) x :=
  (cd_ray hn).sub ((contDiffAt_pi.mp hn 2).smul contDiffAt_const)

include hn in
lemma cd_az : ContDiffAt ℝ k (fun y => az (n y)) x :=
  contDiff_axis.contDiffAt.comp x (cd_ray hn)

def twirl (t : ℝ) (x : X) := sp (Ax.rot t (ray x))

variable (t : ℝ)

lemma twirl_2 (x) : twirl t x 2 = x 2 := rfl

lemma twirl_sp (x : Z) : sp (Ax.rot t x) = twirl t (sp x) :=
  vecExt3 rfl rfl rfl

lemma rad_twirl (x : X) : rad (twirl t x) = rad x :=
  (srad_rot t (ray x)).trans (congrArg _ (sp_tx 0 x))

lemma post_twirl (x : X) : post (twirl t x) = post x := by
  have e : rho (twirl t x) = rho x := by
    rw [rho_eq, rho_eq]; exact cylrad_rot t (ray x)
  rw [post, post, e, twirl_2]

lemma twirl_smul (s : ℝ) (x : X) : twirl t (s • x) = s • twirl t x := by
  apply vecExt3
  · change _ * (s*x 0) - _ * (s*x 1) = s*(_*x 0 - _*x 1)
    ring
  · change _ * (s*x 0) + _ * (s*x 1) = s*(_*x 0 + _*x 1)
    ring
  · rfl

lemma ray_twirl (x) : ray (twirl t x) = rotM t *ᵥ ray x := by
  rw [rotM_mulVec]
  exact ext4 rfl rfl rfl rfl

lemma dt_rot : dt = rotM t *ᵥ dt := by simp [dt, Ax.rot]

lemma dz_rot : dz = rotM t *ᵥ dz := by simp [dz, Ax.rot]

lemma H_twirl (x) : H (twirl t x) = rotM t *ᵥ H x := by
  rw [H, H, twirl_2, ray_twirl, Matrix.mulVec_sub, Matrix.mulVec_smul, ← dz_rot]

lemma az_twirl (x) : az (twirl t x) = rotM t *ᵥ az x := by
  rw [az, ray_twirl, az]
  apply ext4 <;> simp [axis, Ax.rot] <;> ring

lemma exists_twirl (x : X) : ∃ t y, x = twirl t (wire y) := by
  obtain ⟨t, p, hc, hs⟩ := Harmonic.polar (x 0) (x 1)
  refine ⟨t, ![p, x 2], vecExt3 ?_ ?_ rfl⟩
  · change _ = C t * p - _ * 0
    rw [hc, mul_zero, sub_zero]
  · change _ = S t * p + _ * 0
    rw [hs, mul_zero, add_zero]

def Leads (u a b : Quad) : Prop := b = u*a*uᵀ

namespace Leads
variable {u a b c d : Quad}

lemma add (h : Leads u a b) (k : Leads u c d) : Leads u (a+c) (b+d) := by
  rw [h, k, Leads, mul_add, add_mul]
lemma sub (h : Leads u a b) (k : Leads u c d) : Leads u (a-c) (b-d) := by
  rw [h, k, Leads, mul_sub, sub_mul]

lemma smul (h : Leads u a b) (r : ℝ) : Leads u (r • a) (r • b) := by
  rw [h]; simp [Leads]

variable {v w v' w' : Z}

lemma outer (hv : v' = u *ᵥ v) (hw : w' = u *ᵥ w) :
    Leads u (vecMulVec v w) (vecMulVec v' w') := by
  rw [hv, hw, Leads, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

lemma square (hv : v' = u *ᵥ v) : Leads u (sqr v) (sqr v') := outer hv hv

lemma crossed (hv : v' = u *ᵥ v) (hw : w' = u *ᵥ w) :
    Leads u (cross v w) (cross v' w') :=
  (outer hv hw).add (outer hw hv)

lemma floor_rot : Leads (rotM t) floor floor := by
  refine Leads.sub (a := 1) (b := 1) ?_ (square (dt_rot t))
  rw [Leads, mul_one, transpose_rotM, ← rotM_add, add_neg_cancel, rotM_zero]

lemma commute {r} (h : Leads u a b)
    (hc : Leads r a c) (hd : Leads r b d) (hr : r*u = u*r) :
    Leads u c d := by
  rw [hc, hd, h, Leads]
  simp only [← mul_assoc, hr]
  rw [mul_assoc _ uᵀ, ← Matrix.transpose_mul, hr, Matrix.transpose_mul,
    ← mul_assoc]

lemma det (h : Leads u a b) (hu : u.det*u.det = 1) : b.det = a.det := by
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, hu, one_mul]

lemma det_swap (h : Leads swap a b) : b.det = a.det :=
  h.det (by rw [← Matrix.det_mul, swap_sq, Matrix.det_one])

lemma det_rot {z} (h : Leads (rotM z) a b) : b.det = a.det :=
  h.det (by rw [det_rotM, one_mul])

end Leads

/-- Switched to Cartesian order, meridian coefficient matrix. -/
def staff (a b c d e f : ℝ) : Quad :=
  rows4
    (vec4 a 0 f 0)
    (vec4 0 d 0 e)
    (vec4 f 0 b 0)
    (vec4 0 e 0 c)

def parity : Quad := Matrix.diagonal (vec4 1 (-1) (-1) (-1))

lemma parity_comm : rotM t * parity = parity * rotM t := by
  ext i j
  rw [parity, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [rotM]

lemma parity_staff (a b c d e f) : Leads parity (staff a b c d e f) (staff a b c d e (-f)) := by
  rw [Leads, parity, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [staff]

/-- Entry at (0,0), (1,1), (3,3), (2,2), (2,3), (0,1). -/
def reading (g : Quad) := staff (g 0 0) (g 1 1) (g 3 3) (g 2 2) (g 2 3) (g 0 1)

lemma reading_opposite (g : Quad) :
    Leads parity (reading g) (reading (EE.pull Flip.opposite.robe g)) := by
  rw [reading, reading, Flip.robe_diag]
  simpa only [pull_diag, vec4_0, vec4_1, vec4_2, vec4_3, Flip.opposite, neg_mul_neg, neg_mul,
    mul_neg, one_mul, mul_one, neg_neg] using parity_staff (g 0 0) (g 1 1) (g 3 3) (g 2 2) (g 2 3) (g 0 1)

end Loom

open Loom

namespace Neat

variable {g : Mantle} {y : P} (h : Neat g y)
include h

lemma read : EE.pull swap (g y) = reading (g y) := by
  have f (i j) : g y (Orbit.fib i) (Orbit.bas j) = 0 :=
    congrArg (fun z => z i j) h.mixed
  have e (i j) : g y (Orbit.bas j) (Orbit.fib i) = 0 :=
    (h.symm.apply _ _).trans (f i j)
  ext i j
  rw [pull_swap]
  fin_cases i <;> fin_cases j <;> try rfl
  · exact f 0 0
  · exact f 0 1
  · exact e 0 0
  · exact e 1 0
  · exact h.symm.apply 0 1
  · exact f 1 0
  · exact f 1 1
  · exact e 0 1
  · exact h.symm.apply 2 3
  · exact e 1 1

lemma parity_read : Leads parity (reading (g y)) (reading (g (-y))) := by
  rw [← Flip.antipode, h.flip]; exact reading_opposite _

/-- The three quantities that need division. -/
def gap (a : Quad) := a 2 2 - a 1 1

lemma west :
    let z := Flip.west.run y
    (g z 0 0 = g y 0 0 ∧ g z 1 1 = g y 1 1 ∧ g z 3 3 = g y 3 3) ∧
    gap (g z) = gap (g y) ∧ g z 2 3 = -g y 2 3 ∧ g z 0 1 = -g y 0 1 := by
  simp [gap, h.flip, Flip.robe_diag, pull_diag, Flip.west]

omit h in
lemma west_fixed (hp : y 0 = 0) : Flip.west.run y = y := by
  ext i; fin_cases i <;> simp [hp, Flip.west]

lemma axis_zero (hp : y 0 = 0) :
    gap (g y) = 0 ∧ g y 2 3 = 0 ∧ g y 0 1 = 0 := by
  have e := h.west.2.2
  rw [west_fixed hp] at e
  exact ⟨sub_eq_zero.mpr (h.axis hp).symm, by linarith [e.1], by linarith [e.2]⟩

end Neat

namespace Loom

lemma parity_of {f : X → Quad} {g : Mantle}
    (ht : ∀ t z, Leads (rotM t) (f z) (f (twirl t z)))
    (hn : ∀ y, rad y = 1 → Neat g y)
    (hw : ∀ y, rad y = 1 → f (wire y) = reading (g y))
    {z} (hz : rad z = 1) : Leads parity (f z) (f (-z)) := by
  obtain ⟨t, y, rfl⟩ := exists_twirl z
  rw [rad_twirl, rad_wire] at hz
  have e : -twirl t (wire y) = twirl t (wire (-y)) := by
    rw [← neg_one_smul ℝ, ← twirl_smul, neg_one_smul]
    exact congrArg _ (vecExt3 rfl (neg_zero) rfl)
  rw [e]
  refine Leads.commute ?_ (ht _ _) (ht _ _) (parity_comm _)
  rw [hw _ hz, hw _ ((rad_neg _).trans hz)]
  exact (hn y hz).parity_read

abbrev Palette := (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ

def cloth (p : Palette) (n : X) : Quad :=
  p.1.1 • sqr dt + p.1.2.1 • (floor - sqr dz) +
    p.1.2.2 • sqr dz + p.2.1 • sqr (H n) +
    p.2.2.1 • cross (H n) dz + p.2.2.2 • cross dt (az n)

lemma symm_cloth (p n) : (cloth p n).IsSymm :=
  ((((((symm_sqr dt).smul _).add ((symm_floor.sub (symm_sqr dz)).smul _)).add
    ((symm_sqr dz).smul _)).add ((symm_sqr _).smul _)).add
    ((symm_cross ..).smul _)).add ((symm_cross ..).smul _)

lemma cd_cloth : ContDiff ℝ k (fun b : Palette × X => cloth b.1 b.2) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have l := (contDiffAt_fst (𝕜 := ℝ) (p := x) (n := k)).fst
  have r := (contDiffAt_fst (𝕜 := ℝ) (p := x) (n := k)).snd
  have h := cd_H (contDiffAt_snd (p := x) (n := k))
  exact (((((l.fst.smul contDiffAt_const).add
    (l.snd.fst.smul contDiffAt_const)).add
    (l.snd.snd.smul contDiffAt_const)).add (r.fst.smul (cd_sqr h))).add
    (r.snd.fst.smul (cd_cross h contDiffAt_const))).add
    (r.snd.snd.smul (cd_cross contDiffAt_const (cd_az contDiffAt_snd)))

lemma twirl_cloth (p t n) : Leads (rotM t) (cloth p n) (cloth p (twirl t n)) :=
  have hd := Leads.square (dz_rot t)
  ((((((Leads.square (dt_rot t)).smul _).add (((Leads.floor_rot t).sub hd).smul _)).add
    (hd.smul _)).add ((Leads.square (H_twirl t n)).smul _)).add
    ((Leads.crossed (H_twirl t n) (dz_rot t)).smul _)).add
    ((Leads.crossed (dt_rot t) (az_twirl t n)).smul _)

lemma ray_wire (y) : ray (wire y) = vec4 0 (y 0) 0 (y 1) := ext4 rfl rfl rfl rfl

lemma H_wire (y) : H (wire y) = vec4 0 (y 0) 0 0 := by
  apply ext4 <;> simp [H, dz, ray_wire]
  exact sub_self _

lemma az_wire (y) : az (wire y) = vec4 0 0 (y 0) 0 := by
  simp [az, ray_wire, axis]

lemma cloth_wire (p y) :
    cloth p (wire y) = staff p.1.1 p.1.2.1 p.1.2.2
      (p.1.2.1+p.2.1*y 0^2) (p.2.2.1*y 0) (p.2.2.2*y 0) := by
  rw [cloth, H_wire, az_wire]
  ext i j
  simp only [floor, sqr, cross, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, dt, dz]
  fin_cases i <;> fin_cases j <;> simp [staff, pow_two]

def needle : Pin Dial :=
  ⟨(ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ..),
    (0, ![1, 0]), rfl⟩

def reflect (q : Dial) := (q.1, Flip.west.run q.2)

lemma reflect_reflect (q) : reflect (reflect q) = q := by simp [reflect]

lemma reflect_p (q) : (reflect q).2 0 = -q.2 0 := by simp [reflect, Flip.west]

lemma reflect_fix {q} (hp : q.2 0 = 0) : reflect q = q := by rw [reflect, Neat.west_fixed hp]

lemma cd_reflect : ContDiff ℝ ω reflect :=
  contDiff_fst.prodMk (Flip.west.cd.comp contDiff_snd)

/-- Extract the p-odd part and divide out p. -/
def pluck (u : Dial → ℝ) := needle.div (fun q => (u q - u (reflect q)) / 2)

lemma pluck_mul (u q) : pluck u q * q.2 0 = (u q - u (reflect q)) / 2 := by
  rw [mul_comm]
  exact needle.cancel (f := fun r => (u r - u (reflect r)) / 2) (by
    intro hp; rw [reflect_fix hp, sub_self, zero_div])

lemma pluck_reflect (u q) : pluck u (reflect q) = pluck u q := by
  by_cases h : q.2 0 = 0
  · rw [reflect_fix h]
  apply mul_right_cancel₀ h
  have e := pluck_mul u (reflect q)
  rw [reflect_p, reflect_reflect, mul_neg] at e
  rw [pluck_mul]
  linarith

lemma pluck_div (u : Dial → ℝ) (q : Dial) (hz : q.2 0 = 0 → u q = 0)
    (he : u (reflect q) = u q) :
    pluck (needle.div u) q * q.2 0^2 = u q := by
  have e : q.2 0 * needle.div u q = u q := needle.cancel hz
  have er : (reflect q).2 0 * needle.div u (reflect q) = u (reflect q) :=
    needle.cancel (f := u) (a := reflect q) (by
      rw [he]
      intro h
      apply hz
      exact neg_eq_zero.mp ((reflect_p q).symm.trans h))
  rw [reflect_p, he] at er
  rw [sq, ← mul_assoc, pluck_mul]
  linear_combination e/2 + er/2

def palette (g : Dial → Quad) (q : Dial) : Palette :=
  ((g q 0 0, g q 1 1, g q 3 3),
    pluck (needle.div (fun r => Neat.gap (g r))) q,
    pluck (fun r => g r 2 3) q,
    pluck (fun r => g r 0 1) q)

def sail (g : Dial → Quad) (b : Face) :=
  cloth (palette g (b.1, post b.2)) b.2

lemma symm_sail (g b) : (sail g b).IsSymm := symm_cloth ..

lemma twirl_sail (g s t n) :
    Leads (rotM t) (sail g (s, n)) (sail g (s, twirl t n)) := by
  simpa [sail, post_twirl] using twirl_cloth (palette g (s, post n)) t n

variable {g : Dial → Quad} {s : ℝ} {y : P} (h : Neat (fun z => g (s, z)) y)

include h in
lemma palette_reflect : palette g (reflect (s, y)) = palette g (s, y) := by
  obtain ⟨e₁, e₂, e₃⟩ := h.west.1
  simp only [palette, pluck_reflect]
  simp [reflect, e₁, e₂, e₃]

include h in
lemma palette_wire : palette g (s, post (wire y)) = palette g (s, y) := by
  rw [post_wire]
  rcases le_total 0 (y 0) with hp | hp
  · rw [abs_of_nonneg hp]
    exact congrArg (fun z => palette g (s, z)) (by ext i; fin_cases i <;> rfl)
  · rw [abs_of_nonpos hp]
    simpa [reflect, Flip.run, Flip.west] using palette_reflect h

include h in
lemma sail_wire : sail g (s, wire y) = reading (g (s, y)) := by
  change cloth _ (wire y) = _
  rw [palette_wire h, cloth_wire]
  obtain ⟨ed, ee, ef⟩ := h.west.2
  have e := pluck_div (fun q => Neat.gap (g q)) (s, y) (fun hp => (h.axis_zero hp).1) ed
  simp only [palette]
  rw [e]
  rw [pluck_mul, pluck_mul]
  simp [reading, reflect, Neat.gap, ee, ef]

end Loom

/-! ### Smooth secants through the axis -/

variable {c : Warp} {Q : Prop} {q : Dial}

lemma Weave.pluck {f : Hy (Run → Dial → ℝ)} (hf : Weave Q c f q)
    (hr : Weave Q c f (reflect q)) : Weave Q c (fun i => pluck (f i)) q := by
  refine ((hf.sub (hr.comp (.analytic cd_reflect.contDiffAt) .self)).map
    (· / 2) (contDiff_id.div_const 2)).div_pin ?_
  intro i z _
  exact .of_forall fun hp => by rw [reflect_fix hp, sub_self, zero_div]

def Board {d : ℕ} (p : ℝ × V d) : Prop := p.1 ∈ span ∧ p.2 ≠ 0

lemma Board.blur {d : ℕ} {p : ℝ × V d} {z : Hy (ℝ × V d)}
    (h : Board p) (hz : z ≈ₛ p) : Ev (Board z) :=
  (hz.fst.ev (Ioo_mem_nhds h.1.1 h.1.2)).and (hz.snd.ne h.2)

lemma Board.reflect (h : Board q) : Board (reflect q) :=
  ⟨h.1, rad_pos_iff.mp ((rad_pos_iff.mpr h.2).trans_eq (Flip.west.rad_run _).symm)⟩

namespace Loom
variable {g : Hy (Run → Dial → Quad)}
variable (hg : ∀ {q}, Board q → Weave (q.1 ∈ through) c g q)
variable (hn : ∀ i, Ev (∀ s y, Board (s, y) → Neat (fun z => g i (s, z)) y))

include hg hn in
lemma weave_palette (hq : Board q) :
    Weave (q.1 ∈ through) c (fun i => palette (g i)) q := by
  have e {b} (hb : Board b) (j k) := (hg hb).map _ (contDiff_id.matrix_elem j k)
  have d {b} (hb : Board b) : Weave (b.1 ∈ through) c
      (fun i => needle.div (fun r => Neat.gap (g i r))) b := by
    refine ((e hb 2 2).sub (e hb 1 1)).div_pin ?_
    intro i z hz
    filter_upwards [hn i, hb.blur hz] with _ h hz hp
    exact ((h _ _ hz).axis_zero hp).1
  have r := hq.reflect
  exact ((e hq 0 0).pair ((e hq 1 1).pair (e hq 3 3))).pair
    (((d hq).pluck (d r)).pair
      (((e hq 2 3).pluck (e r 2 3)).pair ((e hq 0 1).pluck (e r 0 1))))

def string (v : ℝ × Face) : Dial := (v.2.1, ![v.1, v.2.2 2])

lemma cd_string : ContDiff ℝ ω string :=
  contDiff_snd.fst.prodMk (contDiff_pi.mpr (by
    intro i; fin_cases i
    · exact contDiff_fst
    · exact contDiff_pi.mp contDiff_snd.snd 2))

lemma string_neg (t v) : string (-t, v) = reflect (string (t, v)) := by
  simp [string, reflect, Flip.west, Flip.run]

include hg hn in
lemma weave_sail {b : Face} (hb : Board b) :
    Weave (b.1 ∈ through) c (fun i => sail (g i)) b := by
  have hs : Board (string (rho b.2, b)) :=
    ⟨hb.1, rad_pos_iff.mp ((rad_pos_iff.mpr hb.2).trans_eq (rad_post b.2).symm)⟩
  rw [rho_eq] at hs
  have e := (weave_palette hg hn hs).comp (.analytic cd_string.contDiffAt) .self
  have a := e.even (contDiffAt_pi.mp (contDiffAt_snd (p := b)) 0)
    (contDiffAt_pi.mp (contDiffAt_snd (p := b)) 1) (by
      intro h₀ h₁ i t z ht hz
      simp only [h₀, h₁] at hs
      norm_num at hs
      filter_upwards [hn i, hs.blur ((ht.pair hz).map cd_string.continuous.continuousAt)]
        with _ h hw
      rw [string_neg]
      exact palette_reflect (h _ _ hw))
  exact ((a.pair Weave.id.snd).map _ cd_cloth).congr (fun i z _ =>
    .of_forall (by intro; rw [← rho_eq]; rfl))

end Loom

lemma blur_scaled {z : Hy E} [FiniteDimensional ℝ E] {a : Hy ℝ} (ha : Ev (0 < a)) :
    ‖z‖ ≲ a ↔ ∃ w, a⁻¹ • z ≈ₛ w := by
  constructor
  · intro h
    apply Blur.exists_of_bounded
    have g : a⁻¹ ≲ a⁻¹ := .rfl
    refine (Bound.of_ev_eq ?_).trans ((g.mul h).trans (.of_ev_eq ?_))
    · exact ha.mono fun h => norm_smul_of_nonneg (inv_pos.mpr h).le _
    · exact ha.mono fun h => inv_mul_cancel₀ h.ne'
  · rintro ⟨w, h⟩
    have g : a ≲ a := .rfl
    refine (Bound.of_ev_eq ?_).trans ((g.mul h.bounded).trans (.of_ev_eq (.of_forall (mul_one _))))
    exact ha.mono fun h => by rw [← norm_smul_of_nonneg h.le, smul_inv_smul₀ h.ne']

lemma Loom.Leads.bound {u a b : Hy Quad} {v : Quad} {e : Hy ℝ} (he : Ev (0 < e))
    (hu : u ≈ₛ v) (h : Ev (Leads u a b)) (ha : ‖a‖ ≲ e) : ‖b‖ ≲ e := by
  obtain ⟨z, hz⟩ := (blur_scaled he).mp ha
  refine (blur_scaled he).mpr ⟨v*z*vᵀ, ?_⟩
  exact ((hu.pair hz).map ((continuous_fst.matrix_mul continuous_snd).matrix_mul
    continuous_fst.matrix_transpose).continuousAt).congr
      (h.mono fun h => (h.smul _).symm)

lemma blur_rot (t : Hy ℝ) : ∃ v, rotM t ≈ₛ v := by
  apply Blur.exists_of_bounded
  refine Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro _
  refine (Matrix.norm_le_iff zero_le_one).mpr ?_
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotM, Real.abs_cos_le_one, Real.abs_sin_le_one]

def Folio.rise (f : Folio 2) : Folio 3 := ⟨f.mass, f.spin, sail f.error⟩

namespace Folio

namespace Margin

variable {f : Folio 2} {m : Mantle} (h : f.Margin m) {s : ℝ} {y : P}
include h

lemma wire_leads (hs : s ∈ span) (hy : y ≠ 0) :
    Leads swap (f.error (s, y)) (f.rise.error (s, wire y)) := by
  have n := h.neat hs hy
  rw [Leads, swap_transpose, rise]
  change sail _ _ = _
  rw [sail_wire n, ← n.read, EE.pull, swap_transpose]

lemma anchor_rise (ha : f.Anchor) : f.rise.Anchor where
  mass := ha.mass
  spin := ha.spin
  zero {s n} hs hn := by
    obtain ⟨t, y, rfl⟩ := exists_twirl n
    rw [rad_twirl, rad_wire] at hn
    have e : sail f.error (s, wire y) = 0 := by
      change f.rise.error _ = _
      rw [h.wire_leads hs (rad_pos_iff.mp (hn.symm ▸ one_pos)),
        ha.zero hs hn, mul_zero, zero_mul]
    change sail _ _ = _
    rw [twirl_sail, e, mul_zero, zero_mul]

end Margin

end Folio

lemma pos_span : Set.Ioo 0 0.239 ⊆ span := Set.Ioo_subset_Ioo (by norm_num) le_rfl

lemma Meridian.rise {m : Hy (Run → Mantle)} {f : Hy (Run → Folio 2)}
    (h : Meridian c m f) : Binding c (fun i => (f i).rise) where
  anchor := ((h.margin _).and h.anchor).mono fun h => h.1.anchor_rise h.2
  one := h.one
  params := h.params
  error hs hn := weave_sail (g := fun i => (f i).error)
    (fun hb => h.error hb.1 hb.2)
    (fun i => (h.margin i).mono fun h _ _ hb => h.neat hb.1 hb.2) ⟨hs, hn⟩
  sharp {p} hp := by
    obtain ⟨t, ht⟩ := ev_exists.mp (.of_forall (exists_twirl p.2))
    obtain ⟨y, hy⟩ := ev_exists.mp ht
    have hw : Ev (p.1 ∈ Set.Ioo 0 0.239 ∧ rad y = 1) := by
      filter_upwards [hp, hy] with _ hp he
      rwa [he, rad_twirl, rad_wire] at hp
    obtain ⟨v, hv⟩ := blur_rot t
    have e := (c.pos 0).mono fun h => pow_pos h 2
    refine Leads.bound e hv ?_ (Leads.bound (b := p.1 • (f 1).rise.error (p.1, wire y))
      e (Blur.self (a := swap)) ?_ (h.sharp (q := (p.1, y)) hw))
    · refine hy.mono fun he => Leads.smul ?_ _
      change Leads _ _ ((f 1).rise.error (p.1, p.2))
      rw [he]
      exact twirl_sail ..
    · exact ((h.margin 1).and hw).mono fun k => (k.1.wire_leads (pos_span k.2.1)
        (rad_pos_iff.mp (k.2.2.symm ▸ one_pos))).smul _

/-! ### Two-term metric -/

namespace Frame

def angular (n : X) := floor - sqr (ray n)

/-- In dimensions scaled with current radius, so u is the ratio
of mass to radius. -/
def schwarz (u : ℝ) (n : X) :=
  angular n - delta u 0 • sqr dt + (delta u 0)⁻¹ • sqr (ray n)

def current (n : X) := (-2:ℝ) • cross dt (az n)

def first (u j : ℝ) (n : X) := schwarz u n + j • current n

def base (M J : ℝ) (p : Face) := first (M*p.1) (J*p.1^2) p.2

lemma symm_angular (n) : (angular n).IsSymm := symm_floor.sub (symm_sqr _)

lemma symm_first (u j n) : (first u j n).IsSymm :=
  (((symm_angular _).sub ((symm_sqr _).smul _)).add ((symm_sqr _).smul _)).add
    (((symm_cross ..).smul _).smul _)

lemma twirl_angular (t n) : Leads (rotM t) (angular n) (angular (twirl t n)) :=
  (Leads.floor_rot t).sub (Leads.square (ray_twirl t n))

lemma twirl_first (t u j n) :
    Leads (rotM t) (first u j n) (first u j (twirl t n)) :=
  (((twirl_angular t n).sub ((Leads.square (dt_rot t)).smul _)).add
    ((Leads.square (ray_twirl t n)).smul _)).add
    (((Leads.crossed (dt_rot t) (az_twirl t n)).smul _).smul _)

private lemma tile_read (u j y) :
    reading (tile u j y) =
      let b := panel (delta u 0)⁻¹ y
      staff (-(delta u 0)) 1 (b 1 1) (b 0 0) (b 0 1) (-2*j*y 0) := rfl

lemma wire_first (u j y) : first u j (wire y) = reading (tile u j y) := by
  rw [tile_read, first, schwarz, angular, ray_wire, current, az_wire]
  ext i l
  simp only [floor, sqr, cross, panel, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, dt]
  fin_cases i <;> fin_cases l <;> simp [staff] <;> ring

lemma swap_first (u j y) : Leads swap (tile u j y) (first u j (wire y)) := by
  rw [wire_first, ← (tile_neat ..).read, Leads, EE.pull, swap_transpose]

lemma parity_first (u j) {n} (hn : rad n = 1) :
    Leads parity (first u j n) (first u j (-n)) :=
  parity_of (f := first u j) (g := tile u j)
    (fun t n => twirl_first t u j n) (fun y _ => tile_neat u j y) (fun y _ => wire_first u j y) hn

lemma det_base {p : Face} (hs : p.1 ∈ span) (hn : rad p.2 = 1) : (base 1 0 p).det < 0 := by
  rcases p with ⟨s, n⟩
  change s ∈ span at hs
  obtain ⟨t, y, rfl⟩ := exists_twirl n
  change rad (twirl _ _) = 1 at hn
  rw [rad_twirl, rad_wire] at hn
  rw [base, one_mul, zero_mul, (twirl_first t s 0 (wire y)).det_rot,
    (swap_first s 0 y).det_swap, tile_zero]
  exact (Yolk.firm_seed (by linarith [hs.2]) 0 hn).det

variable {n : E → X}

lemma cd_angular (hn : ContDiffAt ℝ k n x) :
    ContDiffAt ℝ k (fun y => angular (n y)) x :=
  contDiffAt_const.sub (cd_sqr (cd_ray hn))

lemma cd_first {u j : E → ℝ}
    (hu : ContDiffAt ℝ k u x) (hj : ContDiffAt ℝ k j x) (hn : ContDiffAt ℝ k n x)
    (hd : delta (u x) 0 ≠ 0) :
    ContDiffAt ℝ k (fun y => first (u y) (j y) (n y)) x :=
  have d : ContDiffAt ℝ k (fun y => delta (u y) 0) x :=
    (contDiffAt_const.sub (contDiffAt_const.mul hu)).add contDiffAt_const
  (((cd_angular hn).sub (d.smul contDiffAt_const)).add
    ((d.inv hd).smul (cd_sqr (cd_ray hn)))).add
    (hj.smul ((contDiffAt_const (c := (-2:ℝ))).smul (cd_cross contDiffAt_const (cd_az hn))))

end Frame

open Weyl.Frame Ultra.Frame

/-! ### Compact domain for both sides -/

def lip := (0.23895:ℝ)

def Hoop (p : Face) : Prop :=
  p.1 ∈ Set.Icc (-0.05) lip ∧ rad p.2 = 1

def Shelf (x : Z) : Prop := lip⁻¹ < srad x

namespace Hoop

variable {p : Face} (hp : Hoop p)
include hp

lemma span : p.1 ∈ span :=
  ⟨lt_of_lt_of_le (by norm_num) hp.1.1, hp.1.2.trans_lt (by norm_num [lip])⟩

lemma ne : p.2 ≠ 0 := rad_pos_iff.mp (hp.2.symm ▸ one_pos)

lemma through (h : p.1 ≤ 0.05) : p.1 ∈ through :=
  ⟨hp.span.1, h.trans_lt (by norm_num)⟩

end Hoop

lemma compact_hoop : IsCompact {p | Hoop p} := isCompact_Icc.prod (isCompact_rad_eq _)

def dial (x : Z) := compass (sp x)

namespace Shelf

variable {x : Z} (hx : Shelf x)

lemma of_here (h : 4.19 ≤ srad x) : Shelf x :=
  lt_of_lt_of_le (by norm_num [lip]) h

include hx

lemma range : Range (sp x) := lt_trans (by norm_num [lip]) hx

lemma pos : 0 < srad x := hx.range.pos

lemma small : (srad x)⁻¹ < lip := inv_lt_of_inv_lt₀ (by norm_num [lip]) hx

lemma hoop : Hoop (dial x) :=
  ⟨⟨le_trans (by norm_num) hx.range.inv.le, hx.small.le⟩, rad_dir hx.range.ne⟩

lemma germ : ∀ᶠ y in 𝓝 x, Shelf y :=
  (continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hx)

lemma cd : ContDiffAt ℝ k dial x :=
  ((cd_compass hx.range.ne).of_le le_top).comp x contDiffAt_id.sp

end Shelf

def inverted (x : Z) := tx (x 0) (-sp x)

lemma dial_inverted (x : Z) : dial (inverted x) = ((dial x).1, -(dial x).2) := by
  simp [dial, inverted, compass, dir]

lemma dial_rot (t x) :
    dial (Ax.rot t x) = ((dial x).1, twirl t (dial x).2) := by
  rw [dial, twirl_sp, compass, dir, rad_twirl, ← twirl_smul]; rfl

namespace Folio

def face (f : Folio 3) (p : Face) :=
  base f.mass f.spin p + p.1^3 • f.error p

def native (f : Folio 3) (x : Z) := f.face (dial x)

structure Full (f : Folio 3) : Prop where
  mass : f.mass ∈ Set.Ioo 0 2
  det {p} : Hoop p → (f.face p).det < 0
  smooth {p} : Hoop p → ContDiffAt ℝ ∞ f.face p
  analytic {p} : Hoop p → p.1 ≤ 0.05 → ContDiffAt ℝ ω f.error p

structure Frontispiece (f : Folio 3) (m : Mantle) : Prop extends f.Full where
  error_symm (p) : (f.error p).IsSymm
  symm (p) : (f.face p).IsSymm
  quiet {x : Z} : Shelf x → Quiet f.native x
  toric {x : Z} : Shelf x → ToricAt f.native x
  even {x : Z} : Shelf x → Leads parity (f.native x) (f.native (inverted x))
  agrees {y} : Band (rad y) → slice f.native y = m y

lemma Anchor.face {f : Folio 3} (h : f.Anchor) {p} (hs : p.1 ∈ span) (hn : rad p.2 = 1) :
    f.face p = base 1 0 p := by
  cases p
  rw [Folio.face, h.mass, h.spin, h.zero hs hn, smul_zero, add_zero]

end Folio

structure Year (c : Warp) (m : Hy (Run → Mantle)) (f : Hy (Run → Folio 3)) : Prop
    extends Binding c f where
  page (i : Run) : Ev ((f i).Frontispiece (m i))

namespace Binding

variable {f : Hy (Run → Folio 3)} (h : Binding c f)
include h

lemma anchor_params : ((f 0).mass, (f 0).spin) ≈ₛ ((1:ℝ), (0:ℝ)) :=
  Blur.self.congr (h.anchor.mono fun h => by rw [h.mass, h.spin])

lemma blur_params (i) : ((f i).mass, (f i).spin) ≈ₛ ((1:ℝ), (0:ℝ)) :=
  h.params.blur h.anchor_params i .self

lemma weave_params : Weave Q c (fun i _ => ((f i).mass, (f i).spin)) x :=
  (h.params.mono (fun _ => trivial)).comp (.plain 0) .self

variable {p : Face}

lemma weave_base (hs : p.1 ∈ span) :
    Weave Q c (fun i => base (f i).mass (f i).spin) p := by
  refine ((h.weave_params (x := p) (Q := Q)).pair Weave.id).mapAt (g := fun b : (ℝ × ℝ) × Face => base b.1.1 b.1.2 b.2)
    (h.anchor_params.pair .self) ?_
  refine cd_first (contDiffAt_fst.fst.mul contDiffAt_snd.fst)
    (contDiffAt_fst.snd.mul (contDiffAt_snd.fst.pow 2)) contDiffAt_snd.snd ?_
  change delta (1*p.1) 0 ≠ 0
  unfold delta
  linarith [hs.2]

lemma face (hs : p.1 ∈ span) (hn : p.2 ≠ 0) :
    Weave (p.1 ∈ through) c (fun i => (f i).face) p :=
  (h.weave_base hs).add ((Weave.id.fst.pow 3).smul (h.error hs hn))

lemma blur_face (hp : Hoop p) (i) {z : Hy Face} (hz : z ≈ₛ p) :
    (f i).face z ≈ₛ base 1 0 p :=
  (h.face hp.span hp.ne).blur
    (Blur.self.congr (h.anchor.mono fun h => (h.face hp.span hp.2).symm)) i hz

lemma full (i) : Ev ((f i).Full) := by
  have e : Ev (∀ z, Hoop z →
      ((f i).face z).det < 0 ∧ ContDiffAt ℝ ∞ (f i).face z ∧
      (z.1 ≤ 0.05 → ContDiffAt ℝ ω (f i).error z)) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨p, hp, hb⟩ := Blur.compact compact_hoop hz
    change Hoop p at hp
    have d := (h.blur_face hp i hb).map continuous_id.matrix_det.continuousAt
    have g := ((h.face hp.span hp.ne).leg i).cd hb
    refine (d.ev (gt_mem_nhds (det_base hp.span hp.2))).and
      ((g.mono (fun h => h.of_le sheen_ge)).and (ev_imp.mpr fun ha => ?_))
    have ha := hp.through (hb.fst.le .self ha)
    simpa only [sheen_of ha] using ((h.error hp.span hp.ne).leg i).cd hb
  filter_upwards [e, (h.blur_params i).fst.ev
    (Ioo_mem_nhds zero_lt_one one_lt_two)] with _ e b
  exact ⟨b, fun hp => (e _ hp).1, fun hp => (e _ hp).2.1, fun hp => (e _ hp).2.2⟩

end Binding

/-! ### Returning through the axis -/

namespace Drum

open Orbit EE.Spot Cal
variable {g : MetricField ℝ} {m : Mantle}
variable (hm : ∀ x, Shelf x → IsMetricAt g x)
variable (ht : ∀ x, ToricAt g x)
variable (hs : ∀ y, Range y → slice g y = m y)
variable (ha : ∀ y, Range y → Air m y)

lemma range_project {y : Z} (hy : Shelf (cyl y)) : Range (project y) := by
  rw [Range, ← rad_cyl]; exact hy.range

include ht hs in
lemma through_cyl {y} (hy : Shelf (cyl y)) : pull cyl g y = column m y := by
  have e (z) := (torus_real g z).mpr (ht z)
  rw [cyl_body (e (cyl y)) (e (edge (project y))), body, column, column, hs _ (range_project hy)]

variable [EE.Theory]
include hm ht hs ha

lemma quiet_off {y} (hy : Shelf (cyl y)) (hp : y 2 ≠ 0) : Quiet g (cyl y) := by
  have h := ha _ (range_project hy) hp y rfl
  have c := (niceV_real.mp (nice_cyl y)).continuousAt
  refine Quiet.image (h.congr ?_) (hm _ hy) (cyl_chart hp)
  rw [hood_real]
  exact (c.eventually hy.germ).mono fun _ hz => (through_cyl ht hs hz).symm

lemma quiet_through {x : Z} (hx : Shelf x) : Quiet g x := by
  refine ⟨hm x hx, ?_⟩
  ext i j
  refine zero_through ((hm x hx).nice_ricci i j) 1 ?_
  rw [hood_real]
  filter_upwards [hx.germ] with z hz hp
  obtain ⟨y, rfl⟩ := cyl_surj z
  have hy : y 2 ≠ 0 := right_ne_zero_of_mul (show C (y 1) * y 2 ≠ 0 from hp)
  exact congrArg (fun m => m i j) (quiet_off hm ht hs ha hz hy).vac

end Drum

lemma wire_dir (y) : dir (wire y) = wire (dir y) := by
  rw [dir, rad_wire]
  exact vecExt3 rfl (mul_zero _) rfl

lemma dial_edge (y) : dial (edge y) = ((compass y).1, wire (compass y).2) := by
  have e : sp (edge y) = wire y := vecExt3 rfl rfl rfl
  rw [dial, e, compass, rad_wire, wire_dir]
  rfl

open EE.Spot Cal

namespace Folio

variable {b : Folio 3} (hb : b.Full) {z : Z}

include hb in
lemma Full.native_cd (hz : Shelf z) : ContDiffAt ℝ ∞ b.native z :=
  (hb.smooth hz.hoop).comp z hz.cd

include hb in
lemma Full.metric (hs : ∀ p, (b.face p).IsSymm) (hz : Shelf z) :
    IsMetricAt b.native z where
  nice := niceM_real.mpr (hz.germ.mono fun _ hx => hb.native_cd hx)
  eventually_isSymm := .of_forall fun _ => hs _
  det_ne := (hb.det hz.hoop).ne

variable (f : Folio 2)

lemma symm_rise (p) : (f.rise.face p).IsSymm :=
  (symm_first ..).add ((symm_sail ..).smul _)

lemma twirl_rise (s t n) :
    Leads (rotM t) (f.rise.face (s, n)) (f.rise.face (s, twirl t n)) :=
  (twirl_first ..).add ((twirl_sail ..).smul _)

lemma toric_rise (z) : ToricAt f.rise.native z where
  time _ := by rw [native, native, dial, shiftT, sp_tx]; rfl
  axial t := by rw [native, native, dial_rot]; exact f.twirl_rise ..

namespace Margin

variable {f} {m : Mantle} (h : f.Margin m)
include h

lemma edge_rise {s y} (hs : s ∈ span) (hy : y ≠ 0) :
    Leads swap (f.edge (s, y)) (f.rise.face (s, wire y)) :=
  (swap_first ..).add ((h.wire_leads hs hy).smul _)

lemma parity_error {s n} (hs : s ∈ span) (hn : rad n = 1) :
    Leads parity (f.rise.error (s, n)) (f.rise.error (s, -n)) := by
  have e y (hy : rad y = 1) := h.neat hs (rad_pos_iff.mp (hy.symm ▸ one_pos))
  exact parity_of (f := fun n => sail f.error (s, n)) (twirl_sail f.error s)
    e (fun y hy => sail_wire (e y hy)) hn

lemma parity_rise {s n} (hs : s ∈ span) (hn : rad n = 1) :
    Leads parity (f.rise.face (s, n)) (f.rise.face (s, -n)) :=
  (parity_first _ _ hn).add ((h.parity_error hs hn).smul _)

lemma slice_rise (y) (hy : Range y) :
    slice f.rise.native y = f.edge (compass y) := by
  have n := rad_pos_iff.mp ((rad_dir hy.ne).symm ▸ one_pos)
  rw [slice, native, dial_edge, compass, h.edge_rise (pos_span ⟨hy.inv, hy.small⟩) n,
    EE.pull, swap_transpose, mul_assoc, mul_assoc, swap_sq, mul_one, ← mul_assoc, swap_sq, one_mul]

lemma front [EE.Theory] (hf : f.rise.Full) : f.rise.Frontispiece m where
  toFull := hf
  error_symm _ := symm_sail ..
  symm := f.symm_rise
  quiet := quiet_through (fun _ => hf.metric f.symm_rise) f.toric_rise h.slice_rise
    (fun _ => h.air)
  toric _ := f.toric_rise _
  even hz := by
    rw [native, native, dial_inverted]
    exact h.parity_rise hz.hoop.span hz.hoop.2
  agrees hy := (h.slice_rise _ hy.range).trans (h.band hy)

end Margin

end Folio

lemma Meridian.year [EE.Theory] {m : Hy (Run → Mantle)} {f : Hy (Run → Folio 2)}
    (h : Meridian c m f) : Year c m (fun i => (f i).rise) where
  toBinding := h.rise
  page i := ((h.margin i).and (h.rise.full i)).mono fun k => k.1.front k.2

/-- Two-term expansion output for one meridian. -/
def atlas (m : Mantle) : Folio 3 := (leaf m).rise

lemma Season.year [EE.Theory] [RegTheory] {m : Hy (Run → Mantle)}
    (h : Season c m) : Year c m (fun i => atlas (m i)) :=
  h.meridian.year

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
