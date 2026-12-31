module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Spool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Probe

/-!
# Arch launches: sided symmetry

Time intervals, motions (clock & longitude translations),
reversing the persisting rays, and screen coordinate algebra.
See `Arch.Spool` for the interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

variable [Zoom]

/-! ## Rates -/

theorem Copy.hinge_abs (i : Copy) : |(i.hinge : K)| ≤ 1.35 := by
  cases i <;> rw [Copy.hinge, abs_le] <;> constructor <;> karith

namespace Forge.Strung
open scoped Probe

variable [Request] [Design] [Block] {f : Forge K} {dw : ℝ} {C E : K}
variable (h : f.Strung dw C E)

include h

theorem ruler : Probe.Scale f.d f.m where
  small := ⟨h.d_pos,h.d_le⟩
  pos := h.base.1.m_pos
  eqn := by
    obtain ⟨e, anti, pos, add, one, m, -⟩ := h.dial
    have hd : KSolve.Dial f.d e := ⟨add,pos,anti,one.symm,h.d_le⟩
    rw [m, one, ← hd.npow, ← hd.npow]
    congr 1
    norm_num
    ring

theorem scales : f.S ∈ Icc (f.m^1000) (f.m^999) := ⟨h.base.1.s_lo,h.base.1.s_hi⟩

theorem constant : C ∈ Icc 1 (f.m⁻¹) :=
  ⟨h.one,by rw [← one_div, le_div_iff₀ h.ruler.pos]; exact h.fits⟩

theorem range_pos : 0 < f.range := by unfold range; rodprobe h.ruler

theorem beyond : 2 * f.range ≤ f.breadth := by
  unfold range breadth
  rodprobe h.ruler

theorem toe_pos : 0 < f.toe := pow_pos h.d_pos _

theorem runway_span : f.runway ⊆ f.span := by
  have a : 3*f.toe ≤ 4*f.toe :=
    mul_le_mul_of_nonneg_right (by karith) h.toe_pos.le
  exact Icc_subset_Icc (sub_le_sub_left a _) (add_le_add_right a _)

variable [GenericTheory]

theorem runway_length : Icc (-1.57) 1.57 ⊆ f.runway := by
  have p : size (f.dial - Dial.center) ≤ 1e-9 := h.box
  rw [BigZ.size_prod, BigZ.size_prod, Cart.size_k, Cart.size_k] at p
  simp only [Dial.center, Prod.fst_sub, Prod.snd_sub] at p
  have r := max_le_iff.mp (max_le_iff.mp p).1
  apply Icc_subset_Icc <;> rodprobe +scalar (unfold := [toe]) h.ruler [r]

theorem runway_hinge (i : Copy) : i.hinge ∈ f.runway := by
  apply h.runway_length
  exact abs_le.mp (i.hinge_abs.trans (by karith))

theorem span_hinge (i : Copy) : i.hinge ∈ f.span :=
  h.runway_span (h.runway_hinge i)

omit [GenericTheory] in
theorem span_bound {t} (ht : t ∈ f.span) : |t| ≤ 1.571 :=
  (h.path t ht).time

end Forge.Strung

/-! ## Reversal -/

namespace Turnover

/-- Time orientation of each family. -/
def sign (σ : Bool) : K := if σ then -1 else 1

theorem abs_sign (σ) : |sign σ| = 1 := by cases σ <;> simp [sign]

theorem sign_mul (σ) : sign σ * sign σ = 1 := by cases σ <;> simp [sign]

theorem sided_time (σ) (x : K4) : sided σ x 0 = sign σ * x 0 := by
  cases σ <;> simp [sided,sign]

variable [AxK.Theory]

theorem turn_det (σ) : (turn σ).det = sign σ := by
  cases σ <;> simp [turn,sign,det_revM]

theorem turn_mul (σ) : turn σ * turn σ = 1 := by
  cases σ <;> simp [turn,revM_mul_self]

theorem turn_transpose (σ) : (turn σ)ᵀ = turn σ := by
  cases σ <;> simp [turn,transpose_revM]

theorem turn_apply (σ) (x : K4) : turn σ *ᵥ x = sided σ x := by
  cases σ
  · exact Matrix.one_mulVec x
  · exact revM_mulVec x

variable (σ : Bool) (x y : K4)

theorem sided_twice : sided σ (sided σ x) = x := by
  rw [← turn_apply, ← turn_apply, Matrix.mulVec_mulVec, turn_mul, Matrix.one_mulVec]

theorem sided_add : sided σ (x+y) = sided σ x + sided σ y := by
  simp only [← turn_apply, Matrix.mulVec_add]

theorem sided_smul (b : K) : sided σ (b • x) = b • sided σ x := by
  rw [← turn_apply, Matrix.mulVec_smul, turn_apply]

theorem sided_zero : sided σ (0:K4) = 0 := by rw [← turn_apply, Matrix.mulVec_zero]

theorem sided_dot : sided σ x ⬝ᵥ sided σ y = x ⬝ᵥ y := by
  rw [← turn_apply σ y, ← turn_transpose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, turn_apply, sided_twice]

theorem sided_srad : srad (sided σ x) = srad x := by
  cases σ
  · rfl
  · exact srad_rev x

theorem sided_dr : dr (sided σ x) = sided σ (dr x) := by
  cases σ
  · rfl
  · exact dr_rev x

omit [AxK.Theory] in
private theorem sided_abs (j : Fin 4) : |sided σ x j| = |x j| := by
  cases σ
  · rfl
  · fin_cases j <;> first | exact abs_neg _ | rfl

theorem sided_size [GenericTheory] : size (sided σ x) = size x := by
  have half (q : K4) : size (sided σ q) ≤ size q := by
    refine BigZ.size_pi_le (Cart.size_nonneg _) fun j => ?_
    rw [Cart.size_k, sided_abs, ← Cart.size_k]
    exact BigZ.size_apply_le ..
  exact le_antisymm (half _) (by simpa only [sided_twice] using half (sided σ x))

theorem turn_iso : (turn σ)ᵀ * turn σ = 1 := by rw [turn_transpose,turn_mul]

omit [AxK.Theory] in
theorem iso_size [GenericTheory] {M : Mat4 K} (hM : Mᵀ * M = 1) : size M ≤ 1 := by
  refine BigZ.size_matrixK_le zero_le_one fun i j => ?_
  have w : M i j ^ 2 ≤ 1 := calc
    _ = M i j * M i j := sq _
    _ ≤ ∑ k, M k j * M k j :=
      Finset.single_le_sum (f := fun k => M k j * M k j)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)
    _ = (Mᵀ * M) j j := rfl
    _ = 1 := by rw [hM, Matrix.one_apply_eq]
  apply le_of_sq_le_sq _ zero_le_one
  rwa [sq_abs, one_pow]

omit [AxK.Theory] in
theorem iso_vel {g g' : Background K} {M : Mat4 K} {x x' : K4}
    (hM : Mᵀ * M = 1) (hg : g' x' = M * g x * Mᵀ) (p : K4) :
    Geod.vel g' (x', M *ᵥ p) = M *ᵥ Geod.vel g (x,p) := by
  dsimp [Geod.vel]
  rw [hg, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.inv_eq_left_inv hM, Matrix.inv_eq_right_inv hM, Matrix.mulVec_neg]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec p, hM, Matrix.one_mulVec]

theorem sided_metric {g : Background K} (h : ReversibleAt g x) :
    g (sided σ x) = turn σ * g x * (turn σ)ᵀ := by
  rw [turn_transpose]
  cases σ
  · simp [sided,turn]
  · exact h

theorem sided_vel {g : Background K} (h : ReversibleAt g x) (p : K4) :
    Geod.vel g (sided σ x,sided σ p) = sided σ (Geod.vel g (x,p)) := by
  simpa only [turn_apply] using iso_vel (turn_iso σ) (sided_metric σ x h) p

/-! ## Motion -/

section

variable (b b' : Bool) (t z : K)

theorem rot_iso : (rotM z)ᵀ * rotM z = 1 := by
  rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]

theorem motion_iso : (motion b b' t z).Aᵀ * (motion b b' t z).A = 1 := by
  have mul {A B : Mat4 K} (ha : Aᵀ * A = 1) (hb : Bᵀ * B = 1) :
      (A*B)ᵀ * (A*B) = 1 := by
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc Aᵀ, ha, one_mul, hb]
  exact mul (mul (turn_iso b') (rot_iso z)) (turn_iso b)

theorem motion_det : (motion b b' t z).A.det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (motion_iso b b' t z)
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

theorem motion_lin (p : K4) :
    (motion b b' t z).A *ᵥ sided b p = sided b' (rot z p) := by
  simp only [motion, ← Matrix.mulVec_mulVec, turn_apply, sided_twice, rotM_mulVec]

theorem motion_pos (p : K4) :
    (motion b b' t z).pos (sided b p) = sided b' (shiftT t (rot z p)) := by
  rw [Motion.pos,motion_lin,shiftT_eq_add_smul,sided_add]
  rfl

theorem motion_dr (p : K4) :
    dr ((motion b b' t z).pos p) = (motion b b' t z).A *ᵥ dr p := by
  rw [← sided_twice b p, motion_pos, sided_dr, sided_dr, motion_lin, dr_shiftT, dr_rot]

omit [AxK.Theory] in
theorem jump_zero : jump 0 0 = 0 := by ext i; fin_cases i <;> rfl

omit [AxK.Theory] in
theorem add_jump (l : Launch K) : (l + jump t z) 2 = l 2 := add_zero _

theorem north_flip : (motion false b 0 0).A = turn b ∧ (motion false b 0 0).c = 0 := by
  dsimp [motion]
  rw [show turn false = 1 from rfl, rotM_zero, mul_one, mul_one, zero_smul, sided_zero]
  exact ⟨rfl,rfl⟩

theorem flip_pos (p : K4) : (motion false b 0 0).pos p = sided b p := by
  rw [Motion.pos, (north_flip b).1,(north_flip b).2,add_zero,turn_apply]

theorem flip_phase (p : Phase K) :
    (motion false b 0 0).phase p = (sided b p.1, sided b p.2) := by
  rw [Motion.phase,flip_pos,(north_flip b).1,
    Matrix.inv_eq_left_inv (turn_iso b), Matrix.transpose_transpose, turn_apply]

theorem flip_metric {g : Background K} (p : K4) (hp : ReversibleAt g p) :
    let m := motion false b 0 0
    g p = m.Aᵀ * g (m.pos p) * m.A := by
  dsimp only
  rw [flip_pos,(north_flip b).1,sided_metric b p hp, ← mul_assoc, ← mul_assoc,
      turn_iso, one_mul, mul_assoc, turn_iso, mul_one]

end
end Turnover

open Turnover

namespace Forge.Strung
variable [Request] [Design] [Block] [AxK.Theory]

theorem translate (f : Forge K) (i : Copy) (l : Launch K) (t z r : K) :
    f.arc i (l+jump t z) r =
    (shiftT t (rot z (f.arc i l r).1), rotM z *ᵥ (f.arc i l r).2) := by
  have c : f.clock i (l+jump t z) = t+f.clock i l := by
    rw [clock,clock, add_jump, Pi.add_apply]
    change l 0 + t - _ = _
    rw [add_comm (l 0), add_sub_assoc]
  have a : (l+jump t z) 1 = z+l 1 := add_comm ..
  simp only [arc,add_jump,c,a,shiftT_add,rot_add,rotM_mulVec,rot_shiftT]

theorem shift_pos (f : Forge K) (i : Copy) (σ σ' : Bool) (t z : K) (l : Launch K) :
    (f.pennant i σ').q (l+jump t z) =
      (motion σ σ' t z).pos ((f.pennant i σ).q l) := by
  simp only [pennant,Pendant.side,pendant,translate,motion_pos]

/-- Hinge position when translating the clock. -/
theorem clock_shift (f : Forge K) (i : Copy) (σ : Bool) (l : Launch K) (t : K) :
    (f.pennant i σ).q (l+jump t 0) =
      (f.pennant i σ).q l + t • sided σ dt := by
  simp only [pennant,Pendant.side,pendant,translate,rot_zero,
    shiftT_eq_add_smul,sided_add,sided_smul]

variable [GenericTheory]

/-- Equivariance of the persistent pendant. -/
theorem shift {f : Forge K} {dw C E} (h : f.Strung dw C E)
    (i : Copy) (σ σ' : Bool) (t z : K) {l : Launch K} (hl : |l 2| ≤ f.breadth) :
    let m := motion σ σ' t z
    (f.pennant i σ').q (l+jump t z) = m.pos ((f.pennant i σ).q l) ∧
    (f.pennant i σ').lead (l+jump t z) = m.A *ᵥ (f.pennant i σ).lead l := by
  dsimp only
  refine ⟨shift_pos ..,?_⟩
  let p := (f.arc i l i.hinge).1
  have band : p ∈ Round.band := (h.traj hl (h.span_hinge i)).frame.band.trans (by karith)
  have metric : f.g (shiftT t (rot z p)) = rotM z * f.g p * (rotM z)ᵀ := by
    have hb : rot z p ∈ Round.band := by
      show |srad _ - 3| ≤ _
      rwa [srad_rot]
    rw [(h.toric _ hb).time, (h.toric _ band).axial]
  simp only [pennant,Pendant.side,pendant]
  rw [motion_lin, ← rotM_mulVec, translate, iso_vel (rot_iso z) metric]

end Forge.Strung

/-! ## Coordinates and longitudinal shifts -/

namespace Lookout
open scoped ZoomCalc.KRing

open Geod.Round

/-- Spatial cross product. -/
def wedge (a b : KV 3) : KV 3 :=
  vec3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

/-- Angular speed. -/
def speed (S : K) (g : Background K) (z : Phase K) :=
  K.sqrt (W S g z ⬝ᵥ W S g z)

section
variable (a b : KV 3) (p q : K4) (θ t : K)

theorem T_add : T (p+q) = T p + T q := add_div ..

theorem T_smul : T (t • p) = t * T p := mul_div_assoc ..

theorem wedge_smul : wedge a (t • b) = t • wedge a b := by
  ext i
  fin_cases i <;> simp [wedge] <;> kring

theorem wedge_dot : wedge a b ⬝ᵥ b = 0 := by
  simp [dotProduct, Fin.sum_univ_succ, wedge]
  kring +merge

variable [AxK.Theory]

theorem turn_add : Round.turn θ (a+b) = Round.turn θ a + Round.turn θ b := by
  simp only [Round.turn,← rotM_mulVec]
  rw [← ksp_add,← Matrix.mulVec_add,← ktx_add,zero_add]

theorem turn_smul : Round.turn θ (t • a) = t • Round.turn θ a := by
  simp only [Round.turn,← rotM_mulVec]
  rw [← ksp_smul,← Matrix.mulVec_smul,← ktx_smul,mul_zero]

theorem turn_zero : Round.turn θ 0 = 0 := by
  simpa using turn_smul (0:KV 3) θ 0
end

variable (S : K) (g : Background K) (z : Phase K)

theorem front_eq : front S g z = (speed S g z)⁻¹ • W S g z := rfl

theorem side_eq : side S g z = wedge (n S z.1) (front S g z) := rfl

section
variable [AxK.Theory]

theorem dn_add (p v w : K4) : dn S p (v+w) = dn S p v + dn S p w := by
  simp only [dn,T_add,ksp_add,turn_add,dotProduct_add, mul_add,
    add_smul, add_sub_add_comm, smul_add]

theorem dn_smul (p v : K4) (t : K) : dn S p (t • v) = t • dn S p v := by
  rw [dn,dn,ksp_smul,turn_smul,dotProduct_smul,smul_eq_mul,T_smul,mul_left_comm _ t,
      mul_smul,mul_smul,← smul_sub, smul_comm _ t, ← smul_sub]

theorem coords_add (v w : K4) :
    coords S g z (v+w) = coords S g z v + coords S g z w := by
  ext i
  fin_cases i <;> simp [coords,dn_add,T_add,add_div,add_smul,add_sub_add_comm,dotProduct_add]

theorem coords_smul (t : K) (v : K4) :
    coords S g z (t • v) = t • coords S g z v := by
  ext i
  fin_cases i <;> simp [coords,dn_smul,T_smul,mul_div_assoc,mul_smul,← smul_sub,dotProduct_smul]

end

theorem coords_velocity (hp : pace g z ≠ 0) : coords S g z (Geod.vel g z) = 0 := by
  ext i
  fin_cases i
  · rw [coords, ← pace, div_self hp, one_smul, sub_self, dotProduct_zero, zero_div]
    rfl
  · change side S g z ⬝ᵥ W S g z = 0
    rw [side_eq, front_eq, wedge_smul, smul_dotProduct, wedge_dot, smul_zero]

/-! ### Rescaling the momentum -/

section
variable (k : K)

theorem vel_scale : Geod.vel g (rescale k z) = k • Geod.vel g z := by
  simp only [Geod.vel, rescale, Matrix.mulVec_smul, smul_neg]

theorem pace_scale : pace g (rescale k z) = k * pace g z := by
  rw [pace,vel_scale,T_smul]; rfl

theorem radial_scale : Round.V S g (rescale k z) = k * Round.V S g z := by
  rw [Round.V,vel_scale,dotProduct_smul,smul_eq_mul,mul_div_assoc]; rfl

variable [AxK.Theory]

theorem W_scale : W S g (rescale k z) = k • W S g z := by
  rw [W,vel_scale,dn_smul]; rfl

theorem speed_scale : speed S g (rescale k z) = |k| * speed S g z := by
  rw [speed,W_scale,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    ← mul_assoc, ← sq, K.sqrt_mul (sq_nonneg k), K.sqrt_sq_eq_abs]; rfl

theorem front_scale : front S g (rescale k z) = (k / |k|) • front S g z := by
  rw [front_eq,speed_scale,W_scale,front_eq,smul_smul,smul_smul]
  congr 1
  kring

theorem side_scale : side S g (rescale k z) = (k / |k|) • side S g z := by
  rw [side_eq,front_scale,wedge_smul]; rfl

theorem pitch_scale : Round.pitch S g (rescale k z) = (k / |k|) * Round.pitch S g z := by
  rw [Round.pitch,front_scale,dotProduct_smul,smul_eq_mul,← mul_neg]; rfl

theorem coords_scale (v : K4) (hk : k ≠ 0) :
    coords S g (rescale k z) v =
      ![coords S g z v 0, k / |k| * coords S g z v 1] := by
  have r : T v / (k * pace g z) * k = T v / pace g z := by kring [hk]
  rw [coords,pace_scale,vel_scale,side_scale,smul_dotProduct, smul_smul,r]
  rfl

end

/-! ### Effect of reversal on corotating coordinates -/

/-- Spatial part of the reversal. -/
def flip (σ : Bool) (a : KV 3) : KV 3 :=
  if σ then vec3 (a 0) (-a 1) (-a 2) else a

/-- Arc phase on either side. -/
def onSide (σ : Bool) (y : Phase K) : Phase K :=
  (sided σ y.1,sided σ y.2)

variable (σ : Bool)

section
variable (a b : KV 3) (x : K4)

theorem T_sided : T (sided σ x) = sign σ * T x := by
  rw [T,sided_time,mul_div_assoc]; rfl

theorem flip_ksp : ksp (sided σ x) = flip σ (ksp x) := by
  cases σ <;> ext i <;> fin_cases i <;> rfl

theorem flip_ktx : sided σ (ktx 0 a) = ktx 0 (flip σ a) := by
  cases σ
  · rfl
  · ext i
    fin_cases i
    · exact neg_zero
    all_goals rfl

theorem flip_dot : flip σ a ⬝ᵥ flip σ b = a ⬝ᵥ b := by
  cases σ
  · rfl
  · simp [flip,dotProduct,Fin.sum_univ_succ]

theorem flip_sub : flip σ (a-b) = flip σ a - flip σ b := by
  cases σ
  · rfl
  · ext i; fin_cases i <;> simp [flip, sub_eq_add_neg] <;> exact add_comm ..

theorem flip_smul (c : K) : flip σ (c • a) = c • flip σ a := by
  cases σ
  · rfl
  · ext i; fin_cases i <;> simp [flip]

theorem flip_wedge : wedge (flip σ a) (flip σ b) = flip σ (wedge a b) := by
  cases σ
  · rfl
  · ext i; fin_cases i <;> simp [wedge,flip] <;> kring +merge

theorem axial_flip : axial (flip σ a) = sign σ • flip σ (axial a) := by
  cases σ
  · rw [show sign false = 1 from rfl, one_smul]; rfl
  · ext i; fin_cases i <;> simp [flip,axial,sign]

variable [AxK.Theory]

theorem flip_turn (θ : K) :
    Round.turn (sign σ * θ) (flip σ a) = flip σ (Round.turn θ a) := by
  rw [Round.turn,Round.turn, ← flip_ksp, ← flip_ktx]
  congr 1
  cases σ
  · rw [show sign false = 1 from rfl, one_mul]; rfl
  · rw [show sign true = -1 from rfl, neg_one_mul]
    exact (rev_rot θ _).symm

theorem flip_sdir : sdir (sided σ x) = flip σ (sdir x) := by
  rw [sdir,sdir,sided_srad,flip_ksp,flip_smul]

theorem flip_n : n S (sided σ x) = flip σ (n S x) := by
  rw [n,T_sided,mul_left_comm,flip_sdir,flip_turn]; rfl

theorem flip_dn (v : K4) : dn S (sided σ x) (sided σ v) = flip σ (dn S x v) := by
  rw [dn,dn,sided_srad,T_sided,mul_left_comm,flip_ksp,flip_turn,sided_dr,sided_dot,
    flip_n,T_sided,axial_flip,flip_sub,flip_smul,flip_sub,flip_smul,flip_smul,smul_smul]
  rw [show S/3 * (sign σ * T v) * sign σ = S/3 * T v by kring [sign_mul σ]]

end

variable [AxK.Theory] (hr : ReversibleAt g z.1)

include hr

theorem flip_vel : Geod.vel g (onSide σ z) = sided σ (Geod.vel g z) :=
  sided_vel σ _ hr _

theorem flip_pace : pace g (onSide σ z) = sign σ * pace g z := by
  rw [pace,flip_vel g z σ hr,T_sided]; rfl

theorem flip_radial : Round.V S g (onSide σ z) = Round.V S g z := by
  rw [Round.V,flip_vel g z σ hr]
  simp only [onSide,sided_dr,sided_dot]; rfl

theorem flip_W : W S g (onSide σ z) = flip σ (W S g z) := by
  rw [W,flip_vel g z σ hr]
  exact flip_dn S σ _ _

theorem flip_speed : speed S g (onSide σ z) = speed S g z := by
  rw [speed,flip_W S g z σ hr,flip_dot]; rfl

theorem flip_front : front S g (onSide σ z) = flip σ (front S g z) := by
  rw [front_eq,flip_speed S g z σ hr,flip_W S g z σ hr,front_eq,flip_smul]

theorem flip_side : side S g (onSide σ z) = flip σ (side S g z) := by
  rw [side_eq,flip_front S g z σ hr]
  simp only [onSide,flip_n,flip_wedge,side_eq]

theorem flip_pitch :
    Round.pitch S g (onSide σ z) = sign σ * Round.pitch S g z := by
  rw [Round.pitch,flip_front S g z σ hr]
  simp only [onSide,flip_n,axial_flip,smul_dotProduct,flip_dot,Round.pitch,mul_neg,smul_eq_mul]

theorem flip_coords (v : K4) :
    coords S g (onSide σ z) (sided σ v) = coords S g z v := by
  have n : sign σ ≠ 0 := abs_pos.mp ((abs_sign σ).symm ▸ zero_lt_one)
  have sub (x y : K4) : sided σ x - sided σ y = sided σ (x-y) := by
    simp only [← turn_apply,Matrix.mulVec_sub]
  rw [coords,flip_vel g z σ hr, flip_pace g z σ hr,T_sided,
    mul_div_mul_left _ _ n,← sided_smul,sub,flip_side S g z σ hr]
  simp only [onSide,sided_dr,sided_dot,flip_dn,flip_dot]
  rfl

end Lookout

namespace Lookout
open Geod.Round

variable (S : K) (g : Background K) (z : Phase K)

theorem T_dr (x : K4) : T (dr x) = 0 := zero_div _

theorem ksp_dr (x : K4) : ksp (dr x) = sdir x := ksp_ktx ..

theorem ksp_dt : ksp dt = 0 := by ext i; fin_cases i <;> rfl

variable [AxK.Theory]

theorem dr_dt (x : K4) : dr x ⬝ᵥ dt = 0 := by
  rw [dotProduct_comm,dt_dotProduct]; rfl

theorem dn_dr {x : K4} (hx : 0 < srad x) : dn S x (dr x) = 0 := by
  rw [dn, ksp_dr, T_dr, dr_dot_self hx, one_smul, ← n, sub_self,
      smul_zero,mul_zero,zero_smul,sub_zero]

theorem dn_dt (x : K4) : dn S x dt = -((S/3 * T dt) • axial (n S x)) := by
  rw [dn,ksp_dt,turn_zero,dr_dt,zero_smul,sub_zero,smul_zero,zero_sub]

theorem coords_dr (hx : 0 < srad z.1) :
    coords S g z (dr z.1) = ![1 / K.sqrt 3, 0] := by
  rw [coords,T_dr,zero_div,zero_smul,sub_zero,dr_dot_self hx,dn_dr S hx,dotProduct_zero]

end Lookout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
