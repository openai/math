module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof.Shaft

/-!
# The exact screen equation

Implements `Geod.ScreenTheory`.

For the screen reduction we use the same phase-space techniques
as in the reduced shaft calculation:

* Extend the phase to the tube. It solves Hamilton's equations up
  to a vertical residual, which we express via the pullback of the
  canonical 1-form (and null form). On the axis this calculation
  through two variations gives test fields whose symplectic pairings
  and residuals encode the Jacobi equation matrices.
* For any Jacobi field in the null hyperplane, tangent also to
  energy zero, project onto the screen. There is a useful expression
  for projected derivative (hence momentum) via Wronskians with the
  test fields; see `Projectible.yEq`. We differentiate this to get
  the screen Jacobi system and later use it also to lift the through
  solution. `On.facts`, `On.mismatch` specialize to the geometric columns.
* For the torque calculation, use isotropy of the leaf variations
  to write derivative of Gram as twice pairing with covariant
  momentum. The weight derivative then cancels from shear numerator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Ultra Set Filter ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

attribute [local irreducible] HasDifZ HolAt High Low

variable [Zoom]
/-! ## Chirp algebra -/

namespace Chirps

open Chirp

theorem det_mix (X g : Mat2 K) :
    (mix X g).det = X.det ^ 2 * g.det := by
  rw [mix,Matrix.det_mul, Matrix.det_mul,Matrix.det_transpose]
  ring

theorem sym_mix (X : Mat2 K) {g : Mat2 K} (h : g.IsSymm) :
    (mix X g).IsSymm := by
  unfold mix Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,h.eq,
    Matrix.mul_assoc]

theorem trace (F G : Mat2 K) : pair F G = (F * Gᵀ).trace := rfl

theorem pair_mix (g D G : Mat2 K) :
    pair g⁻¹ (mix D⁻¹ G) = pair (mix D g)⁻¹ G := by
  rw [trace, trace,mix,mix, Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc]

theorem numbers {D g : Mat2 K} (hg : g.IsSymm) (gn : g.det ≠ 0) (dn : D.det ≠ 0)
    (Q P : K) : Numbers D g Q P := by
  have sym := sym_mix D hg
  have qp : pair g⁻¹ (q D Q) = Q * (mix D g) 0 0 / (mix D g).det := by
    rw [q,pair_mix,Matrix.inv_def,Matrix.adjugate_fin_two]
    simp [pair,Fin.sum_univ_two]
    ring
  have pp : pair g⁻¹ (p D Q P) = Q * P * (mix D g) 0 1 / (mix D g).det := by
    rw [p,pair_mix,Matrix.inv_def,Matrix.adjugate_fin_two,sym.apply 0 1]
    simp [pair,Fin.sum_univ_two]
    ring
  refine ⟨det_mix .., sym_mix _ ?_, sym_mix _ ?_, qp,pp, fun h => ?_⟩
  · unfold Matrix.IsSymm; ext i j; fin_cases i <;> fin_cases j <;> rfl
  · unfold Matrix.IsSymm; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [pp,qp,shear]
  have hdet : (mix D g).det ≠ 0 := by rw [det_mix]; exact mul_ne_zero (pow_ne_zero _ dn) gn
  field_simp

theorem mix_entry (X g : Mat2 K) (i j) :
    mix X g i j = bil g (column X i) (column X j) := by
  rw [mix,Matrix.mul_assoc]; rfl

theorem dot_entry (X P : Mat2 K) (i j) :
    (Xᵀ * P) i j = column X i ⬝ᵥ column P j := rfl

theorem torque {g X P : Mat2 K} (hg : g.IsSymm) (h : (Xᵀ * P).IsSymm) :
    numerator (mix X g) ((2 : K) • (Xᵀ * P)) =
      2 * X.det * det2 (g *ᵥ column X 0) (column P 0) := by
  simp only [numerator, Matrix.smul_apply, smul_eq_mul]
  rw [h.apply 1 0,(sym_mix X hg).apply 1 0]
  simp only [mix_entry,dot_entry,bil]
  generalize g *ᵥ column X 0 = y
  simp [det2,cols,column,dotProduct,Matrix.det_fin_two,Fin.sum_univ_two]
  ring

end Chirps

omit [Zoom] in
theorem chirpAPI [ArcTheory] : ChirpAPI where
  numbers := Chirps.numbers
  torque := Chirps.torque
  dif_shear {_ F t} hf hn := by
    unfold Chirp.numerator
    rw [mul_comm (F t 0 0)]
    have d := hasDifZ_matrix_iffZ.mp (hf.hasDifZ 1)
    exact ((d 0 1).div (d 0 0) hn).difZ

/-! ## Residual

Extend the phase to the whole tube: the momentum is determined by
the time velocity, allowing clock `rate` off-axis. The resulting error
`res` in the phase ODE is vertical. We always differentiate on the tube
before restricting to the axis.
-/

theorem sub_wr (η ρ θ : Phase K) : wr (η - ρ) θ = wr η θ - wr ρ θ := by
  simp only [wr, Prod.snd_sub, Prod.fst_sub, sub_dotProduct, dotProduct_sub]
  abel

abbrev Tube := K × Vec2 K

namespace Residual
variable (o : Screen)

def dt : Tube := (1,0)

def rate (x : Tube) := o.factor / o.weight x

def phase (x : Tube) : Phase K :=
  (o.embed x, (-o.weight x / o.factor) •
    (o.d.g (o.embed x) *ᵥ difZ o.embed x dt))

def en (x : Tube) := energy o.d.g (phase o x)

def res (x : Tube) :=
  difZ (phase o) x dt - rate o x • ham o.d.g (phase o x)

def cross (u : Tube) (x : Tube) := o.pull x u dt

end Residual
open Residual

structure Off (o : Screen) (x : Tube) : Prop where
  embed : HolAt o.embed x
  weight : HolAt o.weight x
  factor : o.factor ≠ 0
  ne : o.weight x ≠ 0
  reg : Regular o.d.g (phase o x)
  sym : ∀ᶠ y in nhdsZ (phase o x).1, (o.d.g y).IsSymm

variable [ArcTheory]

namespace Off
variable {o : Screen} {x : Tube} (h : Off o x)
include h

theorem holG : HolAt (fun x => o.d.g (o.embed x)) x := h.reg.hol.comp (f := o.embed) h.embed

theorem holRate : HolAt (rate o) x := (HolAt.const _).div h.weight h.ne

theorem holP : HolAt (phase o) x :=
  h.embed.pair ((h.weight.neg.divConstGeo _).smul
    (h.holG.mulVecZ (h.embed.holAt_difZ_const _)))

theorem holRes : HolAt (res o) x :=
  (h.holP.holAt_difZ_const _).sub (h.holRate.smul (h.reg.hol_ham.comp h.holP))

theorem holPull (u v) : HolAt (fun x => o.pull x u v) x :=
  h.weight.mul ((h.embed.holAt_difZ_const _).dotZ
    (h.holG.mulVecZ (h.embed.holAt_difZ_const _)))

theorem holCross (u) : HolAt (cross o u) x := h.holPull u dt

theorem holNull : HolAt o.nullForm x := h.holCross dt

theorem fst (u) : (difZ (phase o) x u).1 = difZ o.embed x u :=
  (h.holP.hasDifZ u).fst.difZ.symm

theorem near : ∀ᶠ y in nhdsZ x, Off o y := by
  have p := h.holP.contAtZ.tendsto
  have s := h.holP.fst.contAtZ.tendsto.eventually (eventually_eventually_nhdsZ h.sym)
  filter_upwards [h.embed.eventually,h.weight.eventually,near_ne h.weight h.ne,
    p.eventually h.reg.eventually,s] with y a b c d e
  exact ⟨a,b,h.factor,c,d,e⟩

omit [ArcTheory] in
theorem vel : rate o x • Geod.vel o.d.g (phase o x) = difZ o.embed x dt := by
  simp only [Geod.vel, phase, Matrix.mulVec_smul]
  rw [vm_inv (M := o.d.g (o.embed x)) h.reg.det,smul_neg,smul_smul,← neg_smul]
  have hc : - (rate o x * (-o.weight x / o.factor)) = 1 := by
    unfold rate; field_simp [h.ne,h.factor]
  rw [hc,one_smul]

theorem vertical : (res o x).1 = 0 := by
  rw [res,Prod.fst_sub,h.fst,← h.vel]
  exact sub_self _

theorem vertical' (u) : (difZ (res o) x u).1 = 0 :=
  ((h.holRes.hasDifZ u).fst.congr (g := fun _ => 0)
    (h.near.mono fun _ k => k.vertical)).difZ.symm.trans (HasDifZ.const _).difZ

theorem pull (u) :
    (phase o x).2 ⬝ᵥ (difZ (phase o) x u).1 = -cross o u x / o.factor := by
  rw [h.fst, phase, smul_dotProduct,dotProduct_comm,smul_eq_mul,cross,Screen.pull,bil]
  ring

theorem pull_wr (u v) :
    o.factor * wr (difZ (phase o) x u) (difZ (phase o) x v) =
      difZ (cross o u) x v - difZ (cross o v) x u := by
  have d (u v) : difZ (fun y => (phase o y).2 ⬝ᵥ (difZ (phase o) y u).1) x v =
      -difZ (cross o u) x v / o.factor :=
    ((((h.holCross u).hasDifZ v).neg.divConstGeo o.factor).congr
      (h.near.mono fun _ k => (k.pull u).symm)).difZ
  rw [wr_pull h.holP,d,d]
  field_simp [h.factor]
  ring

theorem enEq : o.nullForm x = -(2*o.factor) * (rate o x * en o x) := by
  have e := h.pull dt
  rw [h.fst, ← h.vel,dotProduct_smul,smul_eq_mul] at e
  unfold en energy
  change cross o dt x = _
  field_simp [h.factor] at e
  linear_combination e

theorem den (u) :
    HasDifZ (en o) x u (wr (difZ (phase o) x u) (ham o.d.g (phase o x))) :=
  ((h.holP.hasDifZ u).comp h.reg.hol_energy).congr_value
    (h.reg.denergy ((mem_of_mem_nhdsZ h.sym : _)) _).difZ

theorem dnull (u) :
    difZ o.nullForm x u = -(2*o.factor) *
      (difZ (rate o) x u * en o x +
        rate o x * wr (difZ (phase o) x u) (ham o.d.g (phase o x))) := by
  have d := (HasDifZ.const (-(2*o.factor))).mul ((h.holRate.hasDifZ u).mul (h.den u))
  rw [zero_mul,zero_add] at d
  exact (d.congr (h.near.mono fun _ k => k.enEq.symm)).difZ

theorem residual (u) :
    o.factor * wr (res o x) (difZ (phase o) x u) =
      difZ o.nullForm x u / 2 - difZ (cross o u) x dt -
        o.factor * (difZ (rate o) x u * en o x) := by
  rw [res,sub_wr,smul_wr,wr_swap (ham ..), mul_sub,h.pull_wr]
  change difZ o.nullForm x u - _ - _ = _
  rw [h.dnull]; ring

end Off

/-! ## On axis -/

/-- Restriction to the axis. -/
theorem along {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : Tube → A} {t : K} (hf : HolAt f (t,0)) :
    HasDifZ (fun u => f (u,0)) t 1 (difZ f (t,0) dt) :=
  (HasDifZ.id.pair (HasDifZ.const 0)).comp hf

theorem chain1 {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} {g : K → K} {t : K} (hf : HolAt f (g t)) (hg : HolAt g t) :
    HasDifZ (fun u => f (g u)) t 1 (difZ g t 1 • difZ f (g t) 1) := by
  refine ((hg.hasDifZ _).comp hf).congr_value ?_
  rw [← hf.difZ_dir_smul,smul_eq_mul,mul_one]

structure On (h : ℝ) (w : Scale) (o : Screen) (t : K) : Prop where
  p : o.Placed t
  r : o.Ready h w (o.time t)

open Screen (axis)
open Proof.Path

variable {h : ℝ} {w : Scale} {o : Screen} {t : K}

-- Carry a fixed set of theory parameters internally.

set_option linter.unusedSectionVars false
variable [TravelAPI] [ActionAPI] [ElemTheory] [GenericTheory]

namespace On

variable (a : On h w o t)
include a

theorem center : o.centered t := a.p.germ.mem

theorem weight : o.weight (t,0) ≠ 0 :=
  left_ne_zero_of_mul (a.center.2.1.symm ▸ a.p.factor)

theorem pace : o.pace t ≠ 0 :=
  right_ne_zero_of_mul (a.center.2.1.symm ▸ a.p.factor)

theorem rateEq : rate o (t,0) = o.pace t := by
  rw [rate, div_eq_iff a.weight, mul_comm, a.center.2.1]

theorem path : Path o.toShaft h w (o.time t) := Frame.path a.r

theorem alongZ :
    HasDifZ (fun u => Z o.toShaft (o.time u)) t 1
      (o.pace t • H o.toShaft (o.time t)) := by
  rw [← a.path.hasZ.difZ]
  exact chain1 a.path.holZ a.p.hol_time

theorem pos : o.embed (t,0) = (Z o.toShaft (o.time t)).1 := a.center.1

theorem alongV :
    difZ o.embed (t,0) dt = o.pace t • (H o.toShaft (o.time t)).1 :=
  (along a.p.hol_embed).difZ.symm.trans
    (a.alongZ.fst.congr (Eventually.mono a.p.germ (fun _ k => k.1.symm))).difZ

theorem metric : o.d.g (o.embed (t,0)) = o.g (o.time t) := by rw [a.pos]; rfl

theorem phaseEq : phase o (t,0) = Z o.toShaft (o.time t) := by
  rw [phase,a.alongV,a.pos,Matrix.mulVec_smul]
  refine Prod.ext rfl ?_
  change _ • (_ • (o.d.g _ *ᵥ vel o.d.g (Z o.toShaft (o.time t)))) = _
  rw [a.path.reg.gv,smul_smul,div_mul_eq_mul_div,neg_mul,a.center.2.1,neg_div,
    div_self a.p.factor, neg_one_smul,neg_neg]

theorem sym : ∀ᶠ y in nhdsZ (Z o.toShaft (o.time t)).1, (o.d.g y).IsSymm :=
  Eventually.mono (eventually_high_nhdsZ h) (lawsAim a.r.guide).symm

theorem off : Off o (t,0) :=
  ⟨a.p.hol_embed, a.p.hol_weight, a.p.factor, a.weight,
   a.phaseEq.symm ▸ a.path.reg, a.phaseEq.symm ▸ a.sym⟩

theorem holA : HolAt o.A t :=
  holAt_matrix_iffZ.mpr (fun _ _ => (a.off.holPull ..).comp (f := fun v => (v,0)) (HolAt.id.pair (.const _)))

theorem holD : HolAt o.D t :=
  holAt_matrix_iffZ.mpr (fun i _ =>
    ((a.off.holCross (axis i)).holAt_difZ_const _).comp (f := fun v => (v,0)) (HolAt.id.pair (.const _)))

theorem holR : HolAt o.R t :=
  holAt_matrix_iffZ.mpr (fun _ _ =>
    (((a.off.holNull.holAt_difZ_const _).holAt_difZ_const _).divConstGeo 2).comp (f := fun v => (v,0))
      (HolAt.id.pair (.const _)))

theorem near : ∀ᶠ u in nhdsZ t, On h w o u := by
  have d := near_ne a.holA.detZ a.p.det
  have c := (HolAt.id (x := t) |>.pair (HolAt.const (0 : Vec2 K))).contAtZ.tendsto
  filter_upwards [a.p.hol_time.contAtZ.tendsto.eventually (nearby a.r),
    a.p.hol_time.eventually,c.eventually a.off.near,eventually_eventually_nhdsZ a.p.germ,d]
    with u r m f g n
  exact ⟨⟨m,f.embed,f.weight,g,f.factor,n⟩,r⟩

theorem phaseDt :
    difZ (phase o) (t,0) dt = o.pace t • H o.toShaft (o.time t) :=
  (along a.off.holP).difZ.symm.trans
    (a.alongZ.congr (a.near.mono fun _ k => k.phaseEq.symm)).difZ

theorem resEq : res o (t,0) = 0 := by
  rw [res,a.phaseDt,a.phaseEq,a.rateEq]
  exact sub_self _

theorem en0 : en o (t,0) = 0 := by
  rw [en,a.phaseEq]
  exact (lawsAim a.r.guide).null

theorem null : o.nullForm (t,0) = 0 := by rw [a.off.enEq,a.en0,mul_zero,mul_zero]

theorem timeNull : difZ o.nullForm (t,0) dt = 0 :=
  ((along a.off.holNull).congr (g := fun _ => 0)
    (a.near.mono fun _ k => k.null)).difZ.symm.trans (HasDifZ.const _).difZ

theorem crossNull (i) : difZ (cross o (axis i)) (t,0) dt = 0 :=
  ((along (a.off.holCross _)).congr (g := fun _ => 0)
    (a.near.mono fun _ k => k.center.2.2 i)).difZ.symm.trans (HasDifZ.const _).difZ

theorem axNull (i) : difZ o.nullForm (t,0) (axis i) = 0 := by
  have e := a.off.residual (axis i)
  rw [a.resEq,zero_wr,a.en0,a.crossNull] at e
  linear_combination -2*e

omit a in
theorem hor (x : Vec2 K) :
    (0,x) = x 0 • axis 0 + x 1 • axis 1 := by
  apply Prod.ext
  · simp [axis]
  · simpa [Fin.sum_univ_two,axis] using vec_eq_sum x

theorem critical (u) : difZ o.nullForm (t,0) u = 0 := by
  rw [show u = u.1 • dt + (0,u.2) by ext <;> simp [dt],hor]
  have f := a.off.holNull
  simp only [f.difZ_dir_add,f.difZ_dir_smul,a.timeNull,a.axNull,smul_zero,add_zero]

theorem wrH (u) :
    wr (difZ (phase o) (t,0) u) (H o.toShaft (o.time t)) = 0 := by
  have n := a.off.dnull u
  rw [a.critical,a.en0,a.phaseEq,a.rateEq] at n
  simpa [a.p.factor,a.pace,H] using n.symm

theorem den (u) : HasDifZ (en o) (t,0) u 0 := by
  have e := a.off.den u
  rw [a.phaseEq] at e
  exact e.congr_value (a.wrH u)

theorem dres (u v) :
    o.factor * wr (difZ (res o) (t,0) v) (difZ (phase o) (t,0) u) =
      difZ (fun x => difZ o.nullForm x u) (t,0) v / 2 -
        difZ (fun x => difZ (cross o u) x v) (t,0) dt := by
  have l := (HasDifZ.const o.factor).mul ((a.off.holRes.hasDifZ v).wrGeo
    ((a.off.holP.holAt_difZ_const u).hasDifZ _))
  simp only [a.resEq,zero_wr,zero_mul,zero_add,add_zero] at l
  have k := (HasDifZ.const o.factor).mul
    (((a.off.holRate.holAt_difZ_const u).hasDifZ v).mul (a.den v))
  have r := ((((a.off.holNull.holAt_difZ_const u).hasDifZ v).divConstGeo 2).sub
    (((a.off.holCross u).holAt_difZ_const dt).hasDifZ v)).sub k
  simp only [a.en0,mul_zero,add_zero,sub_zero] at r
  rw [(a.off.holCross u).difZ_comm] at r
  exact l.difZ.symm.trans (r.congr (a.off.near.mono fun _ g => (g.residual u).symm)).difZ

theorem dresH (v) : wr (difZ (res o) (t,0) v) (H o.toShaft (o.time t)) = 0 := by
  have n : difZ (fun x => difZ o.nullForm x v) (t,0) dt = 0 :=
    ((along (a.off.holNull.holAt_difZ_const v)).congr (g := fun _ => 0)
      (a.near.mono fun _ k => k.critical v)).difZ.symm.trans (HasDifZ.const _).difZ
  have k := a.dres dt v
  rw [a.phaseDt,wr_smul,a.off.holNull.difZ_comm,
    show cross o dt = o.nullForm from rfl,n] at k
  simpa [a.p.factor,a.pace] using k

theorem symR : (o.R t).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply,Screen.R,Matrix.of_apply]
  rw [a.off.holNull.difZ_comm]

end On

def test (o : Screen) (t : K) (i) := difZ (phase o) (t,0) (axis i)
def err (o : Screen) (t : K) (i) := difZ (res o) (t,0) (axis i)

namespace On
variable (a : On h w o t)
include a

theorem dresT (i j) : o.factor * wr (err o t j) (test o t i) =
    o.R t j i - difZ o.D t 1 i j := by
  have d : difZ (fun x => difZ (cross o (axis i)) x (axis j)) (t,0) dt =
      difZ o.D t 1 i j :=
    (along ((a.off.holCross _).holAt_difZ_const _)).difZ.symm.trans
      (hasDifZ_matrix_iffZ.mp (a.holD.hasDifZ 1) i j).difZ
  rw [err,test,a.dres,d,a.symR.apply i j]
  rfl

theorem wrTT (i j) :
    o.factor * wr (test o t i) (test o t j) = o.D t i j - o.D t j i :=
  a.off.pull_wr _ _

theorem wrTH (i) : wr (test o t i) (H o.toShaft (o.time t)) = 0 := a.wrH _

theorem errVertical (i) : (err o t i).1 = 0 := a.off.vertical' _

end On

/-! ## Covariant derivative

Here we mean the derivative in phase in the moving frame of
the linearized Hamiltonian flow: no Christoffel symbols needed.
-/

def nil (o : Screen) (t : K) := H o.toShaft (o.time t)

def HasCov (o : Screen) (t : K) (y : K → Phase K) (v : Phase K) :=
  HasDifZ y t 1 (o.pace t •
    difZ (ham o.d.g) (Z o.toShaft (o.time t)) (y t) + v)

namespace On
variable (a : On h w o t)
include a

section
variable {y z : K → Phase K} {v v' : Phase K}

theorem covAdd (dy : HasCov o t y v) (dz : HasCov o t z v') :
    HasCov o t (fun s => y s + z s) (v+v') := by
  unfold HasCov at *
  refine (dy.add dz).congr_value ?_
  rw [a.path.reg.hol_ham.difZ_dir_add,smul_add]; abel

theorem covSub (dy : HasCov o t y v) (dz : HasCov o t z v') :
    HasCov o t (fun s => y s - z s) (v-v') := by
  unfold HasCov at *
  refine (dy.sub dz).congr_value ?_
  rw [a.path.reg.hol_ham.difZ_dir_sub,smul_sub]; abel

theorem covSmul {c : K → K} {r} (dc : HasDifZ c t 1 r) (dy : HasCov o t y v) :
    HasCov o t (fun s => c s • y s) (r • y t + c t • v) := by
  unfold HasCov at *
  refine (dc.smul dy).congr_value ?_
  rw [a.path.reg.hol_ham.difZ_dir_smul,smul_add,smul_comm (o.pace t)]; abel

theorem covWr (dy : HasCov o t y v) (dz : HasCov o t z v') :
    HasDifZ (fun s => wr (y s) (z s)) t 1 (wr v (z t) + wr (y t) v') := by
  unfold HasCov at *
  refine (dy.wrGeo dz).congr_value ?_
  rw [add_wr,wr_add,smul_wr,wr_smul]
  linear_combination o.pace t * a.path.reg.wr_dham a.sym (y t) (z t)

theorem vertWr (dy : HasCov o t y v) (h : ∀ᶠ s in nhdsZ t, (y s).1 = 0) (p : Phase K) :
    o.factor * wr (y t) p = o.weight (t,0) * bil (o.g (o.time t)) p.1 v.1 := by
  unfold HasCov at dy
  have k := (dy.fst.congr (g := fun _ => 0) h).difZ.symm.trans (HasDifZ.const _).difZ
  have hz : (y t).1 = 0 := (mem_of_mem_nhdsZ h : _)
  have r := a.path.reg
  have m := r.dvel_relation (y t)
  rw [hz,difZ_dir_zero,Matrix.zero_mulVec,zero_add] at m
  rw [Prod.fst_add,Prod.smul_fst, ← r.hol_ham.difZ_fst] at k
  change o.pace t • difZ (vel o.d.g) _ _ + _ = 0 at k
  change o.g (o.time t) *ᵥ _ = _ at m
  rw [wr,hz,dotProduct_zero,sub_zero,dotProduct_comm,← a.center.2.1,
    eq_neg_of_add_eq_zero_right k, bil,Matrix.mulVec_neg,Matrix.mulVec_smul,m,
    smul_neg,neg_neg,dotProduct_smul,smul_eq_mul,mul_assoc]

end

theorem covJac {y : K → Phase K} (hy : HolAt y (o.time t))
    (j : FieldJac o.toShaft y (o.time t)) :
    HasCov o t (fun s => y (o.time s)) 0 := by
  refine (chain1 hy a.p.hol_time).congr_value ?_
  rw [add_zero,(show HasDifZ .. from j).difZ]
  rfl

theorem covNil : HasCov o t (nil o) 0 :=
  a.covJac (a.path.reg.hol_ham.comp a.path.holZ) a.path.jacH

theorem covTest (i) :
    HasCov o t (fun s => test o s i)
      (err o t i + difZ (rate o) (t,0) (axis i) • nil o t) := by
  have p := a.off.holP
  refine (along (p.holAt_difZ_const _)).congr_value ?_
  rw [p.difZ_comm]
  have e := ((p.holAt_difZ_const dt).hasDifZ (axis i)).sub
    ((a.off.holRate.hasDifZ _).smul ((p.hasDifZ _).comp a.off.reg.hol_ham))
  have k : err o t i = _ := e.difZ
  rw [a.phaseEq,a.rateEq] at k
  rw [k,nil,H]
  dsimp only [test]
  abel

end On

/-! ## The moving frame on the screen -/

def E (o : Screen) (t : K) (i) := difZ o.embed (t,0) (axis i)
def frameQ (o : Screen) (t : K) :=
  quad (Frame.q o.toShaft (o.time t)) (E o t 0) (E o t 1) (o.L (o.time t))

def long (o : Screen) (t : K) (v : K4) := ((frameQ o t)⁻¹ *ᵥ v) 3

theorem projAdd (o : Screen) (t : K) (u v) :
    o.project t (u+v) = o.project t u + o.project t v := by
  unfold Screen.project
  rw [← Matrix.mulVec_add]
  congr 1
  funext i; rw [bil_add,mul_add]; rfl

theorem projSmul (o : Screen) (t c : K) (v) :
    o.project t (c • v) = c • o.project t v := by
  unfold Screen.project
  rw [← Matrix.mulVec_smul]
  congr 1
  funext i; rw [bil_smul,mul_left_comm]; rfl

namespace On
variable (a : On h w o t)
include a

theorem testE (i) : (test o t i).1 = E o t i := a.off.fst _

theorem pair (i j) :
    o.weight (t,0) * bil (o.g (o.time t)) (E o t i) (E o t j) = o.A t i j := by
  rw [← a.metric]; rfl

theorem gram : o.A t = o.weight (t,0) • Geod.gram (o.g (o.time t)) (E o t 0) (E o t 1) := by
  ext i j; rw [← a.pair]
  fin_cases i <;> fin_cases j <;> rfl

theorem symA : (o.A t).IsSymm := by
  ext i j; rw [Matrix.transpose_apply,← a.pair,← a.pair,bil_comm a.path.sym]

theorem ort (i) : bil (o.g (o.time t)) (E o t i) (o.L (o.time t)) = 0 := by
  have q : o.weight (t,0) * bil (o.d.g _) (E o t i) (difZ o.embed (t,0) dt) = 0 :=
    a.center.2.2 i
  rw [a.metric,a.alongV,← a.path.L,bil_smul] at q
  simpa [a.weight,a.pace] using q

theorem ort' (i) : bil (o.g (o.time t)) (o.L (o.time t)) (E o t i) = 0 :=
  (bil_comm a.path.sym ..).trans (a.ort i)

theorem projL : o.project t (o.L (o.time t)) = 0 := by
  unfold Screen.project
  refine (congrArg (_ *ᵥ ·) (show _ = 0 from ?_)).trans (Matrix.mulVec_zero _)
  funext i; rw [show difZ _ _ _ = E o t i from rfl,a.ort,mul_zero]; rfl

theorem projE (j) : o.project t (E o t j) = Pi.single j 1 := by
  unfold Screen.project
  refine Eq.trans ?_ (vm_inv a.p.det _)
  congr 1
  funext i; rw [Matrix.mulVec,dotProduct_single,mul_one]
  exact a.pair i j

theorem frameDet : (frameQ o t).det ≠ 0 := by
  have d := a.p.det
  rw [a.gram,Matrix.det_smul] at d
  have e := nullVolume a.path.sym (Frame.q o.toShaft (o.time t)) _ _ _
    (a.ort' 0) (a.ort' 1) (Frame.orth_ll a.r)
  unfold frameQ
  intro n
  rw [n,zero_pow (by decide),mul_zero,Frame.q_test a.r] at e
  exact (neg_ne_zero.mpr (mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr a.r.axes.j_zero_ne)) (right_ne_zero_of_mul d))) e.symm

theorem decomp {v} (hv : bil (o.g (o.time t)) (o.L (o.time t)) v = 0) :
    v = o.project t v 0 • E o t 0 + o.project t v 1 • E o t 1 +
      long o t v • o.L (o.time t) := by
  let c := (frameQ o t)⁻¹ *ᵥ v
  have e : v = c 0 • Frame.q o.toShaft (o.time t) +
      c 1 • E o t 0 + c 2 • E o t 1 + c 3 • o.L (o.time t) := by
    refine (show v = frameQ o t *ᵥ c from (vm_cancel a.frameDet _).symm).trans ?_
    funext i
    rw [Matrix.mulVec,dotProduct_comm,dotProduct,Fin.sum_univ_four]
    rfl
  rw [e] at hv
  simp only [bil_add,bil_smul,a.ort',Frame.orth_ll a.r,Frame.q_test a.r,mul_zero,add_zero] at hv
  rw [mul_eq_zero] at hv
  rw [hv.resolve_right (neg_ne_zero.mpr a.r.axes.j_zero_ne),zero_smul,zero_add] at e
  have p := congrArg (o.project t) e
  rw [projAdd,projAdd,projSmul,projSmul,projSmul,a.projE,a.projE,a.projL] at p
  rw [p]
  simp; exact e

theorem holE (i) : HolAt (fun u => E o u i) t :=
  (a.p.hol_embed.holAt_difZ_const _).comp (f := fun u => (u,0)) (HolAt.id.pair (.const _))

theorem holG : HolAt (fun u => o.g (o.time u)) t := a.path.holG.comp a.p.hol_time

theorem holW : HolAt (fun u => o.weight (u,0)) t :=
  a.p.hol_weight.comp (f := fun u => (u,0)) (HolAt.id.pair (.const _))

theorem holProj {v : K → K4} (hv : HolAt v t) : HolAt (fun u => o.project u (v u)) t :=
  (a.holA.matrix_invZ a.p.det).mulVecZ (holAt_pi_iff.mpr fun i =>
    a.holW.mul ((a.holE i).dotZ (a.holG.mulVecZ hv)))

theorem holFrame : HolAt (frameQ o) t := by
  refine holAt_matrix_iffZ.mpr fun i j => ?_
  fin_cases j
  · exact (((zHol a.r.guide).holAt_difZ_const _).comp (f := fun u => (o.ℓ,o.time u))
      ((HolAt.const _).pair a.p.hol_time)).apply i
  · exact (a.holE _).apply i
  · exact (a.holE _).apply i
  · exact (a.path.holL.comp a.p.hol_time).apply i

theorem holLong {v : K → K4} (hv : HolAt v t) : HolAt (fun u => long o u (v u)) t :=
  ((a.holFrame.matrix_invZ a.frameDet).mulVecZ hv).apply _

end On

/-! ## Projected Jacobi fields -/

def X (o : Screen) (y : K → Phase K) (t : K) := o.project t (y t).1

def W (o : Screen) (y : K → Phase K) (t : K) (i) :=
  o.factor * wr (test o t i) (y t)

/-- The remainder after splitting off screen and longitudinal components. -/
def rest (o : Screen) (y : K → Phase K) (t : K) :=
  y t - (X o y t 0 • test o t 0 + X o y t 1 • test o t 1 +
    long o t (y t).1 • nil o t)

theorem split_phase (o : Screen) (y : K → Phase K) (t) :
    y t = rest o y t + (X o y t 0 • test o t 0 + X o y t 1 • test o t 1 +
      long o t (y t).1 • nil o t) :=
  (sub_add_cancel ..).symm

structure Projectible (h : ℝ) (w : Scale) (o : Screen) (y : K → Phase K) : Prop where
  hol {t : K} : On h w o t → HolAt y t
  cov {t : K} : On h w o t → HasCov o t y 0
  ort {t : K} : On h w o t → bil (o.g (o.time t)) (o.L (o.time t)) (y t).1 = 0
  null {t : K} : On h w o t → wr (nil o t) (y t) = 0

namespace Projectible
variable {y : K → Phase K} (p : Projectible h w o y) (a : On h w o t)
include p a

theorem holX : HolAt (X o y) t := a.holProj (p.hol a).fst

theorem vertical : (rest o y t).1 = 0 := by
  rw [rest,Prod.fst_sub,Prod.fst_add,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,Prod.smul_fst,
    a.testE,a.testE,nil, ← a.path.L]
  exact sub_eq_zero.mpr (a.decomp (p.ort a))

theorem wrRest (i) :
    o.factor * wr (test o t i) (rest o y t) =
      (o.A t *ᵥ difZ (X o y) t 1) i := by
  have d := (p.holX a).hasDifZ 1
  have e := (a.holLong (p.hol a).fst).hasDifZ 1
  have c : HasCov o t (rest o y) _ := a.covSub (p.cov a)
    (a.covAdd (a.covAdd (a.covSmul (d.apply 0) (a.covTest 0))
      (a.covSmul (d.apply 1) (a.covTest 1))) (a.covSmul e a.covNil))
  rw [wr_swap,mul_neg,a.vertWr c (a.near.mono fun _ b => p.vertical b)]
  rw [zero_sub,Prod.fst_neg,bil,Matrix.mulVec_neg,dotProduct_neg,mul_neg,neg_neg,← bil]
  simp only [smul_zero,add_zero,Prod.fst_add,Prod.smul_fst,a.testE,a.errVertical,zero_add,
    nil, ← a.path.L,bil_add,bil_smul,a.ort,mul_zero]
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two, ← a.pair, ← a.pair]
  ring

theorem yEq :
    o.y (X o y) t = W o y t + (o.D t)ᵀ *ᵥ X o y t := by
  funext i
  rw [Screen.y,Pi.add_apply,Pi.add_apply,W,split_phase o y t]
  simp only [wr_add,wr_smul,nil,a.wrTH,mul_zero,add_zero,mul_add,p.wrRest a]
  rw [mul_left_comm o.factor,mul_left_comm o.factor,a.wrTT,a.wrTT]
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_two]
  ring

theorem errPair (i) :
    o.factor * wr (err o t i) (y t) =
      ((o.R t - (difZ o.D t 1)ᵀ) *ᵥ X o y t) i := by
  have h : wr (err o t i) (rest o y t) = 0 := by
    rw [wr,p.vertical a,a.errVertical,dotProduct_zero,dotProduct_zero,sub_self]
  have n : wr (err o t i) (nil o t) = 0 := a.dresH _
  rw [split_phase o y t]
  simp only [wr_add,wr_smul,h,n,mul_zero,add_zero,zero_add,mul_add]
  rw [mul_left_comm o.factor,mul_left_comm o.factor,a.dresT,a.dresT,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  simp only [Matrix.sub_apply, Matrix.transpose_apply]
  ring

theorem dW : HasDifZ (W o y) t 1 ((o.R t - (difZ o.D t 1)ᵀ) *ᵥ X o y t) := by
  refine hasDifZ_pi_iff.mpr fun i => ?_
  refine ((HasDifZ.const o.factor).mul (a.covWr (a.covTest i) (p.cov a))).congr_value ?_
  rw [zero_mul,zero_add,wr_zero,add_zero,add_wr,smul_wr,p.null a,mul_zero,add_zero,p.errPair a]

theorem dy : HasDifZ (o.y (X o y)) t 1
    ((o.D t)ᵀ *ᵥ difZ (X o y) t 1 + o.R t *ᵥ X o y t) := by
  have d := (p.dW a).add
    ((a.holD.hasDifZ 1).transposeZ.mulVecZ ((p.holX a).hasDifZ _))
  refine (d.congr (a.near.mono fun _ b => (p.yEq b).symm)).congr_value ?_
  rw [Matrix.sub_mulVec]; abel

theorem column : o.Column t (X o y) := by
  have x := p.holX a
  refine ⟨x, (a.holA.mulVecZ (x.holAt_difZ_const _)).add (a.holD.mulVecZ x),
    ((x.hasDifZ 1).pair (p.dy a)).difZ.trans ?_⟩
  simp only [Screen.jacField,jacField,Screen.state,Screen.y,add_sub_cancel_right,vm_inv a.p.det]

theorem nilRest : wr (nil o t) (rest o y t) = 0 := by
  have d (i) : wr (nil o t) (test o t i) = 0 := by rw [wr_swap,nil,a.wrTH,neg_zero]
  have k := p.null a
  rw [split_phase o y t] at k
  simpa only [wr_add,wr_smul,d,wr_self,mul_zero,add_zero] using k

theorem restPair {z} (q : Projectible h w o z) :
    o.factor * wr (z t) (rest o y t) =
      X o z t ⬝ᵥ (o.A t *ᵥ difZ (X o y) t 1) := by
  have h : wr (rest o z t) (rest o y t) = 0 := by
    rw [wr,p.vertical a,q.vertical a,dotProduct_zero,dotProduct_zero,sub_self]
  rw [split_phase o z t]
  simp only [add_wr,smul_wr,p.nilRest a,h,mul_zero,add_zero,zero_add,mul_add]
  rw [mul_left_comm o.factor,mul_left_comm o.factor,p.wrRest a,p.wrRest a,
    dotProduct,Fin.sum_univ_two]

theorem bracket_eq {z} (q : Projectible h w o z) :
    bracket (o.state (X o y) t) (o.state (X o z) t) = o.factor * wr (y t) (z t) := by
  simp only [bracket,Screen.state,q.yEq a]
  rw [Screen.y,dotProduct_add,dotProduct_add,Matrix.dotProduct_transpose_mulVec,
    add_sub_add_right_eq_sub,split_phase o y t]
  simp only [add_wr,smul_wr,q.null a,mul_zero,add_zero,mul_add]
  rw [wr_swap (rest ..), mul_neg,p.restPair a q,dotProduct,Fin.sum_univ_two]
  simp only [W]
  ring

end Projectible

theorem col0 (x y : Vec2 K) : column (cols x y) 0 = x := by ext i; fin_cases i <;> rfl
theorem col1 (x y : Vec2 K) : column (cols x y) 1 = y := by ext i; fin_cases i <;> rfl

theorem projU (h w) (o : Screen) : Projectible h w o (fun t => o.U (o.time t)) :=
  ⟨fun a => a.path.holU.comp a.p.hol_time,fun a => a.covJac a.path.holU a.path.jacU,
    fun a => Frame.orth_u a.r, fun a => by rw [nil,← a.path.uEq,wr_swap,a.path.wr_H,neg_zero]⟩

theorem projN (h w) (o : Screen) : Projectible h w o (fun t => o.N (o.time t)) :=
  ⟨fun a => a.path.holN.comp a.p.hol_time,fun a => a.covJac a.path.holN a.path.jacN,
    fun a => Frame.orth_n a.r, fun a => by rw [nil,← a.path.nEq,wr_swap,a.path.wr_H,neg_zero]⟩

theorem projV (h w) (o : Screen) : Projectible h w o (fun t => o.V (o.time t)) :=
  ⟨fun a => a.path.holV.comp a.p.hol_time,fun a => a.covJac a.path.holV a.path.jacV,
    fun a => Frame.orth_v a.r, fun a => by
      rw [wr_swap, neg_eq_zero]
      exact a.path.wr_H (v _)⟩

namespace On
variable (a : On h w o t)
include a

theorem frame_gram {x y} (hx : bil (o.g (o.time t)) (o.L (o.time t)) x = 0)
    (hy : bil (o.g (o.time t)) (o.L (o.time t)) y = 0) :
    mix (cols (o.project t x) (o.project t y)) (o.A t) =
      o.weight (t,0) • Geod.gram (o.g (o.time t)) x y := by
  rw [mix,a.gram, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  symm
  apply screen_change a.path.sym (Frame.orth_ll a.r) (a.ort' _) (a.ort' _) _
    (long o t x) (long o t y)
  · rw [duo_mul,col0]; exact a.decomp hx
  · rw [duo_mul,col1]; exact a.decomp hy

theorem facts : o.Facts t := by
  have u := projU h w o
  have n := projN h w o
  have v := projV h w o
  have cg : mix (o.central t) (o.A t) = o.weight (t,0) • o.C (o.time t) :=
    a.frame_gram (u.ort a) (n.ort a)
  refine ⟨a.null,a.critical,a.holA,a.holD,a.holR,a.symA,a.symR,a.pace,a.weight,?_,
    u.column a,n.column a,v.column a,(u.bracket_eq a n).trans ?_,
    (u.bracket_eq a v).trans ?_,(n.bracket_eq a v).trans ?_,
    cg, a.frame_gram (u.ort a) (v.ort a), ?_,?_⟩
  · intro x hx
    refine ⟨long o t x,?_⟩
    have e := a.p.hol_embed
    rw [hor,e.difZ_dir_add,e.difZ_dir_smul,e.difZ_dir_smul]
    exact a.decomp hx
  · rw [Frame.wr_un a.r]
  · rw [Frame.wr_uv a.r,mul_zero]
  · rw [Frame.wr_nv a.r,mul_neg]
  · rw [(Frame.frame a.r).det_iff]
    have e := congrArg Matrix.det cg
    rw [Chirps.det_mix,Matrix.det_smul] at e
    simpa [a.weight,a.p.det] using
      (not_congr (eq_iff_eq_cancel_right.mpr e.symm (c := 0)))
  · intro e
    rw [Screen.xv,Screen.xn,e, Initial.v_zero (show o.Ready h w 0 by rw [← e]; exact a.r)]

theorem vEq (d : (o.jac (o.time t)).det ≠ 0) :
    o.xv t = o.a (o.time t) • o.xu t + o.b (o.time t) • o.xn t := by
  rw [Screen.xv,Law.position a.r d,projAdd,projAdd,projSmul,projSmul,projSmul,
    a.projL,smul_zero,add_zero]
  rfl

theorem mismatch (d : (o.jac (o.time t)).det ≠ 0) : o.Mismatch t := by
  have e : o.leaf t = o.central t * o.change (o.time t) := by
    rw [Screen.leaf,a.vEq d,Screen.central,Shaft.change]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cols,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  refine ⟨e, ?_, ?_⟩
  · rw [e,Matrix.det_mul,Shaft.change,Matrix.det_fin_two]
    simp
  have n := a.p.hol_time.contAtZ.tendsto.eventually (Law.near a.r d)
  have u := (chain1 (Law.hol_a a.r d) a.p.hol_time).smul (a.facts.u.hol_x.hasDifZ _)
  have v := (chain1 (Law.hol_b a.r d) a.p.hol_time).smul (a.facts.n.hol_x.hasDifZ _)
  have k := ((u.add v).congr (g := o.xv)
    ((a.near.and n).mono fun _ b => (b.1.vEq b.2.2).symm)).difZ
  rw [k,mul_comm,← smul_smul,← projSmul,Law.mism a.r d,projAdd,projAdd,
    projSmul,projSmul,projSmul,a.projL,smul_zero,add_zero]
  simp only [Screen.pace,Screen.xu,Screen.xn,smul_add,smul_eq_mul,← smul_smul]
  abel

/-! ## Torque for the screen leaf -/

theorem cov_rate {x z} (hx : o.Column t x) (hz : o.Column t z)
    (e : bracket (o.state x t) (o.state z t) = 0) :
    HasDifZ (fun u => bil (o.A u) (x u) (z u)) t 1
      (2 * (x t ⬝ᵥ o.cov z t)) := by
  refine ((hx.hol_x.hasDifZ 1).dotZ
    ((a.holA.hasDifZ _).mulVecZ (hz.hol_x.hasDifZ _))).congr_value ?_
  simp only [bracket,Screen.state,Screen.y,dotProduct_add] at e
  simp only [Screen.cov,Screen.y,Matrix.sub_mulVec,dotProduct_add,dotProduct_smul,
    dotProduct_sub,smul_eq_mul]
  rw [vm_comm a.symA,Matrix.dotProduct_transpose_mulVec]
  linear_combination -e

theorem gram_rate : HasDifZ (fun u => mix (o.leaf u) (o.A u)) t 1
    ((2 : K) • ((o.leaf t)ᵀ * o.momenta t)) := by
  have f := a.facts
  refine hasDifZ_matrix_iffZ.mpr fun i j => ?_
  have cases' (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> decide
  rcases cases' i with rfl | rfl <;> rcases cases' j with rfl | rfl <;>
    simp only [Matrix.smul_apply,Chirps.dot_entry,Chirps.mix_entry,
      Screen.leaf,Screen.momenta,col0,col1]
  · exact a.cov_rate f.u f.u (sub_self _)
  · exact a.cov_rate f.u f.v f.wr_uv
  · exact a.cov_rate f.v f.u (sub_eq_zero.mpr (sub_eq_zero.mp f.wr_uv).symm)
  · exact a.cov_rate f.v f.v (sub_self _)

theorem symmetric : ((o.leaf t)ᵀ * o.momenta t).IsSymm := by
  have d := a.gram_rate
  have e := d.transposeZ.congr (g := fun u => mix (o.leaf u) (o.A u))
    (a.near.mono fun _ b => (Chirps.sym_mix _ b.symA).eq)
  have k := e.difZ.symm.trans d.difZ
  rw [Matrix.transpose_smul] at k
  exact smul_right_injective _ two_ne_zero k

theorem dif : difZ o.weightedGram t 1 = (2 : K) • ((o.leaf t)ᵀ * o.momenta t) :=
  (a.gram_rate.congr (a.near.mono fun _ b => b.facts.leaf_gram)).difZ

theorem torque : o.Torque t := by
  refine ⟨a.symmetric,a.dif,fun H => ?_⟩
  dsimp only
  have x : mix (o.leaf t * H) (o.A t) = mix H (mix (o.leaf t) (o.A t)) := by
    simp only [mix,Matrix.transpose_mul,Matrix.mul_assoc]
  have y : (o.leaf t * H)ᵀ * (o.momenta t * H) = mix H ((o.leaf t)ᵀ * o.momenta t) := by
    simp only [mix,Matrix.transpose_mul,Matrix.mul_assoc]
  have z := y.symm ▸ Chirps.sym_mix H a.symmetric
  rw [← Chirps.torque a.symA z,x,y,a.facts.leaf_gram]
  have e : difZ o.weightedGram t 1 = _ :=
    ((a.holW.hasDifZ 1).smul (chain1 (Frame.frame a.r).hol_gram a.p.hol_time)).difZ
  unfold mix
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← a.dif,e]
  simp only [Matrix.mul_smul,Matrix.mul_add,Matrix.smul_mul, Matrix.add_mul,
    Screen.pace,Chirp.numerator,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

end On

/-! ## Through solutions -/

def TubeDomain (I : Set K) (r : ℝ) : Set Tube :=
  {x | ∃ t ∈ I, x ∈ disc r (t,0)}

structure Tested (o : Screen) (I : Set K) : Prop where
  a : LiftsOn o.A I
  d : LiftsOn o.D I
  r : LiftsOn o.R I
  weight : LiftsOn (fun t => o.weight (t,0)) I
  fields (i) : LiftsOn (fun t => test o t i) I

variable {I : Set K}

section
variable [TransferTheory] [FilterTheory]

section
variable {r : ℝ} {R B : Type} [Reps B R] {f : Tube → B}

theorem toAxis (lf : LiftsOn f (TubeDomain I r)) : LiftsOn (fun u => f (u,0)) I :=
  lf.comp (LiftsOn.id.pair (.const _)) fun t h => ⟨t,h,mem_disc_self⟩

theorem tubeDiff [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup R] [Module ℝ R] [RepsCart B R]
    (lf : LiftsOn f (TubeDomain I r)) (hf : ∀ t ∈ I, Hol f (disc r (t,0))) (u) :
    LiftsOn (fun x => difZ f x u) (TubeDomain I r) := by
  refine (lf.difZ_local (r := r) ?_).comp (LiftsOn.id.pair (.const u))
    (fun _ h => ⟨h,trivial⟩)
  rintro x ⟨t,ht,hx⟩
  rw [disc_eq hx]
  exact ⟨fun _ h => ⟨t,ht,h⟩,hf t ht⟩
end

theorem tested (c : o.carries I) : Tested o I := by
  obtain ⟨r,lp,hp⟩ := c.2.2
  change LiftsOn _ (TubeDomain I r) at lp
  have lw : LiftsOn o.weight _ := lp.snd.fst
  have le (u) : LiftsOn (fun x => difZ o.embed x u) (TubeDomain I r) :=
    tubeDiff lp.fst (fun t h => (hp t h).fst) u
  have he (u) (t) (h : t ∈ I) : Hol (fun x => difZ o.embed x u) (disc r (t,0)) :=
    (hp t h).fst.hol_difZ_const (.disc ..) _
  have l (u v) : LiftsOn (fun x => o.pull x u v) (TubeDomain I r) :=
    lw.mul ((le u).dotGeo (lp.snd.snd.mulVec (le v)))
  have k (u v) (t) (h : t ∈ I) : Hol (fun x => o.pull x u v) (disc r (t,0)) :=
    (hp t h).snd.fst.mul ((he u t h).dotZ ((hp t h).snd.snd.mulVecZ (he v t h)))
  have d (u v) := tubeDiff (l u v) (k u v)
  refine ⟨.matrix (fun _ _ => toAxis (l ..)),
    .matrix (fun _ _ => toAxis (d ..)),.matrix ?_, toAxis lw, ?_⟩
  · intro i j
    exact (toAxis (tubeDiff (d dt dt (axis i))
        (fun t h => (k _ _ t h).hol_difZ_const (.disc ..) _) (axis j))).div
      (.const _) (fun _ _ => two_ne_zero)
  · have lph : LiftsOn (phase o) (TubeDomain I r) := by
      unfold phase; simp only [div_eq_mul_inv]
      exact lp.fst.pair ((lw.neg.mul (.const _)).smul (lp.snd.snd.mulVec (le dt)))
    intro i
    refine toAxis (tubeDiff lph ?_ (axis i))
    intro t h
    unfold phase; simp only [div_eq_mul_inv]
    exact (hp t h).fst.pair (((hp t h).snd.fst.neg.mul (.const _)).smul
      ((hp t h).snd.snd.mulVecZ (he dt t h)))

end

theorem Projectible.solves [SolveTheory] {y} (p : Projectible h w o y)
    (a : ∀ t ∈ I, On h w o t) (k : Tested o I)
    (g : LiftsOn (fun t => o.g (o.time t)) I) (l : LiftsOn y I) :
    SolvesZ o.jacField (o.state (X o y)) I := by
  have b := invLift k.a (fun t h => (a t h).p.det)
  have e (i) : LiftsOn (fun t => E o t i) I :=
    (k.fields i).fst.congr (fun t h => (a t h).testE i)
  have x : LiftsOn (X o y) I :=
    b.mulVec (.pi fun i => k.weight.mul ((e i).dotGeo (g.mulVec l.fst)))
  have d : LiftsOn (fun t => (o.D t)ᵀ) I := .matrix (fun _ _ => k.d.entry _ _)
  have z : LiftsOn (W o y) I := .pi fun i =>
    (LiftsOn.const _).mul (((k.fields i).snd.dotGeo l.fst).sub (l.snd.dotGeo (k.fields i).fst))
  have r := (z.add (d.mulVec x)).congr (f' := o.y (X o y))
    (fun t h => (p.yEq (a t h)).symm)
  have f := b.mulVec (r.sub (k.d.mulVec x))
  refine SolvesZ.of_hasDifZ (x.pair r) (f.pair ((d.mulVec f).add (k.r.mulVec x))) ?_
  intro t ht
  have c := p.column (a t ht.mem)
  exact ((c.hol_x.pair c.hol_y).hasDifZ 1).congr_value c.ode

omit [Zoom] in
theorem screenAPI [TransferTheory] [FilterTheory] [SolveTheory] : ScreenAPI where
  facts p r := On.facts ⟨p,r⟩
  torque p r := On.torque ⟨p,r⟩
  mismatch p r := On.mismatch ⟨p,r⟩
  solved {_ h w o I _} c r m := by
    have a (t) (ht : t ∈ I) : On h w o t := ⟨c.1 t ht,segment r (m ht)⟩
    have k := tested c
    have f := through r
    have g := f.g.comp c.2.1 m
    exact ⟨k.a,k.d,k.r,
      (projU h w o).solves a k g (f.u.comp c.2.1 m),
      (projN h w o).solves a k g (f.n.comp c.2.1 m),
      (projV h w o).solves a k g (f.v.comp c.2.1 m)⟩

omit [Zoom] [TravelAPI] [ActionAPI] in
theorem makeScreenTheory [Theory] [TransferTheory] [FilterTheory] [SolveTheory] :
    ScreenTheory :=
  ⟨chirpAPI, screenAPI, ⟨ConformalAux.law⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Geod.Proof.makeScreenTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof
