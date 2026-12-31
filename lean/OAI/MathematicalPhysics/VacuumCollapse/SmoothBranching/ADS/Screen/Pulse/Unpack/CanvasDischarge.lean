module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SoloTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.PictureTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TidyTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Unpack.CanvasLinseed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverMotion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Discharging the matching conditions

To compare fields on a stage with leading models, we use the outer
and inner pictures at the two ends of the pulse belt. The inner one
needs some matrix algebra: through the belt at that end, to the
accuracy needed here, **only** a radial and isotropic mass effect
remains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Unpack

set_option autoImplicit false

@[expose] public section
noncomputable section
section

open ZoomCalc Wave Wave.Lab Echo AxK
open Collar (border border_transpose border_mul border_one block block_zero block_succ
  block_mul block_mulVec put put_zero put_succ)
open scoped Matrix

/-! ## Pilot algebra -/

section

variable [Zoom] {Q O : KMat 3 3}

def cabinInv (Q : KMat 3 3) : KMat 4 4 := border ((2 : K) • Qᵀ)

lemma enlarge_eq (Q : KMat 3 3) : enlarge Q = border Q := rfl

lemma border_vec (Q : KMat 3 3) (t : K) (v : KV 3) :
    border Q *ᵥ ktx t v = ktx t (Q *ᵥ v) := by
  change _ *ᵥ put _ _ = put _ _
  simp [border,block_mulVec]

lemma orthoT (h : Qᵀ * Q = 1) : Qᵀᵀ * Qᵀ = 1 := by
  rw [Matrix.transpose_transpose,mul_eq_one_comm.mpr h]

def act (h : Qᵀ * Q = 1) (n : KS2) : KS2 := ⟨Q *ᵥ n.1, Yaw.dot_one h n⟩

lemma dt_eq : AxK.dt = ktx 1 0 := by funext i; fin_cases i <;> rfl

lemma priceBorder (h : Price 0 Q) : Price 0 (border Q) := by
  intro i
  cases i using Fin.cases
  · exact Price.ktx .one .zero
  · rw [border,block_succ]
    exact Price.ktx .zero (h _)

lemma priceBorderSub {p} (h : Price p (Q - O)) : Price p (border Q - border O) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [border,Matrix.sub_apply,block_zero,block_succ,put_zero,put_succ,sub_self]
  all_goals first | exact Price.zero | exact h _ _

lemma priceInv [KmanTheory] (h : Qᵀ * Q = 1) : Price 0 (cabinInv Q) :=
  priceBorder (by zprice [(Yaw.price h).transp])

lemma priceN [KmanTheory] (n : KS2) : Price 0 n.1 :=
  KSph.price_iff.mp (KSph.price_zero _)

lemma keta_eq : keta 4 = block (-1) 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def center : KMat 4 4 := block (-1) 0 0 ((4 : K) • (1 : KMat 3 3))

lemma center_diag : center = Matrix.diagonal (fun i => if i = 0 then -1 else 4) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [center,block_succ,put_succ,Matrix.diagonal_apply,Matrix.one_apply,
      Ne.symm (Fin.succ_ne_zero _)]

lemma eta_lab (h : Qᵀ * Q = 1) :
    (cabinInv Q)ᵀ * keta 4 * cabinInv Q = center := by
  rw [cabinInv,border_transpose,keta_eq]
  simp [border,center,block_mul,mul_eq_one_comm.mpr h,smul_smul]
  norm_num

def cloud (m z : K) (n : KS2) : KMat 4 4 :=
  (2*m) • KerrK.square AxK.dt +
    (2*m/(1-2*m*z)) • KerrK.square (ktx 0 ((2 : K) • n.1))

lemma square (A : KMat 4 4) (v : KV 4) :
    A * KerrK.square v * Aᵀ = KerrK.square (A *ᵥ v) := by
  rw [KerrK.square,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]
  rfl

lemma cloud_act (m z : K) {n n' : KS2} (h : O *ᵥ n.1 = n'.1) :
    border O * cloud m z n * (border O)ᵀ = cloud m z n' := by
  simp [cloud,dt_eq,mul_add,add_mul,square,border_vec,Matrix.mulVec_smul,h]

lemma square' (A : KMat 4 4) (v : KV 4) :
    Aᵀ * KerrK.square v * A = KerrK.square (Aᵀ *ᵥ v) := by
  simpa only [Matrix.transpose_transpose] using square Aᵀ v

lemma schwarz_lab (h : Qᵀ * Q = 1) (m z : K) (n : KS2) :
    (cabinInv Q)ᵀ * schwarzFar m z (Qᵀ *ᵥ n.1) * cabinInv Q =
      center + z • cloud m z n := by
  simp only [schwarzFar,cloud,mul_add,add_mul,eta_lab h,Matrix.mul_smul,Matrix.smul_mul,
    square']
  simp only [cabinInv,border_transpose,Matrix.transpose_smul,Matrix.transpose_transpose,
    dt_eq,border_vec,Matrix.smul_mulVec,Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec,
    mul_eq_one_comm.mpr h,Matrix.one_mulVec]
  module

lemma price_outer {v w : KV 4} (hv : Price 0 v) (hw : Price 0 w) :
    Price 0 (Matrix.vecMulVec v w) := by
  intro i j
  exact (hv i).mul_at_unit (hw j)

lemma price_dt : Price 0 AxK.dt :=
  dt_eq ▸ Price.ktx .one .zero

lemma price_axis {v : KV 4} (hv : Price 0 v) : Price 0 (axis v) := by
  intro i; fin_cases i
  · exact Price.zero
  · exact (hv 2).neg
  · exact hv 1
  · exact Price.zero

lemma price_cloud [KmanTheory] {m z : K} (hm : Price 0 m) (hz : High 0 z) (n : KS2) :
    Price 0 (cloud m z n) := by
  have v : Price 0 (ktx 0 ((2 : K) • n.1)) := Price.ktx .zero (by zprice [priceN n])

  unfold cloud KerrK.square
  zprice [hm,hz,price_outer v v,price_outer price_dt price_dt]

lemma price_spin [KmanTheory] (n : KS2) : Price 0 (spinTerm n.1) := by
  have p := price_axis (Price.ktx (t := 0) .zero (priceN n))
  simp only [spinTerm]
  zprice [price_outer p price_dt,price_outer price_dt p]

def mount (Q : KMat 3 3) (r : K) (n : KS2) (T : K := 0) : KV 4 :=
  ktx T (r • (Qᵀ *ᵥ n.1))

def frame (Q : KMat 3 3) (q : Pilot) (r : K) (n : KS2) : KMat 4 4 :=
  (cabinInv Q)ᵀ * q.g (mount Q r n) * cabinInv Q

variable {r : K} {q : Pilot}

lemma mount_rad (h : Qᵀ * Q = 1) (hr : 0 < r) (n : KS2) (T) :
    srad (mount Q r n T) = r := by
  rw [mount,srad,ksp_ktx, dotProduct_smul,smul_dotProduct,Yaw.dot_one (orthoT h)]
  rw [smul_eq_mul,smul_eq_mul,mul_one,← sq,K.sqrt_sq hr.le]

lemma cloud_frame [KmanTheory] (h : Qᵀ * Q = 1) (hq : q.Shape)
    (hr : 3 ≤ r) {p} (hp : 0 < p) (hz : Price p r⁻¹) (n : KS2) :
    Price p (r • (frame Q q r n - center) - cloud q.mass r⁻¹ n) := by
  obtain ⟨e,-,pe,eq⟩ := hq.tail
  have pos : 0 < r := by linarith
  have rad := mount_rad h pos n 0
  have d := Yaw.dot_one (orthoT h) n
  have dir : sdir (mount Q r n) = Qᵀ *ᵥ n.1 := by
    rw [sdir,rad,mount,ksp_ktx,inv_smul_smul₀ pos.ne']
  specialize eq _ (.inl (rad.symm ▸ hr)) (rad.symm ▸ hz.high hp)
  rw [frame,eq]
  simp only [schwarz,rad,dir,mul_add,add_mul,schwarz_lab h]
  rw [add_assoc, add_assoc, add_sub_cancel_left, smul_add, smul_inv_smul₀ pos.ne',
    add_sub_cancel_left]
  have tail : (r⁻¹,Qᵀ *ᵥ n.1) ∈ tailDom := ⟨hz.high hp, by simp [d]⟩
  have sp : Price 0 (spinTerm (Qᵀ *ᵥ n.1)) := price_spin ⟨_,d⟩
  zprice [priceInv h,(priceInv h).transp,(pe _ tail).2,hq.spin,sp,hp,hz,pos.ne']

lemma mount_g (h : Qᵀ * Q = 1) (hq : q.Shape) (hr : 3 ≤ r) (n : KS2) (T) :
    q.g (mount Q r n T) = q.g (mount Q r n) := by
  have rad := mount_rad h (by linarith : 0 < r) n 0
  have e := (hq.toric _ (.inl (rad.symm ▸ hr))).time T
  rw [shiftT,mount,ksp_ktx,show ktx 0 _ 0 = (0 : K) from rfl, zero_add] at e
  exact e

lemma pivot (q : Pilot) {P : KMat 3 3} {n n' : KS2} (ho : Qᵀ * O = Pᵀ)
    (hn : O *ᵥ n.1 = n'.1) (r : K) :
    frame P q r n = (border O)ᵀ * frame Q q r n' * border O := by
  have m : mount P r n = mount Q r n' := by
    rw [mount,mount,← hn,Matrix.mulVec_mulVec,ho]
  have l : cabinInv P = cabinInv Q * border O := by
    rw [cabinInv,cabinInv,border_mul,Matrix.smul_mul,ho]
  rw [frame,frame,l,m,Matrix.transpose_mul]
  simp only [mul_assoc]

lemma price_conjugate {A B D : KMat 4 4} {p} (hD : Price 0 D)
    (h : Price p (A - B)) : Price p (Dᵀ * A * D - Dᵀ * B * D) := by
  rw [← sub_mul,← mul_sub]; zprice [hD,hD.transp,h]

lemma price_conjugated {A D : KMat 4 4} {p} (hp : 0 ≤ p)
    (h : Price p (D - 1)) (hA : Price 0 A) :
    Price p (Dᵀ * A * D - A) := by
  have hD := Price.one.via (h.mono hp)
  rw [show Dᵀ * A * D - A = ((D - 1)ᵀ * A * D) + A * (D - 1) by
    rw [Matrix.transpose_sub,Matrix.transpose_one]; noncomm_ring]
  zprice [h,h.transp,hA,hD]

end

variable [Request] [Design] [Block] [Loom] {S : Stage} {k j : ℝ}

/-! ## Cabin conversion -/

section

variable {Q : KMat 3 3}

omit [Loom]

lemma cabin (Q : KMat 3 3) : Kin.cabinMat Q = border ((2 : K)⁻¹ • Q) := by
  rw [Kin.cabinMat,dt_eq]
  rfl

lemma toLab (h : Qᵀ * Q = 1) (t x n) :
    Kin.toLab ftn Q (mount Q (bodyR x) n (t / massUnit)) = pt t x n := by
  rw [Kin.toLab,cabin,mount,border_vec,Matrix.smul_mulVec,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,mul_eq_one_comm.mpr h,Matrix.one_mulVec,← ktx_smul]
  have pos := massUnit_pos
  rw [show ftn = massUnit from rfl,mul_div_cancel₀ _ pos.ne',
    smul_smul,smul_smul,bodyR,pt]
  congr 2
  field_simp

lemma cabin_mul (h : Qᵀ * Q = 1) : Kin.cabinMat Q * cabinInv Q = 1 := by
  rw [cabin,cabinInv,border_mul,Matrix.smul_mul,Matrix.mul_smul,mul_eq_one_comm.mpr h,
    inv_smul_smul₀ two_ne_zero,border_one]

variable {x : K}

lemma cos_price {p} (h : Price p x) : Price p (K.cos x - 1) := by
  simpa using (show Price p (x - 0) by simpa).cos_sub

lemma bg_price {p} (hx : x ∈ sector) (h : Price p x) (t n) :
    Price p (kBg (pt t x n) - center) := by
  have d : Price p ((1 + K.cos x)^2 - 4) := by
    rw [show _ ^ 2 - _ = (K.cos x-1)*(3 + K.cos x) by ring]
    zprice [Price.cos x,cos_price h]
  rw [center_diag,kBg,factor_pt t n hx]
  intro i j
  by_cases h : i = j
  · subst j; simp only [Matrix.sub_apply,Matrix.diagonal_apply_eq]; split
    · rw [sub_self]; exact Price.zero
    · exact d
  · simp [h]

lemma cos_inv {p} (hp : 0 < p) (h : Price p x) : Price p (1 - (K.cos x ^ 2)⁻¹) := by
  have s := cos_price h
  have e : ExactPrice 0 (K.cos x) := by zprice [s,hp]
  rw [show _ - _ = ((K.cos x - 1) * (K.cos x + 1)) / K.cos x ^ 2 by
    have := e.ne_zero
    field_simp
    ring]
  zprice [s,e]

end

omit [Loom] in
lemma radius {w : ℝ} (hw : 0 ≤ w) {x} (hx : x ∈ lane w) : 3 < bodyR x := by
  have h := (halo_bodyR (sector_bottom hw) (lane_afloat hw hx).sector).mp
    ((mem_lane hw).mp hx).1
  rw [bottomAngle,bodyR_bodyAngle,add_sub_cancel_right] at h
  rcases h with h|h
  · linarith [mon_pos w]
  · have a := h.abs_lt (b := mon w) (by zprice [])
    rw [abs_of_pos (mon_pos w)] at a
    linarith [(abs_lt.mp a).1,mon_pos w]

/-! ## The band tests -/

structure Sheet (S : Stage) (k : ℝ) (Q : KMat 3 3) (j : ℝ) (q : Pilot)
    (g₀ g : LabTen) : Prop extends Quiet (baseRange S k Q) j where
  full : (baseRange S k Q).Full j 0 g
  good : q.Shape
  inner : ∀ z ∈ innerBand (s 500), Price (lumen/4) (Kin.inner ftn Q g z - q.g z)
  bass : BassLine (s 500) (bass g₀ g)
  close : ∀ θ z, z ∈ (baseRange S k Q).thru ftn → Price (s 570) (g₀ θ z - kBg z)

variable {Q : KMat 3 3} {q : Pilot} {g₀ g : LabTen}

namespace Sheet
variable (H : Sheet S k Q j q g₀ g) {x : K}
include H

lemma ortho : Qᵀ * Q = 1 := H.valid.axes.1
lemma nnw : 0 ≤ S.w := H.w₀
lemma nnp : 0 ≤ S.P.p := H.p₀
lemma width : S.w ≤ s 405 := (show S.w ≤ _ from H.valid.width_hi).trans (by zprice [])

lemma outer_test (x) (hx : x ∈ far S.P) (le : x ≤ wallAngle)
    (hp : Price (-(s 500 : ℝ)) (rho x)⁻¹) : Level S g₀ g x := by
  have a := far_afloat H.nnp hx
  have r t n : rhoDisk (pt t x n) = rho x := rhoAt_pt t n a.sector a.pos
  have band t n : pt t x n ∈ outerBand (s 500) := by
    have l := radius H.nnw (far_lane H.nnp H.nnw hx)
    have shell := pt_mem_shell (by norm_num : (0 : K) < 3)
      ⟨(bodyAngle_le a.sector).mpr l.le,le⟩ t n
    exact ⟨(tube_iff _).mpr shell.2,r t n ▸ a.rho_pos,r t n ▸ hp⟩
  have e θ t n : S.stain g₀ g θ t x n =
      Screen.bass g₀ g (θ+t • S.ν) (pt t x n) := by
    simp only [Stage.stain,Stage.on,stamp,pt_time,Screen.bass,r]; rfl
  constructor
  · intro θ t n
    rw [e]
    exact H.bass.cost _ _ (band t n)
  · intro θ t n θ' t' n' O ho _ hn
    rw [e,e,enlarge_eq]
    have h := H.bass.steady (θ'+t' • S.ν) (θ+t • S.ν) t Oᵀ (orthoT ho) _ (band t' n')
    rw [← border_transpose,Matrix.transpose_transpose,pt_space,Matrix.mulVec_smul,
      ← hn,Matrix.mulVec_mulVec,ho,Matrix.one_mulVec] at h
    exact h.mono (by zprice [])

variable [HearTheory] [KmanTheory]

lemma price (hx : x ∈ lane S.w) (θ t n) : Price 0 (S.on g θ t x n) :=
  H.full.price_thru H.valid (.inl rfl) _ _ (H.lane_thru hx t n)

section

variable (hx : x ∈ lane S.w) (small : Price (s 570) x)
include hx small

omit [KmanTheory] in
lemma spot (t n) : pt t x n ∈ (baseRange S k Q).spot ftn j :=
  H.tiny (lane_voyage H.nnw hx) (small.mono (by zprice [])) t n

omit [KmanTheory] in
lemma value (θ t n) : S.on g θ t x n = g 0 (pt t x n) :=
  H.full.mantle.neutral _ (H.spot hx small t n) _

lemma angular (θ t n) : Hol (S.on g θ t x) (kBall S.w n) := by
  have a := lane_afloat H.nnw hx
  have h := H.full.mantle.annulus _ (H.spot hx small t n)
  rw [pt_time] at h
  intro f hf hm
  simp only [H.value hx small]
  exact h ((Arc.const (rho x / 2)).smul hf.ksph_val)
    (fun _ ht => polar_ear a a.sector self_relBall (hm ht) t)

lemma motion [ArcTheory] (θ t) {n n' : KS2} (hp : Price (s 510) (n'.1 - n.1)) :
    Price (s 500) (S.on g θ t x n' - S.on g θ t x n) := by
  have h := ((H.angular hx small θ t n).pull_ksph H.nnw).price_sub_disc
    (fun _ _ => H.price hx θ t _)
    (hp.high (by zprice [H.width])) mem_kBall hp
  rw [KSph.toSph_val_self, KSph.toSph_val_self] at h
  exact h.mono (by zprice [H.width])

lemma solver_frame (hi : Price (-(s 440 : ℝ)) (bodyR x)) (θ t n) :
    Price (s 570) (S.on g θ t x n - frame Q q (bodyR x) n) := by
  have ge := (radius H.nnw hx).le
  have rad := mount_rad H.ortho (by linarith : 0 < bodyR x) n (t/massUnit)
  have z := price_conjugate (priceInv H.ortho)
    (H.inner _ ⟨rad.symm ▸ ge,rad.symm ▸ hi.mono (by zprice [])⟩)
  rw [Kin.inner] at z
  rw [mount_g H.ortho H.good ge,toLab H.ortho,kZ_pt t n (lane_afloat H.nnw hx).sector,
    ← H.value hx small θ,Matrix.mul_smul,Matrix.smul_mul,← mul_assoc,← mul_assoc,
    ← Matrix.transpose_mul,cabin_mul H.ortho,Matrix.transpose_one,one_mul,mul_assoc,
    cabin_mul H.ortho,mul_one] at z
  apply Price.sub_trans _ (z.mono (by zprice []))
  nth_rw 1 [← one_smul K (S.on g θ t x n)]
  rw [← sub_smul]
  zprice [cos_inv (by zprice []) small,H.price hx θ t n]

omit [HearTheory] in
lemma bg_frame (θ t n) : Price (s 570) (S.on g₀ θ t x n - center) :=
  (H.close _ _ (H.lane_thru hx t n)).sub_trans
    (bg_price (lane_afloat H.nnw hx).sector small t n)

end

lemma inner_test (x) (hx : x ∈ far S.P) (_ : x ≤ wallAngle)
    (hi : Price (-(s 440 : ℝ)) (bodyR x)) : Level S g₀ g x := by
  have l := far_lane H.nnp H.nnw hx
  have v := val_bodyR (far_afloat H.nnp hx).sector
  have small : Price (s 570) x := by zprice [hi,v]
  have hz : Price (s 425) (bodyR x)⁻¹ := by zprice [v,far_low H.nnp hx]
  have p : 0 < (s 425 : ℝ) := by zprice []
  have hit θ t n :
      Price (s 425) (S.stain g₀ g θ t x n - cloud q.mass (bodyR x)⁻¹ n) := by
    apply Price.sub_trans _ (cloud_frame H.ortho H.good (radius H.nnw l).le p hz n)
    rw [Stage.stain,← smul_sub,sub_sub_sub_comm]
    zprice [hi,H.solver_frame l small hi θ t n,H.bg_frame l small θ t n]
  constructor
  · intro θ t n
    have m : Price 0 q.mass := Price.one.via H.good.mass.price
    exact (price_cloud m (hz.high p) n).via ((hit θ t n).mono p.le)
  · intro θ t n θ' t' n' O ho _ hn
    apply (hit θ' t' n').sub_trans
    rw [← cloud_act _ _ hn,enlarge_eq]
    simpa only [Matrix.transpose_transpose] using price_conjugate
      (priceBorder (Yaw.price ho)).transp (hit θ t n).sub_symm

lemma model_test [ArcTheory] (hs : S.Qᵀ * S.Q = 1) (hp : Price (s 510) (S.Q - Q))
    (θ t x n) (hx : x ∈ near S.w) :
    Price (s 500) (S.on g θ t x n - S.shape q x n) := by
  have l := near_lane H.nnw hx
  have near := near_price H.nnw hx
  have small : Price (s 570) x := by zprice [near]
  have hi : Price (-(s 440 : ℝ)) (bodyR x) :=
    by zprice [near,val_bodyR (near_afloat H.nnw hx).sector]
  let O := Q * S.Qᵀ
  have ho := Yaw.product H.ortho (orthoT hs)
  have e : Qᵀ * O = S.Qᵀ := by rw [← mul_assoc,H.ortho,one_mul]
  have r : Price (s 510) (O - 1) := by
    rw [← mul_eq_one_comm.mpr H.ortho, ← mul_sub,← Matrix.transpose_sub]
    zprice [Yaw.price H.ortho,hp.transp]
  let n' := act ho n
  have m : Price (s 510) (n'.1 - n.1) := by
    have w := r.mulVec (priceN n)
    rw [add_zero,Matrix.sub_mulVec,Matrix.one_mulVec] at w
    exact w
  apply (H.motion l small θ t m).sub_symm.sub_trans
  change Price _ (_ - frame S.Q _ _ _)
  rw [pivot q e (show _ = n'.1 from rfl)]
  have d : Price (s 500) (border O - 1) :=
    by rw [← border_one]; exact priceBorderSub (r.mono (by zprice []))
  exact (price_conjugated (by zprice []) d (H.price l θ t n')).sub_symm.sub_trans
    (price_conjugate (priceBorder (Yaw.price ho))
      ((H.solver_frame l small hi θ t n').mono (by zprice [])))

end Sheet

/-! ## Applying to the portal -/

variable {R : Range}

lemma hot_refines (h : R.Valid j) : (Hear.hot R.P j).Refines R.P where
  tier := rfl
  strip := (Plan.Refines.refl h.plan).strip
  heat := by rw [h.cold]; intro j hj; cases hj
  atom := by
    rintro x r ξ ⟨⟨a,b,c⟩,d,e,φ,f,g,k⟩
    exact ⟨⟨a,b,c⟩,d,e,φ,f,g,k⟩

variable [HearTheory] [PaletteTheory]

lemma of_bulk {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
    {f : TField A} {v} (h : R.Valid j)
    (hf : (Family.singleton R.P R.k).Bulk v (fun _ => f)) (hd : DeckT f kTube) :
    R.Full j v f := by
  have hv := h.valid_single (show Price 0 (0 : Speed) from .zero)
  obtain ⟨b,p⟩ := Family.bulk_singleton.mp hf
  have hot : (R.single 0).Bulk j v (fun _ => f) :=
    ⟨Family.bulk_singleton.mpr ⟨b.refine h.plan h.hot (hot_refines h),p⟩,
      fun _ _ => hd, fun h => False.elim h⟩
  have mass : Hear.Mass ftn := .inl rfl
  exact (Scope.FieldOK.bulk hv mass hot).eval hv mass () trivial

variable [PhasePaletteTheory] [KmanTheory]

structure Wash (R : Range) (j : ℝ) (g₀ : LabTen) : Prop where
  full : R.Full j 0 g₀
  inverse : R.P.Bulk R.k (fun θ z => (g₀ θ z)⁻¹)
  close : ∀ θ z, z ∈ R.thru ftn → Price (s 570) (g₀ θ z - kBg z)

lemma of_metric (h : R.Valid j) {σ v} (hs : Price v σ)
    (hm : R.P.Metric R.k σ v g₀) (hv : (s 570 : ℝ) ≤ v) :
    Wash R j g₀ := by
  have p : 0 < v := by zprice [hv]
  have m := hm.single
  have z := Family.valid_singleton.mpr h.plan
  have i := Family.item_singleton (P := R.P) (k := R.k) |>.mpr hs
  refine ⟨of_bulk h (m.unit z (i.mono p.le) p.le) (Trim.shell_full ▸ hm.ready.deck),
    (m.volume z i p).1.bulk () trivial, ?_⟩
  exact fun θ x hx => ((m.perturb z i p.le).price_thick z () trivial θ x hx.2).mono hv

variable [Tidy] [TidyTheory]

lemma wash (h : R.Valid j) {σ p} (hb : BaseDoor R.k R.P σ p) :
    Wash R j (regular R.P.s σ p) :=
  of_metric h (hb.speed.mono (by zprice [hb.valid.lower]))
    (TidyTheory.fill hb.openDoor).metric (by zprice [hb.ceiling])

variable [Channel.Theory] [Channel.Transfer] [ArcTheory] [ElemTheory]
  [Neck.NeckTheory] [Neck.ExpansionTheory] [Neck.FamilyTheory] [GlyphTheory]
  [PictureTheory]

lemma of_cast {P σ p G b a} (hb : BaseDoor k P σ p) (hw : q.Worthy)
    (cast : Cast q k P (regular P.s σ p) b a)
    (hk : k ≤ c 130) (hu : P.g.u 0 ≠ 0) (hz : P.g.q 0 = 0)
    (he : Era P σ.ν (regular P.s σ p) G) (ho : Qᵀ * Q = 1)
    (hp : Price (s 510) (Q - getQ (centerConn (regular P.s σ p)))) :
    Payload ⟨P,Q,q.width,σ.ν,G⟩ (regular P.s σ p) a.sound.1 q := by
  have ok : GlyphOK P Q q.width :=
    ⟨⟨_,hk,hb.valid⟩,hz,hu,ho,by zprice [hw.width_lo],by zprice [hw.width_hi]⟩
  have v := cast.picture.valid
  have w := wash v hb
  have H : Sheet ⟨P,Q,q.width,σ.ν,G⟩ k b.Q 13 q (regular P.s σ p) a.sound.1 :=
    ⟨⟨v,hk⟩,cast.picture.full,hw.toShape,(PictureTheory.pilot hw cast.picture
      ((TidyTheory.response hb).lapse_diff.mono (by zprice [hk]))
      (cast.scale.price.mono (by zprice []))).1,
      cast.bassLine _ (PictureTheory.budget v),w.close⟩
  rw [← cast.axes] at hp
  exact certify H.valid hk w.full H.full w.inverse H.close he ok
    (hb.speed.2.2.mono (by zprice []))
    (hp.high (show q.width < s 510 by zprice [hw.width_hi]))
    H.outer_test H.inner_test (H.model_test ho hp)

theorem provider [Portal] [Solo] [Kiosk.Feedback] [SoloTheory] : PayloadTheory where
  thru h v k := Quiet.through ⟨v,k⟩ h
  linseed := linseed
  through e k := by
    rw [SoloTheory.grow_eq]
    have pic := (SoloTheory.soloed e).cast.picture
    exact Quiet.through ⟨pic.valid,k⟩ pic.full
  payload e := by
    rw [SoloTheory.grow_eq]
    exact of_cast e.toBaseDoor e.worthy (SoloTheory.soloed e).cast

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Pulse.Unpack.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Unpack
