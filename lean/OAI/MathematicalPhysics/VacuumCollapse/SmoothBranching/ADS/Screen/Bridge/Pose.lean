module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Tilt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The body gauge on an inner band

Here it is in pilot units. We change radial gauge, rotate and
set the clock. We also untwist over the same annulus where we
have the instantaneous tipping model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RealArith
open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix

/-! ## Turntable and elementary lemmas -/

section
variable [Zoom] [AxK.Theory]

lemma time_rot (z : K) (x : KV 4) : rot z x 0 = x 0 := rfl

lemma turn_submatrix (z : K) (i j : Fin 3) :
    turntable z i j = rotM z i.succ j.succ := by
  fin_cases i <;> fin_cases j <;> rfl

lemma ksp_rot (z : K) (x : KV 4) :
    ksp (rot z x) = turntable z *ᵥ ksp x := by
  ext i
  have h : rotM z i.succ 0 = 0 := by fin_cases i <;> rfl
  rw [← rotM_mulVec, ksp_apply]
  simp only [Matrix.mulVec, dotProduct, ksp_apply, turn_submatrix]
  rw [Fin.sum_univ_succ, h, zero_mul, zero_add]

lemma turn_zero : turntable 0 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  simpa only [ksp_rot, ksp_ktx, Matrix.one_mulVec] using
    congrArg ksp (rot_zero (ktx 0 (Pi.single i 1)))

lemma turn_add (z w : K) : turntable (z+w) = turntable z * turntable w := by
  apply Matrix.ext_of_mulVec_single
  intro i
  simpa only [ksp_rot, ksp_ktx, Matrix.mulVec_mulVec] using
    congrArg ksp (rot_add z w (ktx 0 (Pi.single i 1)))

lemma turn_transpose (z : K) : (turntable z)ᵀ = turntable (-z) := by
  ext i j
  rw [Matrix.transpose_apply, turn_submatrix, turn_submatrix, ← transpose_rotM]
  rfl

lemma turn_orth (z : K) : (turntable z)ᵀ * turntable z = 1 := by
  rw [turn_transpose, ← turn_add, neg_add_cancel, turn_zero]

lemma turn_price (z : K) : Price 0 (turntable z) := by
  intro i j
  rw [turn_submatrix]
  exact price_rotM z _ _

lemma turn_lifts : Lifts turntable := by
  apply LiftsOn.matrix
  intro i j
  simp only [turn_submatrix]
  exact model_rotM.lifts.entry _ _

lemma turn_hol (z : K) : Hol turntable (disc 0 z) := by
  intro f hf hm i j
  simp only [turn_submatrix]
  exact hol_rotM z hf hm _ _

variable [ArcTheory]

lemma turn_sub {p : ℝ} {z w : K} (hp : 0 < p) (h : Price p (z-w)) :
    Price p (turntable z - turntable w) :=
  ((turn_hol w).price_sub_disc (fun _ _ => turn_price _) (h.high hp) mem_disc_self h).mono
    (by rarith)

lemma pinion_sub [Tip.TiltTheory] {p : ℝ} {z w : KV 2}
    (hp : 0 < p) (hw : Price 0 w) (h : Price p (z-w)) :
    Price p (Tip.pinion z - Tip.pinion w) :=
  ((Tip.pinion_hol hw).price_sub_disc (fun _ _ => Tip.pinion_price _)
    (h.high hp) mem_disc_self h).mono (by rarith)

end

section
variable [Zoom] {A B C D : Type} [Reps A C] [Reps B D] {m n k : ℕ}
variable {p : ℝ}

lemma lifts_space {s : Set A} {f : A → KV (n+1)} (h : LiftsOn f s) :
    LiftsOn (fun a => ksp (f a)) s :=
  LiftsOn.pi (fun i => h.apply i.succ)

lemma lifts_ktx {s : Set A} {t : A → K} {x : A → KV n}
    (h : LiftsOn t s) (g : LiftsOn x s) :
    LiftsOn (fun a => ktx (t a) (x a)) s := by
  apply LiftsOn.pi
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => simp only [ktx_succ]; exact g.apply i

lemma lifts_div {s : Set A} {t : A → K} (h : LiftsOn t s) (c : K) :
    LiftsOn (fun a => t a / c) s := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const _)

lemma pmatl {x : KMat m n} {y : KMat n k} (h : Price p x) (g : Price 0 y) :
    Price p (x * y) := (h.matMul g).mono (add_zero p).ge

lemma pmatr {x : KMat m n} {y : KMat n k} (h : Price 0 x) (g : Price p y) :
    Price p (x * y) := (h.matMul g).mono (zero_add p).ge

lemma pvecr {x : KMat m n} {y : KV n} (h : Price 0 x) (g : Price p y) :
    Price p (x *ᵥ y) := (h.mulVec g).mono (zero_add p).ge

lemma hvecr {x : KMat m n} {y : KV n} (h : Price 0 x) (g : High p y) :
    High p (x *ᵥ y) :=
  let ⟨_,hq,g'⟩ := g
  (pvecr h g').high hq

lemma pmaterr {x x' : KMat m n} {y y' : KMat n k}
    (h : Price 0 x) (g : Price 0 y')
    (ex : Price p (x-x')) (ey : Price p (y-y')) :
    Price p (x*y - x'*y') :=
  Price.sub_trans (b := x*y') (by rw [← Matrix.mul_sub]; exact pmatr h ey)
    (by rw [← Matrix.sub_mul]; exact pmatl ex g)

lemma arc_vec {M : K → KMat m n} {x : K → KV n} (h : Arc M) (g : Arc x) :
    Arc (fun z => M z *ᵥ x z) :=
  fun i => Arc.sum (s := Finset.univ) (fun j _ => (h i j).mul (g j))

lemma krad_orth {U : KMat n n} (h : Uᵀ * U = 1) (x : KV n) :
    krad (U *ᵥ x) = krad x := by
  rw [krad_def, krad_def]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

lemma srad_krad (x : KV 4) : srad x = krad (ksp x) := by rw [srad, krad_def]

lemma srad_space [AxK.Theory] {x y : KV 4} (h : High p (ksp x - ksp y)) :
    High p (srad x - srad y) := by
  obtain ⟨q,hq,g⟩ := h
  rw [srad_krad, srad_krad]; exact g.krad_sub.high hq

lemma exact_move {x y : K} (h : ExactPrice p x) (g : High p (y-x)) :
    ExactPrice p y := add_sub_cancel x y ▸ h.add g

end

namespace Shuttle
variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]

/-! ## The calibrated chart -/

abbrev Mark := K × K

/-- Body macro radius as a function of inner coordinates. -/
def chi (x : KV 4) : K := ftn * srad x

def scale (x : KV 4) := Radius.rho (chi x) / chi x

def rangeR (x : KV 4) := Radius.rho (chi x) / ftn

def latch (r : K) := K.smoothTransition (r - 7)

variable (R : Shuttle)

/-- Lab time for an inner event, with a choice of macro time origin. -/
def now (i : Mark) (x : KV 4) := R.lab 1 (i.1 + ftn * x 0)

/-- Angular offset. -/
def phi (i : Mark) (x : KV 4) := i.2 - R.angle 1 (R.now i x)

def tip (i : Mark) (x : KV 4) :=
  Tip.pinion (-(latch (rangeR x) • R.α (R.now i x)))

def mount (i : Mark) (x : KV 4) :=
  scale x • (R.tip i x * turntable (R.phi i x))

/-- Body to inner-lab map on an inner band, in pilot units on both sides.
Parametrized by time origin and angular offset. -/
def pose (i : Mark) (x : KV 4) : KV 4 :=
  ktx (R.now i x / ftn) (R.mount i x *ᵥ ksp x)

/-! ## Widths -/

def yard : Set (KV 4) := {x | x ∈ extAF R.w ∧ High R.rim (chi x)}

structure Hoop (d : ℝ) (x : KV 4) : Prop where
  nonneg : 0 ≤ d
  small : R.rim < life - d
  rad : ExactPrice (-d) (srad x)

/-- Time and relative spatial width. -/
def box (d p : ℝ) (x : KV 4) : Set (KV 4) :=
  {y | High (2*R.k - life) (y 0 - x 0) ∧ High (p-d) (ksp y - ksp x)}

variable {R} {d p q : ℝ} {x y : KV 4}

lemma mem_box : x ∈ R.box d p x := ⟨by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero⟩

lemma box_mono (h : p ≤ q) : R.box d q x ⊆ R.box d p x :=
  fun _ g => ⟨g.1,g.2.mono (by rarith [h])⟩

lemma box_move (hy : y ∈ R.box d p x) : R.box d p y ⊆ R.box d p x :=
  fun _ h => ⟨h.1.sub_trans hy.1, h.2.sub_trans hy.2⟩

lemma hoop (hx : x ∈ R.yard) : ∃ d, R.Hoop d x := by
  obtain ⟨d, hd, h⟩ := exists_cost R.wpos.le hx.1
  exact ⟨d, hd, hx.2.lt ((ExactPrice.mon life).mul h).low, h⟩

namespace Hoop
variable (H : R.Hoop d x)
include H

lemma pos : 0 < srad x := (srad_nonneg x).lt_of_ne H.rad.ne_zero.symm

lemma ex : ExactPrice (life - d) (chi x) := (ExactPrice.mon life).mul H.rad

lemma chi_pos : 0 < chi x := mul_pos (mon_pos _) H.pos

lemma high : High R.rim (chi x) := H.ex.price.high H.small

lemma tiny : High 0 (chi x) := H.high.mono R.rpos.le

lemma place : Price (-d) (ksp x) := price_srad_iff.mp H.rad.price

lemma same (h : srad y = srad x) : R.Hoop d y :=
  ⟨H.nonneg, H.small, h.symm ▸ H.rad⟩

lemma box_rad (hy : y ∈ R.box d 0 x) : High (-d) (srad y - srad x) :=
  (srad_space hy.2).mono (by rarith)

lemma box_hoop (hy : y ∈ R.box d 0 x) : R.Hoop d y :=
  ⟨H.nonneg, H.small, exact_move H.rad (H.box_rad hy)⟩

lemma box_chi (hy : y ∈ R.box d 0 x) : chi y ∈ disc (life-d) (chi x) := by
  rw [mem_disc, chi, chi, ← mul_sub]
  exact (Price.mon life).mul_high (H.box_rad hy)

lemma disc_box (hp : 0 ≤ p) : disc (p-d) x ⊆ R.box d p x :=
  fun _ hy => ⟨(High.apply hy 0).mono (by rarith [H.small, hp, R.size]), High.ksp hy⟩

lemma box0 : disc (-d) x ⊆ R.box d 0 x := by
  simpa only [zero_sub] using H.disc_box (le_refl 0)

lemma af_box (hp : 0 ≤ p) : discAF p x ⊆ R.box d p x := by
  rw [discAF_eq H.rad]; exact H.disc_box hp

lemma box_yard (hx : x ∈ extAF R.w) : R.box d R.w x ⊆ R.yard := by
  intro y hy
  refine ⟨?_, (H.box_hoop (box_mono R.wpos.le hy)).high⟩
  have g : ktx (x 0) (ksp y) ∈ extAF R.w :=
    discAF_subset R.wpos.le hx (by
      rw [discAF_eq H.rad, mem_disc]
      conv => rhs; rhs; rw [← ktx_ksp x]
      rw [← ktx_sub, sub_self]
      exact High.zero.ktx hy.2)
  simpa only [extAF, Set.mem_ofPred_eq, srad, ksp_ktx] using g

lemma af_yard (hx : x ∈ extAF R.w) : discAF R.w x ⊆ R.yard :=
  (H.af_box R.wpos.le).trans (H.box_yard hx)

/-! ## Radius -/

lemma rho : ExactPrice (life-d) (Radius.rho (chi x)) := Radius.rho_exact H.tiny H.ex

lemma scale_pos : 0 < scale x := div_pos (Radius.pos_rho H.tiny H.chi_pos) H.chi_pos

lemma scale_ex : ExactPrice 0 (scale x) := by
  simpa only [sub_self, scale] using H.rho.div H.ex

lemma scale_err : Price (2 * (life-d)) (scale x - 1) := by
  rw [scale, div_sub_one H.ex.ne_zero]
  exact ((Radius.rho_err H.tiny H.ex.price).div H.ex.low).mono (by rarith)

lemma range_eq : rangeR x = scale x * srad x := by
  unfold rangeR scale chi
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ H.rad.ne_zero]

lemma range_ex : ExactPrice (-d) (rangeR x) := by
  rw [H.range_eq]; simpa only [zero_add] using H.scale_ex.mul H.rad

lemma range_pos : 0 < rangeR x :=
  H.range_eq ▸ mul_pos H.scale_pos H.pos

lemma range_move (hy : y ∈ R.box d 0 x) : rangeR y ∈ disc (-d) (rangeR x) := by
  rw [mem_disc, rangeR, rangeR, ← sub_div]
  exact ((Radius.rho_high_sub H.tiny H.ex (H.box_chi hy)).div
    (ExactPrice.mon life).low).mono (by rarith)

lemma scale_one (h : srad x ≤ 5) : scale x = 1 := by
  rw [scale, Radius.rho_near, div_self H.ex.ne_zero]
  rwa [chi, mul_div_cancel_left₀ _ (mon_pos _).ne', abs_of_pos H.pos]

lemma range_one (h : srad x ≤ 5) : rangeR x = srad x := by
  rw [H.range_eq, H.scale_one h, one_mul]

lemma range_lo (h : 3 ≤ srad x) : 3 ≤ rangeR x := by
  rcases le_or_gt (srad x) 5 with h' | h'
  · rwa [H.range_one h']
  have p : High 0 (scale x - 1) := H.scale_err.high (by rarith [H.small,R.rpos])
  have hs := (abs_lt.mp (p.abs_lt (by zprice [] : Low 0 ((1:K)/4)))).1
  rw [abs_of_pos (by norm_num)] at hs
  rw [H.range_eq]
  exact le_trans (by linarith only [hs]) (mul_le_mul_of_nonneg_left h'.le H.scale_pos.le)

lemma pose_rad (i : Mark) : srad (R.pose i x) = rangeR x := by
  rw [srad_krad, pose, ksp_ktx, mount, tip,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, krad_smul,
    krad_orth (Tip.pinion_orth _), krad_orth (turn_orth _),
    abs_of_pos H.scale_pos, ← srad_krad, H.range_eq]

lemma pose_hoop (i) : R.Hoop d (R.pose i x) :=
  ⟨H.nonneg, H.small, by rw [H.pose_rad]; exact H.range_ex⟩

lemma pose_yard (hx : x ∈ extAF R.w) (i) : R.pose i x ∈ R.yard := by
  refine ⟨?_, (H.pose_hoop i).high⟩
  rw [extAF, Set.mem_ofPred_eq, H.pose_rad]
  rcases le_or_gt 3 (srad x) with h | h
  · exact Or.inl (H.range_lo h)
  rw [H.range_one (h.le.trans (by norm_num))]
  exact hx

/-! ## Regularity -/

lemma chi_hol : Hol chi (R.box d 0 x) := by
  intro f hf hm
  have a := hol_srad H.rad.low ((Arc.const (x 0)).ktx hf.ksp)
    (fun z hz => by
      rw [mem_disc]
      conv => rhs; rhs; rw [← ktx_ksp x]
      rw [← ktx_sub, sub_self]
      exact High.zero.ktx ((hm hz).2.mono (by rarith)))
  simp only [srad, ksp_ktx] at a
  exact (Arc.const ftn).mul a

lemma rho_hol : Hol (fun y => Radius.rho (chi y)) (R.box d 0 x) :=
  (Radius.hol_rho H.tiny H.ex).comp H.chi_hol (fun _ => H.box_chi)

lemma scale_hol : Hol scale (R.box d 0 x) :=
  H.rho_hol.div H.chi_hol (fun _ hy => (H.box_hoop hy).ex)

lemma range_hol : Hol rangeR (R.box d 0 x) :=
  H.rho_hol.div (.const _) (fun _ _ => ExactPrice.mon _)

end Hoop

lemma latch_one {r : K} (h : 8 ≤ r) : latch r = 1 :=
  K.smoothTransition.one_of_one_le (by linarith only [h])

lemma latch_zero {r : K} (h : r ≤ 7) : latch r = 0 :=
  K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

lemma latch_price (r : K) : Price 0 (latch r) := Price.smoothTransition _

lemma latch_hol {r : K} {p : ℝ} (hr : 0 < r) (h : ExactPrice p r) :
    Hol latch (disc p r) := by
  intro f hf hm
  rcases le_or_gt 0 p with hp | hp
  · apply (hf.sub (.const _)).smoothTransition
    intro z hz
    rw [sub_sub_sub_cancel_right]
    exact ((High.sub_trans (hm hz) (High.sub_symm (hm zero_mem_delta))).mono hp).price
  · refine (Arc.const 1).congr fun z hz => (latch_one ?_).symm
    have hin : High p ((f z - r) - 8) :=
      High.sub (hm hz) ((Price.ofNat _).high hp)
    have hl := (abs_lt.mp (hin.abs_lt h.low)).1
    rw [abs_of_pos hr] at hl
    linarith only [hl]

variable (R) (i : Mark)

lemma stamp_move (hy : y ∈ R.box d p x) :
    i.1 + ftn * y 0 ∈ disc (2*R.k) (i.1 + ftn * x 0) := by
  rw [mem_disc, add_sub_add_left_eq_sub, ← mul_sub]
  exact ((Price.mon life).mul_high hy.1).mono (by rarith)

lemma now_move (hy : y ∈ R.box d p x) :
    R.now i y ∈ disc (2*R.k) (R.now i x) :=
  R.lab_mem .one .one (R.stamp_move i hy)

lemma now_hol : Hol (R.now i) (R.box d p x) :=
  (R.lab_hol .one _).comp
    ((Hol.const _).add ((Hol.const _).mul (fun _ hf _ => hf.apply 0)))
    (fun _ => R.stamp_move i)

lemma phi_hol : Hol (R.phi i) (R.box d p x) :=
  (Hol.const _).sub ((R.angle_hol _ _).comp (R.now_hol i) (fun _ => R.now_move i))

lemma phi_move (hy : y ∈ R.box d p x) :
    Price (9*lumen/10) (R.phi i y - R.phi i x) := by
  rw [phi, phi, sub_sub_sub_cancel_left]
  exact (R.angle_sub .one .one ((High.mono (R.now_move i hy) (by fare)).price)).sub_symm

lemma tip_arg (x) :
    Price (life - lumen - R.fee) (-(latch (rangeR x) • R.α (R.now i x))) :=
  (psmulr (latch_price _) (R.price_alpha _)).neg

lemma tip_err (x) : Price (life - lumen - R.fee) (R.tip i x - 1) := by
  rw [tip, ← Tip.pinion_zero]
  exact pinion_sub (by fare) .zero (by rw [sub_zero]; exact R.tip_arg _ _)

variable {R}

namespace Hoop
variable (H : R.Hoop d x)
include H

lemma mount_hol : Hol (R.mount i) (R.box d 0 x) := by
  have a := (R.alpha_hol _).comp (R.now_hol (x := x) (p := 0) (d := d) i)
    (fun _ => R.now_move i)
  have b := (latch_hol H.range_pos H.range_ex).comp H.range_hol (fun _ => H.range_move)
  have c : Hol (R.tip i) (R.box d 0 x) :=
    (Tip.pinion_hol Price.zero).comp ((b.smul a).neg) (fun y _ => by
      rw [mem_disc, sub_zero]; exact (R.tip_arg i y).high (by fare))
  exact H.scale_hol.smul (c.mul ((turn_hol _).comp (R.phi_hol i)
    (fun _ hy => (R.phi_move i hy).high (by fare))))

lemma pose_hol : Hol (R.pose i) (R.box d 0 x) :=
  fun _ hf hm => (arc_div (R.now_hol i hf hm) _).ktx (arc_vec (H.mount_hol i hf hm) hf.ksp)

lemma pose_at : HolAt (R.pose i) x := ⟨_, (H.pose_hol i).mono H.box0⟩

lemma mount_err (hy : y ∈ R.box d 0 x) :
    Price R.rim (R.mount i y - turntable (R.phi i x)) := by
  have G := H.box_hoop hy
  unfold mount
  rw [← Matrix.smul_mul]
  have h : Price R.rim (scale y • R.tip i y - 1) := by
    apply Price.sub_trans (b := R.tip i y)
    · simpa only [sub_smul, one_smul, tip] using
        (psmull G.scale_err (show Price 0 (R.tip i y) from Tip.pinion_price _)).mono
          (show R.rim ≤ _ by rarith [H.small,R.rpos])
    · exact (R.tip_err i y).mono (by fare)
  rw [← one_mul (turntable (R.phi i x))]
  exact pmaterr (psmull G.scale_ex.price (Tip.pinion_price _)) (turn_price _) h
    (turn_sub R.rpos ((R.phi_move i hy).mono (by fare)))

lemma pose_space_err (hy : y ∈ R.box d 0 x) :
    Price (R.rim-d) (ksp (R.pose i y) - ksp (rot (R.phi i x) y)) := by
  rw [pose, ksp_ktx, ksp_rot, ← Matrix.sub_mulVec]
  exact (H.mount_err i hy).mulVec (H.box_hoop hy).place

end Hoop

variable (R)

lemma chi_lifts : Lifts chi := (LiftsOn.const _).mul model_srad.lifts

lemma rho_lifts : LiftsOn (fun x => Radius.rho (chi x)) R.yard :=
  Radius.lift_rho.comp (chi_lifts.mono (Set.subset_univ _))
    (fun _ h => h.2.mono R.rpos.le)

lemma range_lifts : LiftsOn rangeR R.yard := lifts_div R.rho_lifts ftn

lemma scale_lifts : LiftsOn scale R.yard :=
  R.rho_lifts.div (chi_lifts.mono (Set.subset_univ _))
    (fun _ h => let ⟨_, g⟩ := hoop h; g.ex.ne_zero)

lemma now_lifts : Lifts (R.now i) :=
  R.lab_lifts.comp ((LiftsOn.const _).add ((LiftsOn.const _).mul (LiftsOn.id.apply 0)))
    (fun _ _ => Set.mem_univ _)

lemma phi_lifts : Lifts (R.phi i) :=
  (LiftsOn.const _).sub (R.angle_lifts.comp (R.now_lifts i) (fun _ _ => Set.mem_univ _))

lemma tip_lifts : LiftsOn (R.tip i) R.yard :=
  Tip.pinion_lifts.comp
    ((((R.range_lifts.sub (.const _)).smoothTransition).smul
      (R.picture.tilt.lifts.comp ((R.now_lifts i).mono (Set.subset_univ _))
        (fun _ _ => Set.mem_univ _))).neg) (fun _ _ => Set.mem_univ _)

lemma mount_lifts : LiftsOn (R.mount i) R.yard :=
  R.scale_lifts.smul ((R.tip_lifts i).mul
    (turn_lifts.comp ((R.phi_lifts i).mono (Set.subset_univ _))
      (fun _ _ => Set.mem_univ _)))

lemma pose_lifts : LiftsOn (R.pose i) R.yard :=
  lifts_ktx (lifts_div ((R.now_lifts i).mono (Set.subset_univ _)) ftn)
    ((R.mount_lifts i).mulVec (lifts_space LiftsOn.id))

end Shuttle

/-! ## General Jacobian helpers -/

section
variable [Zoom] [ArcTheory] [Cal.ZoomTheory] {n m l : ℕ}
variable {f g : KV n → KV m} {x : KV n} {p q : ℝ} {U : Set (KV n)}

lemma jac_apply (hf : HolAt f x) (i j) :
    Cal.Jac f x i j = difZ f x (Pi.single j 1) i :=
  hf.difZ_apply _ _

lemma jac_comp {h : KV m → KV l} (hh : HolAt h (f x)) (hf : HolAt f x) :
    Cal.Jac (fun y => h (f y)) x = Cal.Jac h (f x) * Cal.Jac f x :=
  Cal.Jac_comp (Cal.niceV_zoom.mpr hh) (Cal.niceV_zoom.mpr hf)

lemma jac_hol (hf : Hol f U) (h : WideZ U) : Hol (Cal.Jac f) U :=
  fun _ ha hm i j => (hf.apply i).hol_difZ_const h (Pi.single j 1) ha hm

lemma jac_lifts [TransferTheory] [FilterTheory] (hf : LiftsOn f U)
    (h : ∀ x ∈ U, disc p x ⊆ U ∧ Hol f (disc p x)) :
    LiftsOn (Cal.Jac f) U := by
  apply LiftsOn.matrix
  intro i j
  have l := (hf.apply i).difZ_local (fun x hx => ⟨(h x hx).1, (h x hx).2.apply i⟩)
  exact l.comp (f := fun x => (x, Pi.single j 1)) (LiftsOn.id.pair (.const _))
    (fun _ hx => ⟨hx, Set.mem_univ _⟩)

lemma basis_cost (j : Fin n) : Price 0 (Pi.single j 1 : KV n) := by
  intro i
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

lemma jac_gap_row (hf : Hol f (disc p x)) (hg : Hol g (disc p x))
    (i : Fin m) (h : ∀ y ∈ disc p x, Price q (f y i - g y i)) (j) :
    Price (q - p) (Cal.Jac f x i j - Cal.Jac g x i j) := by
  have e := ((hf.apply i).sub (hg.apply i)).price_difZ_disc h mem_disc_self (basis_cost j)
  rw [HolAt.difZ_sub ⟨_,hf.apply i⟩ ⟨_,hg.apply i⟩, add_zero] at e
  exact e

lemma jac_gap (hf : Hol f (disc p x)) (hg : Hol g (disc p x))
    (h : ∀ y ∈ disc p x, Price q (f y - g y)) :
    Price (q - p) (Cal.Jac f x - Cal.Jac g x) :=
  fun i j => jac_gap_row hf hg i (fun y hy => h y hy i) j

lemma det_gap {a b : KMat n n} (hp : 0 < p)
    (h : Price 0 b) (g : Price p (a-b)) : Price p (a.det - b.det) := by
  have h₁ : Hol Matrix.det (disc 0 b) := fun _ hf _ => hf.detZ
  exact (h₁.price_sub_disc (fun _ hc => ((recover (High.price hc) h).detZ).mono
    (show 0 ≤ _ by rw [mul_zero])) (g.high hp) mem_disc_self g).mono (by rarith)

end

namespace Shuttle
variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable (R : Shuttle)

/-- The Jacobian of the pose. -/
abbrev stile (i : Mark) := Cal.Jac (R.pose i)

lemma stile_time (i) (x) (j) :
    R.stile i x 0 j = (Pi.single j 1 : KV 4) 0 / R.tick (R.now i x) := by
  let v := (Pi.single j 1 : KV 4)
  let t := fun y : KV 4 => i.1 + ftn * y 0
  have e : HasDifZ t x v (ftn * v 0) := by
    simpa only [zero_add] using! (HasDifZ.const i.1).add
      (((HasDifZ.id (x := x) (v := v)).apply 0).const_smul ftn)
  change difZ (fun y => R.lab 1 (t y) / ftn) x v = _
  have hv := ((R.lab_at _).hasDifZ_comp e).const_smul ftn⁻¹
  simp only [smul_eq_mul, inv_mul_eq_div] at hv
  rw [hv.difZ, R.dif_lab, div_right_comm, mul_div_cancel_left₀ _ (mon_pos _).ne']
  rfl

variable {R} {d : ℝ} {x : KV 4}

namespace Hoop
variable (H : R.Hoop d x)
include H

lemma wide_box : WideZ (R.box d 0 x) :=
  ⟨-d, fun _ hy => ((H.box_hoop hy).box0).trans (box_move hy)⟩

lemma stile_hol (i) : Hol (R.stile i) (R.box d 0 x) :=
  jac_hol (H.pose_hol i) H.wide_box

lemma stile_gap (i) :
    Price R.rim (R.stile i x - rotM (R.phi i x)) := by
  let z := R.phi i x
  rw [← jac_rot z x]
  intro k j
  rw [Matrix.sub_apply]
  cases k using Fin.cases with
  | zero =>
    have e : Cal.Jac (rot z) x 0 j = (Pi.single j 1 : KV 4) 0 :=
      ((HasDifZ.id (x := x) (v := Pi.single j 1)).apply 0).difZ
    rw [stile_time, e, div_sub' (R.tick_price _).ne_zero]
    refine pdivl ?_ (R.tick_price _).low
    rw [mul_comm, ← neg_sub, ← mul_sub_one]
    exact (pmulr (basis_cost j 0)
      (((R.tick_dif _).mono (by fare)).sub_trans (R.lapse_dif.mono (by fare)))).neg
  | succ k =>
    exact (jac_gap_row ((H.pose_hol i).mono H.box0)
      ((hol_rot_const z).mono (Set.subset_univ _)) k.succ
      (fun _ hy => H.pose_space_err i (H.box0 hy) k) j).mono (by rarith)

lemma stile_price (i) : Price 0 (R.stile i x) :=
  recover ((H.stile_gap i).mono R.rpos.le) (price_rotM _)

lemma stile_det (i) : High 0 ((R.stile i x).det - 1) := by
  rw [← det_rotM (R.phi i x)]
  exact (det_gap R.rpos (price_rotM _) (H.stile_gap i)).high R.rpos

end Hoop

lemma yard_disc (hx : x ∈ R.yard) : disc R.w x ⊆ R.yard := by
  obtain ⟨d, H⟩ := hoop hx
  refine Set.Subset.trans ?_ (H.af_yard hx.1)
  rw [discAF_eq H.rad]
  exact disc_anti (by rarith [H.nonneg])

lemma stile_lifts (R : Shuttle) (i) : LiftsOn (R.stile i) R.yard := by
  refine jac_lifts (R.pose_lifts i) (fun x hx => ⟨yard_disc hx, ?_⟩)
  obtain ⟨d,H⟩ := hoop hx
  exact ((H.pose_hol i).mono H.box0).mono (disc_anti (by rarith [H.nonneg,R.wpos]))

/-! ## The accuracy of the match

Here is one way to see the full two powers of the mass in the error
(up to losses). At a point, freeze the spatial tilt from the model
and use a frame turning at the model rate. We need the Jacobian of
the resulting chart into pilot coordinates.

In an inner-scale neighborhood, compare this instantaneously
defined chart with just the constant rotation. In space the
discrepancy is second order: in particular the time-varying tilt
moves very slowly even compared to what one would expect from its
price and regularity widths. This suffices to compute the spatial
rows of the Jacobian, while the time row uses the clock calibration.
-/

variable (R)

/-- In the instantaneous coframe. -/
def slant (x y : KV 4) : KV 4 :=
  rot ((y 0 - x 0) * (ftn * R.ω)) y +
    (y 0 - x 0) • ((R.b.lapse (ftn * x 0) - 1) • dt)

lemma slant_eq (x) : R.slant x x = x := by
  rw [slant, sub_self, zero_mul, rot_zero, zero_smul, add_zero]

lemma slant_hol (x) : HolAt (R.slant x) x := by
  refine ⟨0, fun _ hf hm => ?_⟩
  have a := (hf.apply 0).sub (.const (x 0))
  refine (hol_rot 0 ((a.mul (.const _)).pair hf) (fun z hz => ⟨?_,Set.mem_univ _⟩)).add
    (a.smul (.const _))
  rw [mem_disc, sub_zero]
  exact ((High.apply (hm hz) 0).mul_price ((Price.mon life).mul R.omega)).mono (by fare)

lemma rot_at (z : K) (x : KV 4) : HolAt (Function.uncurry rot) (z,x) :=
  ⟨0, (hol_rot z).mono (fun _ h => ⟨High.fst h,trivial⟩)⟩

lemma rot_dif (x : KV 4) (u : K) (v : KV 4) :
    difZ (Function.uncurry rot) (0,x) (u,v) = v + u • axis x := by
  have h := rot_at 0 x
  have e : difZ (fun z => rot z x) 0 1 = difZ (Function.uncurry rot) (0,x) (1,0) :=
    (((HasDifZ.id (x := (0:K)) (v := 1)).pair (.const x)).comp (rot_at _ _)).difZ
  have g : difZ (fun y => rot 0 y) x v = difZ (Function.uncurry rot) (0,x) (0,v) :=
    (((HasDifZ.const 0).pair (HasDifZ.id (x := x) (v := v))).comp (rot_at _ _)).difZ
  rw [show (u,v) = ((0,v) : K × KV 4) + u • ((1,0) : K × KV 4) by simp,
    h.difZ_dir_add, h.difZ_dir_smul, ← e, ← g, difZ_rot]
  simp only [rot_zero, difZ_id]

lemma slant_dif (x v : KV 4) :
    difZ (R.slant x) x v = v + v 0 •
    ((R.b.lapse (ftn * x 0) - 1) • dt + (ftn * R.ω) • axis x) := by
  have g : HasDifZ (fun y => y 0 - x 0) x v (v 0) := by
    simpa only [sub_zero] using! ((HasDifZ.id (x := x) (v := v)).apply 0).sub (.const (x 0))
  have r := (((g.mul (.const (ftn * R.ω))).pair HasDifZ.id).comp (rot_at _ _))
  have d := (r.add (g.smul (.const ((R.b.lapse (ftn * x 0) - 1) • dt)))).difZ
  unfold slant
  simpa only [Function.uncurry_apply_pair, sub_self, zero_mul, add_zero, zero_smul, rot_dif,
    smul_add, smul_smul, ← add_assoc,
    add_right_comm v ((v 0 * (ftn * R.ω)) • axis x)] using! d

lemma slant_jac (x : KV 4) : Cal.Jac (R.slant x) x = R.b.coframe x := by
  ext i j
  rw [jac_apply (R.slant_hol _), R.slant_dif, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Baton.coframe, Matrix.add_apply, Matrix.vecMulVec_apply, mul_comm, dt_eq]
  simp only [Matrix.one_apply, Pi.single_apply, eq_comm (a := (0 : Fin 4))]

/-- The full instantaneous chart into pilot coordinates; frozen at `x`. -/
def inspect (i : Mark) (x y : KV 4) :=
  Tip.orientate (R.α (R.now i x)) (R.slant (R.pose i x) (R.pose i y))

def jitter (i : Mark) (x y : KV 4) :=
  R.ω * (R.now i y - R.now i x)

def key (i : Mark) (x y : KV 4) :=
  Tip.pinion (latch (rangeR y) • R.α (R.now i x))

lemma pose_first (i) (x) : R.pose i x 0 = R.now i x / ftn := rfl

lemma stamp (i) (x) : ftn * (R.pose i x 0) = R.now i x :=
  mul_div_cancel₀ _ (mon_pos _).ne'

lemma slant_space (i) (x y) :
    ksp (R.slant (R.pose i x) (R.pose i y)) =
    turntable (R.jitter i x y) *ᵥ ksp (R.pose i y) := by
  rw [slant, ksp_add, ksp_smul, ksp_smul, show ksp dt = 0 from by
    ext j; fin_cases j <;> rfl, smul_zero, smul_zero, add_zero, ksp_rot,
    jitter, ← R.stamp i y, ← R.stamp i x, ← mul_sub]
  rw [show (R.pose i y 0 - R.pose i x 0) * (ftn * R.ω) =
    R.ω * (ftn * (R.pose i y 0 - R.pose i x 0)) by ring]

lemma inspect_time (i) (x y) :
    R.inspect i x y 0 = R.pose i x 0 + R.b.lapse (R.now i x) *
      (R.pose i y 0 - R.pose i x 0) := by
  rw [inspect, Tip.orientate, ktx_zero, slant, Pi.add_apply, time_rot,
    Pi.smul_apply, Pi.smul_apply, dt_zero, smul_eq_mul, smul_eq_mul, R.stamp]
  ring

variable {R}

namespace Hoop
variable (H : R.Hoop d x)
include H

lemma inspect_space (i) (y) :
    ksp (R.inspect i y x) =
    R.key i y x *ᵥ turntable (R.jitter i y x) *ᵥ ksp (R.pose i x) := by
  have e : srad (R.slant (R.pose i y) (R.pose i x)) = rangeR x := by
    rw [srad_krad, R.slant_space, krad_orth (turn_orth _), ← srad_krad, H.pose_rad]
  rw [inspect, Tip.orientate, ksp_ktx, SS.yCut, e, R.slant_space]
  rfl

lemma inspect_jac (i) :
    Cal.Jac (R.inspect i x) x =
      Cal.Jac (Tip.orientate (R.α (R.now i x))) (R.pose i x) *
        (R.b.coframe (R.pose i x) * R.stile i x) := by
  have ho : HolAt (Tip.orientate (R.α (R.now i x)))
      (R.slant (R.pose i x) (R.pose i x)) := by
    rw [R.slant_eq]
    have ha := Tip.orientate_hol ((R.price_alpha (R.now i x)).mono (by fare))
      _ (H.pose_hoop i).pos
    rw [discAF_eq (H.pose_hoop i).rad] at ha
    exact ⟨_, fun _ hf hm => ha ((Arc.const _).pair hf)
      (fun _ hz => ⟨mem_disc_self, hm hz⟩)⟩
  have hj := R.slant_hol (R.pose i x)
  have hp := H.pose_at i
  unfold inspect stile
  rw [jac_comp (f := fun y => R.slant (R.pose i x) (R.pose i y)) ho (hj.comp hp),
    jac_comp hj hp, R.slant_eq, R.slant_jac]

variable {y : KV 4}

lemma disc0 (hy : y ∈ disc 0 x) : y ∈ R.box d 0 x :=
  H.box0 (High.mono hy (by rarith [H.nonneg]))

lemma now_short (i) (hy : y ∈ disc 0 x) :
    Price life (R.now i y - R.now i x) :=
  R.lab_price_sub (R.stamp_move i (H.disc0 hy)) (by
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact pmull (Price.mon life) (High.apply hy 0).price)

lemma jitter_price (i) (hy : y ∈ disc 0 x) :
    Price (lumen - R.fee + life) (R.jitter i x y) :=
  R.omega_sharp.mul (H.now_short i hy)

lemma key_hol (i) : Hol (R.key i x) (R.box d 0 x) :=
  (Tip.pinion_hol Price.zero).comp
    (((latch_hol H.range_pos H.range_ex).comp H.range_hol
      (fun _ => H.range_move)).smul (.const _)) (fun y _ => by
      rw [mem_disc, sub_zero]
      exact (psmulr (latch_price _) (R.price_alpha _)).high (by fare))

lemma inspect_hol (i) : Hol (R.inspect i x) (disc 0 x) := by
  intro f hf hm
  have b : Set.MapsTo f delta (R.box d 0 x) := fun _ hz => H.disc0 (hm hz)
  have r : Arc (fun z => turntable (R.jitter i x (f z))) :=
    turn_hol 0 ((Arc.const _).mul ((R.now_hol i hf b).sub (.const _))) (fun z hz => by
      rw [mem_disc, sub_zero]
      exact (H.jitter_price i (hm hz)).high (by fare))
  have p := H.pose_hol i hf b
  refine (((Arc.const (R.pose i x 0)).add ((Arc.const (R.b.lapse (R.now i x))).mul
    ((p.apply 0).sub (.const (R.pose i x 0))))).ktx
      (arc_vec (H.key_hol i hf b) (arc_vec r p.ksp))).congr fun z hz => ?_
  dsimp only
  rw [← (H.box_hoop (b hz)).inspect_space, ← R.inspect_time, ktx_ksp]

lemma inspect_stile_time (i) (j) :
    Cal.Jac (R.inspect i x) x 0 j =
      R.b.lapse (R.now i x) * ((Pi.single j 1 : KV 4) 0 / R.tick (R.now i x)) := by
  have g : HasDifZ (fun y => R.pose i y 0) x (Pi.single j 1) (R.stile i x 0 j) :=
    ((H.pose_at i).apply _).hasDifZ _
  have h := ((HasDifZ.const (R.pose i x 0)).add ((g.sub (.const (R.pose i x 0))).const_smul
    (R.b.lapse (R.now i x)))).difZ
  simp only [smul_eq_mul, ← R.inspect_time, R.stile_time, sub_zero, zero_add] at h
  exact h

/-- The pinion at the frozen point cancels the pinion at a nearby lab
time, to second order, including through the radial taper on that turn. -/
lemma key_gap (i) (hy : y ∈ disc 0 x) :
    Price (2*life - 2*R.fee) (R.key i x y * R.tip i y - 1) := by
  have h : Price (2*life - 2*R.fee) (R.key i x y - R.key i y y) := by
    refine pinion_sub (by fare)
      ((psmulr (latch_price _) (R.price_alpha _)).mono (by fare)) ?_
    rw [← smul_sub]
    exact psmulr (latch_price _)
      (((R.alpha_price_sub (R.now_move i (H.disc0 hy)) (H.now_short i hy))).sub_symm.mono
        (by rarith))
  have e : R.key i y y * R.tip i y = 1 := by
    rw [key, tip, Tip.pinion_neg]
    exact mul_eq_one_comm.mp (Tip.pinion_orth _)
  rw [← e, ← sub_mul]
  exact pmatl h (Tip.pinion_price _)

/-- We can commute past the very short-in-time spin:
its angle is of order `ftn * mon lumen`, versus a tilt of
order `ftn / mon lumen`, up to fees. -/
lemma jitter_comm (i) (hy : y ∈ disc 0 x) :
    Price (2*life - 2*R.fee)
      (turntable (R.jitter i x y) * R.tip i y -
        R.tip i y * turntable (R.jitter i x y)) := by
  have g : Price (lumen - R.fee + life) (turntable (R.jitter i x y) - 1) := by
    rw [← turn_zero]
    exact turn_sub (by fare) (by rw [sub_zero]; exact H.jitter_price i hy)
  have h := R.tip_err i y
  have e (a b : KMat 3 3) :
      a*b-b*a = (a-1)*(b-1) - (b-1)*(a-1) := by
    simp only [mul_sub, sub_mul, one_mul, mul_one]
    abel
  rw [e]
  exact ((g.matMul h).mono (by rarith)).sub ((h.matMul g).mono (by rarith))

lemma phi_gap (i) (hy : y ∈ disc 0 x) :
    Price (2*life - 2*R.fee)
      (turntable (R.jitter i x y + R.phi i y) - turntable (R.phi i x)) := by
  apply turn_sub (by fare)
  rw [phi, phi, jitter, show R.ω * (R.now i y - R.now i x) +
    (i.2 - R.angle 1 (R.now i y)) - (i.2 - R.angle 1 (R.now i x)) =
    -(R.angle 1 (R.now i y) - R.angle 1 (R.now i x) - R.ω * (R.now i y - R.now i x)) by ring]
  exact ((R.angle_short (R.now_move i (H.disc0 hy)) (H.now_short i hy)).mono (by fare)).neg

lemma inspect_space_gap (hd : d ≤ 3*R.rim) (i) (hy : y ∈ disc 0 x) :
    Price (2*life - 3*R.fee) (ksp (R.inspect i x y) - ksp (rot (R.phi i x) y)) := by
  have G := H.box_hoop (H.disc0 hy)
  let k := R.key i x y
  let j := turntable (R.jitter i x y)
  let a := R.tip i y
  let b := turntable (R.phi i y)
  have hp : Price 0 k := Tip.pinion_price _
  have hj : Price (2*life - 2*R.fee) (k*(j*a) - j) := by
    refine Price.sub_trans (b := k*(a*j)) ?_ ?_
    · rw [← mul_sub k]; exact pmatr hp (H.jitter_comm i hy)
    · rw [← mul_assoc, ← sub_one_mul]
      exact pmatl (H.key_gap i hy) (turn_price _)
  have hm : Price (2*life - 2*R.fee) (R.mount i y - a*b) := by
    have hs := psmull G.scale_err
      (show Price 0 (a*b) from pmatl (Tip.pinion_price _) (turn_price _))
    rw [sub_smul, one_smul] at hs
    exact hs.mono (by rarith [hd,R.size])
  have hb : Price (2*life - 2*R.fee) (k*(j*R.mount i y) - turntable (R.phi i x)) := by
    refine Price.sub_trans (b := k*(j*(a*b))) ?_ (Price.sub_trans ?_ (H.phi_gap i hy))
    · rw [← mul_sub k, ← mul_sub j]
      exact pmatr hp (pmatr (turn_price _) hm)
    · rw [← mul_assoc j, ← mul_assoc, turn_add]
      change Price _ (k * (j*a) * b - j*b)
      rw [← sub_mul]
      exact pmatl hj (turn_price _)
  rw [G.inspect_space, pose, ksp_ktx, ksp_rot, Matrix.mulVec_mulVec (ksp y),
    Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
  exact (hb.mulVec G.place).mono (by rarith [hd,R.size])

lemma inspect_stile_gap (hd : d ≤ 3*R.rim) (i) :
    Price (2*life - 3*R.fee) (Cal.Jac (R.inspect i x) x - rotM (R.phi i x)) := by
  let z := R.phi i x
  rw [← jac_rot z x]
  intro k j
  rw [Matrix.sub_apply]
  cases k using Fin.cases with
  | zero =>
    have e : Cal.Jac (rot z) x 0 j = (Pi.single j 1 : KV 4) 0 :=
      ((HasDifZ.id (x := x) (v := Pi.single j 1)).apply 0).difZ
    rw [H.inspect_stile_time, e, ← mul_div_assoc, div_sub' (R.tick_price _).ne_zero,
      ← sub_mul]
    exact pdivl (pmull ((R.tick_gap _).sub_symm.mono (by fare)) (basis_cost j 0))
      (R.tick_price _).low
  | succ k =>
    exact (jac_gap_row (H.inspect_hol i) ((hol_rot_const z).mono (Set.subset_univ _)) k.succ
      (fun _ hy => H.inspect_space_gap hd i hy k) j).mono (sub_zero _).ge

end Hoop

/-! ## Metric in the body gauge -/

section
variable (R)

abbrev cabin := Kin.inner ftn R.Q R.sound

/-- Inner chart, physical metric. -/
def reading (i : Mark) (x : KV 4) :=
  (R.stile i x)ᵀ * R.cabin (R.pose i x) * R.stile i x

variable [SS.ToolsTheory]

lemma facts : SS.Facts R.q R.w :=
  SS.ToolsTheory.facts ⟨R.worthy.toGood, le_rfl⟩

lemma pilot_price (hx : x ∈ extAF R.w) : Price 0 (R.q.g x) := by
  obtain ⟨_,_,h⟩ := exists_cost R.wpos.le hx
  simpa using R.facts.g.val hx h

lemma pilot_hol (hx : x ∈ extAF R.w) :
    Hol R.q.g (discAF R.w x) := R.facts.reg.hol _ hx

variable {R}
namespace Hoop
variable (H : R.Hoop d x)
include H

lemma pilot_gap (hd : d ≤ 3*R.rim) (hx : x ∈ extAF R.w) (i) :
    Price (2*life - 4*R.fee)
      (R.q.g (R.inspect i x x) - R.q.g (rot (R.phi i x) x)) := by
  -- Match to a time translate of the reference point.
  let y := R.inspect i x x
  let z := rot (R.phi i x) x
  have hz : z ∈ extAF R.w := by
    simpa only [z, extAF, Set.mem_ofPred_eq, srad_rot]
  let u := shiftT (y 0 - z 0) z
  have eu : srad u = srad x := (srad_shiftT _ z).trans (srad_rot _ _)
  have hu : u ∈ extAF R.w := by simpa only [extAF, Set.mem_ofPred_eq, eu]
  have gap : Price (2*life - 3*R.fee) (y-u) := by
    rw [show u = ktx (y 0) (ksp z) by simp [u,shiftT]]
    conv => rhs; lhs; rw [← ktx_ksp y]
    rw [← ktx_sub, sub_self]
    exact Price.zero.ktx (H.inspect_space_gap hd i mem_disc_self)
  have h₁ := R.pilot_hol hu
  have h₂ := discAF_subset R.wpos.le hu
  rw [discAF_eq (H.same eu).rad] at h₁ h₂
  rw [← (R.worthy.toric z hz).time (y 0 - z 0)]
  exact (h₁.price_sub_disc (fun _ hv => R.pilot_price (h₂ hv))
    (gap.high (by rarith [H.nonneg,R.size])) mem_disc_self gap).mono
      (by rarith [H.nonneg,R.size])

lemma model_eq (i) :
    (R.stile i x)ᵀ * model R.q R.b R.α (R.pose i x) * R.stile i x =
    (Cal.Jac (R.inspect i x) x)ᵀ * R.q.g (R.inspect i x x) * Cal.Jac (R.inspect i x) x := by
  rw [H.inspect_jac, inspect, R.slant_eq, model, R.stamp, twist]
  simp only [Tip.sigma, Matrix.transpose_mul, mul_assoc]

lemma model_gap (hd : d ≤ 3*R.rim) (hx : x ∈ extAF R.w) (i) :
    Price (2*life - 4*R.fee)
      ((R.stile i x)ᵀ * model R.q R.b R.α (R.pose i x) * R.stile i x - R.q.g x) := by
  let z := R.phi i x
  have e : R.q.g x = (rotM z)ᵀ * R.q.g (rot z x) * rotM z := by
    rw [(R.worthy.toric x hx).axial, transpose_rotM, mul_assoc, mul_assoc,
      ← rotM_add, neg_add_cancel, rotM_zero, mul_one, ← mul_assoc,
      ← rotM_add, neg_add_cancel, rotM_zero, one_mul]
  rw [H.model_eq, e]
  have j := H.inspect_stile_gap hd i
  have g := H.pilot_gap hd hx i
  have b : Price 0 (R.q.g (rot z x)) :=
    R.pilot_price (by simpa only [extAF, Set.mem_ofPred_eq, srad_rot])
  have c := recover (g.mono (by fare)) b
  have a := (recover (j.mono (by fare)) (price_rotM z)).transposeZ
  refine pmaterr (pmatl a c) (price_rotM _) (pmaterr a b ?_ g) (j.mono (by fare))
  rw [← Matrix.transpose_sub]
  exact j.transposeZ.mono (by fare)

/-- On the inside of the overlap we see the untilted and unspun pilot,
to almost second order accuracy. The extension to the screen halo
will follow upon establishing regularity. -/
lemma match_pilot (hd : d ≤ 3*R.rim) (hx : 3 ≤ srad x) (i) :
    Price (2*life - 4*R.fee) (R.reading i x - R.q.g x) := by
  have h : R.pose i x ∈ innerBand (3*R.rim) :=
    ⟨by rw [H.pose_rad]; exact H.range_lo hx,
     (H.pose_hoop i).rad.price.mono (neg_le_neg hd)⟩
  refine Price.sub_trans ?_ (H.model_gap hd (Or.inl hx) i)
  rw [reading, ← sub_mul, ← mul_sub ((R.stile i x)ᵀ)]
  have b : Price (2*life - R.fee) (R.cabin (R.pose i x) - model R.q R.b R.α (R.pose i x)) :=
    R.bands.inner _ h
  exact pmatl (pmatr (H.stile_price i).transposeZ (b.mono (by fare))) (H.stile_price i)

end Hoop
end

end Shuttle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
