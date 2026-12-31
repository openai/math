module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Tilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Indicial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Tipping a pilot: finite rotations

Part of TiltTheory. Cayley rotations, the cut-off action and the
pulled-back metric; its first variation and the relevant spin asymptotic.

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Rig

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

open Ext Ext.G.Tide Filter

-- We work with fixed prerequisite contracts in blocks throughout
-- this implementation of TiltTheory.

set_option linter.unusedSectionVars false

/-! ### Cayley rotations -/

variable [Zoom] {a b : KV 2} {Q : KMat 3 3} {x : X4} {w q s : ℝ}

def liftL : KV 2 →ₗ[K] X4 where
  toFun := lift2
  map_add' u v := by
    ext i
    fin_cases i
    · exact (zero_add _).symm
    · rfl
    · rfl
    · exact (zero_add _).symm
  map_smul' c u := by
    ext i
    fin_cases i
    · exact (mul_zero _).symm
    · rfl
    · rfl
    · exact (mul_zero _).symm

def arm : KV 2 →ₗ[K] KV 3 where
  toFun c := ksp (liftL c)
  map_add' _ _ := by rw [map_add, ksp_add]
  map_smul' _ _ := by rw [map_smul, ksp_smul]; rfl

lemma cross_eq (u v : KV 3) : cross3 u v = u ⨯₃ v := by ext i; fin_cases i <;> rfl

def skew : KV 2 →ₗ[K] KMat 3 3 :=
  LinearMap.toMatrix'.toLinearMap.comp (crossProduct.comp arm)

lemma skew_vec (a : KV 2) (u : KV 3) : skew a *ᵥ u = arm a ⨯₃ u :=
  LinearMap.toMatrix'_mulVec _ _

def denom (a : KV 2) : K := 4 + arm a ⬝ᵥ arm a

lemma denom_ge (a : KV 2) : 4 ≤ denom a :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma pinion_eq (a : KV 2) :
    pinion a = 1 + (2 / denom a) • (skew a + skew a + skew a * skew a) := by
  simp only [pinion, cross_eq]
  rfl

lemma skew_trans (a : KV 2) : (skew a)ᵀ = -skew a := by
  suffices h : ∀ u v, u ⬝ᵥ (skew a)ᵀ *ᵥ v =
      u ⬝ᵥ (-skew a) *ᵥ v by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    ext j
    simpa only [single_dotProduct, one_mul] using h (Pi.single j 1) (Pi.single i 1)
  intro u v
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.neg_mulVec, skew_vec,
      skew_vec, cross_anticomm, dotProduct_comm, ← triple_product_permutation]

lemma pinion_neg (a : KV 2) : pinion (-a) = (pinion a)ᵀ := by
  simp [pinion_eq, denom, skew_trans]

lemma pinion_zero : pinion 0 = 1 := by simp [pinion_eq]

lemma cube (a : KV 2) :
    skew a * (skew a * skew a) = -(arm a ⬝ᵥ arm a) • skew a := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    skew_vec, skew_vec, skew_vec, cross_cross_eq_smul_sub_smul', dot_self_cross, zero_smul,
    zero_sub, neg_smul]

def chartM (a : KV 2) : KMat 3 3 := (1 + 1) - skew a

lemma chart_spec (a : KV 2) : chartM a * pinion a = chartM (-a) := by
  have d : denom a ≠ 0 := (lt_of_lt_of_le (by norm_num) (denom_ge a)).ne'
  rw [pinion_eq, chartM, chartM, mul_add, mul_one, map_neg, Matrix.mul_smul, sub_mul,
    add_mul, one_mul, mul_add, cube, mul_add]
  unfold denom at *
  match_scalars <;> field_simp <;> ring

lemma chart_det (a : KV 2) : (chartM a).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have z := congrArg (v ⬝ᵥ ·) e
  rw [chartM, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, skew_vec,
    dotProduct_sub, dotProduct_add, dot_cross_self, dotProduct_zero] at z
  exact hv (dotProduct_self_eq_zero.mp (by linarith only [z]))

lemma pinion_det (a : KV 2) : (pinion a).det = 1 := by
  have t : chartM (-a) = (chartM a)ᵀ := by simp [chartM, skew_trans]
  exact mul_left_cancel₀ (chart_det a) (by
    rw [← Matrix.det_mul, chart_spec, t, Matrix.det_transpose, mul_one])

lemma pinion_orth (a : KV 2) : (pinion a)ᵀ * pinion a = 1 := by
  have u := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (chart_det (-a)))
  exact u.mul_left_cancel (by
    rw [← pinion_neg, ← mul_assoc, chart_spec, neg_neg, chart_spec, mul_one])

lemma orth_dot {n : ℕ} {M : KMat n n} (h : Mᵀ * M = 1) (u v : KV n) :
    (M *ᵥ u) ⬝ᵥ M *ᵥ v = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]

lemma orth_cross (h : Qᵀ * Q = 1) (d : Q.det = 1) (u v : KV 3) :
    (Q *ᵥ u) ⨯₃ (Q *ᵥ v) = Q *ᵥ (u ⨯₃ v) := by
  have e (w) : Q *ᵥ w ⬝ᵥ (Q *ᵥ u) ⨯₃ (Q *ᵥ v) = Q *ᵥ w ⬝ᵥ Q *ᵥ (u ⨯₃ v) := by
    rw [orth_dot h, triple_product_eq_det, triple_product_eq_det]
    have r : Matrix.of ![Q *ᵥ w,Q *ᵥ u,Q *ᵥ v] = Matrix.of ![w,u,v] * Qᵀ := by
      rw [← Matrix.vecMul_transpose, ← Matrix.vecMul_transpose Q u, ← Matrix.vecMul_transpose Q v]
      ext i j
      fin_cases i <;> rfl
    refine (congrArg Matrix.det r).trans ?_
    rw [Matrix.det_mul, Matrix.det_transpose, d, mul_one]
    rfl
  ext j
  simpa only [Matrix.mulVec_mulVec, mul_eq_one_comm.mp h, Matrix.one_mulVec,
    single_dotProduct, one_mul] using e (Qᵀ *ᵥ Pi.single j 1)

lemma pinion_apply (a : KV 2) (u : KV 3) :
    pinion a *ᵥ u = u + (2 / denom a) •
      (arm a ⨯₃ u + arm a ⨯₃ u + arm a ⨯₃ (arm a ⨯₃ u)) := by
  simp only [pinion_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, skew_vec]

lemma orth_price {n : ℕ} {M : KMat n n} (h : Mᵀ * M = 1) : Price 0 M := by
  apply price_matrix_iff.mpr
  intro i j
  have c : Price 0 (Pi.single j 1 : KV n) := by
    refine price_pi_iff.mpr fun l => ?_
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  have b : Price 0 (M *ᵥ Pi.single j 1) := by
    rwa [← price_krad_iff, krad_def, orth_dot h, ← krad_def, price_krad_iff]
  simpa [Matrix.mulVec] using b.apply i

lemma pinion_price (a : KV 2) : Price 0 (pinion a) := orth_price (pinion_orth a)

/-- Embed spatial rotations. -/
def block (M : KMat 3 3) : T4 :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun k => Fin.cases 0 (M k) j) i

lemma block_vec (M : KMat 3 3) (x : X4) : block M *ᵥ x = action M x := by
  apply ktx_ext
  · change ∑ j, block M 0 j * x j = x 0
    rw [Fin.sum_univ_succ]
    change 1 * x 0 + ∑ i : Fin 3, 0 * x i.succ = _
    simp
  · rw [action, ksp_ktx]
    ext i
    change ∑ j, block M i.succ j * x j = _
    rw [Fin.sum_univ_succ]
    change 0 * x 0 + (M *ᵥ ksp x) i = _
    rw [zero_mul, zero_add]

lemma block_transpose (M : KMat 3 3) : (block M)ᵀ = block Mᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

lemma block_det (M : KMat 3 3) : (block M).det = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero]
  have e : (block M).submatrix Fin.succ Fin.succ = M := rfl
  have f (i : Fin 3) : block M 0 i.succ = 0 := rfl
  rw [e, show block M 0 0 = 1 from rfl]
  simp [f]

lemma block_orth (h : Qᵀ * Q = 1) : (block Q)ᵀ * block Q = 1 := by
  have e (x : X4) : ((block Q)ᵀ * block Q) *ᵥ x = (1 : T4) *ᵥ x := by
    rw [block_transpose, ← Matrix.mulVec_mulVec, block_vec, block_vec]
    simp [action, Matrix.mulVec_mulVec, h]
  exact Matrix.ext_of_mulVec_single fun _ => e _

lemma lift_rot (z : K) (a : KV 2) : lift2 (rot2 z a) = rot z (lift2 a) := by
  ext i; fin_cases i <;> rfl

variable [ElemTheory] [AFTheory] [AxK.Theory] [ArcTheory] [Cal.ZoomTheory] [EarTheory]

lemma rot_block (z : K) :
    ∃ Q : KMat 3 3, Qᵀ * Q = 1 ∧ Q.det = 1 ∧ rot z = action Q := by
  obtain ⟨Q,h,e⟩ := Indicial.rot_action z
  have c : block Q = rotM z :=
    Matrix.ext_of_mulVec_single fun _ => by rw [block_vec, rotM_mulVec, e]
  exact ⟨Q,h,by rw [← block_det, c, det_rotM],e⟩

lemma pinion_rot (z : K) (a : KV 2) (x : X4) :
    rot z (action (pinion a) x) = action (pinion (rot2 z a)) (rot z x) := by
  obtain ⟨Q,h,d,e⟩ := rot_block z
  have b : arm (rot2 z a) = Q *ᵥ arm a := by
    change ksp (lift2 _) = _
    rw [lift_rot, e, action, ksp_ktx]
    rfl
  rw [e]
  simp only [action, ktx_zero, ksp_ktx, pinion_apply, denom, b, orth_dot h, orth_cross h d,
    Matrix.mulVec_add, Matrix.mulVec_smul]

lemma lift_inj : Function.Injective lift2 := by
  intro a b h
  ext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 2

def rotL (z : K) : KV 2 →ₗ[K] KV 2 where
  toFun := rot2 z
  map_add' a b := by
    ext i
    fin_cases i <;> simp [rot2] <;> ring
  map_smul' c a := by
    ext i
    fin_cases i <;> simp [rot2] <;> ring

lemma price_lift : Price q (lift2 a) ↔ Price q a := by
  constructor
  · intro h
    apply price_pi_iff.mpr
    intro i
    fin_cases i
    · exact h.apply 1
    · exact h.apply 2
  · intro h
    apply price_pi_iff.mpr
    intro i
    fin_cases i
    · exact show Price q (0:K) from Price.zero
    · exact h.apply 0
    · exact h.apply 1
    · exact show Price q (0:K) from Price.zero

lemma price_rot2 (z : K) (ha : Price q a) : Price q (rot2 z a) := by
  rw [← price_lift, lift_rot]
  exact price_rot z (price_lift.mpr ha)

lemma rot2_cancel (z : K) (a : KV 2) : rot2 z (rot2 (-z) a) = a :=
  lift_inj (by rw [lift_rot, lift_rot, rot_rot_neg])

def ball : Set (KV 2) := {c | Price 0 c}

lemma within (ha : Price 0 a) : disc 0 a ⊆ ball := by
  intro c hc
  have h : High 0 (c - a) := hc
  exact show Price 0 c by simpa using h.price.add ha

lemma factor_hol : Hol (fun c => 2 / denom c) ball := by
  have ha : Hol arm ball := Hol.id.linear arm
  have hd : Hol denom ball := (Hol.const 4).add (ha.bilinear ha (dotProductBilin K K))
  refine (Hol.const 2).div (p := 0) hd fun c hc => ⟨?_, ?_⟩
  · have hb : Price 0 (arm c) := (price_lift.mpr hc).ksp
    exact (Price.ofNat 4).add (by simpa using hb.kdot hb)
  · refine (show ExactPrice 0 (1:K) from ExactPrice.one).low.of_abs_le ?_
    rw [abs_one]
    exact (le_trans (by norm_num) (denom_ge c)).trans (le_abs_self _)

lemma pinion_hol : Hol pinion ball := by
  have hs : Hol skew ball := Hol.id.linear skew
  rw [funext pinion_eq]
  exact (Hol.const 1).add (factor_hol.smul ((hs.add hs).add (hs.bilinear hs (LinearMap.mul K _))))

lemma pinion_lifts : Lifts pinion := by
  have ha : LiftsOn arm Set.univ := LiftsOn.id.linear arm
  have hs : LiftsOn skew Set.univ := LiftsOn.id.linear skew
  have hd : LiftsOn denom Set.univ :=
    (LiftsOn.const 4).add (LiftsOn.sum fun i _ => (ha.apply i).mul (ha.apply i))
  rw [funext pinion_eq]
  exact (LiftsOn.const _).add (((LiftsOn.const _).div hd fun c _ =>
    (lt_of_lt_of_le (by norm_num) (denom_ge c)).ne').smul ((hs.add hs).add (hs.matMul hs)))

lemma pinion_dif (a : KV 2) : HasDifZ pinion 0 a (skew a) := by
  have f := ((factor_hol.mono (within Price.zero)).at_disc mem_disc_self).hasDifZ a
  have s : HasDifZ skew 0 a (skew a) := HasDifZ.id.linear skew
  have h : HasDifZ (fun c => skew c + skew c + skew c * skew c) 0 a (skew a + skew a) := by
    refine ((s.add s).add (s.bilinear s (LinearMap.mul K _))).congr_value ?_
    simp
  rw [funext pinion_eq]
  refine ((HasDifZ.const 1).add (f.smul h)).congr_value ?_
  simp [denom]
  module

/-! ### Inner cutoff

A muted disc is one throughout which the cutoff vanishes. Strict
support statements hold even at radius seven thanks to flatness.
-/

lemma disc0 (r : ExactPrice (-s) (srad x)) : discAF 0 x = disc (-s) x := by
  rw [discAF_eq r, zero_sub]

lemma center (x : X4) (w : ℝ) : x ∈ discAF w x := by
  show High _ (_ • _)
  rw [sub_self, smul_zero]
  exact High.zero

lemma forward {y : X4} (hx : 0 < srad x) (hy : y ∈ discAF 0 x) :
    0 < srad y ∧ discAF 0 y = discAF 0 x := by
  obtain ⟨t,r⟩ := Reed.rate hx.ne'
  have u := cost_discAF r le_rfl hy
  refine ⟨lt_of_le_of_ne (srad_nonneg y) (Ne.symm u.ne_zero), ?_⟩
  rw [disc0 r] at hy
  rw [disc0 r, disc0 u]
  exact disc_eq hy

def Muted (x : X4) : Prop :=
  ∀ y ∈ discAF 0 x, SS.yCut y = 0

lemma Muted.forward (m : Muted x) (hx : 0 < srad x) {y : X4} (hy : y ∈ discAF 0 x) :
    Muted y := by
  unfold Muted
  rwa [(Rig.forward hx hy).2]

lemma high_rad {y : X4} (r : ExactPrice (-s) (srad x)) (hs : s ≤ 0)
    (hy : y ∈ discAF 0 x) : High 0 (srad y - srad x) := by
  rw [disc0 r] at hy
  obtain ⟨q,hq,t⟩ := hy
  exact ⟨q, by linarith, price_srad_sub t⟩

lemma muted (hx : 0 < srad x) (ht : srad x ≤ 7) : Muted x := by
  obtain ⟨t,r⟩ := Reed.rate hx.ne'
  have hs := r.price_iff.mp ((Price.ofNat 7).of_le hx.le ht)
  intro y hy
  have e := high_rad r (by linarith) hy
  unfold SS.yCut
  rcases le_total (srad y) 7 with h|h
  · exact K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)
  · apply K.smoothTransition.zero_of_small
    apply e.of_abs_le
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (sub_le_sub_left ht _).trans (le_abs_self _)

lemma sounds (hx : 0 < srad x) (m : ¬ Muted x) {y : X4} (hy : y ∈ discAF 0 x) :
    7 < srad y := by
  by_contra! h
  obtain ⟨v,e⟩ := forward hx hy
  apply m
  unfold Muted
  rw [← e]
  exact muted v h

lemma seven (hx : 0 < srad x) (m : ¬ Muted x) : 7 < srad x :=
  sounds hx m (center x 0)

lemma huge (r : ExactPrice (-s) (srad x)) (hs : 0 < s) : 8 < srad x := by
  by_contra! h
  have := r.price_iff.mp ((Price.ofNat 8).of_le (srad_nonneg x) h)
  linarith

lemma cut_one (hx : 8 ≤ srad x) : SS.yCut x = 1 :=
  K.smoothTransition.one_of_one_le (by linarith)

lemma cut_hol (hx : 0 < srad x) : Hol SS.yCut (discAF 0 x) := by
  obtain ⟨t,r⟩ := Reed.rate hx.ne'
  rcases le_or_gt t 0 with h|h
  · refine (hol_smoothTransition (srad x - 7)).comp
      ((Reed.hol_rad le_rfl hx.ne').sub (Hol.const 7)) (fun y hy => ?_)
    show High 0 (_ - _)
    rw [sub_sub_sub_cancel_right]
    exact high_rad r h hy
  exact (Hol.const 1).congr fun _ hy => (cut_one (huge (cost_discAF r le_rfl hy) h).le).symm

lemma cut_lifts : Lifts SS.yCut :=
  (Reed.lifts_rad.sub (LiftsOn.const _)).smoothTransition

lemma cut_price (x : X4) : Price 0 (SS.yCut x) := Price.smoothTransition _

/-! ### The orienting chart -/

lemma srad_orientate (a : KV 2) (x : X4) : srad (orientate a x) = srad x :=
  Reed.action_rad (pinion_orth _) x

lemma orientate_neg (a : KV 2) (x : X4) : orientate (-a) (orientate a x) = x := by
  rw [orientate, SS.yCut, srad_orientate, smul_neg, pinion_neg, orientate, SS.yCut,
    ksp_ktx, Matrix.mulVec_mulVec, pinion_orth, Matrix.one_mulVec, ktx_zero, ktx_ksp]

lemma orientate_rot (z : K) (a : KV 2) (x : X4) :
    rot z (orientate a x) = orientate (rot2 z a) (rot z x) := by
  change rot z (action (pinion _) x) = action (pinion _) (rot z x)
  rw [pinion_rot, SS.yCut, SS.yCut, srad_rot]
  exact congrArg (fun b => action (pinion b) (rot z x)) ((rotL z).map_smul _ a)

lemma orientate_zero : orientate 0 = id := by funext x; simp [orientate, pinion_zero]

def join : K × KV 3 →ₗ[K] X4 where
  toFun p := ktx p.1 p.2
  map_add' _ _ := ktx_add _ _ _ _
  map_smul' _ _ := ktx_smul _ _ _

lemma orientate_hol (hx : 0 < srad x) :
    Hol (Function.uncurry orientate) (ball ×ˢ discAF 0 x) := by
  have a : Hol Prod.fst (ball ×ˢ discAF 0 x) := Hol.id.fst
  have b : Hol Prod.snd (ball ×ˢ discAF 0 x) := Hol.id.snd
  have c := pinion_hol.comp (((cut_hol hx).comp b (fun _ h => h.2)).smul a) fun p hp =>
    show Price 0 _ from zero_add (0:ℝ) ▸ (cut_price p.2).smul (show Price 0 p.1 from hp.1)
  exact ((b.apply 0).pair
    (c.bilinear (b.linear Reed.spatial) Matrix.toLin'.toLinearMap)).linear join

lemma orientate_lifts : Lifts (Function.uncurry orientate) := by
  have b : LiftsOn (Prod.snd : KV 2 × X4 → X4) Set.univ := LiftsOn.id.snd
  exact ((b.apply 0).pair
    ((((b.post cut_lifts).smul LiftsOn.id.fst).post pinion_lifts).mulVec
      (b.linear Reed.spatial))).linear join

lemma orientate_dif (x : X4) (a : KV 2) :
    HasDifZ (fun b => orientate b x) 0 a (SS.Y (lift2 a) x) := by
  have hp := (pinion_hol.mono (within Price.zero)).at_disc mem_disc_self
  have hp' : HolAt pinion (SS.yCut x • (0 : KV 2)) := by simpa
  have e : HasDifZ (fun b => pinion (SS.yCut x • b)) 0 a (SS.yCut x • skew a) := by
    refine ((HasDifZ.id.const_smul (SS.yCut x)).comp hp').congr_value ?_
    rw [smul_zero, (pinion_dif _).difZ, map_smul]
  refine (((HasDifZ.const (x 0)).pair
    (e.bilinear (HasDifZ.const (ksp x)) Matrix.toLin'.toLinearMap)).linear join).congr_value ?_
  change ktx 0 ((SS.yCut x • skew a) *ᵥ ksp x + (_ : KMat 3 3) *ᵥ 0) = SS.yCut x • ktx 0 _
  rw [Matrix.mulVec_zero, add_zero, Matrix.smul_mulVec, skew_vec, ← ktx_smul, mul_zero, cross_eq]
  rfl

lemma ball_wide : WideZ ball := ⟨0,fun _ => within⟩

lemma af_wide (hx : 0 < srad x) (p : ℝ) : WideZ (discAF p x) := by
  obtain ⟨t,r⟩ := Reed.rate hx.ne'
  rw [discAF_eq r]
  exact WideZ.disc _ _

lemma orientate_slice (ha : Price 0 a) (hx : 0 < srad x) :
    Hol (orientate a) (discAF 0 x) :=
  (orientate_hol hx).comp ((Hol.const a).pair Hol.id) fun _ hy => ⟨ha,hy⟩

lemma orientate_at (ha : Price 0 a) (hx : 0 < srad x) : HolAt (orientate a) x :=
  (orientate_slice ha hx).atZ ((af_wide hx _).near (center x _))

abbrev J (c : KV 2) := Cal.Jac (orientate c)

lemma raw_J (a : KV 2) (x : X4) (i j : Fin 4) :
    J a x i j = difZ (fun p : KV 2 × X4 => orientate p.1 p.2 i) (a,x)
      (0, Pi.single j 1) := by
  rw [J, Cal.Jac, Matrix.of_apply, Cal.D_zoom]
  apply difZ_congr_line
  exact Eventually.of_forall fun _ => by simp

lemma hol_J (hx : 0 < srad x) :
    Hol (fun p : KV 2 × X4 => J p.1 p.2) (ball ×ˢ discAF 0 x) := by
  intro g hg t
  refine arc_matrix_iff.mpr fun i j => ?_
  simp only [raw_J]
  exact (((orientate_hol hx).apply i).hol_difZ_const (ball_wide.prod (af_wide hx _)) _).arc hg t

lemma lifts_J [Neck.FamilyTheory] :
    LiftsOn (Function.uncurry J) (ball ×ˢ punctured) :=
  LiftsOn.matrix fun i j =>
    Indicial.lifts_discD (p := 0) (V := punctured) Set.Subset.rfl
      (fun _ hy _ h => (forward hy h).1)
      (U := ball) (f := fun c y => orientate c y i)
      (fun _ h _ hy => ⟨(orientate_slice h hy).apply i, (orientate_at h hy).apply i⟩)
      ((LiftsOn.restrict orientate_lifts _).apply i) j

def pick (i j : Fin 4) : T4 →ₗ[K] K where
  toFun m := m i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pin_dif (x : X4) (a : KV 2) (i : Fin 4) :
    difZ (fun p : KV 2 × X4 => orientate p.1 p.2 i) (0,x) (a,0) = SS.Y (lift2 a) x i := by
  refine Eq.trans ?_ ((orientate_dif x a).apply i).difZ
  exact difZ_congr_line (Eventually.of_forall fun _ => by simp)

lemma J_dif (hx : 0 < srad x) (a : KV 2) :
    HasDifZ (fun c => J c x) 0 a (Cal.Jac (SS.Y (lift2 a)) x) := by
  have h : Hol (fun c => J c x) ball := by
    intro g hg t
    have u := (hol_J hx).arc (hg.pair (Arc.const x)) (fun _ ht => ⟨t ht, center _ _⟩)
    exact u
  have b : (0:KV 2) ∈ ball := show Price 0 (0:KV 2) from Price.zero
  have g := (h.atZ (ball_wide.near b)).hasDifZ a
  refine g.congr_value ?_
  ext i j
  refine (g.linear (pick i j)).difZ.symm.trans ?_
  change difZ (fun c => J c x i j) 0 a = _
  simp only [raw_J]
  have d : HolAt (fun p : KV 2 × X4 => orientate p.1 p.2 i) (0,x) :=
    ((orientate_hol hx).apply i).atZ ((ball_wide.prod (af_wide hx _)).near ⟨b,center _ _⟩)
  refine Eq.trans ?_ ((d.difZ_comm (a,0) (0,Pi.single j 1)).trans ?_)
  · exact difZ_congr_line (Eventually.of_forall fun _ => by simp)
  rw [Cal.Jac, Matrix.of_apply, Cal.D_zoom]
  apply difZ_congr_line
  refine Eventually.of_forall fun t => ?_
  rw [show ((0:KV 2), x) + t • (0, Pi.single j 1) = (0,x + t • Pi.single j 1) by simp,
    pin_dif]

lemma orientate_price (a : KV 2) (h : ExactPrice (-s) (srad x)) {y : X4}
    (hy : y ∈ discAF 0 x) : Price (-s) (orientate a y - ktx (x 0) 0) := by
  rw [← ktx_ksp (orientate a y), ← ktx_sub, price_ktx, sub_zero, ← price_srad_iff,
    srad_orientate]
  refine ⟨?_, (cost_discAF h le_rfl hy).price⟩
  rw [disc0 h] at hy
  exact (show High _ _ from hy).price.apply 0

lemma price_J (ha : Price 0 a) (hx : 0 < srad x) : Price 0 (J a x) := by
  obtain ⟨s,r⟩ := Reed.rate hx.ne'
  have h := orientate_slice ha hx
  rw [disc0 r] at h
  have g := orientate_at ha hx
  apply price_matrix_iff.mpr
  intro i j
  have d := (h.sub (Hol.const (ktx (x 0) 0))).price_difZ_disc
    (fun y hy => orientate_price a r (by rwa [disc0 r])) mem_disc_self (Reed.price_basis j)
  rw [g.difZ_sub (HolAt.const _), difZ_const, sub_zero, add_zero, sub_self] at d
  rw [J, Cal.Jac, Matrix.of_apply, ← (Cal.niceV_zoom.mpr g).difZ_D]
  exact d.apply _

lemma jac_congr {f g : X4 → X4} (e : f =ᶠ[nhdsZ x] g) : Cal.Jac f x = Cal.Jac g x := by
  ext i j
  simp only [Cal.Jac, Matrix.of_apply, Cal.D_zoom]
  exact difZ_congr (e.mono fun _ h => congrFun h i) _

lemma jac_matrix (M : T4) (x : X4) : Cal.Jac (fun y => M *ᵥ y) x = M := by
  ext i j
  simp only [Cal.Jac, Matrix.of_apply, Cal.D_zoom]
  refine ((HasDifZ.id.linear (Matrix.mulVecLin M)).apply i).difZ.trans ?_
  change (M *ᵥ Pi.single j 1) i = _
  simp [Matrix.mulVec]

lemma jac_id (x : X4) : Cal.Jac id x = 1 := by
  rw [show id = (fun y => (1:T4) *ᵥ y) by ext; simp, jac_matrix]

lemma J_zero (x : X4) : J 0 x = 1 := by rw [J, orientate_zero, jac_id]

lemma orientate_chart (ha : Price 0 a) (hx : 0 < srad x) :
    EE.Spot.IsChartAt (orientate a) x := by
  have g := Cal.niceV_zoom.mpr (orientate_at ha hx)
  refine ⟨g,fun e => ?_⟩
  have f := Cal.Jac_comp (Cal.niceV_zoom.mpr (orientate_at ha.neg
    (by rwa [srad_orientate]))) g
  rw [show (fun y => orientate (-a) (orientate a y)) = id by funext y; exact orientate_neg a y,
    jac_id] at f
  have t := congrArg Matrix.det f
  rw [Matrix.det_one, Matrix.det_mul, e, mul_zero] at t
  exact one_ne_zero t

/-! ### Finite tipped metrics -/

variable {P : Pilot}

lemma okay (hp : P.Good) : SS.Okay P P.width := ⟨hp,le_rfl⟩

lemma orientate_mem (a : KV 2) (hx : x ∈ extAF w) : orientate a x ∈ extAF w := by
  simpa only [extAF, Set.mem_ofPred_eq, srad_orientate] using hx

lemma sigma_apply (P : Pilot) (a : KV 2) (x : X4) :
    sigma P a x = (J a x)ᵀ * P.g (orientate a x) * J a x := rfl

lemma sigma_zero (P : Pilot) : sigma P 0 = P.g := by
  funext x
  rw [sigma_apply, J_zero, orientate_zero, Matrix.transpose_one, one_mul, mul_one, id_eq]

lemma Muted.orientate_id (m : Muted x) (a : KV 2) :
    Set.EqOn (orientate a) id (discAF 0 x) :=
  fun y hy => by simp [orientate, m y hy, pinion_zero]

lemma Muted.rest (m : Muted x) (P : Pilot) (a : KV 2) :
    sigma P a x = P.g x := by
  rw [sigma_apply, m.orientate_id a (center _ _), J, jac_congr
    (mem_of_superset (discAF_mem _ _) (m.orientate_id a)), jac_id]
  simp

lemma sigma_symm (hp : P.Good) (hx : x ∈ extAF P.width) (a : KV 2) :
    (sigma P a x).IsSymm := by
  rw [Matrix.IsSymm, sigma_apply, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hp.symm _ (orientate_mem a hx), mul_assoc]

lemma transport {F : X4 → X4} {M : T4}
    (hp : P.Good) (hx : x ∈ extAF P.width) (ha : Price 0 a) (hb : Price 0 b)
    (hrad : srad (F x) = srad x) (hF : Hol F Set.univ) (jac : ∀ y, Cal.Jac F y = M)
    (cov : ∀ y ∈ extAF P.width, Mᵀ * P.g (F y) * M = P.g y)
    (rel : ∀ y, F (orientate a y) = orientate b (F y)) :
    Mᵀ * sigma P b (F x) * M = sigma P a x := by
  have h := srad_pos hp.width hx
  have e : J b (F x) * M = M * J a x := by
    have nice {y} : Cal.niceV F y := Cal.niceV_zoom.mpr hF.atZ_of_univ
    have u := Cal.Jac_comp nice (Cal.niceV_zoom.mpr (orientate_at ha h))
    have v := Cal.Jac_comp (x := x) (Cal.niceV_zoom.mpr (orientate_at hb (by rwa [hrad]))) nice
    rw [funext rel, v, jac, jac] at u
    exact u
  rw [sigma_apply, sigma_apply, ← rel, ← cov _ (orientate_mem a hx)]
  calc
    _ = (J b (F x) * M)ᵀ * P.g (F (orientate a x)) * (J b (F x) * M) := by
      simp only [Matrix.transpose_mul, mul_assoc]
    _ = _ := by rw [e]; simp only [Matrix.transpose_mul, mul_assoc]

lemma sigma_sta (hp : P.Good) (hx : x ∈ extAF P.width) (ha : Price 0 a) :
    StationaryAt (sigma P a) x := by
  intro t
  have h : Hol (shiftT t) Set.univ := by
    have q : Hol (fun y : X4 => (t,y)) Set.univ := (Hol.const t).pair Hol.id
    have e := hol_shiftT.comp_univ q
    exact e
  have u := transport hp hx ha ha (srad_shiftT t x) h (jac_shiftT t)
    (fun y hy => by simp [(hp.toric y hy).time t])
    (fun y => by
      rw [orientate, orientate, SS.yCut, SS.yCut, srad_shiftT]
      simp [shiftT])
  simpa using u

lemma sigma_even (hp : P.Good) (hx : x ∈ extAF P.width) (ha : Price 0 a) :
    EvenAt (sigma P a) x := by
  have u := transport hp hx ha ha (srad_parity x) hol_parity jac_parity
    (fun y hy => by
      rw [hp.even y hy, transpose_parityM, ← mul_assoc, ← mul_assoc, parityM_mul_self,
        one_mul, mul_assoc, parityM_mul_self, mul_one])
    (fun y => by
      rw [orientate, orientate, SS.yCut, SS.yCut, srad_parity]
      simp [parity, Matrix.mulVec_neg])
  rw [transpose_parityM] at u
  rw [EvenAt, ← u, ← mul_assoc, ← mul_assoc, parityM_mul_self, one_mul,
    mul_assoc, parityM_mul_self, mul_one]

lemma rot_orth (z : K) : (rotM z)ᵀ * rotM z = 1 := by
  rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]

lemma g_turn (hp : P.Good) (hx : x ∈ extAF P.width) (z : K) :
    (rotM z)ᵀ * P.g (rot z x) * rotM z = P.g x := by
  rw [(hp.toric x hx).axial, ← mul_assoc, ← mul_assoc, rot_orth, one_mul,
    mul_assoc, rot_orth, mul_one]

lemma sigma_turn (hp : P.Good) (hx : x ∈ extAF P.width) (ha : Price 0 a) (z : K) :
    SS.turnTen z (sigma P a) x = sigma P (rot2 (-z) a) x :=
  transport hp hx (price_rot2 _ ha) ha (srad_rot z x) (hol_rot_const z) (jac_rot z)
    (fun _ hy => g_turn hp hy z)
    (fun y => by rw [orientate_rot, rot2_cancel])

lemma sigma_pull (P : Pilot) (a : KV 2) : sigma P a = EE.Spot.pull (orientate a) P.g := by
  funext x
  rw [EE.Spot.pull, EE.Spot.jac_self]
  rfl

variable [EE.Theory] [SS.ToolsTheory] [Neck.FamilyTheory]

lemma sigma_metric (hp : P.Good) (ha : Price 0 a) (hx : x ∈ extAF P.width) :
    EE.Spot.IsMetricAt (sigma P a) x := by
  rw [sigma_pull]
  exact ((okay hp).facts.metric (orientate_mem a hx)).pull
    (orientate_chart ha (srad_pos hp.width hx))

lemma sigma_vacuum (hp : P.Good) (ha : Price 0 a) (hx : x ∈ extAF P.width) :
    EE.Spot.ricci (sigma P a) x = 0 := by
  rw [sigma_pull, (orientate_chart ha (srad_pos hp.width hx)).ricci_pull
    ((okay hp).facts.metric (orientate_mem a hx)), EE.Spot.pull, hp.ricci _ (orientate_mem a hx),
    EE.pull, mul_zero, zero_mul]

def tr : T4 →ₗ[K] T4 where
  toFun := Matrix.transpose
  map_add' := Matrix.transpose_add
  map_smul' := Matrix.transpose_smul

lemma sigma_lifts (hp : P.Good) :
    LiftsOn (Function.uncurry (sigma P)) (ball ×ˢ extAF P.width) := by
  have j := lifts_J.mono (Set.prod_mono (Set.Subset.rfl (s := ball))
    (fun _ h => srad_pos hp.width h))
  exact ((j.linear tr).matMul (hp.reg.lifts.comp (LiftsOn.restrict orientate_lifts _)
    (fun _ h => orientate_mem _ h.2))).matMul j

lemma sigma_wide (hp : P.Good) (hx : 0 < srad x) (m : ¬ Muted x) :
    Hol (Function.uncurry (sigma P)) (ball ×ˢ discAF 0 x) := by
  intro c h t
  obtain ⟨s,r⟩ := Reed.rate hx.ne'
  let y := fun u => orientate (c u).1 (c u).2
  have hy : Arc y := (orientate_hol hx).arc h t
  have g : Arc (fun u => P.g (y u)) := by
    have v : 6 ≤ srad (y 0) := by
      rw [srad_orientate]
      exact (show (6:K) ≤ 7 by norm_num).trans (sounds hx m (t zero_mem_delta).2).le
    have r₀ : ExactPrice (-s) (srad (y 0)) := by
      rw [srad_orientate]; exact cost_discAF r le_rfl (t zero_mem_delta).2
    refine (hp.far _ v).arc hy fun u hu => ?_
    rw [disc0 r₀]
    have z := (hy.sub (Arc.const (ktx (x 0) 0))).high_sub
      (fun u hu => orientate_price _ r (t hu).2) hu zero_mem_delta
    rw [sub_sub_sub_cancel_right] at z
    exact z
  have j := (hol_J hx).arc h t
  exact ((j.linear tr).bilinear g (LinearMap.mul K _)).bilinear j (LinearMap.mul K _)

lemma sigma_hol (hp : P.Good) (hx : x ∈ extAF P.width) :
    Hol (Function.uncurry (sigma P)) (ball ×ˢ discAF P.width x) := by
  have h := srad_pos hp.width hx
  have i := discAF_mono hp.width x
  by_cases m : Muted x
  · have u := (hp.reg.hol x hx).comp (U := ball ×ˢ discAF P.width x)
      Hol.id.snd (fun _ hy => hy.2)
    exact u.congr fun _ hy => ((m.forward h (i hy.2)).rest P _).symm
  exact (sigma_wide hp h m).mono fun _ hy => ⟨hy.1,i hy.2⟩

def bob (P : Pilot) (a : KV 2) : SS.Ten := sigma P a - P.g

lemma bob_wide (hp : P.Good) (hx : 0 < srad x) :
    Hol (Function.uncurry (bob P)) (ball ×ˢ discAF 0 x) := by
  by_cases m : Muted x
  · exact (Hol.const 0).congr fun _ hy =>
      (sub_eq_zero.mpr ((m.forward hx hy.2).rest P _)).symm
  have h : 6 ≤ srad x := le_trans (by norm_num) (seven hx m).le
  exact (sigma_wide hp hx m).sub ((hp.far x h).comp Hol.id.snd (fun _ hy => hy.2))

/-! ### Differentiating the tilt -/

lemma lie_eq (P : Pilot) (X : SS.Vec) (x : X4) :
    SS.L P X x = (Cal.Jac X x)ᵀ * P.g x +
      (∑ i, X x i • EE.Spot.dm P.g x i) + P.g x * Cal.Jac X x := by
  ext i j
  rw [SS.L, EE.Spot.lieCov, EE.lieCov, Matrix.of_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm (EE.Spot.dv X x j l), add_comm (X x l * _)]
  rfl

lemma Muted.y (m : Muted x) (a : X4) : SS.Y a x = 0 := by
  rw [SS.Y, m x (center _ _), zero_smul]

lemma Muted.sway_zero (m : Muted x) (hx : 0 < srad x) (P : Pilot) (a : KV 2) :
    sway P a x = 0 := by
  have j : SS.Y (lift2 a) =ᶠ[nhdsZ x] fun y => (0:T4) *ᵥ y :=
    mem_of_superset (discAF_mem x 0) fun y hy =>
      ((m.forward hx hy).y _).trans (Matrix.zero_mulVec y).symm
  rw [sway, lie_eq, jac_congr j, jac_matrix, m.y]
  simp

lemma valid (hx : 0 < srad x) (m : ¬ Muted x) (P : Pilot) : x ∈ extAF P.width :=
  Or.inl (le_trans (by norm_num) (seven hx m).le)

lemma dp (g : SS.Ten) (h : HolAt g x) (v : X4) :
    difZ g x v = ∑ i, v i • EE.Spot.dm g x i := by
  ext i j
  have u := Cal.niceM_zoom.mpr h
  refine (((h.hasDifZ v).linear (pick i j)).difZ.symm.trans ?_)
  change difZ (fun y => g y i j) x v = _
  rw [Cal.difZ_eq_sum_D (u i j), Matrix.sum_apply]
  rfl

lemma sigma_deriv (hp : P.Good) (hx : 0 < srad x) (a : KV 2) :
    HasDifZ (fun b => sigma P b x) 0 a (sway P a x) := by
  by_cases m : Muted x
  · rw [m.sway_zero hx]
    simp only [m.rest]
    exact HasDifZ.const _
  have h := hp.reg.holAt (valid hx m P)
  have g := (orientate_dif x a).comp (g := P.g) (by rwa [orientate_zero,id_eq])
  have j := J_dif hx a
  refine (((j.linear tr).bilinear g (LinearMap.mul K _)).bilinear j
    (LinearMap.mul K _)).congr_value ?_
  have t : tr 1 = 1 := Matrix.transpose_one
  simp only [LinearMap.mul_apply', J_zero, orientate_zero, id_eq, dp P.g h, t, one_mul, mul_one]
  exact (lie_eq _ _ _).symm

lemma bob_deriv (hp : P.Good) (hx : 0 < srad x) (a : KV 2) :
    difZ (fun b => bob P b x) 0 a = sway P a x :=
  ((sigma_deriv hp hx a).sub (HasDifZ.const _)).difZ.trans (sub_zero _)

lemma bob_zero (P : Pilot) (x : X4) : bob P 0 x = 0 := sub_eq_zero.mpr (congrFun (sigma_zero P) x)

/-! ### The spin asymptotic -/

def inc : KV 3 →ₗ[K] X4 where
  toFun := ktx 0
  map_add' u v := by simpa using ktx_add 0 0 u v
  map_smul' c u := by simpa using ktx_smul c 0 u

def duo : X4 →ₗ[K] T4 where
  toFun v := EE.sym dt v
  map_add' u v := by ext i j; simp only [EE.sym, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; ring
  map_smul' c u := by ext i j; simp [EE.sym]; ring

lemma duo_eq (u : X4) : duo u = Matrix.vecMulVec dt u + Matrix.vecMulVec u dt := rfl

def plume (P : Pilot) (x : X4) : KV 3 →ₗ[K] T4 :=
  (-2 * P.spin * (srad x)⁻¹ ^ 3) • (duo.comp (inc.comp (crossProduct.flip (ksp x))))

lemma plume_eq (P : Pilot) (x : X4) (u : KV 3) :
    plume P x u = (-2 * P.spin * (srad x)⁻¹ ^ 3) • duo (inc (u ⨯₃ ksp x)) := rfl

def pole : KV 3 := Pi.single 2 1

lemma axis_inc (u : KV 3) : axis (ktx 0 u) = inc (pole ⨯₃ u) := by
  rw [← cross_eq]
  change _ = ktx 0 _
  have e : cross3 pole u = ![-u 1,u 0,0] := by
    ext i; fin_cases i <;> simp [cross3, pole]
  rw [e]
  ext i; fin_cases i <;> rfl

lemma plume_spin (P : Pilot) (x : X4) :
    ((srad x)⁻¹ ^ 2 * P.spin) • spinTerm (sdir x) = plume P x pole := by
  simp only [spinTerm, axis_inc, ← duo_eq, sdir, map_smul, plume_eq]
  module

lemma tail_price (hp : P.Good) (r : ExactPrice (-s) (srad x)) (hs : 0 < s) :
    Price (3*s) (P.g x - schwarz P.mass x - plume P x pole) := by
  have m : x ∈ extAF P.width := Or.inl (le_trans (by norm_num) (huge r hs).le)
  have z : Price s (srad x)⁻¹ := by simpa using r.inv.price
  have h : High 0 (srad x)⁻¹ := ⟨s,hs,z⟩
  have d : ((srad x)⁻¹, sdir x) ∈ tailDom := by
    refine ⟨h,show High 0 (sdir x ⬝ᵥ sdir x - 1) from ?_⟩
    have a : krad (sdir x) = 1 := by
      rw [sdir, krad_smul, abs_of_nonneg (inv_nonneg.mpr (srad_nonneg _))]
      rw [krad_def]
      exact inv_mul_cancel₀ r.ne_zero
    rw [krad_eq_one.mp a, sub_self]
    exact High.zero
  obtain ⟨e,-,u,v⟩ := hp.tail
  simp only at v
  rw [v x m h, plume_spin, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
  simpa using (z.pow 3).smul (u _ d).2

lemma block_dt (Q : KMat 3 3) : (block Q)ᵀ *ᵥ dt = dt := by
  have h : dt = ktx 1 0 := by ext i; fin_cases i <;> rfl
  simp [block_transpose, block_vec, action, h]

lemma block_metric (h : Qᵀ * Q = 1) :
    (block Q)ᵀ * keta 4 * block Q = keta 4 := by
  have v (x : X4) :
      ((block Q)ᵀ * keta 4 * block Q) *ᵥ x = keta 4 *ᵥ x := by
    rw [← ktx_ksp x, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, block_transpose,
      block_vec, block_vec]
    simp only [action, keta_mulVec_ktx, ksp_ktx, ktx_zero, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  exact Matrix.ext_of_mulVec_single fun _ => v _

lemma block_dir (h : Qᵀ * Q = 1) (x : X4) :
    (block Q)ᵀ *ᵥ ktx 0 (sdir (action Q x)) = ktx 0 (sdir x) := by
  rw [block_transpose, block_vec, sdir, Reed.action_rad h]
  simp [action, sdir, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h]

lemma block_black (h : Qᵀ * Q = 1) (m : K) (x : X4) :
    (block Q)ᵀ * schwarz m (action Q x) * block Q = schwarz m x := by
  simp only [schwarz, schwarzFar, KerrK.square, Reed.action_rad h, Matrix.mul_add,
    Matrix.add_mul, block_metric h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, block_dt, block_dir h]

lemma block_plume (h : Qᵀ * Q = 1) (d : Q.det = 1) (P : Pilot) (x : X4) (u : KV 3) :
    (block Q)ᵀ * plume P (action Q x) u * block Q = plume P x (Qᵀ *ᵥ u) := by
  have e : (block Q)ᵀ *ᵥ inc (u ⨯₃ ksp (action Q x)) =
      inc ((Qᵀ *ᵥ u) ⨯₃ ksp x) := by
    rw [block_transpose, block_vec]
    change ktx 0 (Qᵀ *ᵥ (u ⨯₃ (Q *ᵥ ksp x))) = ktx 0 _
    rw [← orth_cross (by rw [Matrix.transpose_transpose, mul_eq_one_comm.mp h])
        (by rwa [Matrix.det_transpose]), Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  simp only [plume_eq, Reed.action_rad h, duo_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, e, block_dt]

lemma sigma_far (P : Pilot) (a : KV 2) (r : ExactPrice (-s) (srad x)) (hs : 0 < s) :
    sigma P a x = (block (pinion a))ᵀ * P.g (action (pinion a) x) * block (pinion a) := by
  have h : Set.EqOn (orientate a) (fun y => block (pinion a) *ᵥ y) (discAF 0 x) := by
    intro y hy
    dsimp only
    rw [orientate, cut_one (huge (cost_discAF r le_rfl hy) hs).le, one_smul, block_vec, action]
  rw [sigma_apply, h (center _ _)]
  dsimp only
  rw [block_vec, J,
    jac_congr (mem_of_superset (discAF_mem _ _) h), jac_matrix]

lemma price_tr {n : ℕ} {M : KMat n n} (h : Price q M) : Price q Mᵀ :=
  price_matrix_iff.mpr fun i j => h.entry j i

def speed (a : KV 2) := (pinion a)ᵀ *ᵥ pole

lemma sigma_tail (hp : P.Good) (r : ExactPrice (-s) (srad x)) (hs : 0 < s) (a : KV 2) :
    Price (3*s) (sigma P a x - schwarz P.mass x - plume P x (speed a)) := by
  have h := pinion_orth a
  have n := orth_price (block_orth h)
  have t := tail_price hp (x := action (pinion a) x)
    (by rwa [Reed.action_rad h]) hs
  rw [speed, sigma_far P a r hs, ← block_black h, ← block_plume h (pinion_det _),
    ← sub_mul, ← mul_sub, ← sub_mul, ← mul_sub]
  simpa using ((price_tr n).matMul t).matMul n

lemma dt_price : Price 0 dt := dt_eq.symm ▸ Reed.price_basis 0

lemma pole_price : Price 0 pole := by
  refine price_pi_iff.mpr fun i => ?_
  rw [pole, Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

lemma duo_price {v : X4} (h : Price q v) : Price q (duo v) := by
  refine price_matrix_iff.mpr fun i j => ?_
  have a := (dt_price.apply i).mul (h.apply j)
  have b := (h.apply i).mul (dt_price.apply j)
  rw [zero_add] at a
  rw [add_zero] at b
  exact a.add b

lemma plume_price (hp : P.Good) (r : ExactPrice (-s) (srad x))
    {u : KV 3} (h : Price q u) :
    Price (q + 2*s) (plume P x u) := by
  have v : Price (q + -s) (inc (u ⨯₃ ksp x)) := by
    rw [← cross_eq]
    exact price_ktx.mpr ⟨Price.zero,h.kcross3 (price_srad_iff.mp r.price)⟩
  have c := ((Price.ofNat 2).neg.mul hp.spin.price).mul (r.inv.price.pow 3)
  exact (c.smul (duo_price v)).mono (by push_cast; linarith)

lemma sigma_black (hp : P.Good) (r : ExactPrice (-s) (srad x)) (hs : 0 < s) (a : KV 2) :
    Price (2*s) (sigma P a x - schwarz P.mass x) := by
  have p : Price 0 (speed a) := by
    unfold speed
    simpa using (price_tr (pinion_price a)).mulVec pole_price
  have u := plume_price hp r p
  rw [zero_add] at u
  simpa using ((sigma_tail hp r hs a).mono (show 2*s ≤ _ by linarith)).add u

lemma g_price (hp : P.Good) (hx : x ∈ extAF P.width) : Price 0 (P.g x) := by
  obtain ⟨_,r⟩ := Reed.rate (srad_pos hp.width hx).ne'
  simpa using (okay hp).facts.g.val hx r

lemma bob_price (hp : P.Good) (r : ExactPrice (-s) (srad x)) (ha : Price 0 a) :
    Price (2*s) (bob P a x) := by
  change Price _ (sigma P a x - P.g x)
  rcases lt_or_ge 0 s with h|h
  · have u := (sigma_black hp r h a).sub (sigma_black hp r h 0)
    rwa [sigma_zero, sub_sub_sub_cancel_right] at u
  by_cases m : Muted x
  · rw [m.rest, sub_self]; exact Price.zero
  have hx := lt_of_le_of_ne (srad_nonneg x) r.ne_zero.symm
  have j := price_J ha hx
  have v := valid hx m P
  have p : Price 0 (sigma P a x) := by
    rw [sigma_apply]
    simpa using ((price_tr j).matMul (g_price hp (orientate_mem a v))).matMul j
  exact (p.sub (g_price hp v)).mono (by linarith)

/-- Transverse asymptotic induced by infinitesimal tilt. -/
def liftPole (a : KV 2) : KV 3 := pole ⨯₃ arm a

def timesPole : KMat 3 3 →ₗ[K] KV 3 where
  toFun m := mᵀ *ᵥ pole
  map_add' _ _ := by rw [Matrix.transpose_add, Matrix.add_mulVec]
  map_smul' _ _ := by rw [Matrix.transpose_smul, Matrix.smul_mulVec]; rfl

lemma speed_dif (a : KV 2) : HasDifZ speed 0 a (liftPole a) := by
  refine ((pinion_dif a).linear timesPole).congr_value ?_
  change (skew a)ᵀ *ᵥ pole = _
  rw [skew_trans, Matrix.neg_mulVec, skew_vec, liftPole, cross_anticomm]

lemma sway_tail (hp : P.Good) (r : ExactPrice (-s) (srad x)) (hs : 0 < s)
    (ha : Price q a) :
    Price (3*s + q) (sway P a x - plume P x (liftPole a)) := by
  have hx : x ∈ extAF P.width := Or.inl (le_trans (by norm_num) (huge r hs).le)
  have u : Hol (fun b => sigma P b x - schwarz P.mass x - plume P x (speed b)) ball :=
    (((sigma_hol hp hx).comp (Hol.id.pair (Hol.const x)) (fun _ hb => ⟨hb,center _ _⟩)).sub
      (Hol.const _)).sub ((pinion_hol.linear timesPole).linear (plume P x))
  have p := (u.mono (within Price.zero)).price_difZ_disc
    (fun b _ => sigma_tail hp r hs b) mem_disc_self ha
  rwa [sub_zero, (((sigma_deriv hp (srad_pos hp.width hx) a).sub
    (HasDifZ.const _)).sub ((speed_dif a).linear (plume P x))).difZ, sub_zero] at p

/-! ### Prices for the tangent approximation -/

lemma ball_sub {f : KV 2 → T4} {p : ℝ} (h : Hol f ball)
    (c : ∀ a ∈ ball, Price p (f a)) (ha : Price 0 a) (hb : Price 0 b)
    (t : Price q (a - b)) : Price (p + q) (f a - f b) := by
  refine h.price_sub_scaled c ha hb fun u hu => hb.add ?_
  simpa using (show High 0 u from hu).price.smul ((price_mon_iff.mpr (le_refl (-q))).smul t)

lemma ball_dif {f : KV 2 → T4} {p : ℝ} (h : Hol f ball)
    (c : ∀ a ∈ ball, Price p (f a)) (ha : Price q a) :
    Price (p + q) (difZ f 0 a) := by
  simpa using (h.mono (within Price.zero)).price_difZ_disc
    (fun b hb => c b (within Price.zero hb)) mem_disc_self ha

lemma tangent {f : KV 2 → T4} {p v : ℝ} (h : Hol f ball)
    (c : ∀ a ∈ ball, Price p (f a)) (hv : 0 ≤ v)
    (ha : Price v a) (hb : Price v b) (t : Price q (a - b)) :
    Price (p + q + v) (f a - f b - difZ f 0 (a - b)) := by
  rcases hv.eq_or_lt with rfl|hv
  · rw [add_zero]; exact (ball_sub h c ha hb t).sub (ball_dif h c t)
  have g := (h.mono (within Price.zero)).at_disc mem_disc_self
  let L := g.difZLinear
  let A (u : K) (z : KV 2) := u • mon (-v) • z
  have n := price_mon_iff.mpr (le_refl (-v))
  have d {u} {z : KV 2} (hu : u ∈ delta) (hz : Price v z) : Price 0 (A u z) := by
    unfold A; simpa using (show High 0 u from hu).price.smul (n.smul hz)
  have r {z} (hz : Price v z) : Arc (fun u => f (A u z)) :=
    h.arc (Arc.id.smul (Arc.const _)) fun _ hu => d hu hz
  have j (z : KV 2) : HasDifZ (fun u => f (A u z)) 0 1 (L (mon (-v) • z)) := by
    refine ((HasDifZ.id.smul (HasDifZ.const _)).comp
      (by rwa [zero_smul])).congr_value ?_
    rw [zero_smul, one_smul, zero_smul, add_zero]
    rfl
  have e (u) (hu : u ∈ delta) : Price (p + (-v + q)) (f (A u a) - f (A u b)) := by
    refine ball_sub h c (d hu ha) (d hu hb) ?_
    unfold A
    rw [← smul_sub, ← smul_sub]
    simpa using (show High 0 u from hu).price.smul (n.smul t)
  have z := ((r ha).sub (r hb)).price_sub_sum_range e hv (price_mon_iff.mpr (le_refl v)) 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, coeffZ_zero, coeffZ_one,
    ((j a).sub (j b)).difZ, pow_one, ← map_sub, ← map_smul,
    ← smul_sub, smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul] at z
  simp only [A, zero_mul, zero_smul, sub_self, smul_zero, zero_add, smul_smul, ← mon_add, add_neg_cancel,
    mon_zero, one_smul] at z
  exact z.mono (by push_cast; linarith)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Rig
