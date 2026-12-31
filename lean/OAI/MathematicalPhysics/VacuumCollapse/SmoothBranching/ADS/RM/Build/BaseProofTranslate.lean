module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build.BaseProofRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTranslateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPath

/-!
# Translations

We realize the matrices on scalar L² and use polynomial restrictions
to see that they preserve exact degree. Differentiating the matrix
identities can always be done with finite sums, as the two translation
families and their generators act on finite common blocks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build

set_option autoImplicit false

public section
noncomputable section

section
open scoped Extensions.Matrix
open Micro S3 PeterAPI MeasureTheory
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {I J K : Type}

section
attribute [local instance] buildBase

/-! ## Realization on one scalar component -/

structure Realize (i : I) (u : SField I) (f : S3 → ℂ) : Prop where
  lp : MemLp f 2 area3
  eq : ∀ l, u (l,i) = spaceWaves.cf₀ f l

namespace Realize
variable {i : I} {u v : SField I} {f g : S3 → ℂ}

theorem match_at (h : Realize i u f) (k : Realize i v g) (e : f = g) (l) :
    u (l,i) = v (l,i) := by rw [h.eq, k.eq, e]

theorem neg (h : Realize i u f) : Realize i (-u) (-f) :=
  ⟨h.lp.neg, fun _ => by rw [map_neg, Pi.neg_apply, Pi.neg_apply, h.eq]⟩

theorem scale (h : Realize i u f) (c : ℂ) : Realize i (c • u) (c • f) :=
  ⟨h.lp.const_smul _, fun _ => by rw [map_smul, Pi.smul_apply, Pi.smul_apply, h.eq]⟩

theorem sum [Fintype J] {v : J → SField I} {g : J → S3 → ℂ}
    (h : ∀ j, Realize i (v j) (g j)) :
    Realize i (∑ j, v j) (∑ j, g j) :=
  ⟨memLp_finsetSum' _ (fun j _ => (h j).lp), fun _ => by
    simp only [map_sum, Finset.sum_apply, (h _).eq]⟩

theorem from_coeff [Fintype I] {f : S3 → Arr I} (hf : MemLp f 2 area3) (i) :
    Realize i (scoeff f) (fun x => f x i) :=
  ⟨hf.eval _, fun _ => Modes.cf_def ..⟩

variable [PeterAPI]

theorem row (h : Realize i u f) (T : SOp I I) (l : Freq)
    (hg : MemLp g 2 area3)
    (hr : ∀ p, T.get (l,i) p = conj (spaceWaves.cf₀ g p.1) * unit p.2 i) :
    T u (l,i) = ∫ x, conj (g x) * f x ∂area3 := by
  have he := tensor_parseval spaceWaves (-T) (l,i) hg (fun p => by
    rw [MatOp.neg_get, hr, neg_mul]) h.lp 1 (u := u) (fun _ => by rw [mul_one]; exact h.eq _)
  rw [MatOp.neg_ap, Pi.neg_apply, mul_one, neg_inj] at he
  exact he

theorem deriv (h : Realize i u f) (hf : Cm S3 1 f) (a) :
    Realize i (sframeOp a u) (Qderiv a f) := by
  refine ⟨space_lp (cont_der S3.isDFrame hf a), fun l => ?_⟩
  rw [s_ibp hf, ← mul_one (-_)]
  exact tensor_parseval spaceWaves _ _ (psi_der_lp ..) (s_get_row _ _) h.lp 1
    (fun _ => by rw [mul_one]; exact h.eq _)

theorem test (l) (i j : I) :
    Realize i (unit (l,j)) (unit j i • psi l) := by
  classical
  refine ⟨(space_lp (psi_cm l).continuous).const_smul _, fun m => ?_⟩
  rw [map_smul, show spaceWaves.cf₀ (psi l) = unit l from spaceWaves.cf₀_mode _]
  simp [unit_apply, ← ite_and, and_comm]

end Realize

structure Pull (a b : S3 → S3) (T : SOp I I) : Prop where
  inv : ∀ x, b (a x) = x
  mp : MeasurePreserving a area3 area3
  mp' : MeasurePreserving b area3 area3
  get : ∀ q p, T.get q p = spaceWaves.cf₀ (psi p.1 ∘ a) q.1 * unit p.2 q.2

variable [PeterAPI]

theorem real_ext {T S : SOp I I}
    (h : ∀ (i : I) (u) (f), Realize i u f → Cm S3 1 f → FinSupp u →
      ∀ l, T u (l,i) = S u (l,i)) : T = S := by
  apply MatOp.ext_col; rintro ⟨m,j⟩; rw [← MatOp.ap_unit, ← MatOp.ap_unit]
  funext ⟨l,i⟩
  exact h _ _ _ (Realize.test m i j)
    ((show Cm S3 1 (fun _ => unit j i) from cm_const).smul (psi_one m)) (.unit _) l

theorem scf_lp {f} (hf : MemLp f 2 area3) (l) :
    spaceWaves.cf₀ f l = ∫ x, conj (psi l x) * f x ∂area3 :=
  spaceWaves.cf₀_apply (hf.integrable (by norm_num)) l

namespace Pull
variable {a b : S3 → S3} {T : SOp I I} (h : Pull a b T)
include h

theorem adj {f} (hf : MemLp f 2 area3) (l) :
    spaceWaves.cf₀ (f ∘ a) l = ∫ x, conj (psi l (b x)) * f x ∂area3 := by
  rw [scf_lp (hf.comp_measurePreserving h.mp)]
  have hg := ((space_lp (psi_cm l).continuous (p := 2)).comp_measurePreserving h.mp')
  symm
  exact (integral_mp h.mp (hg.aestronglyMeasurable.star.mul hf.aestronglyMeasurable)).symm.trans (by
    simp [h.inv])

theorem row (q p) :
    T.get q p = conj (spaceWaves.cf₀ (psi q.1 ∘ b) p.1) * unit p.2 q.2 := by
  rw [h.get, h.adj (space_lp (psi_cm _).continuous),
    scf_lp ((space_lp (psi_cm _).continuous).comp_measurePreserving h.mp'),
    ← integral_conj]
  simp only [map_mul, starRingEnd_self_apply, Function.comp_apply, mul_comm]

theorem dag {S} (g : Pull b a S) : T† = S := by
  apply MatOp.ext; intro p q
  rw [MatOp.dag_get, h.row, g.get, map_mul, starRingEnd_self_apply, conj_unit, unit_comm]

theorem act {i u f} (hf : Realize i u f) : Realize i (T u) (f ∘ a) := by
  refine ⟨hf.lp.comp_measurePreserving h.mp, fun l => ?_⟩
  rw [h.adj hf.lp]
  exact hf.row T l ((space_lp (psi_cm _).continuous).comp_measurePreserving h.mp')
    (h.row _)

theorem coeff [Fintype I] {f : S3 → Arr I} (hf : MemLp f 2 area3) :
    T (scoeff f) = scoeff (f ∘ a) := by
  funext ⟨l,i⟩; rw [scoeff, Modes.cf_def]
  exact (h.act (.from_coeff hf i)).eq l

theorem bar : sbarMat T = T := by
  have hl (l) := (space_lp (psi_cm l).continuous (p := 2)).comp_measurePreserving h.mp
  apply MatOp.ext; intro q p
  rw [sbarMat, Signed.bars_get, h.get, h.get, map_mul, conj_unit, ← mul_assoc,
    scf_lp (hl _), scf_lp (hl _)]
  simp only [sbarSigned]
  rw [← integral_conj, ← integral_const_mul]
  congr 1
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro x
  simp only [Function.comp_apply, map_mul, starRingEnd_self_apply]
  rw [conj_psi, conj_psi, sbarIdx_sbarIdx, sbarSign_sbarIdx]
  linear_combination (sbarSign q.1 * psi (sbarIdx q.1) x * psi p.1 (a x)) * sbarSign_mul_self p.1

theorem deg_eq
    (ha : ∀ l, SPoly (deg l) (psi l ∘ a))
    (hb : ∀ l, SPoly (deg l) (psi l ∘ b))
    {q p} (hne : T.get q p ≠ 0) : deg q.1 = deg p.1 := by
  apply le_antisymm
  · exact le_of_not_gt fun hh => hne (by rw [h.get, (Low.of_poly (ha _)).off _ hh, zero_mul])
  · exact le_of_not_gt fun hh => hne (by
      rw [h.row, (Low.of_poly (hb _)).off _ hh, map_zero, zero_mul])

theorem block (ha : ∀ l, SPoly (deg l) (psi l ∘ a)) (hb : ∀ l, SPoly (deg l) (psi l ∘ b)) :
    Block sShell T :=
  fun q p he => Prod.ext (h.deg_eq ha hb he) (show q.2 = p.2 by
    by_contra hn
    exact he (by simp [h.get,hn]))

theorem unitary (hb : Block sShell T) {S : SOp I I} (g : Pull b a S) : T† ⊚ T = 1 := by
  have hr := hb.dag.rowFin finite_sShell
  rw [h.dag g] at *
  apply real_ext; intro i u f hf _ _ l
  rw [MatOp.one_ap, hr.mul_ap]
  exact (g.act (h.act hf)).match_at hf (funext fun x => by simp [g.inv]) l

theorem mbd (hb : Block sShell T) {S : SOp I I} (g : Pull b a S)
    {w} (hw : SRadial w) : MBd w w T 1 := by
  apply MBd.of_test
  intro x hf hx
  have hy := (hb.colFin finite_sShell).ap hf
  rw [(hy.fits w).ball_iff]
  refine le_trans (le_of_sq_le_sq ?_ (wnorm_nonneg _ _)) hx.wnorm_le
  apply le_of_eq; apply Complex.ofReal_injective
  rw [← (hy.fits _).wpair_self, ← (hf.fits _).wpair_self, wpair_eq, wpair_eq,
    ← hb.commute_weight (hw.mul hw), MatOp.pair_finSupp' hy,
    ← (hb.dag.rowFin finite_sShell).mul_ap, h.unitary hb g, MatOp.one_ap]

variable [Fintype I]

theorem rep {u f} (hf : SRep u f) : SRep (T u) (f ∘ a) := by
  rw [← hf.coeff_eq]
  exact ⟨hf.memLp.comp_measurePreserving h.mp, (h.coeff hf.memLp).symm⟩

theorem fn (ha : Continuous a) {u} (hu : Fits (spat 2) u) :
    stoFn (T u) = stoFn u ∘ a := by
  have hu₀ : Fits 1 u := by simpa using hu.wmono (spat.mono (by norm_num : (0:ℝ) ≤ 2))
  rw [← (h.rep (.to_fn hu₀)).coeff_eq]
  exact stoFn_scoeff ((continuous_stoFn hu).comp ha)

theorem matrix [Fintype J] (hc : T.ColFin) {S} (g : Pull a b S)
    {F : S3 → Matrix J I ℂ} (hf : MemLp F ⊤ area3) :
    S ⊚ smatrixOp F = smatrixOp (F ∘ a) ⊚ T :=
  spaceWaves.mop_transport F a hc
    (fun p => (spaceWaves.memLp_wave p).comp_measurePreserving h.mp)
    (fun p => h.coeff (spaceWaves.memLp_wave p))
    (fun p => g.coeff (spaceWaves.mul_wave (hf.mono_exponent le_top) p))

theorem scalar (hc : T.ColFin) {f : S3 → ℂ} (hf : MemLp f ⊤ area3) :
    T ⊚ sscalarOp f = sscalarOp (f ∘ a) ⊚ T :=
  h.matrix hc h (Modes.scalar_mem hf)

end Pull

/-! ## Left and right pullbacks -/

omit [PeterAPI] in
theorem poly_linear {f n} (hf : SPoly n f) (p : S3 → S3) (L : V 4 →ₗ[ℝ] V 4)
    (h : ∀ x, (p x).1 = L x.1) : SPoly n (fun x => f (p x)) := by
  induction hf with
  | const => exact .const _
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g
  | mono _ g h => exact h.mono g
  | coord i =>
    have he (x) : ((p x).1 i : ℂ) =
        ∑ j, (x.1 j : ℂ) * (L (Pi.single j 1) i : ℂ) := by
      have ex : x.1 = ∑ j, x.1 j • Pi.single j 1 := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h, ex]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul]
    rw [funext he]
    exact SPoly.sum _ fun j _ => (SPoly.coord j).mul_const _

omit [PeterAPI] in
theorem poly_left {f n} (hf : SPoly n f) (x : S3) :
    SPoly n (fun y => f (x * y)) :=
  poly_linear hf _ (leftQ x.1) (fun _ => rfl)

omit [PeterAPI] in
theorem poly_right {f n} (hf : SPoly n f) (x : S3) :
    SPoly n (fun y => f (y * x)) :=
  poly_linear hf _ (rightQ x.1) (fun _ => rfl)

omit [PeterAPI] in
theorem left (x : S3) : Pull (x * ·) (x⁻¹ * ·) (leftShift (I := I) x) :=
  ⟨inv_mul_cancel_left _, area_mp_mul_left _, area_mp_mul_left _, leftShift_get x⟩

omit [PeterAPI] in
theorem right (x : S3) : Pull (· * x) (· * x⁻¹) (rightShift (I := I) x) :=
  ⟨fun _ => mul_inv_cancel_right .., area_mp_mul_right _, area_mp_mul_right _, rightShift_get x⟩

theorem mirror_pull : Pull mirror mirror (smirrorOp (I := I)) where
  inv := mirror_mirror
  mp := area_mp_mirror
  mp' := area_mp_mirror
  get q p := by
    classical
    rw [show psi p.1 ∘ mirror = smirrorSign p.1 • psi (smirrorIdx p.1) from
          funext fun _ => psi_mirror .., map_smul,
      show spaceWaves.cf₀ (psi _) = unit _ from spaceWaves.cf₀_mode (smirrorIdx p.1),
      Pi.smul_apply, smul_eq_mul, smirror_signed, Signed.op_get]
    simp only [smirrorSigned]
    by_cases e : q.1 = smirrorIdx p.1
    · simp [e, unit_apply, Prod.ext_iff]
    · have e' : smirrorIdx q.1 ≠ p.1 := fun h => e (by rw [← h]; simp)
      simp [e, unit_apply, Prod.ext_iff, e']

omit [PeterAPI] in
theorem mirror_block : Block sShell (smirrorOp (I := I)) := by
  intro p q h
  rw [smirror_signed, Signed.op_get, mul_ne_zero_iff] at h
  have : smirrorSigned.idx p = q := by by_contra e; exact h.2 (by simp [e])
  rw [← this]; rfl

theorem Pull.opposite {a b} {T : SOp I I} (h : Pull a b T) (he : ∀ x, a x = -x) :
    T = soppositeOp := by
  classical
  apply MatOp.ext; intro q p
  have hf : psi p.1 ∘ a = ((-1 : ℂ)^deg p.1) • psi p.1 :=
    funext fun x => (congrArg _ (he x)).trans (psi_neg _ _)
  rw [h.get, hf, map_smul,
    show spaceWaves.cf₀ (psi p.1) = unit _ from spaceWaves.cf₀_mode _,
    Pi.smul_apply, smul_eq_mul, soppositeOp, MatOp.diag_get]
  by_cases e : q.1 = p.1 <;> simp [e, unit_apply, Prod.ext_iff]

omit [PeterAPI] in
theorem pull_mmul {a b} {T : SOp I I} {S : SOp J J} {W : SOp Unit Unit}
    (h : Pull a b T) (g : Pull a b S) (k : Pull a b W) (hw : Block sShell W)
    (F : Freq → Matrix J I ℂ) (hf : ∀ l m, deg l = deg m → F l = F m) :
    S ⊚ MatOp.mmul F = MatOp.mmul F ⊚ T := by
  apply tensor_mmul (fun l m => spaceWaves.cf₀ (psi m ∘ a) l) g.get h.get F
  intro l m hne
  have hw' : W.get (l,()) (m,()) ≠ 0 := by rw [k.get]; simpa using hne
  exact hf l m (Prod.ext_iff.mp (hw hw')).1

omit [PeterAPI] in
theorem left_inv (x : S3) : Pull (x⁻¹ * ·) (x * ·) (leftShift (I := I) x⁻¹) := by
  simpa only [inv_inv] using left (I := I) x⁻¹

theorem left_block (x) : Block sShell (leftShift (I := I) x) :=
  (left x).block (fun l => poly_left (poly_psi l) x) (fun l => poly_left (poly_psi l) _)

theorem left_row (x) : (leftShift (I := I) x).RowFin :=
  (left_block x).rowFin finite_sShell

theorem left_bd {w} (hw : SRadial (I := I) w) (x) : MBd w w (leftShift x) 1 :=
  (left x).mbd (left_block x) (left_inv x) hw

omit [PeterAPI] in
theorem right_inv (x : S3) : Pull (· * x⁻¹) (· * x) (rightShift (I := I) x⁻¹) := by
  simpa only [inv_inv] using right (I := I) x⁻¹

theorem right_block (x) : Block sShell (rightShift (I := I) x) :=
  (right x).block (fun l => poly_right (poly_psi l) x) (fun l => poly_right (poly_psi l) _)

theorem right_row (x) : (rightShift (I := I) x).RowFin :=
  (right_block x).rowFin finite_sShell

theorem right_bd {w} (hw : SRadial (I := I) w) (x) : MBd w w (rightShift x) 1 :=
  (right x).mbd (right_block x) (right_inv x) hw

omit [PeterAPI] in
private theorem neg_mul₃ (x y : S3) : -x * y = -(x*y) :=
  Subtype.ext (neg_mulQ ..)

omit [PeterAPI] in
private theorem mul_neg₃ (x y : S3) : x * -y = -(x*y) :=
  Subtype.ext (mulQ_neg ..)

theorem shifts : Translate.ShiftLemmas where
  leftShift_support x _ _ h := left_block x h
  rowFin_leftShift := left_row
  colFin_leftShift x := (left_block x).colFin finite_sShell
  dag_leftShift x := (left x).dag (left_inv x)
  sbarMat_leftShift x := (left x).bar
  leftShift_one := by
    intro I
    apply real_ext; intro i u f h _ _ l
    rw [MatOp.one_ap]
    exact ((left 1).act h).match_at h (by ext; simp) l
  leftShift_neg_one := (left (-1)).opposite (by intro; dsimp; rw [neg_mul₃, one_mul])
  leftShift_mul x y := by
    apply real_ext; intro i u f h _ _ l
    rw [(left_row y).mul_ap]
    exact ((left _).act h).match_at ((left y).act ((left x).act h)) (by ext; simp [mul_assoc]) l
  mbd_leftShift := left_bd
  mbd_leftShift_spat s := left_bd (radial_spat s)
  mbd_leftShift_one := left_bd ShellWt.one
  leftShift_mmul x := pull_mmul (left x) (left x) (left x) (left_block x)
  smirrorOp_leftShift x := by
    apply real_ext; intro i u f h _ _ l
    rw [(mirror_block.rowFin finite_sShell).mul_ap, (right_row _).mul_ap]
    exact (mirror_pull.act ((left x).act h)).match_at
      ((right _).act (mirror_pull.act h)) (by ext; simp [mirror]; rw [mul_neg₃]) l
  rightShift_support x _ _ h := right_block x h
  rowFin_rightShift := right_row
  colFin_rightShift x := (right_block x).colFin finite_sShell
  dag_rightShift x := (right x).dag (right_inv x)
  sbarMat_rightShift x := (right x).bar
  rightShift_one := by
    intro I
    apply real_ext; intro i u f h _ _ l
    rw [MatOp.one_ap]
    exact ((right 1).act h).match_at h (by ext; simp) l
  rightShift_neg_one := (right (-1)).opposite (by intro; dsimp; rw [mul_neg₃, mul_one])
  rightShift_mul y x := by
    apply real_ext; intro i u f h _ _ l
    rw [(right_row y).mul_ap]
    exact ((right _).act h).match_at ((right y).act ((right x).act h)) (by ext; simp [mul_assoc]) l
  mbd_rightShift := right_bd
  mbd_rightShift_spat s := right_bd (radial_spat s)
  mbd_rightShift_one := right_bd ShellWt.one
  rightShift_mmul x := pull_mmul (right x) (right x) (right x) (right_block x)
  smirrorOp_rightShift x := by
    apply real_ext; intro i u f h _ _ l
    rw [(mirror_block.rowFin finite_sShell).mul_ap, (left_row _).mul_ap]
    exact (mirror_pull.act ((right x).act h)).match_at
      ((left _).act (mirror_pull.act h)) (by ext; simp [mirror]; rw [neg_mul₃]) l
  leftShift_rightShift x y := by
    apply real_ext; intro i u f h _ _ l
    rw [(left_row x).mul_ap, (right_row y).mul_ap]
    exact ((left x).act ((right y).act h)).match_at
      ((right y).act ((left x).act h)) (by ext; simp [mul_assoc]) l

attribute [local instance] shifts

/-! ## Flip left to right via mirror -/

def flip : SOp I J →ₗ[ℂ] SOp I J where
  toFun T := smirrorOp ⊚ T ⊚ smirrorOp
  map_add' _ _ := by rw [MatOp.add_mul, MatOp.mul_add]
  map_smul' _ _ := by rw [MatOp.smul_mul, MatOp.mul_smul]; rfl

omit [PeterAPI] in
theorem flip_def (T : SOp I J) : flip T = smirrorOp ⊚ T ⊚ smirrorOp := by rfl

-- We retain PeterAPI here to use the standard RowFin instances.

theorem mir_row : (smirrorOp (I := I)).RowFin := mirror_block.rowFin finite_sShell

theorem flip_of {T S : SOp I J} (e : smirrorOp ⊚ T = S ⊚ smirrorOp) : flip T = S := by
  have hc : (smirrorOp (I := I)).ColFin := mirror_block.colFin finite_sShell
  rw [flip_def, ← mir_row.mul_assoc, e, hc.mul_assoc, smirrorOp_mul_self, MatOp.mul_one]

theorem flip_mul {T : SOp J K} {S : SOp I J} (h : T.RowFin ∨ S.ColFin) :
    flip (T ⊚ S) = flip T ⊚ flip S := by
  have hc : (smirrorOp (I := I)).ColFin := mirror_block.colFin finite_sShell
  rw [flip_def, flip_def, flip_def, mir_row.mul_assoc, hc.mul_assoc]
  rcases h with h | h
  · rw [h.mul_assoc, ← mir_row.mul_assoc smirrorOp, smirrorOp_mul_self, MatOp.one_mul]
  · have hh := ((mirror_block.colFin finite_sShell).mul (h.mul hc))
    rw [hh.mul_assoc, ← mir_row.mul_assoc smirrorOp, smirrorOp_mul_self, MatOp.one_mul]

omit [PeterAPI] in
theorem flip_D (i) : flip (sframeOp (I := I) i) = -rightGen i := by
  rw [rightGen_def, flip_def, neg_neg]

theorem flip_l (x) : flip (leftShift (I := I) x) = rightShift x⁻¹ :=
  flip_of (smirrorOp_leftShift x)
theorem flip_r (x) : flip (rightShift (I := I) x) = leftShift x⁻¹ :=
  flip_of (smirrorOp_rightShift x)

omit [PeterAPI] in
theorem Block.neg {b : I → J} {T : MatOp I I} (h : Block b T) : Block b (-T) :=
  fun _ _ hn => h (fun e => hn (by rw [MatOp.neg_get, e, neg_zero]))

theorem rightPack : Pack (I := Freq × I) sShell spat rightGen where
  fin := finite_sShell
  rad := radial_spat
  block i := by
    rw [rightGen_def]
    exact (mirror_block.mul ((spatial.block i).mul mirror_block)).neg
  skew i := by
    rw [rightGen_def, MatOp.dag_neg, MatOp.dag_mul, MatOp.dag_mul,
      dag_sframeOp, dag_smirrorOp, mir_row.mul_assoc, MatOp.neg_mul, MatOp.mul_neg]
  lap := by
    have h := congrArg flip (sframeOp_lap (I := I))
    rw [map_sub, map_sum, flip_def 1, MatOp.one_mul, smirrorOp_mul_self] at h
    simp only [flip_mul (.inl (rowFin_sframeOp _)), flip_D, MatOp.neg_mul, MatOp.mul_neg,
      neg_neg] at h
    exact h.trans (flip_of (mirror_block.commute_diag (fun p => (spat 2 p : ℂ))
      (fun _ _ e => congrArg Complex.ofReal (radial_spat 2 e))))

/-! ## Physical formula for right generators -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def rd (i : Fin 3) (f : S3 → E) (x : S3) :=
  ∑ j, rotate x j i • Qderiv j f x

omit [PeterAPI]
theorem rd_mirror {f : S3 → E} (hf : Cm S3 1 f) (i) :
    -(Qderiv i (f ∘ mirror) ∘ mirror) = rd i f := by
  funext x
  have he : rotate (mirror x)⁻¹ = rotate x := by rw [rotate_inv, rotate_mirror]; simp
  rw [Pi.neg_apply, Function.comp_apply, Function.comp_def, Qderiv_mirror (hf _),
    he, mirror_mirror]
  simp [rd, Finset.sum_neg_distrib]

theorem rd_cont {f : S3 → E} (hf : Cm S3 1 f) (i) : Continuous (rd i f) := by
  rw [← rd_mirror hf]
  exact ((cont_der S3.isDFrame (hf.comp cd_mirror) i).comp
    ((cd_mirror (k := 1)).continuous)).neg

theorem rd_inv (f : S3 → E) (i x) :
    ∑ j, rotate x i j • rd j f x = Qderiv i f x := by
  classical
  simp only [rd, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have he (k) : ∑ j, rotate x i j * rotate x k j = if i = k then 1 else 0 :=
    congrArg (fun A => A i k) (rotate_mul_transpose x) |>.trans (Matrix.one_apply ..)
  simp [he]

end

theorem right_ap (i) (u : SField I) :
    rightGen i u = -smirrorOp (sframeOp i (smirrorOp u)) := by
  rw [rightGen_def, MatOp.neg_ap, mir_row.mul_ap, (rowFin_sframeOp i).mul_ap]

namespace Realize
variable {i : I} {u} {f : S3 → ℂ}

theorem right (h : Realize i u f) (hf : Cm S3 1 f) (a) :
    Realize i (rightGen a u) (rd a f) := by
  rw [right_ap, ← rd_mirror hf]
  exact (mirror_pull.act ((mirror_pull.act h).deriv (hf.comp cd_mirror) a)).neg

theorem mul (h : Realize i u f) {g : S3 → ℂ} (hg : Continuous g) :
    Realize i (sscalarOp g u) (fun x => g x * f x) := by
  have hlp : MemLp (fun x => g x * f x) 2 area3 :=
    (space_lp hg (p := ⊤)).fun_mul h.lp
  refine ⟨hlp, fun l => ?_⟩
  let v := fun x => conj (g x) * psi l x
  have hv : MemLp v 2 area3 := space_lp (hg.star.mul (psi_cm l).continuous)
  rw [scf_lp hlp, h.row _ _ hv]
  · exact integral_congr_ae (.of_forall fun _ => by simp [v, mul_assoc, mul_left_comm])
  · intro p
    rw [← MatOp.dag_dag (sscalarOp _), MatOp.dag_get, dag_sscalarOp,
      ← MatOp.col_apply, sscalarOp, Modes.sop_col, Modes.cf_def]
    have he : (fun x => (conj (g x) • spaceWaves.wave (l,i) x) p.2) =
        unit i p.2 • v := by
      funext x
      simp [Modes.wave, spaceWaves, v, mul_comm, mul_assoc]
    rw [he, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, conj_unit, unit_comm, mul_comm]

end Realize

omit [PeterAPI] in
theorem rotate_cont (a b) : Continuous (fun x => (rotate x a b : ℂ)) :=
  Complex.continuous_ofReal.comp ((cm_rotate (k := 1)).continuous.matrix_elem a b)

theorem right_eq (i) :
    rightGen (I := I) i =
      ∑ j, sscalarOp (fun x => rotate x j i) ⊚ sframeOp j := by
  apply real_ext; intro k u f h hf hu l
  simp only [MatOp.sum_ap, MatOp.mul_ap_finSupp hu]
  refine (h.right hf i).match_at
    (.sum (fun j => (h.deriv hf j).mul (rotate_cont j i))) ?_ l
  ext x; simp [rd, Complex.real_smul]

theorem left_eq (i) :
    sframeOp (I := I) i =
      ∑ j, sscalarOp (fun x => rotate x i j) ⊚ rightGen j := by
  apply real_ext; intro k u f h hf hu l
  simp only [MatOp.sum_ap, MatOp.mul_ap_finSupp hu]
  refine (h.deriv hf i).match_at
    (.sum (fun j => (h.right hf j).mul (rotate_cont i j))) ?_ l
  funext x; rw [← rd_inv]; simp [Complex.real_smul]

section

private theorem flip_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (op : (S3 → E) → SOp I J) (hn : ∀ g, op (-g) = -op g)
    (mirror_op : ∀ {g}, Integrable g area3 →
      smirrorOp ⊚ op g = op (g ∘ mirror) ⊚ smirrorOp)
    (comm : ∀ {g}, Cm S3 1 g → ∀ i,
      sframeOp i ⊚ op g - op g ⊚ sframeOp i = op (Qderiv i g))
    {f} (hf : Cm S3 1 f) (i) :
    rightGen i ⊚ op f - op f ⊚ rightGen i = op (rd i f) := by
  have hm := hf.comp cd_mirror
  have eq {g} (h : Continuous g) : flip (op g) = op (g ∘ mirror) :=
    flip_of (mirror_op (memLp_one_iff_integrable.mp (space_lp h)))
  have h := congrArg flip (comm hm i)
  rw [map_sub, flip_mul (.inl (rowFin_sframeOp i)), flip_mul (.inr (colFin_sframeOp i)),
    flip_D, flip_D, eq hm.continuous, eq (cont_der S3.isDFrame hm i),
    MatOp.neg_mul, MatOp.mul_neg,
    show (f ∘ mirror) ∘ mirror = f from funext fun _ => congrArg f (mirror_mirror _)] at h
  rw [← rd_mirror hf, hn, ← h]; abel

theorem shift_physical : Translate.Physical where
  left_shift h x := (left x).rep h
  stoFn_leftShift hu x y := congrFun ((left x).fn
    (cd_const_mul x (k := 1)).continuous hu) y
  leftShift_scoeff hf x := (left x).coeff hf
  leftShift_smatrixOp hf x := (left x).matrix (colFin_leftShift x) (left x) hf
  leftShift_sscalarOp hf x := (left x).scalar (colFin_leftShift x) hf
  right_shift h x := (right x).rep h
  stoFn_rightShift hu x y := congrFun ((right x).fn
    (cd_mul_const x (k := 1)).continuous hu) y
  rightShift_scoeff hf x := (right x).coeff hf
  rightShift_smatrixOp hf x := (right x).matrix (colFin_rightShift x) (right x) hf
  rightShift_sscalarOp hf x := (right x).scalar (colFin_rightShift x) hf
  rightGen_scoeff hf i := by
    have hm := hf.comp cd_mirror
    change _ = scoeff (rd i _)
    rw [right_ap, mirror_pull.coeff (space_lp hf.continuous), ← sDer hm,
      mirror_pull.coeff (space_lp (cont_der S3.isDFrame hm i)), ← rd_mirror hf, map_neg]
  comm_rightGen_smatrixOp := flip_comm smatrixOp (map_neg _)
    smirrorOp_smatrixOp comm_sframeOp_smatrixOp
  comm_rightGen_sscalarOp := flip_comm sscalarOp (map_neg _)
    smirrorOp_sscalarOp comm_sframeOp_sscalarOp

end

/-! ## Generator algebra -/

theorem Dleft (i x) :
    sframeOp (I := I) i ⊚ leftShift x =
      ∑ j, (rotate x j i : ℂ) • (leftShift x ⊚ sframeOp j) := by
  apply real_ext; intro k u f h hf hu l
  simp only [MatOp.sum_ap, MatOp.smul_ap, MatOp.mul_ap_finSupp hu]
  refine (((left x).act h).deriv (hf.comp (cd_const_mul _)) i).match_at
    (.sum (fun j => ((left x).act (h.deriv hf j)).scale (rotate x j i))) ?_ l
  funext y; rw [Function.comp_def, Qderiv_const_mul (hf _)]
  simp

theorem Dright (i x) :
    sframeOp (I := I) i ⊚ rightShift x = rightShift x ⊚ sframeOp i := by
  apply real_ext; intro k u f h hf hu l
  simp only [MatOp.mul_ap_finSupp hu]
  refine (((right x).act h).deriv (hf.comp (cd_mul_const _)) i).match_at
    ((right x).act (h.deriv hf i)) ?_ l
  exact funext fun y => Qderiv_mul_const (hf _) _

theorem Rleft (i x) :
    rightGen (I := I) i ⊚ leftShift x = leftShift x ⊚ rightGen i := by
  have h := congrArg flip (Dright (I := I) i x⁻¹)
  rwa [flip_mul (.inl (rowFin_sframeOp _)), flip_mul (.inl (right_row _)), flip_D, flip_r,
    inv_inv, MatOp.neg_mul, MatOp.mul_neg, neg_inj] at h

theorem Rright (i x) :
    rightGen (I := I) i ⊚ rightShift x =
      ∑ j, (rotate x⁻¹ j i : ℂ) • (rightShift x ⊚ rightGen j) := by
  have h := congrArg flip (Dleft (I := I) i x⁻¹)
  simpa only [map_sum, map_smul, flip_mul (.inl (rowFin_sframeOp _)),
    flip_mul (.inl (left_row _)), flip_l, inv_inv, flip_D, MatOp.neg_mul, MatOp.mul_neg,
    smul_neg, Finset.sum_neg_distrib, neg_inj] using h

theorem Rbar (i) : sbarMat (rightGen (I := I) i) = rightGen i := by
  rw [rightGen_def, map_neg, sbarMat_mul (.of_rowFin mir_row),
    sbarMat_mul (.of_rowFin (rowFin_sframeOp _)), mirror_pull.bar, sbarMat_sframeOp]

private theorem flip_mmul (F : Freq → Matrix J I ℂ) (h : ∀ l m, deg l = deg m → F l = F m) :
    flip (MatOp.mmul F) = MatOp.mmul F :=
  flip_of (pull_mmul mirror_pull mirror_pull mirror_pull mirror_block F h)

private theorem Rmmul (i) (F : Freq → Matrix J I ℂ)
    (hf : ∀ l m, deg l = deg m → F l = F m) :
    rightGen i ⊚ MatOp.mmul F = MatOp.mmul F ⊚ rightGen i := by
  have h := congrArg flip (sframeOp_mmul i F hf)
  rwa [flip_mul (.inl (rowFin_sframeOp _)), flip_mul (.inr (colFin_sframeOp _)),
    flip_mmul F hf, flip_D, flip_D, MatOp.neg_mul, MatOp.mul_neg, neg_inj] at h

/-! ## Velocity -/

omit [PeterAPI] in
theorem rotate_axis (v : V 3) (t : ℝ) : rotate (exp (t • v)) *ᵥ v = v := by
  have he (s : ℝ) : exp (s • (rotate (exp (t • v)) *ᵥ v)) = exp (s • v) := by
    rw [← Matrix.mulVec_smul, exp_rotate, ← exp_add_smul, add_comm, exp_add_smul,
      mul_inv_cancel_right]
  have h (w : V 3) : HasDerivAt (fun s : ℝ => (exp (s • w)).1) (packQ w 0) 0 := by
    simpa [exp_zero, basisAt, show (1:S3).1 = oneQ from rfl, mulQ_one] using hasDerivAt_exp_smul 0 w
  have h' := h (rotate (exp (t • v)) *ᵥ v)
  simp_rw [he] at h'
  simpa using congrArg imQ (h'.unique (h v))

structure Velo (D : Fin 3 → SOp I I) (L : V 3 → SOp I I) : Prop extends Pack sShell spat D where
  barD : ∀ i, sbarMat (D i) = D i
  vel : ∀ v, L v = ∑ i, (v i : ℂ) • D i

namespace Velo
variable {D : Fin 3 → SOp I I} {L : V 3 → SOp I I} (h : Velo D L)
include h
omit [PeterAPI]

theorem supp (v) : Block sShell (L v) := by
  intro p q hn
  by_contra he
  apply hn
  rw [h.vel, MatOp.sum_get]
  exact Finset.sum_eq_zero fun i _ => by
    rw [MatOp.smul_get, show (D i).get p q = 0 by by_contra hg; exact he (h.block i hg)]
    simp

theorem dag (v) : (L v)† = -L v := by
  simp only [h.vel, MatOp.dag_sum, MatOp.dag_smul, h.skew, Complex.conj_ofReal, smul_neg,
    Finset.sum_neg_distrib]

theorem bar (v) : sbarMat (L v) = L v := by
  simp only [h.vel, map_sum, map_smulₛₗ, h.barD, Complex.conj_ofReal]

theorem single (i) : L (Pi.single i 1) = D i := by simp [h.vel, Pi.single_apply, ite_smul]

theorem comm (T : SOp I I) (g : ∀ i, D i ⊚ T = T ⊚ D i) (v) :
    L v ⊚ T = T ⊚ L v := by
  simp only [h.vel, MatOp.sum_mul, MatOp.mul_sum, MatOp.smul_mul, MatOp.mul_smul, g]

theorem rot (T : SOp I I) (x)
    (g : ∀ i, D i ⊚ T = ∑ j, (rotate x j i : ℂ) • (T ⊚ D j)) (v) :
    L v ⊚ T = T ⊚ L (rotate x *ᵥ v) := by
  simp only [h.vel, MatOp.sum_mul, MatOp.mul_sum, MatOp.smul_mul, MatOp.mul_smul, g,
    Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

attribute [local instance] energyLemmas'

theorem bound {w} (hw : SRadial w) (v) : MBd (w * spat 1) w (L v) (3 * ‖v‖) := by
  have h' (i) : MBd (w * spat 1) w ((v i : ℂ) • D i) ‖v‖ :=
    (((h.energy hw).mbd i).smul _).mono (by
      rw [mul_one, Complex.norm_real]; exact norm_le_pi_norm v i)
  rw [h.vel]
  simpa using MBd.sum_const (s := Finset.univ) (fun i _ => h' i)

end Velo

theorem VL : Velo sframeOp (leftVel (I := I)) :=
  ⟨spatial.toPack, sbarMat_sframeOp, leftVel_def⟩

theorem VR : Velo rightGen (rightVel (I := I)) :=
  ⟨rightPack, Rbar, rightVel_def⟩

theorem velocity : Translate.Velocity where
  leftVel_support v _ _ h := VL.supp v h
  rowFin_leftVel v := (VL.supp v).rowFin finite_sShell
  colFin_leftVel v := (VL.supp v).colFin finite_sShell
  dag_leftVel := VL.dag
  sbarMat_leftVel := VL.bar
  leftVel_single := VL.single
  mbd_leftVel := VL.bound
  leftVel_leftShift v x := VL.rot _ x (Dleft · x) v
  leftVel_rightShift v x := VL.comm _ (Dright · x) v
  rightVel_support v _ _ h := VR.supp v h
  rowFin_rightVel v := (VR.supp v).rowFin finite_sShell
  colFin_rightVel v := (VR.supp v).colFin finite_sShell
  dag_rightVel := VR.dag
  sbarMat_rightVel := VR.bar
  rightVel_single := VR.single
  mbd_rightVel := VR.bound
  rightVel_rightShift v x := VR.rot _ x⁻¹ (Rright · x) v
  rightVel_leftShift v x := VR.comm _ (Rleft · x) v
  leftVel_flow v t := by
    rw [VL.rot _ _ (Dleft · _), rotate_axis]
  rightVel_flow v t := by
    rw [VR.rot _ _ (Rright · _), ← exp_neg, ← neg_smul, rotate_axis]

attribute [local instance] velocity

/-! ## Parameter derivatives -/

omit [PeterAPI] in
theorem Q_sum {s : Finset K} {f : K → S3 → ℂ} (hf : ∀ k, Cm S3 1 (f k)) (a : K → ℂ)
    (i x) :
    Qderiv i (fun x => ∑ k ∈ s, a k * f k x) x = ∑ k ∈ s, a k * Qderiv i (f k) x := by
  rw [Qderiv, frD_sum (F := fun k x => a k * f k x) _ (fun k _ => (cm_const.mul (hf k)) x)]
  exact Finset.sum_congr rfl fun k _ => frD_const_smul S3.frame (hf k x) (a k) i

theorem linear_poly (L : Arr K →ₗ[ℂ] ℂ) {f : S3 → Arr K} {n}
    (hf : ∀ y, SPoly n (fun x => f x y)) :
    SPoly n (fun x => L (f x)) ∧ ∀ i x,
      Qderiv i (fun x => L (f x)) x = L (fun y => Qderiv i (fun z => f z y) x) := by
  let s := (finite_deg_le n).toFinset
  let a (l y) := spaceWaves.cf₀ (fun z => f z y) l
  have he (x y) : f x y = ∑ l ∈ s, a l y * psi l x :=
    ((Low.of_poly (hf y)).expand x).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)
  have aux (b : Freq → ℂ) {u} (h : ∀ y, u y = ∑ l ∈ s, a l y * b l) :
      L u = ∑ l ∈ s, L (a l) * b l := by
    rw [show u = ∑ l ∈ s, b l • a l by funext y; simp [h, mul_comm], map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [funext (fun x => aux (fun l => psi l x) (he x))]
  constructor
  · exact SPoly.sum s fun l hl =>
      ((poly_psi l).smul _).mono ((finite_deg_le n).mem_toFinset.mp hl)
  · intro i x
    rw [Q_sum psi_one]
    symm
    apply aux; intro y
    dsimp only
    rw [funext (fun z => he z y), Q_sum psi_one]

private theorem cfpoly {f : S3 → S3 → ℂ} {n}
    (hf : ∀ y, SPoly n (fun x => f x y)) (l) :
    SPoly n (fun x => spaceWaves.cf₀ (f x) l) ∧ ∀ i x,
      Qderiv i (fun x => spaceWaves.cf₀ (f x) l) x =
        spaceWaves.cf₀ (fun y => Qderiv i (fun z => f z y) x) l :=
  linear_poly (LinearMap.proj l ∘ₗ spaceWaves.cf₀) hf

theorem left_q (q p : Freq × I) :
    SPoly (deg p.1) (fun x => (leftShift x).get q p) ∧ ∀ i x,
      Qderiv i (fun y => (leftShift y).get q p) x =
        (leftShift x ⊚ sframeOp i).get q p := by
  let f := unit p.2 q.2 • psi p.1
  have hf : SPoly (deg p.1) f := (poly_psi _).smul _
  have h1 : Cm S3 1 f := (poly_cm hf).of_le (by simp)
  have h : Realize q.2 (unit p) f := Realize.test ..
  have hp := cfpoly (f := fun x y => f (x * y)) (poly_right hf) q.1
  have he (x) := ((left x).act h).eq q.1
  simp only [MatOp.ap_unit, MatOp.col_apply, Prod.mk.eta] at he
  rw [funext he]
  refine ⟨hp.1, fun i x => (hp.2 i x).trans ?_⟩
  simp only [Qderiv_mul_const (h1 _)]
  rw [MatOp.mul_get, ← MatOp.ap_unit]
  exact (((left x).act (h.deriv h1 i)).eq q.1).symm

theorem right_q (q p : Freq × I) :
    SPoly (deg p.1) (fun x => (rightShift x).get q p) ∧ ∀ i x,
      Qderiv i (fun y => (rightShift y).get q p) x =
        (rightGen i ⊚ rightShift x).get q p := by
  let f := unit p.2 q.2 • psi p.1
  have hf : SPoly (deg p.1) f := (poly_psi _).smul _
  have h1 : Cm S3 1 f := (poly_cm hf).of_le (by simp)
  have h : Realize q.2 (unit p) f := Realize.test ..
  have hp := cfpoly (f := fun x y => f (y * x)) (poly_left hf) q.1
  have he (x) := ((right x).act h).eq q.1
  simp only [MatOp.ap_unit, MatOp.col_apply, Prod.mk.eta] at he
  rw [funext he]
  refine ⟨hp.1, fun i x => (hp.2 i x).trans ?_⟩
  rw [MatOp.mul_get, ← MatOp.ap_unit]
  have hr := ((right x).act h).right (h1.comp (cd_mul_const _)) i
  refine Eq.trans ?_ (hr.eq q.1).symm
  apply congrArg (fun g => spaceWaves.cf₀ g q.1)
  funext y
  rw [Qderiv_const_mul (h1 _), rd]
  simp only [Function.comp_def, Qderiv_mul_const (h1 _)]

theorem ap_q (T : S3 → SOp I I) (C : Fin 3 → S3 → SOp I I)
    (hb : ∀ x, Block sShell (T x))
    (h : ∀ p q, SPoly (deg q.1) (fun x => (T x).get p q) ∧ ∀ i x,
      Qderiv i (fun x => (T x).get p q) x = (C i x).get p q) (u p) :
    Cm S3 ∞ (fun x => T x u p) ∧ ∀ i x,
      Qderiv i (fun x => T x u p) x = C i x u p := by
  have hp (q) : SPoly (deg p.1) (fun x => (T x).get p q) := by
    by_cases he : deg p.1 = deg q.1
    · rw [he]; exact (h p q).1
    · rw [show (fun x => (T x).get p q) = 0 from funext fun x => by
        by_contra hn
        exact he (Prod.ext_iff.mp (hb x hn)).1]
      exact .zero
  let L := hsum ∘ₗ diagOp u
  have he (S : SOp I I) : S u p = L (S.get p) := by
    rw [MatOp.ap_eq, pair_def, show (fun q => conj (S†.col p q) * u q) =
      diagOp u (S.get p) from funext fun q => by
        rw [MatOp.col_apply, MatOp.dag_get, starRingEnd_self_apply, mul_comm]; rfl]
    rfl
  simp only [he]
  have hl := linear_poly (f := fun x => (T x).get p) L hp
  exact ⟨poly_cm hl.1, fun i x => (hl.2 i x).trans (congrArg L (funext fun q => (h p q).2 i x))⟩

theorem left_ap (u : SField I) (p) :
    Cm S3 ∞ (fun x => leftShift x u p) ∧ ∀ i x,
      Qderiv i (fun x => leftShift x u p) x = (leftShift x ⊚ sframeOp i) u p :=
  ap_q leftShift (fun i x => leftShift x ⊚ sframeOp i) left_block left_q u p

theorem right_ap_q (u : SField I) (p) :
    Cm S3 ∞ (fun x => rightShift x u p) ∧ ∀ i x,
      Qderiv i (fun x => rightShift x u p) x = (rightGen i ⊚ rightShift x) u p :=
  ap_q rightShift (fun i x => rightGen i ⊚ rightShift x) right_block right_q u p

theorem left_path (u : SField I) (v : V 3) (p) (t : ℝ) :
    HasDerivAt (fun t => leftShift (exp (t • v)) u p)
      (leftShift (exp (t • v)) (leftVel v u) p) t := by
  rw [← (rowFin_leftShift _).mul_ap, leftVel_def, MatOp.mul_sum]
  simpa only [(left_ap u p).2, MatOp.mul_smul, MatOp.sum_ap, MatOp.smul_ap, Finset.sum_apply,
    Pi.smul_apply, Complex.coe_smul] using
    (hasDerivAt_basis (c := fun t => exp (t • v)) ((left_ap u p).1.of_le (by simp) _)
      (hasDerivAt_exp_smul t v))

theorem right_path (u : SField I) (v : V 3) (p) (t : ℝ) :
    HasDerivAt (fun t => rightShift (exp (t • v)) u p)
      (rightShift (exp (t • v)) (rightVel v u) p) t := by
  rw [← (rowFin_rightShift _).mul_ap, ← rightVel_flow, rightVel_def, MatOp.sum_mul]
  simpa only [(right_ap_q u p).2, MatOp.smul_mul, MatOp.sum_ap, MatOp.smul_ap, Finset.sum_apply,
    Pi.smul_apply, Complex.coe_smul] using
    (hasDerivAt_basis (c := fun t => exp (t • v)) ((right_ap_q u p).1.of_le (by simp) _)
      (hasDerivAt_exp_smul t v))

theorem diff : Translate.Diff where
  mul_left := poly_left
  spoly_leftShift q p := (left_q q p).1
  cm_leftShift q p := poly_cm (left_q q p).1
  Qderiv_leftShift q p := (left_q q p).2
  deriv_leftShift v q p t := by
    simpa only [MatOp.ap_unit, MatOp.col_apply, MatOp.mul_get] using left_path (unit p) v q t
  cm_leftShift_ap u p := (left_ap u p).1
  Qderiv_leftShift_ap u p i x :=
    ((left_ap u p).2 i x).trans (congrFun ((left_row x).mul_ap _ _) _)
  deriv_leftShift_ap := left_path
  mul_right := poly_right
  spoly_rightShift q p := (right_q q p).1
  cm_rightShift q p := poly_cm (right_q q p).1
  Qderiv_rightShift q p := (right_q q p).2
  deriv_rightShift v q p t := by
    simpa only [MatOp.ap_unit, MatOp.col_apply, MatOp.mul_get] using right_path (unit p) v q t
  cm_rightShift_ap u p := (right_ap_q u p).1
  Qderiv_rightShift_ap u p i x :=
    ((right_ap_q u p).2 i x).trans (congrFun ((rightPack.row i).mul_ap _ _) _)
  deriv_rightShift_ap := right_path

/-- Left and right infinitesimal generators commute. Differentiate the
commutation of right generators with left shifts. -/
theorem cross (i j) :
    sframeOp (I := I) i ⊚ rightGen j = rightGen j ⊚ sframeOp i := by
  apply MatOp.ext; intro q p
  have h₁ := (left_ap ((rightGen j).col p) q).2 i 1
  rw [leftShift_one, MatOp.one_mul] at h₁
  have h₂ := (linear_poly (f := fun x => (leftShift x).col p)
    (LinearMap.proj q ∘ₗ (rightGen j).run) (fun l => (left_q l p).1)).2 i 1
  have he (x) : leftShift x ((rightGen j).col p) q = rightGen j ((leftShift x).col p) q := by
    rw [← MatOp.mul_get, ← MatOp.mul_get, Rleft]
  rw [funext he] at h₁
  simp only [MatOp.col_apply, (left_q _ _).2, leftShift_one, MatOp.one_mul] at h₂
  rw [MatOp.mul_get, MatOp.mul_get]
  exact h₁.symm.trans h₂

theorem generators : Translate.GenLemmas where
  rightGen_support i _ _ h := rightPack.block i h
  rowFin_rightGen := rightPack.row
  colFin_rightGen := rightPack.col
  dag_rightGen := rightPack.skew
  sbarMat_rightGen := Rbar
  rightGen_lap := rightPack.lap
  energy_rightGen := rightPack.energy
  mbd_rightGen := rightPack.bd
  comm_rightGen := by
    intro I i j
    have h := congrArg flip (comm_sframeOp (I := I) i j)
    simpa only [map_sum, map_smul, map_sub, flip_mul (.inl (rowFin_sframeOp _)), flip_D,
      MatOp.neg_mul, MatOp.mul_neg, neg_neg, neg_mul, Complex.ofReal_neg, neg_smul,
      smul_neg, map_neg] using h
  sframeOp_rightGen := cross
  rightGen_mmul := Rmmul
  sframeOp_rightShift := Dright
  sframeOp_leftShift := Dleft
  rightGen_leftShift := Rleft
  rightGen_rightShift := Rright
  rightGen_eq := right_eq
  sframeOp_eq_rightGen := left_eq

/-! ## Flow estimates -/

section
omit [PeterAPI]

theorem mbd_mean {w z} {A B : ℝ → MatOp I J} {C}
    (h : ∀ t i j, HasDerivAt (fun t => (A t).get j i) ((B t).get j i) t)
    (hb : ∀ t, MBd w z (B t) C) :
    MBd w z (A 1 - A 0) C := by
  have hd : EntryDerivOn Set.univ (fun t => (A t).run) (fun t => (B t).run) := by
    intro i j t _
    simpa [mat, MatOp.ap_unit, MatOp.col_apply] using ((h t j i).hasDerivWithinAt (s := Set.univ))
  apply MBd.of_test; intro x hx g
  have he := (hd.apFin hx).mean (convex_univ)
    (fun t _ => (hb t).ap g) (Set.mem_univ 0) (Set.mem_univ 1)
  simpa [MatOp.sub_ap] using he

variable {w : Wt I} {z : Wt J} {V : MatOp J J} (T : ℝ → MatOp J J)
    (h₀ : T 0 = 1)
    (hd : ∀ x j t, HasDerivAt (fun s => T s x j) (T t (V x) j) t)
    (hb : ∀ t, MBd z z (T t) 1)
include h₀ hd hb

theorem flow {y : Wt J} {M} (hv : MBd y z V M) :
    MBd y z (T 1 - 1) M := by
  rw [← h₀]
  apply mbd_mean (B := fun t => T t ⊚ V)
  · intro t i j
    simpa only [MatOp.ap_unit, MatOp.col_apply, MatOp.mul_get] using hd (unit i) j t
  · intro t; simpa using (hb t).mul hv

theorem phase (hr : ∀ t, (T t).RowFin) (d : I → ℝ) {A M}
    (h : MBd w z (V ⊚ A - A ⊚ MatOp.diag (fun i => Complex.I * d i)) M) :
    MBd w z (T 1 ⊚ A - A ⊚ MatOp.diag (fun i => Complex.exp (Complex.I * d i))) M := by
  let g (i) := Complex.I * d i
  let p (t : ℝ) (i) := Complex.exp ((1 - (t : ℂ)) * g i)
  let F (t) := (T t ⊚ A) ⊚ MatOp.diag (p t)
  let B (t) := (T t ⊚ (V ⊚ A - A ⊚ MatOp.diag g)) ⊚ MatOp.diag (p t)
  have gp : p 1 = 1 := by ext; simp [p]
  suffices MBd w z (F 1 - F 0) M by
    simp only [F, gp, MatOp.diag_one, MatOp.mul_one, h₀, MatOp.one_mul] at this
    simpa [p,g] using this
  apply mbd_mean (B := B)
  · intro t i j
    have hp : HasDerivAt (fun s => p s i) (-(g i * p t i)) t := by
      simpa [p, mul_comm] using ((((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).const_sub
        1).mul_const (g i)).cexp
    simp only [F, B, MatOp.mul_diag_get]
    rw [MatOp.mul_sub, ← (hr t).mul_assoc A, MatOp.sub_get, MatOp.mul_diag_get]
    have ha : HasDerivAt (fun s => (T s ⊚ A).get j i)
        ((T t ⊚ V ⊚ A).get j i) t := by
      simp only [MatOp.mul_get, MatOp.mul_col]
      exact hd _ j t
    convert ha.mul hp using 1
    all_goals first | rfl | ring
  · intro t
    have hp : MBd w w (MatOp.diag (p t)) 1 :=
      MBd.diag zero_le_one (fun i => by simp [p,g,Complex.norm_exp])
    simpa only [one_mul, mul_one] using ((hb t).mul h).mul hp

end

theorem left_flow {w} (hw : SRadial (I := I) w) (v) :
    MBd (w * spat 1) w (leftShift (exp v) - 1) (3 * ‖v‖) := by
  have h := flow (fun t => leftShift (exp (t • v)))
    (by rw [zero_smul, exp_zero, leftShift_one]) (fun x => left_path x v)
    (fun _ => left_bd hw _) (VL.bound hw v)
  rwa [one_smul] at h

theorem right_flow {w} (hw : SRadial (I := I) w) (v) :
    MBd (w * spat 1) w (rightShift (exp v) - 1) (3 * ‖v‖) := by
  have h := flow (fun t => rightShift (exp (t • v)))
    (by rw [zero_smul, exp_zero, rightShift_one]) (fun x => right_path x v)
    (fun _ => right_bd hw _) (VR.bound hw v)
  rwa [one_smul] at h

theorem estimates : Translate.Estimates where
  mbd_leftShift_exp := left_flow
  mbd_leftShift_exp_spat s v := by
    rw [spat.add]; exact left_flow (radial_spat s) v
  mbd_leftShift_phase hz v d _ _ h := by
    have k := phase (fun t => leftShift (exp (t • v)))
      (by rw [zero_smul, exp_zero, leftShift_one]) (fun x => left_path x v)
      (fun _ => left_bd hz _) (fun _ => left_row _) d h
    rwa [one_smul] at k
  mbd_rightShift_exp := right_flow
  mbd_rightShift_exp_spat s v := by
    rw [spat.add]; exact right_flow (radial_spat s) v
  mbd_rightShift_phase hz v d _ _ h := by
    have k := phase (fun t => rightShift (exp (t • v)))
      (by rw [zero_smul, exp_zero, rightShift_one]) (fun x => right_path x v)
      (fun _ => right_bd hz _) (fun _ => right_row _) d h
    rwa [one_smul] at k

theorem buildTranslate : TranslateAPI :=
  ⟨shifts, generators, shift_physical, velocity, diff, estimates⟩

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Build.buildTranslate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Build
