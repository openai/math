module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionStrip

/-!
# FG frames and jets

We provide API for the centered FG frames (see `Action.FG` and
`Empty.Geo.Collar` for notation). This includes smoothness and
nondegeneracy lemmas, working with radial gauge, the various
conditions on the normal jet, and relating `Quiet` and `CubicTF`
to the leading jet in disk coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG

set_option autoImplicit false

@[expose] public section
noncomputable section

open Collar Cal Ext Filter
open scoped Matrix

/-- Tangential block (lower 3×3). -/
def tg {E : Type} (A : M4 E) : M3 E :=
  A.submatrix Fin.succ Fin.succ

variable {F E ι : Type} [Field E]

section

variable {A : M4 E} {d : E}

omit [Field E] in
theorem tg_block (a : E) (b c : V3 E) (d : M3 E) :
    tg (block a b c d) = d := by
  ext
  simp [tg, block_succ, put_succ]

theorem tg_border (d : M3 E) : tg (border d) = d :=
  tg_block ..

theorem tg_left (A : M4 E) (b : M3 E) : tg (border b * A) = b * tg A := by
  ext
  simp [tg, border, Matrix.mul_apply, Fin.sum_univ_succ, block_succ, put_succ]

theorem tg_right (A : M4 E) (b : M3 E) : tg (A * border b) = tg A * b := by
  ext
  simp [tg, border, Matrix.mul_apply, Fin.sum_univ_succ, block_succ, put_succ]

theorem sym_block (hs : A.IsSymm) (h : ∀ i, A i 0 = if i = 0 then d else 0) :
    A = block d 0 0 (tg A) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [h]
  · rw [hs.apply]
    simp [h, put_succ]
  · simp [h, block_succ]
  · simp [tg, block_succ, put_succ]

theorem sym_block_zero (hs : A.IsSymm) (h : ∀ i, A i 0 = 0) :
    A = block 0 0 0 (tg A) :=
  sym_block hs fun i => by simp [h]

theorem det_of_col (h : ∀ i, A i 0 = if i = 0 then 1 else 0) :
    A.det = (tg A).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h, tg]

theorem border_inv {b : M3 E} (hb : b.det ≠ 0) :
    (border b)⁻¹ = border b⁻¹ :=
  Matrix.inv_eq_left_inv (by
    rw [border_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb), border_one])

theorem border_pair (b : M3 E) (A : M4 E) :
    EE.pair (border b) A = A 0 0 + EE.pair b (tg A) := by
  simp only [EE.pair_eq_trace, border_transpose]
  have eq : ∀ C : M4 E, C.trace = C 0 0 + (tg C).trace := by
    intro C
    rw [Matrix.trace, Fin.sum_univ_succ]
    rfl
  rw [eq, tg_left]
  congr 1
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [border, put_succ]

end

/-! ## Pointwise frames -/

variable [Field F] [Algebra F E]
  {t y : F} {w : V3 F} {x : V4 F} {k h j : Disk F E}

local notation "φ" => algebraMap F E

/-- Local form of `pack`. -/
def box (y : F) (w : V3 F) (m : M4 E) : M4 E :=
  let A := (frame y w).map φ
  co y ^ 2 • (Aᵀ * m * A)

theorem pack_box : pack k y t w = box y w (k (pt y t w)) := rfl

theorem box_symm {m : M4 E} (hm : m.IsSymm) : (box y w m).IsSymm :=
  Matrix.IsSymm.smul (by simp [Matrix.IsSymm, hm.eq, Matrix.mul_assoc]) _

theorem box_zero : box y w (0 : M4 E) = 0 := by simp [box]

theorem pack_zero : pack (0 : Disk F E) y t w = 0 :=
  box_zero

theorem pack_add :
    pack (h + j) y t w = pack h y t w + pack j y t w := by
  simp [pack, add_mul, mul_add, smul_add]

theorem pack_sub :
    pack (h - j) y t w = pack h y t w - pack j y t w := by
  simp [pack, sub_mul, mul_sub, smul_sub]

theorem pack_smul (c : E) :
    pack (c • h) y t w = c • pack h y t w := by
  simp [pack, smul_comm _ c]

theorem gamma_tg : gamma k y t w = tg (pack k y t w) := rfl

theorem map_border (d : M3 F) :
    (border d).map φ = border (d.map φ) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, block_succ, put_succ]

theorem lay_symm {m : M3 E} (hm : m.IsSymm) : (lay y w m).IsSymm :=
  Matrix.IsSymm.smul
    (by simp [Matrix.IsSymm, block_transpose, hm.eq, Matrix.mul_assoc]) _

section
variable [Streets F]

theorem collar_put (p y : F) (v : V3 F) :
    collar k p (put y v) =
      let b := (turn v).map φ
      border bᵀ * pack k y (p + radius v - 1) (unit v) * border b := by
  simp [collar, jacCol, col, Matrix.map_mul, map_border, border_transpose,
    pack, Matrix.mul_assoc]

theorem tg_collar (p y : F) (v : V3 F) :
    tg (collar k p (put y v)) = patch (gamma k y) p v := by
  simp [collar_put, tg_right, tg_left, patch, gamma_tg]

variable [LinearOrder F] [IsStrictOrderedRing F]

omit [Streets F] in
theorem slope_neg (hy : |y| < 2) : slope y < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (pow_pos (by linarith only [(abs_lt.mp hy).1]) _)

variable [Spots F F] [City F] [Laws F F]

section
variable [Collar.Theory]

local notation "A" => Matrix.map (frame y w) φ
local notation "B" => Matrix.map (invFrame y w) φ

private theorem ef (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) : A * B = 1 := by
  rw [← Matrix.map_mul, frame_invFrame hy hw]
  simp

private theorem fe (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) : B * A = 1 := by
  rw [← Matrix.map_mul, invFrame_frame hy hw]
  simp

theorem box_unpack (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) (m : M4 E) :
    box y w (unpack y w m) = m := by
  simp only [box, unpack]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_inv_smul₀ (pow_ne_zero _ (co_pos y).ne'),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, fe hy hw,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, fe hy hw, Matrix.mul_one]

theorem unpack_box (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) (m : M4 E) :
    unpack y w (box y w m) = m := by
  simp only [box, unpack]
  rw [Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (pow_ne_zero _ (co_pos y).ne'),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ef hy hw,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, ef hy hw, Matrix.mul_one]

theorem box_injective (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) :
    Function.Injective (box (E := E) y w) :=
  (show Function.LeftInverse .. from unpack_box hy hw).injective

theorem box_lay (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) (m : M3 E) :
    box y w (lay y w m) = block 0 0 0 m :=
  box_unpack hy hw _

theorem pack_base (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) (t : F) :
    pack (base E) y t w = border ((tang y w).map φ) := by
  rw [← map_border, ← col_metric hy hw t, Matrix.map_smul, Matrix.map_mul, Matrix.map_mul]
  · rfl
  · intro a
    rw [smul_eq_mul, map_mul, Algebra.smul_def]

theorem collar_center (hw : w ⬝ᵥ w = 1) :
    collar k t (put y w) = pack k y t w := by
  simp [collar_put, turn_unit hw, radius_unit hw, unit_eq hw, border_one]

theorem patch_center (hw : w ⬝ᵥ w = 1) (b : Wall F E) :
    patch b t w = b t w := by
  simp [patch, turn_unit hw, radius_unit hw, unit_eq hw]

theorem box_col_iff (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) (m : M4 E) :
    (∀ i, box y w m i 0 = 0) ↔ m *ᵥ (φ ∘ put 0 w) = 0 := by
  change (∀ i, (box y w m).col 0 i = (0 : V4 E) i) ↔ _
  have e : (A).col 0 = slope y • (φ ∘ put 0 w) := by
    funext i
    cases i using Fin.cases <;>
      simp [Matrix.col, frame, block_succ, put_succ, Algebra.smul_def]
  rw [← funext_iff, ← Matrix.mulVec_single_one]
  simp only [box]
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, e,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
    smul_eq_zero_iff_right (pow_ne_zero _ (co_pos y).ne'),
    smul_eq_zero_iff_right (slope_neg hy).ne]
  constructor
  · intro h
    have : Bᵀ * Aᵀ = 1 := by
      rw [← Matrix.transpose_mul, ef hy hw, Matrix.transpose_one]
    rw [← Matrix.one_mulVec (_ *ᵥ _), ← this, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  · intro h
    rw [h, Matrix.mulVec_zero]

theorem radialVar_pack (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) :
    RadialVar h (pt y t w) ↔ ∀ i, pack h y t w i 0 = 0 := by
  have e : φ ∘ put 0 (tail (pt y t w)) = rad y • (φ ∘ put 0 w) := by
    funext i
    cases i using Fin.cases <;> simp [pt, put_succ, Algebra.smul_def]
  simp only [pack_box]
  rw [RadialVar, e, Matrix.mulVec_smul, smul_eq_zero_iff_right (rad_pos hy).ne',
    box_col_iff hy hw]

theorem radial_pack (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) :
    Radial k (pt y t w) ↔ ∀ i, pack k y t w i 0 = if i = 0 then 1 else 0 := by
  rw [Radial, radialVar_pack hy hw]
  apply forall_congr'
  intro i
  rw [pack_sub, pack_base hy hw, Matrix.sub_apply, sub_eq_zero]
  cases i using Fin.cases <;> simp [border, block_succ]

theorem Radial.pack_border (hr : Radial k (pt y t w)) (hy : |y| < 2) (hw : w ⬝ᵥ w = 1)
    (hs : (k (pt y t w)).IsSymm) :
    pack k y t w = border (gamma k y t w) :=
  sym_block (box_symm hs) ((radial_pack hy hw).mp hr)

theorem box_det (hw : w ⬝ᵥ w = 1) (m : M4 E) :
    (box y w m).det = (co y ^ 4 * (-slope y * rad y ^ 2))^2 • m.det := by
  have e : (A).det = φ (frame y w).det := (RingHom.map_det ..).symm
  simp only [box]
  rw [Matrix.det_smul_of_tower, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, e, det_frame y hw, Algebra.smul_def, Algebra.smul_def]
  simp only [map_mul, map_pow]
  ring

theorem box_det_ne (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) {m : M4 E} :
    (box y w m).det ≠ 0 ↔ m.det ≠ 0 := by
  have h : 0 < co y ^ 4 * (-slope y * rad y ^ 2) := by
    have := neg_pos.mpr (slope_neg hy)
    have := co_pos y
    have := rad_pos hy
    positivity
  rw [box_det hw, Ne, smul_eq_zero_iff_right (pow_ne_zero _ h.ne')]

theorem Radial.det_gamma_ne (hr : Radial k (pt y t w)) (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) :
    (gamma k y t w).det ≠ 0 ↔ (k (pt y t w)).det ≠ 0 := by
  rw [gamma_tg, ← det_of_col ((radial_pack hy hw).mp hr), pack_box, box_det_ne hy hw]

theorem box_inv (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) {m : M4 E} (hm : m.det ≠ 0) :
    (box y w m)⁻¹ = (co y ^ 2)⁻¹ • (B * m⁻¹ * Bᵀ) := by
  apply Matrix.inv_eq_left_inv
  have e : Bᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, ef hy hw, Matrix.transpose_one]
  simp only [box]
  rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ (pow_ne_zero _ (co_pos y).ne'),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Bᵀ, e, Matrix.mul_one,
    Matrix.mul_assoc B, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),
    Matrix.mul_one, fe hy hw]

theorem pair_box (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) {m : M4 E}
    (hm : m.det ≠ 0) (d : M4 E) :
    EE.pair (box y w m)⁻¹ (box y w d) = EE.pair m⁻¹ d := by
  rw [box_inv hy hw hm, EE.pair_eq_trace, EE.pair_eq_trace]
  simp only [box]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ (co_pos y).ne'),
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc A B, ef hy hw, Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ Bᵀ, ← Matrix.transpose_mul,
    ef hy hw, Matrix.transpose_one, Matrix.mul_one]

end

/-! ## Smoothness -/

variable [Spots F E] [Laws F E]

section

variable [Fintype ι] [DecidableEq ι] {p : ι → F}
  {v : (ι → F) → V3 F} {r s : (ι → F) → F} {m : (ι → F) → M4 E}

section
omit [LinearOrder F] [IsStrictOrderedRing F] [City F]
section
omit [Field E] [Field F] [Algebra F E] [Streets F] [Spots F F] [Laws F F] [Laws F E]

theorem nice_tg (hm : niceM m p) : niceM (fun q => tg (m q)) p :=
  fun i j => hm i.succ j.succ

theorem nice_block {a : (ι → F) → E} {b c : (ι → F) → V3 E}
    {d : (ι → F) → M3 E}
    (ha : nice a p) (hb : niceV b p) (hc : niceV c p) (hd : niceM d p) :
    niceM (fun q => block (a q) (b q) (c q) (d q)) p := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [block_zero, put_zero, block_succ, put_succ]
  · exact ha
  · exact hb _
  · exact hc _
  · exact hd _ _

end

omit [Laws F F] in
theorem nice_mapM {α β : Type} {a : (ι → F) → Matrix α β F} (ha : niceM a p) :
    niceM (fun q => (a q).map φ) p :=
  fun i j => nice_map (ha i j)

omit [Laws F F] in
theorem nice_border {d : (ι → F) → M3 E} (hd : niceM d p) :
    niceM (fun q => border (d q)) p :=
  nice_block (nice_const _) (niceV.const _) (niceV.const _) hd

theorem nice_projM (hv : niceV v p) : niceM (fun q => proj (v q)) p :=
  niceM.sub (niceM.const _) (fun i j => (hv i).mul (hv j))

end

theorem nice_slope (hy : |y| < 2) : niceAt slope y :=
  (niceAt.const _).div (((niceAt.const _).add niceAt.id).pow 2)
    (pow_ne_zero _ (ne_of_gt (by linarith only [(abs_lt.mp hy).1])))

theorem nice_frame (hr : nice r p) (hy : |r p| < 2) (hv : niceV v p) :
    niceM (fun q => frame (r q) (v q)) p :=
  nice_block (nice_const _) hv (hv.smul ((nice_slope hy).comp_spatial hr))
    ((nice_projM hv).smul ((nice_rad hy).comp_spatial hr))

theorem nice_box (hr : nice r p) (hy : |r p| < 2) (hv : niceV v p) (hm : niceM m p) :
    niceM (fun q => box (r q) (v q) (m q)) p :=
  have hb := nice_mapM (E := E) (nice_frame hr hy hv)
  ((hb.transpose.mul hm).mul hb).smul_base ((nice_co.comp_spatial hr).pow _)

theorem nice_pack (hr : nice r p) (hy : |r p| < 2) (hs : nice s p) (hv : niceV v p)
    (hk : niceM k (pt (r p) (s p) (v p))) :
    niceM (fun q => pack k (r q) (s q) (v q)) p :=
  nice_box hr hy hv
    (niceM.comp (x := p) (g := fun q => pt (r q) (s q) (v q)) hk (nice_pt hr hy hs hv))

theorem niceAt_pack (hy : |y| < 2) (hk : niceM k (pt y t w)) :
    niceAtM (fun r => pack k r t w) y :=
  nice_pack (nice_proj ()) hy (nice_const _) (niceV.const _) hk

theorem nice_pack_zero (hk : niceM k (put t w)) :
    niceAtM (fun r => pack k r t w) 0 :=
  niceAt_pack zero_abs (by rwa [pt_zero])

theorem nice_packCoef (hk : niceM k (put t w)) (n : ℕ) :
    niceJointM (packCoef n k) t w :=
  have e : niceJointM (fun y q => pack k y (q none) (rest q)) 0 (stamp t w) :=
    nice_pack (nice_proj none) zero_abs (nice_proj (some none))
      (fun i => nice_proj (some (some i))) (show niceM k (pt 0 t w) by rwa [pt_zero])
  (e.taylor n).space

theorem nice_coef (hk : niceM k (put t w)) (n : ℕ) :
    niceJointM (coef n k) t w :=
  fun i j => nice_packCoef hk n i.succ j.succ

theorem nice_wall (hk : niceM k (put t w)) : niceJointM (wall k) t w :=
  nice_tg <| nice_pack (nice_const _) zero_abs (nice_proj none)
    (fun i => nice_proj (some i)) (by rwa [pt_zero])

variable [Collar.Theory]

theorem nice_invFrame (hr : nice r p) (hy : |r p| < 2) (hv : niceV v p) :
    niceM (fun q => invFrame (r q) (v q)) p :=
  nice_block (nice_const _)
    (hv.smul (((nice_slope hy).comp_spatial hr).inv (slope_neg hy).ne)) hv
    ((nice_projM hv).smul (((nice_rad hy).comp_spatial hr).inv (rad_pos hy).ne'))

theorem nice_unpack (hr : nice r p) (hy : |r p| < 2) (hv : niceV v p) (hm : niceM m p) :
    niceM (fun q => unpack (r q) (v q) (m q)) p :=
  have hb := nice_mapM (E := E) (nice_invFrame hr hy hv)
  ((hb.transpose.mul hm).mul hb).smul_base
    (((nice_co.comp_spatial hr).pow _).inv (pow_ne_zero _ (co_pos _).ne'))

theorem nice_lay {d : (ι → F) → M3 E}
    (hr : nice r p) (hy : |r p| < 2) (hv : niceV v p) (hd : niceM d p) :
    niceM (fun q => lay (r q) (v q) (d q)) p :=
  nice_unpack hr hy hv (nice_block (nice_const _) (niceV.const _) (niceV.const _) hd)

theorem nice_jacCol (hy : |x 0| < 2) (hx : tail x ≠ 0) : niceM jacCol x :=
  (nice_frame (nice_proj 0) hy ((nice_unit hx).comp nice_tail)).mul
    (nice_border ((nice_turn hx).comp nice_tail))

theorem nice_collar (hy : |x 0| < 2) (hx : tail x ≠ 0) (hk : niceM k (col t x)) :
    niceM (collar k t) x :=
  have hb := nice_mapM (E := E) (nice_jacCol hy hx)
  ((hb.transpose.mul (hk.comp (nice_col _ hy hx))).mul hb).smul_base
    ((nice_co.comp_spatial (nice_proj 0)).pow _)

theorem nice_base : niceM (base E) x :=
  nice_mapM (nice_g _)

end

end

/-! ## Linear conditions on the normal jet -/

variable [Spots F E]

theorem coef_tg (n : ℕ) :
    coef n h t w = tg (packCoef n h t w) := rfl

theorem packCoef_zero : packCoef 0 h t w = pack h 0 t w :=
  coeffM_zero ..

theorem coef_zero : coef 0 h t w = wall h t w :=
  coeffM_zero ..

theorem Quiet.radial3 (q : Quiet h t w) : RadialVar3 h t w := by
  intro n hn i
  rcases hn.eq_or_lt with rfl|hn
  · exact q.rad i
  · rw [q.lower n (by omega)]
    rfl

theorem Quiet.coef (q : Quiet h t w) (n : ℕ) (hn : n ≤ 2) : FG.coef n h t w = 0 := by
  rw [coef_tg, q.lower _ hn]
  rfl

theorem Quiet.wall (q : Quiet h t w) : FG.wall h t w = 0 := by
  rw [← coef_zero, q.coef 0 (by decide)]

theorem RadialVar3.soft (r : RadialVar3 h t w) (e : coef 1 h t w = 0) :
    Soft h t w :=
  ⟨by rw [← packCoef_zero]; exact r 0 (by decide), e, r _ (by decide) _,
    fun _ => r _ (by decide) _, r _ (by decide) _⟩

theorem Quiet.soft (q : Quiet h t w) : Soft h t w :=
  q.radial3.soft (q.coef _ (by decide))

theorem RadialVar3.jet (q : RadialVar3 h t w)
    (e : ∀ n ≤ 3, packCoef n h t w = packCoef n j t w) :
    RadialVar3 j t w :=
  fun n hn => by rw [← e n hn]; exact q n hn

theorem Quiet.jet (q : Quiet h t w)
    (e : ∀ n ≤ 3, packCoef n h t w = packCoef n j t w) :
    Quiet j t w :=
  ⟨fun n hn => by rw [← e n (by omega), q.lower n hn],
    q.radial3.jet e 3 le_rfl⟩

theorem Soft.jet (q : Soft h t w)
    (e : ∀ n ≤ 3, packCoef n h t w = packCoef n j t w) :
    Soft j t w := by
  constructor
  · rw [← packCoef_zero, ← e 0 (by decide), packCoef_zero]
    exact q.value
  · rw [coef_tg, ← e 1 (by decide)]
    exact q.one
  · rw [← e 1 (by decide), q.radOne]
  · rw [← e 2 (by decide)]
    exact q.mixed
  · rw [← e 3 le_rfl, q.radThree]

variable [Streets F] [LinearOrder F] [IsStrictOrderedRing F]
  [Spots F F] [City F] [Laws F F] [Laws F E]

theorem packCoef_smul (hh : niceM h (put t w)) (c : E) (n : ℕ) :
    packCoef n (c • h) t w = c • packCoef n h t w := by
  simp only [packCoef, pack_smul]
  ext i j
  exact coeff_const_mul c (nice_pack_zero hh i j) n

theorem coef_smul (hh : niceM h (put t w)) (c : E) (n : ℕ) :
    coef n (c • h) t w = c • coef n h t w := by
  rw [coef_tg, packCoef_smul hh c]
  rfl

theorem RadialVar3.smul (q : RadialVar3 h t w)
    (hh : niceM h (put t w)) (c : E) :
    RadialVar3 (c • h) t w := by
  intro n hn i
  rw [packCoef_smul hh c, Matrix.smul_apply]
  simp [q n hn]

theorem Quiet.smul (q : Quiet h t w)
    (hh : niceM h (put t w)) (c : E) :
    Quiet (c • h) t w := by
  refine ⟨?_, (q.radial3.smul hh c) 3 le_rfl⟩
  intro n hn
  rw [packCoef_smul hh c, q.lower _ hn, smul_zero]

theorem Soft.smul (q : Soft h t w)
    (hh : niceM h (put t w)) (c : E) :
    Soft (c • h) t w := by
  constructor
  · intro i
    simp [pack_smul, q.value]
  · simp [coef_smul hh c, q.one]
  · simp [packCoef_smul hh c, q.radOne]
  · intro i
    simp [packCoef_smul hh c, q.mixed]
  · simp [packCoef_smul hh c, q.radThree]

theorem CubicTF.smul (q : CubicTF k h t w)
    (hh : niceM h (put t w)) (c : E) :
    CubicTF k (c • h) t w := by
  simp only [CubicTF, EE.pair_eq_trace] at *
  simp [coef_smul hh c, q]

theorem packCoef_add (hh : niceM h (put t w)) (hj : niceM j (put t w)) (n : ℕ) :
    packCoef n (h + j) t w = packCoef n h t w + packCoef n j t w := by
  simp only [packCoef, pack_add]
  exact coeffM_add (nice_pack_zero hh) (nice_pack_zero hj) n

theorem coef_add (hh : niceM h (put t w)) (hj : niceM j (put t w)) (n : ℕ) :
    coef n (h + j) t w = coef n h t w + coef n j t w := by
  rw [coef_tg, packCoef_add hh hj]
  rfl

theorem RadialVar3.add (q : RadialVar3 h t w) (r : RadialVar3 j t w)
    (hh : niceM h (put t w)) (hj : niceM j (put t w)) :
    RadialVar3 (h + j) t w := by
  intro n hn i
  rw [packCoef_add hh hj, Matrix.add_apply]
  simp [q n hn, r n hn]

theorem Quiet.add (q : Quiet h t w) (r : Quiet j t w)
    (hh : niceM h (put t w)) (hj : niceM j (put t w)) :
    Quiet (h + j) t w := by
  refine ⟨?_, (q.radial3.add r.radial3 hh hj) 3 le_rfl⟩
  intro n hn
  rw [packCoef_add hh hj, q.lower _ hn, r.lower _ hn, add_zero]

theorem Soft.add (q : Soft h t w) (r : Soft j t w)
    (hh : niceM h (put t w)) (hj : niceM j (put t w)) :
    Soft (h + j) t w := by
  constructor
  · intro i
    simp [pack_add, q.value, r.value]
  · simp [coef_add hh hj, q.one, r.one]
  · simp [packCoef_add hh hj, q.radOne, r.radOne]
  · intro i
    simp [packCoef_add hh hj, q.mixed, r.mixed]
  · simp [packCoef_add hh hj, q.radThree, r.radThree]

theorem CubicTF.add (q : CubicTF k h t w) (r : CubicTF k j t w)
    (hh : niceM h (put t w)) (hj : niceM j (put t w)) :
    CubicTF k (h + j) t w := by
  simp only [CubicTF, EE.pair_eq_trace] at *
  simp [coef_add hh hj, mul_add, q, r]

theorem packCoef_sub (hh : niceM h (put t w)) (hj : niceM j (put t w)) (n : ℕ) :
    packCoef n (h - j) t w = packCoef n h t w - packCoef n j t w := by
  simp only [packCoef, pack_sub]
  exact coeffM_sub (nice_pack_zero hh) (nice_pack_zero hj) n

theorem coef_sub (hh : niceM h (put t w)) (hj : niceM j (put t w)) (n : ℕ) :
    coef n (h - j) t w = coef n h t w - coef n j t w := by
  rw [coef_tg, packCoef_sub hh hj]
  rfl

theorem RadialVar3.sub (q : RadialVar3 h t w) (r : RadialVar3 j t w)
    (hh : niceM h (put t w)) (hj : niceM j (put t w)) :
    RadialVar3 (h - j) t w := by
  intro n hn i
  rw [packCoef_sub hh hj, Matrix.sub_apply]
  simp [q n hn, r n hn]

theorem Quiet.sub (q : Quiet h t w) (r : Quiet j t w)
    (hh : niceM h (put t w)) (hj : niceM j (put t w)) :
    Quiet (h - j) t w := by
  refine ⟨?_, (q.radial3.sub r.radial3 hh hj) 3 le_rfl⟩
  intro n hn
  rw [packCoef_sub hh hj, q.lower _ hn, r.lower _ hn, sub_zero]

theorem Soft.sub (q : Soft h t w) (r : Soft j t w)
    (hh : niceM h (put t w)) (hj : niceM j (put t w)) :
    Soft (h - j) t w := by
  constructor
  · intro i
    simp [pack_sub, q.value, r.value]
  · simp [coef_sub hh hj, q.one, r.one]
  · simp [packCoef_sub hh hj, q.radOne, r.radOne]
  · intro i
    simp [packCoef_sub hh hj, q.mixed, r.mixed]
  · simp [packCoef_sub hh hj, q.radThree, r.radThree]

theorem CubicTF.sub (q : CubicTF k h t w) (r : CubicTF k j t w)
    (hh : niceM h (put t w)) (hj : niceM j (put t w)) :
    CubicTF k (h - j) t w := by
  simp only [CubicTF, EE.pair_eq_trace] at *
  simp [coef_sub hh hj, mul_sub, q, r]

theorem packCoef_congr (hh : niceM h (put t w))
    (e : h =ᶠ[hood (put t w)] j) (n : ℕ) :
    packCoef n h t w = packCoef n j t w :=
  coeffM_congr (g := fun y => pack j y t w) (nice_pack_zero hh)
    ((tendsto_pt.eventually e).mono fun y he => congrArg (box y w) he) n

theorem packCoef_pos (hh : niceM h (put t w)) (hj : niceM j (put t w))
    (e : ∀ᶠ y in hoodAt 0, 0 < y → pack h y t w = pack j y t w) (n : ℕ) :
    packCoef n h t w = packCoef n j t w :=
  coeffM_of_pos (nice_pack_zero hh) (nice_pack_zero hj) e n

/-! ## Leading coefficients -/

variable {n : ℕ}

section

variable {α β γ : Type} [Fintype β]
    {a : F → Matrix α β E} {b : F → Matrix β γ E}

omit [Laws F F]

theorem leading_mul_right (ha : niceAtM a t) (hb : niceAtM b t)
    (hz : ∀ i < n, coeffM i b t = 0) :
    coeffM n (fun r => a r * b r) t = a t * coeffM n b t := by
  rw [coeffM_mul ha hb, Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · rw [coeffM_zero]
  · rintro ⟨i, j⟩ h hne
    simp only [Finset.mem_antidiagonal, Ne, Prod.mk.injEq] at h hne
    rw [hz j (by omega), Matrix.mul_zero]

theorem leading_mul_left (ha : niceAtM a t) (hb : niceAtM b t)
    (hz : ∀ i < n, coeffM i a t = 0) :
    coeffM n (fun r => a r * b r) t = coeffM n a t * b t := by
  rw [coeffM_mul ha hb, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · rw [coeffM_zero]
  · rintro ⟨i, j⟩ h hne
    simp only [Finset.mem_antidiagonal, Ne, Prod.mk.injEq] at h hne
    rw [hz i (by omega), Matrix.zero_mul]

end

/-- The leading coefficient in the two frames. -/
theorem packCoef_leading (hh : niceM h (put t w)) (hz : VanishM n h t w) :
    packCoef n h t w = box 0 w (rayCoefM n h t w) := by
  let b := fun y => (frame y w).map φ
  let a := fun y => co y ^ 2 • (b y)ᵀ
  let f := fun y => h (pt y t w)
  have hb : niceAtM b 0 :=
    nice_mapM <| nice_frame (nice_proj ()) zero_abs (niceV.const w)
  have ha : niceAtM a 0 := hb.transpose.smul_base (nice_co.pow 2)
  have hf : niceAtM f 0 := nice_rayM hh
  have eq (y : F) (m : M4 E) : box y w m = a y * m * b y := by
    simp [a, b, box]
  simp only [packCoef, pack_box, eq]
  change coeffM n (fun y => a y * f y * b y) 0 = a 0 * coeffM n f 0 * b 0
  change ∀ i < n, coeffM i f 0 = 0 at hz
  rw [leading_mul_left (ha.mul hf) hb, leading_mul_right ha hf hz]
  intro i hi
  rw [leading_mul_right ha hf (fun j hj => hz j (hj.trans hi)), hz i hi, Matrix.mul_zero]

theorem VanishM.packCoef (hz : VanishM n h t w) (hh : niceM h (put t w))
    (i : ℕ) (hi : i < n) : FG.packCoef i h t w = 0 := by
  rw [packCoef_leading hh (fun j hj => hz j (hj.trans hi)), hz i hi, box_zero]

theorem VanishM.quiet (hz : VanishM 4 h t w) (hh : niceM h (put t w)) :
    Quiet h t w :=
  ⟨fun i hi => hz.packCoef hh _ (by omega), fun _ => by
    rw [hz.packCoef hh 3 (by decide)]
    rfl⟩

theorem VanishM.cubicTF (hz : VanishM 4 h t w) (hh : niceM h (put t w)) :
    CubicTF k h t w := by
  have e : coef 3 h t w = 0 := by
    rw [coef_tg, hz.packCoef hh 3 (by decide)]
    rfl
  simp [CubicTF, e, EE.pair_eq_trace]

theorem packCoef_eq (hh : niceM h (put t w)) (hj : niceM j (put t w))
    (hz : VanishM n (h - j) t w) (i : ℕ) (hi : i < n) :
    packCoef i h t w = packCoef i j t w := by
  rw [← sub_eq_zero, ← packCoef_sub hh hj, hz.packCoef (hh.sub hj) i hi]

variable [Collar.Theory]

theorem vanish_pack (hw : w ⬝ᵥ w = 1) (hh : niceM h (put t w)) :
    VanishM n h t w ↔ ∀ i < n, packCoef i h t w = 0 := by
  refine ⟨fun hz => hz.packCoef hh, ?_⟩
  intro he i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply box_injective zero_abs hw
    rw [box_zero, ← packCoef_leading hh (fun j hj => ih j hj (hj.trans hi)), he i hi]

theorem Quiet.vanish (q : Quiet h t w) (hw : w ⬝ᵥ w = 1) (hh : niceM h (put t w)) :
    VanishM 3 h t w :=
  (vanish_pack hw hh).mpr fun i hi => q.lower i (by omega)

theorem quiet_iff (hw : w ⬝ᵥ w = 1) (hh : niceM h (put t w)) :
    Quiet h t w ↔
      VanishM 3 h t w ∧ rayCoefM 3 h t w *ᵥ (φ ∘ put 0 w) = 0 := by
  rw [← box_col_iff zero_abs hw]
  constructor
  · intro q
    have hz := q.vanish hw hh
    rw [← packCoef_leading hh hz]
    exact ⟨hz, q.rad⟩
  · rintro ⟨hz, e⟩
    refine ⟨fun i hi => hz.packCoef hh i (by omega), ?_⟩
    rw [packCoef_leading hh hz]
    exact e

theorem Here.order_quiet [Factor F E] (q : Here t w (Quiet h)) (hh : niceM h (put t w)) :
    OrderM 3 h (put t w) := by
  refine .of_here hh ?_
  have e : Here t w (fun t w => niceM h (put t w)) :=
    Here.iff.mpr <| (tendsto_put.eventually hh.eventually).mono fun _ h _ => h
  exact (q.and e).mono fun _ _ hw h => h.1.vanish hw h.2

theorem packCoef_side (hw : w ⬝ᵥ w = 1) (hh : niceM h (put t w)) (hj : niceM j (put t w))
    (e : h =ᶠ[side (put t w)] j) (n : ℕ) :
    packCoef n h t w = packCoef n j t w :=
  packCoef_pos hh hj ((side_ray hw e).mono fun y he hp => congrArg (box y w) (he hp)) n

theorem SymSide.packCoef (hh : SymSide h (put t w)) (hw : w ⬝ᵥ w = 1) (n : ℕ) :
    (FG.packCoef n h t w).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  have hn := nice_pack_zero hh.nice
  exact coeff_of_pos (hn j i) (hn i j)
    ((side_ray hw hh.symm).mono fun _ he hp => (box_symm (he hp)).apply i j) n

theorem SymSide.coef (hh : SymSide h (put t w)) (hw : w ⬝ᵥ w = 1) (n : ℕ) :
    (FG.coef n h t w).IsSymm :=
  (hh.packCoef hw n).submatrix _

theorem SymSide.wall (hh : SymSide h (put t w)) (hw : w ⬝ᵥ w = 1) :
    (FG.wall h t w).IsSymm := by
  rw [← coef_zero]
  exact hh.coef hw 0

theorem radialVar3_ray (hw : w ⬝ᵥ w = 1) (hh : niceM h (put t w))
    (hr : ∀ᶠ y in hoodAt 0, 0 < y → RadialVar h (pt y t w)) :
    RadialVar3 h t w := by
  intro n _ i
  exact (coeff_of_pos (nice_pack_zero hh i 0) (niceAt.const 0)
    ((hr.and (abs_eventually zero_abs)).mono fun _ e hp =>
      (radialVar_pack e.2 hw).mp (e.1 hp) i) n).trans (coeff_const_zero ..)

theorem radialVar3_side (hw : w ⬝ᵥ w = 1) (hh : niceM h (put t w))
    (hr : ∀ᶠ x in side (put t w), RadialVar h x) :
    RadialVar3 h t w :=
  radialVar3_ray hw hh (side_ray hw hr)

theorem radial3_side (hw : w ⬝ᵥ w = 1) (hk : niceM k (put t w))
    (hr : ∀ᶠ x in side (put t w), Radial k x) :
    Radial3 k t w :=
  radialVar3_side hw (hk.sub nice_base) hr

section
omit [Laws F E]

theorem RadialVar3.radialVar (r : RadialVar3 h t w) (hw : w ⬝ᵥ w = 1) :
    RadialVar h (put t w) := by
  rw [← pt_zero, radialVar_pack zero_abs hw, ← packCoef_zero]
  exact r 0 (by decide)

theorem Radial3.radial (r : Radial3 k t w) (hw : w ⬝ᵥ w = 1) :
    Radial k (put t w) :=
  RadialVar3.radialVar r hw

omit [Spots F E] in
theorem Radial.det_wall (hr : Radial k (put t w)) (hw : w ⬝ᵥ w = 1) :
    (wall k t w).det = (k (put t w)).det := by
  rw [← pt_zero] at hr
  rw [wall, gamma_tg, ← det_of_col ((radial_pack zero_abs hw).mp hr),
    pack_box, box_det hw, rad_zero, co_zero, pt_zero]
  norm_num [slope]

theorem MetricSide.wall_ne (hk : MetricSide k (put t w))
    (hw : w ⬝ᵥ w = 1) (r : Radial3 k t w) :
    (wall k t w).det ≠ 0 := by
  rw [(r.radial hw).det_wall hw]
  exact hk.det_ne

end

theorem Quiet.cubicTF (q : Quiet h t w) (hw : w ⬝ᵥ w = 1) (hh : niceM h (put t w))
    (hr : Radial k (put t w)) (hs : (k (put t w)).IsSymm) (hd : (k (put t w)).det ≠ 0) :
    CubicTF k h t w ↔ EE.pair (k (put t w))⁻¹ (rayCoefM 3 h t w) = 0 := by
  have dne : (gamma k 0 t w).det ≠ 0 := show (FG.wall k t w).det ≠ 0 by
    rwa [hr.det_wall hw]
  have eb := Radial.pack_border (k := k) (t := t)
    (by rwa [pt_zero]) zero_abs hw (by rwa [pt_zero])
  rw [pack_box, pt_zero] at eb
  rw [← pair_box zero_abs hw hd, eb, border_inv dne,
    ← packCoef_leading hh (q.vanish hw hh), border_pair, q.rad, zero_add]
  rfl

theorem Quiet.trace_zero (q : Quiet h t w) (qtf : CubicTF k h t w) (hw : w ⬝ᵥ w = 1)
    (hh : niceM h (put t w)) (hk : MetricSide k (put t w)) (hr : Radial k (put t w)) :
    EE.pair (k (put t w))⁻¹ (rayCoefM 3 h t w) = 0 :=
  (q.cubicTF hw hh hr (hk.isSymm (z_put hw).ge) hk.det_ne).mp qtf

/-! ## Background metric -/

section
omit [Collar.Theory] [Streets F] [Spots F F] [Spots F E] [City F] [Laws F F] [Laws F E]

theorem pos_factor (v : V3 F) : 0 < factor v :=
  div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

section
omit [LinearOrder F] [IsStrictOrderedRing F]

theorem det_base : (base E x).det = φ (-(factor (tail x) ^ 6)) := by
  have e : (g x).det = -(factor (tail x) ^ 6) := by
    rw [g, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp
    ring
  rw [← e]
  exact (RingHom.map_det ..).symm

theorem sym_base : (base E x).IsSymm :=
  (Matrix.isSymm_diagonal _).map _

theorem radial_base : Radial (base E) x := by simp [Radial, RadialVar]

end

theorem det_base_ne : (base E x).det ≠ 0 := by
  rw [det_base]
  exact (map_ne_zero _).mpr (neg_ne_zero.mpr (pow_ne_zero _ (pos_factor _).ne'))

end

theorem metric_base : EE.Spot.IsMetricAt (base E) x where
  nice := nice_base
  eventually_isSymm := Eventually.of_forall fun _ => sym_base
  det_ne := det_base_ne

theorem side_base : MetricSide (base E) x :=
  MetricSide.of_metric metric_base

theorem radial3_base (hw : w ⬝ᵥ w = 1) : Radial3 (base E) t w :=
  radial3_side hw nice_base (.of_forall fun _ => radial_base)

theorem packCoef_base_col (hw : w ⬝ᵥ w = 1) (n : ℕ) (i : Fin 4) :
    packCoef n (base E) t w i 0 = if n = 0 ∧ i = 0 then 1 else 0 := by
  let c : E := if i = 0 then 1 else 0
  have e : packCoef n (base E) t w i 0 = coeff n (fun _ : F => c) 0 :=
    coeff_congr (nice_pack_zero (k := base E) (t := t) (w := w) nice_base i 0)
      ((abs_eventually zero_abs).mono fun _ hy => (radial_pack hy hw).mp radial_base i) n
  rw [e]
  cases n with
  | zero => simp [c, coeff_zero]
  | succ _ => simp [coeff_succ_const]

theorem packCoef_base_odd (hw : w ⬝ᵥ w = 1) (hn : Odd n) :
    packCoef n (base E) t w = 0 := by
  let := Algebra.charZero_of_charZero F E
  ext i j
  let f := fun y => pack (base E) y t w i j
  have hf : niceAt f 0 := nice_pack_zero nice_base i j
  have he : coeff n f 0 = coeff n (fun y => f (-y)) 0 := by
    refine coeff_congr hf ((abs_eventually zero_abs).mono ?_) n
    intro y hy
    have hneg : |-y| < 2 := by rwa [abs_neg]
    dsimp only [f]
    rw [pack_base hy hw, pack_base hneg hw, tang_neg]
  rw [coeff_flip (f := f) (by simpa only [neg_zero] using hf), hn.neg_one_pow, neg_zero,
    neg_one_mul] at he
  exact neg_eq_self.mp he.symm

theorem coef_base_odd (hw : w ⬝ᵥ w = 1) (hn : Odd n) :
    coef n (base E) t w = 0 := by
  rw [coef_tg, packCoef_base_odd hw hn]
  rfl

/-! ## Through-order radial gauge in components -/

theorem radial3_iff (hw : w ⬝ᵥ w = 1) (hk : niceM k (put t w)) :
    Radial3 k t w ↔
      ∀ n ≤ 3, ∀ i, packCoef n k t w i 0 = if n = 0 ∧ i = 0 then 1 else 0 := by
  simp only [Radial3, RadialVar3, packCoef_sub hk nice_base,
    Matrix.sub_apply, sub_eq_zero, packCoef_base_col hw]

theorem Radial3.packCoef_block (r : Radial3 k t w) (hw : w ⬝ᵥ w = 1)
    (hk : SymSide k (put t w)) (n : ℕ) (hn : n ≤ 3) :
    packCoef n k t w = block (if n = 0 then 1 else 0) 0 0 (coef n k t w) := by
  apply sym_block (hk.packCoef hw n)
  intro i
  rw [(radial3_iff hw hk.nice).mp r n hn i]
  by_cases hi : i = 0 <;> simp [hi]

theorem RadialVar3.packCoef_block (r : RadialVar3 h t w) (hw : w ⬝ᵥ w = 1)
    (hh : SymSide h (put t w)) (n : ℕ) (hn : n ≤ 3) :
    packCoef n h t w = block 0 0 0 (coef n h t w) :=
  sym_block_zero (hh.packCoef hw n) (r n hn)

theorem RadialVar3.quiet (r : RadialVar3 h t w) (hw : w ⬝ᵥ w = 1)
    (hh : SymSide h (put t w)) (hz : ∀ n ≤ 2, coef n h t w = 0) :
    Quiet h t w := by
  refine ⟨fun n hn => ?_, r _ le_rfl⟩
  rw [r.packCoef_block hw hh n (by omega), hz n hn]
  exact (sym_block_zero (A := (0 : M4 E)) rfl (fun _ => rfl)).symm

theorem Radial3.add (rk : Radial3 k t w) (rh : RadialVar3 h t w)
    (hk : niceM k (put t w)) (hh : niceM h (put t w)) :
    Radial3 (k + h) t w := by
  rw [Radial3, add_sub_right_comm]
  exact RadialVar3.add rk rh (hk.sub nice_base) hh

theorem Radial3.sub (rk : Radial3 k t w) (rj : Radial3 j t w)
    (hk : niceM k (put t w)) (hj : niceM j (put t w)) :
    RadialVar3 (k - j) t w := by
  rw [← sub_sub_sub_cancel_right k j (base E)]
  exact RadialVar3.sub rk rj (hk.sub nice_base) (hj.sub nice_base)

/-! ## Leading strips on the wall -/

omit [Streets F] [Spots F F] [City F] [Laws F F] [Laws F E] [Collar.Theory] in
theorem stripM_put {α β : Type} {a : V4 F → Matrix α β E} (hw : w ⬝ᵥ w = 1) :
    stripM n a (put t w) = rayCoefM n a t w := by
  rw [stripM_of_zero (z_put hw), tail_put, put_zero]

theorem SymSide.stripM (hh : SymSide h x) (hx : 0 ≤ z x) (n : ℕ) :
    (FG.stripM n h x).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  exact strip_side (hh.nice j i) (hh.nice i j) hx
    (hh.symm.mono fun _ hs => hs.apply i j) n

theorem SymSide.strip (hh : SymSide h x) (ho : OrderM n h x) :
    SymSide (FG.stripM n h) x :=
  ⟨ho.strip, ((hh.eventually.filter_mono side_le).and side_pos).mono
    fun _ e => e.1.stripM e.2.le n⟩

theorem Quiet.strip_lay (q : Quiet h t w) (hw : w ⬝ᵥ w = 1)
    (hh : SymSide h (put t w)) :
    stripM 3 h (put t w) = lay 0 w (FG.coef 3 h t w) := by
  apply box_injective zero_abs hw
  rw [box_lay zero_abs hw, stripM_put hw, ← packCoef_leading hh.nice (q.vanish hw hh.nice)]
  exact q.radial3.packCoef_block hw hh 3 le_rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG
