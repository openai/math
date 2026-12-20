module

public import OAI.NumberTheory.BSD.C11.D.Surface.Spec
public import OAI.NumberTheory.BSD.C11.D.Surface.Core
public import OAI.NumberTheory.BSD.C11.G.Cross.Mat

/-!
# Surface matrices

The surface-sheet twist has matrix horizontal/vertical base plus
the graph matrices as in Core. We verify the positive-definiteness
and the formulas required, in particular for total determinant.

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
namespace OAI.NumberTheory.BSD.C11.D.Surface

open Matrix G.Cross Filter

variable {ι S κ : Type}

/-- Surface path directions. -/
def columns (x y : ι → ℤ) : Matrix ι (Fin 2) ℤ :=
  of fun i => ![x i,y i]

lemma columns_mulVec (x y : ι → ℤ) (v : Vec) :
    columns x y *ᵥ v = v 0 • x + v 1 • y := by
  ext
  simp [columns,mulVec,dotProduct,Fin.sum_univ_two,mul_comm]

def hz : Vec := ![1,0]
def vt : Vec := ![0,1]
def slant (r : ℤ) : Vec := ![r,1]

lemma columns_hz (x y : ι → ℤ) : columns x y *ᵥ hz = x := by simp [columns_mulVec,hz]
lemma columns_vt (x y : ι → ℤ) : columns x y *ᵥ vt = y := by simp [columns_mulVec,vt]
lemma columns_slant (x y : ι → ℤ) (r : ℤ) :
    columns x y *ᵥ slant r = y + r • x := by
  rw [columns_mulVec]
  change r • x + (1:ℤ) • y = _
  rw [one_smul, add_comm]

private lemma form_hz (A : Mat) : form A hz = A 0 0 := by
  simp [form,hz,mulVec,dotProduct,Fin.sum_univ_two]
private lemma form_vt (A : Mat) : form A vt = A 1 1 := by
  simp [form,vt,mulVec,dotProduct,Fin.sum_univ_two]

private lemma form_sum (v : Vec) (t : Finset κ) (A : κ → Mat) :
    form (∑ i ∈ t, A i) v = ∑ i ∈ t, form (A i) v :=
  map_sum (show Mat →+ ℤ from ⟨⟨fun M => form M v, by simp [form]⟩,
    fun _ _ => form_add ..⟩) A t

private lemma one_slant (n r : ℤ) :
    form (n • (1 : Mat)) (slant r) = n * (1 + r^2) := by
  rw [form, smul_mulVec, one_mulVec, dotProduct_smul]
  simp [slant,dotProduct,Fin.sum_univ_two,sq,add_comm]

private lemma double_sum (v : κ → Vec) (t : Finset κ) (A : Mat) :
    2 * (A + ∑ i ∈ t, transv (v i)).det =
      2 * (A.det + ∑ i ∈ t, form A (v i)) +
      ∑ i ∈ t, ∑ j ∈ t, (G.Cross.area (v i) (v j))^2 := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert i t hi ih =>
    have s : ∑ j ∈ t, (G.Cross.area (v i) (v j))^2 = ∑ j ∈ t, (G.Cross.area (v j) (v i))^2 :=
      Finset.sum_congr rfl fun j _ => by rw [area_swap, neg_sq]
    have e : ∀ M : Mat, (M + transv (v i)).det = M.det + form M (v i) :=
      fun M => by simpa using det_add_transv M (v i) 1
    simp_rw [Finset.sum_insert hi]
    rw [add_comm (transv (v i)), ← add_assoc, e, form_add, form_sum, area_self,
      s, Finset.sum_add_distrib]
    simp_rw [form_transv]
    linear_combination ih

variable [Fintype κ]

/-- Surface-sheet twist matrix. -/
def board (n : ℤ) (r : κ → ℤ) : Mat :=
  n • (1 : Mat) + ∑ i, transv (slant (r i))

lemma board_symm (n : ℤ) (r : κ → ℤ) : (board n r).IsSymm := by
  refine ((show (1 : Mat).IsSymm by simp).smul n).add ?_
  rw [Matrix.IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun _ _ => transv_sym _

lemma board_hz (n : ℤ) (r : κ → ℤ) :
    form (board n r) hz = horDeg n κ := by
  rw [board, form_add, form_hz, form_sum]
  simp [form_transv, G.Cross.area, slant, hz, horDeg]

lemma board_vt (n : ℤ) (r : κ → ℤ) :
    form (board n r) vt = verDeg n r := by
  rw [board, form_add, form_vt, form_sum]
  simp [form_transv, G.Cross.area, slant, vt, verDeg]

private lemma area_slant (r s : ℤ) : G.Cross.area (slant r) (slant s) = r - s := by
  simp [G.Cross.area, slant]

lemma board_slant (n : ℤ) (r : κ → ℤ) (i : κ) :
    form (board n r) (slant (r i)) = graphDeg n r i := by
  rw [board, form_add, one_slant, form_sum, graphDeg, graphBase, crosses]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [form_transv, area_swap, neg_sq, area_slant]

private lemma det_push (A : Mat) (B : ℕ) :
    (A + (B : ℤ) • (1 : Mat)).det =
      (B : ℤ)^2 + B * (form A hz + form A vt) + A.det := by
  rw [form_hz, form_vt]
  simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp
  ring

private lemma eventual_base (A : Mat) (h : A.IsSymm) :
    ∀ᶠ B : ℕ in atTop, (A + (B : ℤ) • (1 : Mat)).PosDef := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (-form A hz)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-(form A hz + form A vt))),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-A.det))]
    with B hb hsum hdet
  apply pd_of_det (p := hz) (h.add ((show (1 : Mat).IsSymm by simp).smul _))
  · rw [det_push]
    linarith only [hdet, mul_le_mul_of_nonneg_left (show 1 ≤ (B:ℤ) + (form A hz + form A vt)
      by omega) (Int.natCast_nonneg B)]
  · rw [form_add, form_hz (_ • _)]
    simpa using (neg_lt_iff_pos_add'.mp hb)

private lemma pd_extend (A : Mat) (h : A.PosDef) (m : ℕ+) (v : κ → Vec) :
    ((N m : ℤ) • A + ∑ i, transv (v i)).PosDef := by
  rw [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm] at h ⊢
  constructor
  · refine (h.1.smul _).add ?_
    rw [Matrix.IsSymm, transpose_sum]
    exact Finset.sum_congr rfl fun _ _ => transv_sym _
  intro p hp
  have hpos : 0 < form A p := by simpa only [star_trivial] using! h.2 hp
  rw [star_trivial, ← form, form_add, form_sum]
  simp_rw [form_transv]
  apply add_pos_of_pos_of_nonneg _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [form, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (by unfold N; positivity) hpos

variable [Fintype ι]

/-- Matrix of a summand line pulled to a surface. -/
def sliceMat (L : Lines ι S) (s : S) (P : Matrix ι (Fin 2) ℤ) : Mat :=
  Pᵀ * L.slope s * P

variable (L : Lines ι S) (s : S) (x y : ι → ℤ) (m : ℕ+) (B : ℕ) (r : κ → ℤ)
variable (P : Matrix ι (Fin 2) ℤ)

private lemma form_sliceMat (v : Vec) :
    form (sliceMat L s P) v = L.q s (P *ᵥ v) := by
  rw [form, sliceMat, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

private lemma sliceMat_symm (h : L.Good) :
    (sliceMat L s P).IsSymm := by
  rw [sliceMat, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (h s).symm.eq, Matrix.mul_assoc]

private lemma sliceMat_scaled :
    sliceMat L s ((m : ℕ) • P) = (N m : ℤ) • sliceMat L s P := by
  rw [sliceMat, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← mul_smul, sliceMat, N, sq, natCast_zsmul]

private lemma scaled_add :
    sliceMat L s ((m : ℕ) • P) + board (span m B) r =
      (N m : ℤ) • (sliceMat L s P + (B : ℤ) • (1 : Mat)) +
      ∑ i, transv (slant (r i)) := by
  rw [sliceMat_scaled, board, span, smul_add, ← mul_smul, add_assoc]

lemma eventual_pd [Fintype S] (h : L.Good) :
    ∀ᶠ B in atTop, ∀ (m : ℕ+) (κ : Type) [Fintype κ] (r : κ → ℤ) (s : S),
      (sliceMat L s ((m : ℕ) • P) + board (span m B) r).PosDef := by
  filter_upwards [eventually_all.mpr (fun s =>
    eventual_base _ (sliceMat_symm L s P h))] with B hB m _ _ r s
  rw [scaled_add]
  exact pd_extend _ (hB s) m _

private lemma det_slice (h : L.Good) :
    ((sliceMat L s (columns x y)).det : ℝ) =
      (L.q s x : ℝ) * L.q s y -
      (((L.q s (x + y) : ℝ) - L.q s x - L.q s y) / 2)^2 := by
  let A := sliceMat L s (columns x y)
  have h₁ : form A hz = L.q s x :=
    (form_sliceMat ..).trans (congrArg _ (columns_hz ..))
  have h₂ : form A vt = L.q s y :=
    (form_sliceMat ..).trans (congrArg _ (columns_vt ..))
  have h₃ : form A ![1,1] = L.q s (x+y) := by
    simp [A, form_sliceMat, columns_mulVec]
  have hs : A 1 0 = A 0 1 := (sliceMat_symm L s _ h).apply 0 1
  change (A.det : ℝ) = _
  rw [← h₁, ← h₂, ← h₃, form_hz, form_vt, det_fin_two]
  simp [form, dotProduct, mulVec, Fin.sum_univ_two, hs]
  ring

private lemma det_total :
    let A := sliceMat L s (columns x y)
    let T := sliceMat L s ((m : ℕ) • columns x y) + board (span m B) r
    2 * T.det =
      2 * ((N m : ℤ)^2 * ((B : ℤ)^2 + B * (L.q s x + L.q s y) + A.det) +
        ∑ i, (N m : ℤ) * (L.q s (y + r i • x) + B * (1 + (r i)^2))) +
      ∑ i, ∑ j, (r i - r j)^2 := by
  dsimp only
  rw [scaled_add, double_sum, det_smul, Fintype.card_fin, det_push,
    form_sliceMat, form_sliceMat, columns_hz, columns_vt]
  have hform (M : Mat) (v : Vec) : form ((N m : ℤ) • M) v = (N m : ℤ) * form M v := by
    rw [form, smul_mulVec, dotProduct_smul, smul_eq_mul, form]
  simp_rw [area_slant, hform, form_add, one_slant, form_sliceMat, columns_slant]

variable {C : Stage} [C.Full] {V : C.Obj} [Fintype S] [AtlasGap]

lemma det_mass (g : Display V ι S) (h : L.Good) :
    (∑ s, ((sliceMat L s ((m : ℕ) • columns x y) + board (span m B) r).det : ℝ) *
      len (g.sector {s})) =
    (N m : ℝ)^2 * base (g.degree L) (g.determinant L) x y B +
      bonus r (pay (g.degree L) x y m B r) (fun _ => ⊤) := by
  have hv : len (⊤ : V.Cut) = ∑ s, len (g.sector {s}) := by
    simpa using g.len_sector_finset Finset.univ
  have ha : g.determinant L x y =
      ∑ s, (sliceMat L s (columns x y)).det * len (g.sector {s}) := by
    simp_rw [Display.determinant, fun s => det_slice L s x y h]
  have hb : (∑ i, pay (g.degree L) x y m B r i ⊤) =
      ∑ s, (∑ i, (N m : ℝ) * ((L.q s (y + r i • x) : ℝ) +
        B * (1 + (r i : ℝ)^2))) * len (g.sector {s}) := by
    simp_rw [pay, single, g.degree_d_top h, hv, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul, add_mul, mul_assoc]
  have hb' : base (g.degree L) (g.determinant L) x y B =
      ∑ s, ((B : ℝ)^2 + B * ((L.q s x : ℝ) + L.q s y) +
        (sliceMat L s (columns x y)).det) * len (g.sector {s}) := by
    rw [base, ← len_top, hv, g.degree_d_top h, g.degree_d_top h, ha,
      ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hp : pairBonus r (fun _ => (⊤ : V.Cut)) =
      ∑ s, (∑ i, ∑ j, ((r i : ℝ) - r j)^2) * len (g.sector {s}) / 2 := by
    simp_rw [pairBonus, inf_idem, ← Finset.sum_mul, hv, ← Finset.sum_div]
    rw [Finset.mul_sum]
  rw [bonus, hb, hp, hb', Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hd := congrArg (fun z : ℤ => (z : ℝ)) (det_total L s x y m B r)
  push_cast at hd ⊢
  linear_combination len (g.sector {s}) * hd / 2

end OAI.NumberTheory.BSD.C11.D.Surface
