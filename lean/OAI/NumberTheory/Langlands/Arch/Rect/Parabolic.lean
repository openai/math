module

public import OAI.NumberTheory.Langlands.Recur
public import OAI.NumberTheory.Langlands.Arch.Rect.Quant
public import OAI.NumberTheory.Langlands.Arch.Rect.Rows
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.Blocks.Volume
import OAI.NumberTheory.Langlands.AdSmooth

/-!
# Row covariance for the (m,1) step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open LieTheory.Langlands

open MGL

variable {K : Type} [NontriviallyNormedField K] {m : ℕ}

abbrev top (p : (lastBlocks m).lower K) : MGL m K :=
  (lastBlocks m).lowerProj p false

abbrev tail (p : (lastBlocks m).lower K) : MGL 1 K :=
  (lastBlocks m).lowerProj p true

lemma lower_iff (g : MGL (m+1) K) :
    g ∈ (lastBlocks m).lower K ↔ ∀ i : Fin m, g.val i.castSucc (Fin.last m) = 0 := by
  rw [Blocks.mem_lower_iff_transpose, Blocks.mem_parabolic_iff_slice]
  unfold lastBlocks
  constructor
  · intro h i
    have := congrArg (fun X => X 0 i) (h true false (by decide))
    rw [Blocks.slice_apply, coord_bin_castSucc, coord_bin_last] at this
    exact this
  · intro h i j lt
    cases i <;> cases j <;> try contradiction
    ext x y
    rw [Blocks.slice_apply, coord_bin_castSucc, coord_bin_last]
    exact h _

lemma top_entry (p : (lastBlocks m).lower K) (i j : Fin m) :
    (top p).val i j = p.val.val i.castSucc j.castSucc := by
  rw [top, Blocks.lowerProj_apply]
  unfold lastBlocks
  rw [coord_bin_castSucc, coord_bin_castSucc]

lemma rows_lower (p : (lastBlocks m).lower K) (g : MGL (m+1) K) :
    rows (p.val * g) = (top p).val * rows g := by
  rw [← rows_upper, rows_mul, rows_mul]
  suffices rows p.val = rows (upper (top p)) by rw [this]
  ext i j
  change p.val.val i.castSucc j = (upper (top p)).val i.castSucc j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [(lower_iff _).mp p.prop, upper, embedUL_apply]
    simp
  · exact (top_entry p i k).symm.trans
      (embedUL_apply_castLE (Nat.le_succ m) _ i k).symm

/-- If two row matrices are related by h, the arrows over them
are related by the lower parabolic with top-left block h. -/
lemma lower_lift (g g' : MGL (m+1) K) (h : MGL m K)
    (e : rows g' = h.val * rows g) :
    ∃ p : (lastBlocks m).lower K, g' = p.val * g ∧ h = top p := by
  have eq : rows (g' * g⁻¹) = rows (upper h) := by
    rw [rows_mul,e, ← rows_upper, ← rows_mul, mul_inv_cancel_right]
  refine ⟨⟨g'*g⁻¹, (lower_iff _).mpr (fun i => ?_)⟩, (inv_mul_cancel_right _ _).symm,
    Units.ext (Matrix.ext fun i j => ?_)⟩
  · change rows (g'*g⁻¹) _ _ = _
    rw [eq]
    change (upper h).val i.castSucc (Fin.last m) = 0
    rw [upper,embedUL_apply]
    simp
  · rw [top_entry]
    change _ = rows (g'*g⁻¹) i j.castSucc
    rw [eq]
    exact (embedUL_apply_castLE (Nat.le_succ m) _ i j).symm

lemma locus_k [LocalFld K] {X} (hx : X ∈ locus m K) :
    ∃ (k : maxK (m+1) K) (h : MGL m K), X = h.val * rows k.val := by
  obtain ⟨g,rfl⟩ := hx
  obtain ⟨p,k,rfl⟩ := (lastBlocks m).iwasawa_lower g
  exact ⟨k,_,rows_lower ..⟩

lemma det_split (p : (lastBlocks m).lower K) :
    det p.val = det (top p) * det (tail p) := by
  let q : (lastBlocks m).parabolic K :=
    ⟨_, (Blocks.mem_lower_iff_transpose _).mp p.prop⟩
  have h := (lastBlocks m).det_parabolic q
  change det (transpose p.val) = ∏ i, det (transpose ((lastBlocks m).lowerProj p i)) at h
  rw [Fintype.prod_bool, det_transpose, det_transpose, det_transpose] at h
  exact h.trans (mul_comm ..)

variable [LocalFld K]

private lemma nu_half {n : ℕ} (g : MGL n K) (d : ℕ) :
    nu (d/2) g = (Real.sqrt (detNorm g ^ d) : ℂ) := by
  have t := detNorm_pos g
  rw [nu_apply, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul t.le,
    Complex.ofReal_cpow t.le]
  push_cast; ring_nf

lemma weights (χ : LocalChar K) (p : (lastBlocks m).lower K) :
    (((lastBlocks m).lowerSpec K).half p : ℂ) * (χ (det (tail p)) : ℂ) =
      zeta m χ p.val * cost m χ (top p) := by
  have ea := detNorm_pos (top p)
  have eb := detNorm_pos (tail p)
  have hn : detNorm p.val = detNorm (top p) * detNorm (tail p) := by
    change uvol (det p.val) = _
    rw [det_split, map_mul]
    rfl
  have d : (lastBlocks m).delta ((lastBlocks m).lowerProj p) =
      detNorm (top p) / detNorm (tail p)^m := by
    unfold lastBlocks
    rw [Blocks.delta_bin, pow_one]
  rw [Blocks.lowerSpec_half,d,zeta,cost,twist_apply,twist_apply, det_split,map_mul, Units.val_mul,
    nu_neg,nu_half, ← Nat.cast_add_one, nu_half, hn, mul_pow, pow_succ, Real.sqrt_div ea.le,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have inv (x : Kˣ) : (χ⁻¹ x : ℂ) = (χ x : ℂ)⁻¹ := Units.val_inv_eq_inv_val _
  have : (χ (det (top p)) : ℂ) ≠ 0 := Units.ne_zero _
  have : (Real.sqrt (detNorm (top p) ^ m) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    positivity
  rw [inv, inv_div]
  push_cast
  field_simp

variable [IsArch K] (σ : HilbRep (MGL m K)) (χ : LocalChar K)

lemma smooth_twist (s : ℂ) : Smooth (twist (n := m) χ s) :=
  isC_monoidHom ⟨_, continuous_twist χ s⟩

abbrev lift : HilbRep (MGL (m+1) K) :=
  (lastBlocks m).lowerInd (extendLast σ χ)

abbrev sec (f : (lift σ χ).Smooth) (g : MGL (m+1) K) : σ :=
  ((lastBlocks m).lowerSpec K).sect (extendLast σ χ) f g

/-- Weighted action on smooth vectors. -/
def carry (h : MGL m K) : σ.Smooth →L[ℂ] σ.Smooth :=
  cost m χ h • σ.sρ h

lemma carry_val (h : MGL m K) (v : σ.Smooth) :
    (carry σ χ h v).val = cost m χ h • σ.ρ h v := rfl

lemma carry_mul (h h' : MGL m K) (v : σ.Smooth) :
    carry σ χ (h*h') v = carry σ χ h (carry σ χ h' v) := by
  simp [carry,mul_smul]
  rw [smul_comm]

lemma carry_one (v : σ.Smooth) : carry σ χ 1 v = v := by
  simp [carry]

variable [HasArchRecur]

def evaluate : (lift σ χ).Smooth →L[ℂ] σ.Smooth :=
  (HasArchRecur.extendLast_smooth σ χ).choose.toContinuousLinearMap.comp
    (((lastBlocks m).lowerSpec K).eval _)

def testAt (g : MGL (m+1) K) : (lift σ χ).Smooth →L[ℂ] σ.Smooth :=
  zeta m χ g⁻¹ • (evaluate σ χ).comp ((lift σ χ).sρ g)

lemma testAt_val (g : MGL (m+1) K) (f : (lift σ χ).Smooth) :
    (testAt σ χ g f).val = zeta m χ g⁻¹ • sec σ χ f g := by
  exact congrArg (zeta m χ g⁻¹ • ·) ((HasArchRecur.extendLast_smooth σ χ).choose_spec _)

open Classical in
/-- Representation of a smooth section on the rectangular frame locus. -/
def descent (X : Mat m K) : (lift σ χ).Smooth →L[ℂ] σ.Smooth :=
  if h : X ∈ locus m K then testAt σ χ h.choose else 0

lemma testAt_covariant (g g' : MGL (m+1) K) (h : MGL m K)
    (e : rows g' = h.val * rows g) (f : (lift σ χ).Smooth) :
    testAt σ χ g' f = carry σ χ h (testAt σ χ g f) := by
  obtain ⟨p,rfl,rfl⟩ := lower_lift g g' h e
  apply HilbRep.Smooth.ext
  rw [testAt_val,carry_val,testAt_val,map_smul]
  have t : sec σ χ f (p.val * g) =
      (((lastBlocks m).lowerSpec K).half p : ℂ) •
        (χ (det (tail p)) : ℂ) • σ.ρ (top p) (sec σ χ f g) :=
    ((lastBlocks m).lowerSpec K).sect_emb (extendLast σ χ) f p g
  rw [t, ← mul_smul (((lastBlocks m).lowerSpec K).half p : ℂ), weights,
    ← mul_smul, ← mul_assoc, ← map_mul, mul_inv_rev, inv_mul_cancel_right,
    mul_smul, smul_comm]

lemma descent_rows (g : MGL (m+1) K) :
    descent σ χ (rows g) = testAt σ χ g := by
  rw [descent, dite_eq_left (rows_mem g)]
  refine ContinuousLinearMap.ext fun f => ?_
  rw [testAt_covariant σ χ g _ 1 _ f, carry_one]
  simpa using (rows_mem g).choose_spec

lemma descent_left {X} (hx : X ∈ locus m K) (h : MGL m K) (f : (lift σ χ).Smooth) :
    descent σ χ (h.val * X) f = carry σ χ h (descent σ χ X f) := by
  obtain ⟨g,rfl⟩ := hx
  rw [← rows_upper, descent_rows, descent_rows]
  exact testAt_covariant σ χ g _ h (rows_upper h g) f

lemma sec_eq (f : (lift σ χ).Smooth) (g : MGL (m+1) K) :
    sec σ χ f g = zeta m χ g • (descent σ χ (rows g) f).val := by
  rw [descent_rows, testAt_val, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

end OAI.NumberTheory.Langlands.Arch.Rect
