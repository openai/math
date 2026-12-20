module
public import OAI.NumberTheory.BSD.C02.Pair.API
public import OAI.NumberTheory.BSD.C02.PriceSpace.Recovery
import OAI.NumberTheory.BSD.C02.MatMore

namespace OAI.NumberTheory.BSD.C02

noncomputable section

open Mat

variable {I : Type 1} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
variable {L : Panel a C} {R : Panel a D} {r : Rack D} {E O : Row I}

namespace Panel

/-- Equation projection of a tensor. -/
@[expose] public def equation (R : Panel a D) (x : R.T r (E + O)) : R.T r E :=
  R.post (fst a E O) x

end Panel

namespace Bilateral

variable (B : Bilateral L R)

/-- Marginal due for y alongside x. -/
@[expose] public def due (j : ℝ) (x y : R.T r (E + O)) : ℝ :=
  (B.cost j (R.overlap x y)).toReal -
    (B.cost j x).toReal - (B.cost j (R.equation y)).toReal

variable {M X : Row I}

-- Ambient rows: (M+O)+E. Shared output, and an independent block of
-- equations E inserted at the end.
private abbrev trunk (a : Atmos I K) (M O E : Row I) : Mat a (M+O+E) O :=
  inl a (M+O) E * inr a M O

private abbrev tip (a : Atmos I K) (M O E : Row I) : Mat a (M+O+E) (E+O) :=
  (inr a (M+O) E).copair (trunk a M O E)

private theorem snd_tip : snd a (M+O) E * tip a M O E = fst a E O := by
  rw [tip, trunk, mul_copair, snd_mul_inr, ← Mat.mul_assoc, snd_mul_inl, Mat.zero_mul]

private theorem tip_has_retraction (a : Atmos I K) (M O E : Row I) :
    ∃ p : Mat a (E+O) (M+O+E), p.Integral ∧ p * tip a M O E = 1 := by
  refine ⟨(snd a (M+O) E).pair (snd a M O * fst a (M+O) E),
    integral_snd.pair (integral_snd.mul integral_fst), ?_⟩
  rw [pair_mul, snd_tip, tip, trunk, mul_copair,
    Mat.mul_assoc, fst_mul_inr, Mat.mul_zero,
    ← Mat.mul_assoc _ (inl a (M+O) E),
    Mat.mul_assoc _ (fst a (M+O) E), fst_mul_inl, Mat.mul_one, snd_mul_inr]
  exact pair_fst_snd

variable [CharZero K] [a.Air] [api : PairAPI] [B.Sound]
include api
variable {j : ℝ}

private theorem cost_tip (hj : 0 < j) (h : Row.Match a.U (E+O) (M+O+E))
    (x : R.T r (E+O)) :
    B.cost j (R.post (tip a M O E) x) = B.cost j x := by
  obtain ⟨_,hp,hpf⟩ := tip_has_retraction a M O E
  exact B.effects.cost_post hj h
    (integral_inr.copair (integral_inl.mul integral_inr)) hp hpf x

private theorem grade_tip (hj : 0 < j) (h : Row.Match a.U (M+O) E)
    (z : R.T r (M+O)) (x : R.T r (E+O)) :
    B.cost j z + B.cost j (R.equation x) ≤
      B.cost j (R.post (inl a _ _) z ⊔ R.post (tip a M O E) x) := by
  have hs : R.post (snd a _ _) (R.post (inl a _ _) z ⊔ R.post (tip a M O E) x)
      = R.equation x := by
    rw [R.post_sup, ← R.post_mul, ← R.post_mul,
      snd_mul_inl, snd_tip, R.post_zero, bot_sup_eq]
    rfl
  rw [← hs]
  exact B.effects.cost_grade hj h le_sup_left

-- Realize packed branches on a common ambient row. If output maps agree,
-- packing factors through the overlap.
private theorem pack_le (hj : 0 < j) (h : Row.Match a.U (E+E+O) X)
    (x y : R.T r (E+O)) {m n : Mat a X (E+O)}
    (hm : m.Integral) (hn : n.Integral)
    (hagree : m * inr a E O = n * inr a E O) :
    B.cost j (R.post m x ⊔ R.post n y) ≤ B.cost j (R.overlap x y) := by
  let f := ((m * inl a E O).copair (n * inl a E O)).copair (m * inr a E O)
  have hf : f.Integral :=
    ((hm.mul integral_inl).copair (hn.mul integral_inl)).copair (hm.mul integral_inr)
  have hx : f * (inl a E E).block (1 : Mat a O O) = m := by
    unfold f
    rw [copair_mul_block, copair_mul_inl, Mat.mul_one, copair_mul_inl_inr]
  have hy : f * (inr a E E).block (1 : Mat a O O) = n := by
    unfold f
    rw [copair_mul_block, copair_mul_inr, Mat.mul_one, hagree, copair_mul_inl_inr]
  have : R.post f (R.overlap x y) = R.post m x ⊔ R.post n y := by
    rw [Panel.overlap, R.post_sup, ← R.post_mul, ← R.post_mul, hx, hy]
  rw [← this]
  exact B.effects.cost_post_le hj h hf _

private theorem grade_two (hj : 0 < j) (h : Row.Match a.U E O)
    (x y : R.T r (E+O)) :
    B.cost j x + B.cost j (R.equation y) ≤ B.cost j (R.overlap x y) := by
  refine (B.grade_tip hj h.left.symm x y).trans ?_
  refine B.pack_le hj ?_ x y integral_inl
    (integral_inr.copair (integral_inl.mul integral_inr)) (copair_mul_inr ..).symm
  exact (h.add h).right.symm.trans (h.right.trans h.left.symm.left)

private theorem grade_three (hj : 0 < j) (h : Row.Match a.U E O)
    (x y z : R.T r (E+O)) :
    B.cost j y + (B.cost j (R.overlap x z) + B.cost j (R.equation y)) ≤
      B.cost j (R.overlap x y) + B.cost j (R.overlap y z) := by
  let i := inl a (E+E+O) E
  let m := i * (inl a E E).block (1 : Mat a O O)
  let n := i * (inr a E E).block (1 : Mat a O O)
  let g := tip a (E+E) O E
  have hm : m.Integral := integral_inl.mul (integral_inl.block integral_one)
  have hn : n.Integral := integral_inl.mul (integral_inr.block integral_one)
  have hg : g.Integral := integral_inr.copair (integral_inl.mul integral_inr)
  have em : m * inr a E O = g * inr a E O := by
    unfold m g tip
    rw [copair_mul_inr, Mat.mul_assoc, block_mul_inr, Mat.mul_one]
  have en : n * inr a E O = g * inr a E O := by
    unfold n g tip
    rw [copair_mul_inr, Mat.mul_assoc, block_mul_inr, Mat.mul_one]
  have h₃ : Row.Match a.U (E+E+O) E :=
    (h.add h).right.symm.trans h.symm
  have gy : B.cost j (R.post g y) = B.cost j y :=
    B.cost_tip hj (h.left.symm.trans h₃.right) y
  let t := R.post m x
  let u := R.post g y
  let v := R.post n z
  have grade : B.cost j (R.overlap x z) + B.cost j (R.equation y) ≤
      B.cost j (t ⊔ v ⊔ u) := by
    have join_xz : R.post i (R.overlap x z) = t ⊔ v := by
      rw [Panel.overlap, R.post_sup, ← R.post_mul, ← R.post_mul]
    rw [← join_xz]
    exact B.grade_tip hj h₃ (R.overlap x z) y
  rw [← gy]
  apply (add_le_add le_rfl grade).trans
  apply le_trans _ (add_le_add
    (B.pack_le hj h₃.left x y hm hg em)
    (B.pack_le hj h₃.left y z hg hn en.symm))
  change B.cost j u + B.cost j (t ⊔ v ⊔ u) ≤ B.cost j (t ⊔ u) + B.cost j (u ⊔ v)
  rw [sup_assoc, sup_comm v, sup_comm t (u ⊔ v), sup_comm t u]
  exact B.effects.cost_dim hj le_sup_left _

public theorem cost_equation_ne_top (hj : 0 < j) (h : Row.Match a.U E O)
    {x : R.T r (E+O)} (hx : B.cost j x ≠ ⊤) : B.cost j (R.equation x) ≠ ⊤ :=
  ((B.effects.cost_post_le hj h.left.symm integral_fst x).trans_lt
    (lt_top_iff_ne_top.mpr hx)).ne

public theorem cost_overlap_ne_top (hj : 0 < j) (h : Row.Match a.U E O)
    {x y : R.T r (E+O)} (hx : B.cost j x ≠ ⊤) (hy : B.cost j y ≠ ⊤) :
    B.cost j (R.overlap x y) ≠ ⊤ := by
  have h' := h.right.symm.trans (h.add h).right
  have : B.cost j (R.overlap x y) ≤ B.cost j x + B.cost j y :=
    (B.effects.cost_fold hj _ _).trans <| add_le_add
      (B.effects.cost_post_le hj h' (integral_inl.block integral_one) x)
      (B.effects.cost_post_le hj h' (integral_inr.block integral_one) y)
  exact (this.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hx, hy⟩))).ne

public theorem due_nonneg (hj : 0 < j) (h : Row.Match a.U E O)
    {x y : R.T r (E+O)} (hx : B.cost j x ≠ ⊤) (hy : B.cost j y ≠ ⊤) :
    0 ≤ B.due j x y := by
  have := ENNReal.toReal_mono (B.cost_overlap_ne_top hj h hx hy) (B.grade_two hj h x y)
  rw [ENNReal.toReal_add hx (B.cost_equation_ne_top hj h hy)] at this
  unfold due
  linarith only [this]

public theorem due_triangle (hj : 0 < j) (h : Row.Match a.U E O)
    {x y z : R.T r (E+O)} (hx : B.cost j x ≠ ⊤) (hy : B.cost j y ≠ ⊤)
    (hz : B.cost j z ≠ ⊤) :
    B.due j x z ≤ B.due j x y + B.due j y z := by
  have hxy := B.cost_overlap_ne_top hj h hx hy
  have hxz := B.cost_overlap_ne_top hj h hx hz
  have hyz := B.cost_overlap_ne_top hj h hy hz
  have hy' := B.cost_equation_ne_top hj h hy
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩) (B.grade_three hj h x y z)
  rw [ENNReal.toReal_add hxy hyz, ENNReal.toReal_add hy (ENNReal.add_ne_top.mpr ⟨hxz, hy'⟩),
    ENNReal.toReal_add hxz hy'] at this
  unfold due
  linarith only [this]

end Bilateral

/-! ## Permuting equations and outputs, or adding a spectator -/

variable {F Y Z : Row I} {r' : Rack D}
namespace Panel
variable (R)

public abbrev rebin (e : Row.Iso E F) : R.T r E → R.T r F :=
  R.post (perm a e)

@[expose] public def widen (x : R.T r (E+O)) (z : R.T r' Z) : R.T (r*r') (E*Z+O*Z) :=
  R.rebin (Row.sumProd E O Z) (R.ten x z)

public theorem rebin_refl (x : R.T r E) : R.rebin (.refl E) x = x := by
  rw [rebin, perm_refl, R.post_one]

public theorem rebin_twice (e : Row.Iso E F) (f : Row.Iso F Y) (x : R.T r E) :
    R.rebin f (R.rebin e x) = R.rebin (e.trans f) x := by
  rw [rebin, rebin, ← R.post_mul, perm_mul_perm]

public theorem rebin_twice_eq (e : Row.Iso E F) (f : Row.Iso F Y) (g : Row.Iso E Y)
    (x : R.T r E) (h : ∀ i j, f i (e i j) = g i j) :
    R.rebin f (R.rebin e x) = R.rebin g x := by
  have : e.trans f = g := funext fun i => Equiv.ext (h i)
  rw [R.rebin_twice, this]

public theorem equation_rebin (e : Row.Iso E F) (g : Row.Iso O Y) (x : R.T r (E+O)) :
    R.equation (R.rebin (e.sum g) x) = R.rebin e (R.equation x) := by
  rw [equation, rebin, perm_sum, ← R.post_mul, fst_mul_block, R.post_mul]
  rfl

public theorem overlap_rebin (e f : Row.Iso E F) (g : Row.Iso O Y) (x y : R.T r (E+O)) :
    R.overlap (R.rebin (e.sum g) x) (R.rebin (f.sum g) y) =
      R.rebin ((e.sum f).sum g) (R.overlap x y) := by
  simp only [overlap, rebin, perm_sum, R.post_sup, ← R.post_mul, block_mul_block,
    block_mul_inl, block_mul_inr, Mat.mul_one, Mat.one_mul]

private theorem left_proj :
    fst a (E*Z) (O*Z) * perm a (Row.sumProd E O Z) = (fst a E O).kron 1 := by
  ext i ⟨x,y⟩ ⟨x' | x', y'⟩
  · rw [mul_perm_apply]
    change (1 : Mat a (E*Z) (E*Z)) i (x,y) (x',y') =
      ((1 : Mat a E E).kron (1 : Mat a Z Z)) i (x,y) (x',y')
    rw [kron_one]
  · rw [mul_perm_apply]
    change (0 : K) = 0 * _
    simp

private theorem right_proj :
    snd a (E*Z) (O*Z) * perm a (Row.sumProd E O Z) = (snd a E O).kron 1 := by
  ext i ⟨x,y⟩ ⟨x' | x', y'⟩
  · rw [mul_perm_apply]
    change (0 : K) = 0 * _
    simp
  · rw [mul_perm_apply]
    change (1 : Mat a (O*Z) (O*Z)) i (x,y) (x',y') =
      ((1 : Mat a O O).kron (1 : Mat a Z Z)) i (x,y) (x',y')
    rw [kron_one]

private theorem left_inc :
    perm a (Row.sumProd E O Z) * (inl a E O).kron (1 : Mat a Z Z) = inl a (E*Z) (O*Z) := by
  apply pair_ext
  · rw [← Mat.mul_assoc, left_proj, kron_mul_kron, Mat.one_mul,
      fst_mul_inl, fst_mul_inl, kron_one]
  · rw [← Mat.mul_assoc, right_proj, kron_mul_kron, snd_mul_inl, snd_mul_inl, zero_kron]

private theorem right_inc :
    perm a (Row.sumProd E O Z) * (inr a E O).kron (1 : Mat a Z Z) = inr a (E*Z) (O*Z) := by
  apply pair_ext
  · rw [← Mat.mul_assoc, left_proj, kron_mul_kron, fst_mul_inr, fst_mul_inr, zero_kron]
  · rw [← Mat.mul_assoc, right_proj, kron_mul_kron, Mat.one_mul,
      snd_mul_inr, snd_mul_inr, kron_one]

private theorem diag (m : Mat a F E) (n : Mat a Y O) :
    (m.kron (1 : Mat a Z Z)).block (n.kron (1 : Mat a Z Z)) * perm a (Row.sumProd E O Z) =
      perm a (Row.sumProd F Y Z) * (m.block n).kron (1 : Mat a Z Z) := by
  apply pair_ext
  · rw [← Mat.mul_assoc, fst_mul_block, Mat.mul_assoc, left_proj,
      ← Mat.mul_assoc _ (perm a (Row.sumProd F Y Z)), left_proj,
      kron_mul_kron, kron_mul_kron, fst_mul_block]
  · rw [← Mat.mul_assoc, snd_mul_block, Mat.mul_assoc, right_proj,
      ← Mat.mul_assoc _ (perm a (Row.sumProd F Y Z)), right_proj,
      kron_mul_kron, kron_mul_kron, snd_mul_block]

public theorem equation_widen (x : R.T r (E+O)) (z : R.T r' Z) :
    R.equation (R.widen x z) = R.ten (R.equation x) z := by
  simp only [equation, widen, rebin, ← R.post_mul, left_proj, R.post_kron_ten, R.post_one]

public theorem widen_post (m : Mat a F E) (n : Mat a Y O)
    (x : R.T r (E+O)) (z : R.T r' Z) :
    R.widen (R.post (m.block n) x) z =
      R.post ((m.kron 1).block (n.kron 1)) (R.widen x z) := by
  rw [widen, widen, rebin, rebin, ← R.post_mul, diag, R.post_mul,
    R.post_kron_ten, R.post_one]

public theorem widen_rebin (e : Row.Iso E F) (g : Row.Iso O Y)
    (x : R.T r (E+O)) (z : R.T r' Z) :
    R.widen (R.rebin (e.sum g) x) z =
      R.rebin ((e.prod (.refl Z)).sum (g.prod (.refl Z))) (R.widen x z) := by
  simp only [rebin, perm_sum, R.widen_post, perm_prod, perm_refl]

private theorem widen_sup (x y : R.T r (E+O)) (z : R.T r' Z) :
    R.widen (x ⊔ y) z = R.widen x z ⊔ R.widen y z := by
  simp only [widen, rebin, R.ten_sup_left, R.post_sup]

public theorem overlap_widen (x y : R.T r (E+O)) (z : R.T r' Z) :
    R.overlap (R.widen x z) (R.widen y z) =
      R.rebin ((Row.sumProd E E Z).sum (.refl _)) (R.widen (R.overlap x y) z) := by
  simp only [overlap, R.widen_sup, R.widen_post, rebin, perm_sum, perm_refl,
    R.post_sup, ← R.post_mul, block_mul_block, kron_one, Mat.one_mul, left_inc, right_inc]

end Panel

namespace Bilateral

variable [CharZero K] [a.Air] [api : PairAPI] (B : Bilateral L R) [B.Sound] {j : ℝ}
include api

public theorem cost_rebin (hj : 0 < j) (e : Row.Iso E F) (x : R.T r E) :
    B.cost j (R.rebin e x) = B.cost j x :=
  B.effects.cost_perm hj e x

public theorem due_rebin (hj : 0 < j) (e f : Row.Iso E F) (g : Row.Iso O Y)
    (x y : R.T r (E+O)) :
    B.due j (R.rebin (e.sum g) x) (R.rebin (f.sum g) y) = B.due j x y := by
  simp only [due, R.overlap_rebin, R.equation_rebin, B.cost_rebin hj]

public theorem cost_widen (hj : 0 < j) (x : R.T r (E+O))
    {z : R.T r' Z} (hz : B.Q j (L.o 1 Z) z = 1) :
    B.cost j (R.widen x z) = B.cost j x * ENNReal.ofReal (Row.wt a.U Z) := by
  rw [Panel.widen, B.cost_rebin hj, B.effects.cost_spectator hj x hz]

public theorem due_widen (hj : 0 < j) (x y : R.T r (E+O))
    {z : R.T r' Z} (hz : B.Q j (L.o 1 Z) z = 1) :
    B.due j (R.widen x z) (R.widen y z) = B.due j x y * Row.wt a.U Z := by
  simp only [due, R.overlap_widen, R.equation_widen, B.cost_rebin hj,
    B.cost_widen hj _ hz, B.effects.cost_spectator hj _ hz, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Row.wt_pos ..).le]
  ring

end Bilateral
end
end OAI.NumberTheory.BSD.C02
