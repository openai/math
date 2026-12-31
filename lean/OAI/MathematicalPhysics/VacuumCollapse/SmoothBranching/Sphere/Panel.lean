module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO.SO
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Panels and angular frames

Calculus for the two-chamber constructions of SB Xb, Aa, and Io1.2.
A `Panel` is an identification of an open region in spacetime with a radial-time
domain times the sphere. No assumptions in the definition; `Panel.RegularAt`
packages pointwise smoothness and nondegeneracy.

An oriented frame `g : SO` over the sphere determines local coordinates, using
centered stereographic coordinates on the sphere. The `frame` of the panel at
`(t,g)` is the Jacobian at the center. It recovers the Jacobian off center via an
explicit angular scale matrix. We describe tensor fields by components in frames,
with a transition rule between two frames over the same point of the sphere.
Smoothness of a tensor field is equivalent to smoothness of its encoded field
(in a single stereo section).

The product metric model (at a frame) is `baseMat q`: in line element notation,
`2 q ds² − 2 ds dy + round`. We often also allow an overall conformal factor.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Coordinate splitting -/

def pack4 (s y : ℝ) (ξ : V 2) : V 4 := tx s (tx y ξ)

def head2 (z : V 4) : ℝ × ℝ := (z 0, z 1)

def tail2 (z : V 4) : V 2 := sp (sp z)

def center4 (t : ℝ × ℝ) : V 4 := pack4 t.1 t.2 0

def packCLE : ((ℝ × ℝ) × V 2) ≃L[ℝ] V 4 :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ (V 2)).trans <|
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (txCLE 2)).trans (txCLE 3)

theorem packCLE_apply (z) : packCLE z = pack4 z.1.1 z.1.2 z.2 := rfl

theorem packCLE_symm_apply (z) : packCLE.symm z = (head2 z, tail2 z) := rfl

@[simp] theorem pack4_tail2 (z : V 4) : pack4 (z 0) (z 1) (tail2 z) = z :=
  packCLE.apply_symm_apply z

@[simp] theorem pack4_head2 (z : V 4) :
    pack4 (head2 z).1 (head2 z).2 (tail2 z) = z := pack4_tail2 z

@[elab_as_elim] theorem pack4_cases {C : V 4 → Prop}
    (h : ∀ s y ξ, C (pack4 s y ξ)) (z : V 4) : C z :=
  pack4_tail2 z ▸ h (z 0) (z 1) (tail2 z)

section
variable (s y : ℝ) (ξ : V 2) (u v : ℝ) (ζ : V 2)

@[simp] theorem pack4_zero : pack4 s y ξ 0 = s := rfl

@[simp] theorem pack4_one : pack4 s y ξ 1 = y := rfl

@[simp] theorem pack4_two : pack4 s y ξ 2 = ξ 0 := rfl

@[simp] theorem pack4_three : pack4 s y ξ 3 = ξ 1 := rfl

@[simp] theorem head2_pack4 : head2 (pack4 s y ξ) = (s,y) := rfl

@[simp] theorem tail2_pack4 : tail2 (pack4 s y ξ) = ξ :=
  congrArg Prod.snd (packCLE.symm_apply_apply ((s,y),ξ))

theorem pack4_succ_succ (i : Fin 2) : pack4 s y ξ i.succ.succ = ξ i :=
  congrFun (tail2_pack4 s y ξ) i

theorem pack4_inj : pack4 s y ξ = pack4 u v ζ ↔ s = u ∧ y = v ∧ ξ = ζ := by
  change packCLE ((s,y),ξ) = packCLE ((u,v),ζ) ↔ _
  rw [packCLE.injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq, and_assoc]

@[simp] theorem pack4_zero_zero_zero : pack4 0 0 0 = 0 := packCLE.map_zero

theorem add_pack4 :
    pack4 s y ξ + pack4 u v ζ = pack4 (s + u) (y + v) (ξ + ζ) :=
  (map_add packCLE ((s,y),ξ) ((u,v),ζ)).symm

theorem neg_pack4 : -pack4 s y ξ = pack4 (-s) (-y) (-ξ) :=
  (map_neg packCLE ((s,y),ξ)).symm

theorem sub_pack4 :
    pack4 s y ξ - pack4 u v ζ = pack4 (s - u) (y - v) (ξ - ζ) :=
  (map_sub packCLE ((s,y),ξ) ((u,v),ζ)).symm

theorem smul_pack4 : u • pack4 s y ξ = pack4 (u*s) (u*y) (u • ξ) :=
  (map_smul packCLE u ((s,y),ξ)).symm

theorem dot_pack4 :
    pack4 s y ξ ⬝ᵥ pack4 u v ζ = s*u + y*v + ξ ⬝ᵥ ζ := by
  rw [dotProduct, Fin.sum_univ_four, dotProduct, Fin.sum_univ_two, ← add_assoc _ (ξ 0 * _)]
  rfl

theorem single_pack4_zero : Pi.single 0 s = pack4 s 0 0 := by
  rw [pack4, tx_zero_zero, tx_single_zero]

theorem single_pack4_one : Pi.single 1 y = pack4 0 y 0 := by
  rw [pack4, tx_single_zero, tx_single_succ]; rfl

theorem single_pack4_succ_succ (i : Fin 2) :
    Pi.single i.succ.succ s = pack4 0 0 (Pi.single i s) := by
  rw [pack4, tx_single_succ, tx_single_succ]

@[simp] theorem head2_center4 (t) : head2 (center4 t) = t := rfl

@[simp] theorem tail2_center4 (t) : tail2 (center4 t) = 0 := tail2_pack4 ..

end

variable {n k : ℕ∞ω}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def head2L : V 4 →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ..).comp packCLE.symm.toContinuousLinearMap

def tail2L : V 4 →L[ℝ] V 2 :=
  (ContinuousLinearMap.snd ..).comp packCLE.symm.toContinuousLinearMap

theorem contDiff_head2 : ContDiff ℝ k head2 := head2L.contDiff

theorem contDiff_tail2 : ContDiff ℝ k tail2 := tail2L.contDiff

theorem contDiff_center4 : ContDiff ℝ k center4 :=
  packCLE.contDiff.comp (contDiff_id.prodMk contDiff_const)

section
variable {s y : E → ℝ} {ξ : E → V 2} {z : E → V 4} {x : E}

protected theorem Extensions.ContDiff.pack4 (hs : ContDiff ℝ k s) (hy : ContDiff ℝ k y)
    (hξ : ContDiff ℝ k ξ) :
    ContDiff ℝ k (fun u => pack4 (s u) (y u) (ξ u)) :=
  hs.tx (hy.tx hξ)

protected theorem Extensions.ContDiffAt.pack4 (hs : ContDiffAt ℝ k s x) (hy : ContDiffAt ℝ k y x)
    (hξ : ContDiffAt ℝ k ξ x) :
    ContDiffAt ℝ k (fun u => pack4 (s u) (y u) (ξ u)) x :=
  hs.tx (hy.tx hξ)

protected theorem Extensions.ContDiffAt.head2 (h : ContDiffAt ℝ k z x) :
    ContDiffAt ℝ k (fun u => head2 (z u)) x :=
  contDiff_head2.contDiffAt.comp x h

protected theorem Extensions.ContDiffAt.tail2 (h : ContDiffAt ℝ k z x) :
    ContDiffAt ℝ k (fun u => tail2 (z u)) x :=
  contDiff_tail2.contDiffAt.comp x h

end

section
variable {s y : ℝ → ℝ} {ξ : ℝ → V 2} {z : ℝ → V 4}
  {s' y' : ℝ} {ξ' : V 2} {z' : V 4} {x : ℝ} {I : Set ℝ}

protected theorem Extensions.HasDerivAt.pack4 (hs : HasDerivAt s s' x)
    (hy : HasDerivAt y y' x) (hξ : HasDerivAt ξ ξ' x) :
    HasDerivAt (fun u => pack4 (s u) (y u) (ξ u)) (pack4 s' y' ξ') x :=
  hs.tx (hy.tx hξ)

protected theorem Extensions.HasDerivAt.head2 (h : HasDerivAt z z' x) :
    HasDerivAt (fun u => head2 (z u)) (head2 z') x :=
  head2L.hasFDerivAt.comp_hasDerivAt x h

protected theorem Extensions.HasDerivAt.tail2 (h : HasDerivAt z z' x) :
    HasDerivAt (fun u => tail2 (z u)) (tail2 z') x :=
  tail2L.hasFDerivAt.comp_hasDerivAt x h

protected theorem Extensions.HasDerivWithinAt.pack4 (hs : HasDerivWithinAt s s' I x)
    (hy : HasDerivWithinAt y y' I x) (hξ : HasDerivWithinAt ξ ξ' I x) :
    HasDerivWithinAt (fun u => pack4 (s u) (y u) (ξ u)) (pack4 s' y' ξ') I x :=
  hs.tx (hy.tx hξ)

protected theorem Extensions.HasDerivWithinAt.head2 (h : HasDerivWithinAt z z' I x) :
    HasDerivWithinAt (fun u => head2 (z u)) (head2 z') I x :=
  head2L.hasFDerivAt.comp_hasDerivWithinAt x h

protected theorem Extensions.HasDerivWithinAt.tail2 (h : HasDerivWithinAt z z' I x) :
    HasDerivWithinAt (fun u => tail2 (z u)) (tail2 z') I x :=
  tail2L.hasFDerivAt.comp_hasDerivWithinAt x h

end

/-! ## Block matrices -/

/-- Block diagonal, with explicit entries in the upper block. -/
def blocks (a b c d : ℝ) (M : Mat 2 2) : Mat 4 4 :=
  of (Fin.cases (pack4 a b 0) (Fin.cases (pack4 c d 0) (fun i => pack4 0 0 (M.row i))))

section

variable (a b c d : ℝ) (M : Mat 2 2)

theorem blocks_zero : (blocks a b c d M).row 0 = pack4 a b 0 := rfl

theorem blocks_one : (blocks a b c d M).row 1 = pack4 c d 0 := rfl

theorem blocks_succ_succ (i : Fin 2) :
    (blocks a b c d M).row i.succ.succ = pack4 0 0 (M.row i) := by
  fin_cases i <;> rfl

private theorem all4 {C : Fin 4 → Prop} (h₀ : C 0) (h₁ : C 1)
    (h : ∀ (i : Fin 2), C i.succ.succ) : ∀ i, C i :=
  Fin.cases h₀ (Fin.cases h₁ h)

theorem blocks_mulVec (s y : ℝ) (w : V 2) :
    blocks a b c d M *ᵥ pack4 s y w =
    pack4 (a*s + b*y) (c*s + d*y) (M *ᵥ w) := by
  change (fun i => (blocks a b c d M).row i ⬝ᵥ pack4 s y w) = _
  refine funext (all4 ?_ ?_ (fun i => ?_))
  · rw [blocks_zero, dot_pack4, zero_dotProduct, add_zero, pack4_zero]
  · rw [blocks_one, dot_pack4, zero_dotProduct, add_zero, pack4_one]
  · rw [blocks_succ_succ, dot_pack4, zero_mul, zero_mul, zero_add, zero_add, pack4_succ_succ]
    rfl

theorem ext_mulVec_pack4 {A B : Mat 4 4}
    (h : ∀ s y w, A *ᵥ pack4 s y w = B *ᵥ pack4 s y w) : A = B :=
  ext_of_mulVec_single (fun i => pack4_cases h (Pi.single i 1))

theorem bil_blocks (s y : ℝ) (w : V 2) (s' y' : ℝ) (w' : V 2) :
    bil (blocks a b c d M) (pack4 s y w) (pack4 s' y' w') =
      s*(a*s' + b*y') + y*(c*s' + d*y') + bil M w w' := by
  rw [bil, blocks_mulVec, dot_pack4]; rfl

theorem transpose_blocks :
    (blocks a b c d M)ᵀ = blocks a c b d Mᵀ := by
  refine bil_ext ?_
  refine fun v => pack4_cases (fun s y w => ?_) v
  refine fun v => pack4_cases (fun s' y' w' => ?_) v
  rw [bil_transpose, bil_blocks, bil_blocks, bil_transpose]
  rarith

theorem smul_blocks (r : ℝ) :
    r • blocks a b c d M = blocks (r*a) (r*b) (r*c) (r*d) (r • M) := by
  refine ext_mulVec_pack4 fun s y w => ?_
  rw [smul_mulVec, blocks_mulVec, blocks_mulVec, smul_pack4, smul_mulVec]
  simp only [mul_add, ← _root_.mul_assoc]

variable (a' b' c' d' : ℝ) (N : Mat 2 2)

theorem blocks_add :
    blocks (a+a') (b+b') (c+c') (d+d') (M+N) =
    blocks a b c d M + blocks a' b' c' d' N := by
  refine ext_mulVec_pack4 fun s y w => ?_
  rw [blocks_mulVec, add_mulVec, add_mulVec, blocks_mulVec, blocks_mulVec, add_pack4]
  exact pack4_inj .. |>.mpr ⟨by rarith, by rarith, rfl⟩

theorem blocks_mul :
    blocks a b c d M * blocks a' b' c' d' N =
    blocks (a*a' + b*c') (a*b' + b*d') (c*a' + d*c') (c*b' + d*d') (M*N) := by
  refine ext_mulVec_pack4 fun s y w => ?_
  rw [← mulVec_mulVec, blocks_mulVec, blocks_mulVec, blocks_mulVec, mulVec_mulVec]
  exact pack4_inj .. |>.mpr ⟨by rarith, by rarith, rfl⟩

theorem det_blocks :
    (blocks a b c d M).det = (a*d - b*c) * M.det := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have he : (blocks a b c d M).submatrix e e = fromBlocks !![a,b;c,d] 0 0 M := by
    ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> rfl
  rw [← det_submatrix_equiv_self e, he, det_fromBlocks_zero₂₁, det_fin_two_of]

end

def blocksL : (ℝ × ℝ × ℝ × ℝ × Mat 2 2) →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun (a,b,c,d,M) => blocks a b c d M
      map_add' := fun _ _ => blocks_add ..
      map_smul' := fun _ _ => (smul_blocks ..).symm }

theorem blocksL_apply (a b c d : ℝ) (M : Mat 2 2) :
    blocksL (a,b,c,d,M) = blocks a b c d M := rfl

theorem blocks_zero_eq : blocks 0 0 0 0 0 = 0 := blocksL.map_zero

theorem blocks_one_eq : blocks 1 0 0 1 1 = 1 := by
  refine ext_mulVec_pack4 fun s y w => ?_
  simp [blocks_mulVec]

theorem contDiff_blocks {a b c d : E → ℝ} {M : E → Mat 2 2}
    (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) (hc : ContDiff ℝ k c)
    (hd : ContDiff ℝ k d) (hM : ContDiff ℝ k M) :
    ContDiff ℝ k (fun x => blocks (a x) (b x) (c x) (d x) (M x)) :=
  blocksL.contDiff.comp (ha.prodMk (hb.prodMk (hc.prodMk (hd.prodMk hM))))

def angBlock (M : Mat 2 2) : Mat 4 4 := blocks 1 0 0 1 M

theorem contDiff_angBlock : ContDiff ℝ k angBlock :=
  contDiff_blocks contDiff_const contDiff_const contDiff_const contDiff_const contDiff_id

section
variable (M N : Mat 2 2)

@[simp] theorem angBlock_one : angBlock 1 = 1 := blocks_one_eq

theorem angBlock_mul : angBlock (M*N) = angBlock M * angBlock N := by
  simp [angBlock, blocks_mul]

theorem transpose_angBlock : (angBlock M)ᵀ = angBlock Mᵀ :=
  transpose_blocks ..

theorem angBlock_mulVec (s y : ℝ) (w : V 2) :
    angBlock M *ᵥ pack4 s y w = pack4 s y (M *ᵥ w) := by
  simp [angBlock, blocks_mulVec]

theorem det_angBlock : (angBlock M).det = M.det := by
  simp [angBlock, det_blocks]

theorem pull_blocks_angBlock (a b c d : ℝ) :
    pull (blocks a b c d N) (angBlock M) = blocks a b c d (pull N M) := by
  simp [pull, angBlock, transpose_blocks, blocks_mul]

end

/-- Product model (angular components in orthonormal frame). -/
def baseMat (q : ℝ) : Mat 4 4 := blocks (2*q) (-1) (-1) 0 1

theorem contDiff_baseMat : ContDiff ℝ k baseMat :=
  contDiff_blocks (contDiff_const.mul contDiff_id) contDiff_const contDiff_const
    contDiff_const contDiff_const

section

variable (q : ℝ)

theorem det_baseMat : (baseMat q).det = -1 := by simp [baseMat, det_blocks]

theorem det_baseMat_ne : (baseMat q).det ≠ 0 := by simp [det_baseMat]

theorem symm_baseMat : (baseMat q).IsSymm := by
  rw [Matrix.IsSymm, baseMat, transpose_blocks, transpose_one]

theorem baseMat_mulVec (s y : ℝ) (w : V 2) :
    baseMat q *ᵥ pack4 s y w = pack4 (2*q*s - y) (-s) w := by
  simp [baseMat, blocks_mulVec, sub_eq_add_neg]

theorem inv_baseMat : (baseMat q)⁻¹ = blocks 0 (-1) (-1) (-2*q) 1 := by
  apply Matrix.inv_eq_left_inv
  simp [baseMat, blocks_mul, blocks_one_eq]

theorem inv_baseMat_mulVec (s y : ℝ) (w : V 2) :
    (baseMat q)⁻¹ *ᵥ pack4 s y w = pack4 (-y) (-s - 2*q*y) w := by
  simp [inv_baseMat, blocks_mulVec, sub_eq_add_neg]

theorem bil_baseMat (s y : ℝ) (w : V 2) (s' y' : ℝ) (w' : V 2) :
    bil (baseMat q) (pack4 s y w) (pack4 s' y' w') =
      2*q*s*s' - s*y' - y*s' + w ⬝ᵥ w' := by
  rw [bil, baseMat_mulVec, dot_pack4]
  rarith

theorem bil_inv_baseMat (s y : ℝ) (w : V 2) (s' y' : ℝ) (w' : V 2) :
    bil (baseMat q)⁻¹ (pack4 s y w) (pack4 s' y' w') =
      -2*q*y*y' - s*y' - y*s' + w ⬝ᵥ w' := by
  rw [bil, inv_baseMat_mulVec, dot_pack4]
  rarith

theorem pull_baseMat {M : Mat 2 2} (h : Mᵀ * M = 1) :
    pull (baseMat q) (angBlock M) = baseMat q := by
  rw [baseMat, pull_blocks_angBlock, pull, Matrix.mul_one, h]

end

/-! ## Angular transition -/

namespace SO

/-- Transition from `h` to `g` if over the same point. -/
def rel (g h : SO) : Mat 2 2 := (up g)ᵀ * up h

@[simp] theorem rel_self (g : SO) : rel g g = 1 := down_mul_up g

theorem transpose_rel (g h : SO) : (rel g h)ᵀ = rel h g := by
  rw [rel, Matrix.transpose_mul, transpose_transpose, rel]

variable {g h : SO}

theorem up_mul_rel (e : ang g = ang h) : up g * rel g h = up h := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, rel, ← mulVec_mulVec, up_down _ (by rw [e, ang_dot_up])]

theorem rel_mul_rel (f : SO) (e : ang g = ang h) :
    rel f g * rel g h = rel f h := by
  rw [rel, Matrix.mul_assoc, up_mul_rel e, rel]

theorem ortho_rel (e : ang g = ang h) : (rel g h)ᵀ * rel g h = 1 := by
  rw [transpose_rel, rel_mul_rel _ e, rel_self]

/-- Off-center coordinate lengths. -/
def zoom (ξ : V 2) : Mat 4 4 := angBlock (c ξ • 1)

theorem zoom_mulVec (ξ : V 2) (s y : ℝ) (w : V 2) :
    zoom ξ *ᵥ pack4 s y w = pack4 s y (c ξ • w) := by
  rw [zoom, angBlock_mulVec, smul_mulVec, one_mulVec]

@[simp] theorem zoom_zero : zoom 0 = 1 := by rw [zoom, c_zero, one_smul, angBlock_one]

theorem det_zoom (ξ : V 2) : (zoom ξ).det = c ξ ^ 2 := by
  rw [zoom, det_angBlock, det_smul, Fintype.card_fin, det_one, mul_one]

theorem det_zoom_ne (ξ : V 2) : (zoom ξ).det ≠ 0 := by
  rw [det_zoom]
  exact pow_ne_zero _ (c_pos ξ).ne'

theorem pull_baseMat_zoom (q : ℝ) (ξ : V 2) :
    pull (baseMat q) (zoom ξ) = blocks (2*q) (-1) (-1) 0 (c ξ ^ 2 • 1) := by
  rw [zoom, baseMat, pull_blocks_angBlock, pull_smul, pull_one]

theorem contDiff_zoom : ContDiff ℝ k zoom :=
  contDiff_angBlock.comp (contDiff_c.smul contDiff_const)

end SO

/-! ## Panels -/

/-- Spacetime identification in radial-time times sphere coordinates.
Only values on the sphere are of interest; however for differentiability we also use the
extension to an ambient neighborhood. -/
structure Panel where
  point : ℝ × ℝ → V 3 → V 4
  deriving Inhabited

namespace Panel

variable (P : Panel)

def atFrame (t : ℝ × ℝ) (g : SO) : V 4 := P.point t (SO.ang g)

/-- Stereo chart, centered at angular frame `g`. -/
def map (g : SO) (z : V 4) : V 4 := P.point (head2 z) (SO.param g (tail2 z))

def frame (t : ℝ × ℝ) (g : SO) : Mat 4 4 :=
  jacmat (P.map g) (center4 t)

/-- Encoding of a covariant tensor field in frames. -/
def read (G : V 4 → Mat 4 4) (t : ℝ × ℝ) (g : SO) : Mat 4 4 :=
  pull (G (P.atFrame t g)) (P.frame t g)

structure RegularAt (k : ℕ∞ω) (t : ℝ × ℝ) (g : SO) : Prop where
  smooth : ContDiffAt ℝ k (Function.uncurry P.point) (t, SO.ang g)
  det : (P.frame t g).det ≠ 0

theorem map_eq (g : SO) (z : V 4) :
    P.map g z = P.atFrame (head2 z) (g * SO.r (tail2 z)) := rfl

theorem map_pack4 (g : SO) (s y : ℝ) (ξ : V 2) :
    P.map g (pack4 s y ξ) = P.atFrame (s,y) (g * SO.r ξ) := by
  rw [map_eq, head2_pack4, tail2_pack4]

@[simp] theorem map_center4 (g : SO) (t) :
    P.map g (center4 t) = P.atFrame t g := by
  rw [map_eq, head2_center4, tail2_center4, SO.r_zero, mul_one]

theorem jacmat_center4 (g : SO) (t) :
    jacmat (P.map g) (center4 t) = P.frame t g := rfl

theorem pullback_center4 (g : SO) (G : V 4 → Mat 4 4) (t) :
    Coord.pullback (P.map g) G (center4 t) = P.read G t g := by
  rw [Coord.pullback, map_center4]
  rfl

variable {P} {t : ℝ × ℝ} {g : SO}

/-! ## Differentials -/

private def pin (g : SO) (z : V 4) := (head2 z, SO.param g (tail2 z))

private theorem pin_center (g : SO) (t) :
    pin g (center4 t) = (t, SO.ang g) := by
  rw [pin, head2_center4, tail2_center4, SO.param_zero]

private theorem cd_pin (g : SO) : ContDiff ℝ k (pin g) :=
  contDiff_head2.prodMk ((SO.contDiff_param g).comp contDiff_tail2)

private theorem d_pin (g : SO) (z v : V 4) :
    fderiv ℝ (pin g) z v =
      (head2 v, SO.c (tail2 z) • (SO.up (g * SO.r (tail2 z)) *ᵥ tail2 v)) := by
  have h := (SO.contDiff_param (k := 1) g).differentiable one_ne_zero (tail2 z)
  have d := head2L.hasFDerivAt.prodMk (h.hasFDerivAt.comp z tail2L.hasFDerivAt)
  rw [show pin g = fun x => (head2L x, (SO.param g ∘ tail2) x) from rfl,
    d.fderiv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, SO.fderiv_param]
  rfl

variable {z : V 4}

theorem contDiffAt_map
    (hp : ContDiffAt ℝ k (Function.uncurry P.point)
      (head2 z, SO.param g (tail2 z))) :
    ContDiffAt ℝ k (P.map g) z :=
  hp.comp z (cd_pin g).contDiffAt

theorem contDiffAt_map_center
    (hp : ContDiffAt ℝ k (Function.uncurry P.point) (t, SO.ang g)) :
    ContDiffAt ℝ k (P.map g) (center4 t) := by
  apply contDiffAt_map
  rwa [head2_center4, tail2_center4, SO.param_zero]

theorem RegularAt.map (h : P.RegularAt k t g) :
    ContDiffAt ℝ k (P.map g) (center4 t) :=
  contDiffAt_map_center h.smooth

theorem RegularAt.of_le (h : P.RegularAt k t g) (hn : n ≤ k) :
    P.RegularAt n t g := ⟨h.smooth.of_le hn, h.det⟩

theorem frame_mulVec
    (hp : DifferentiableAt ℝ (Function.uncurry P.point) (t, SO.ang g))
    (s y : ℝ) (w : V 2) :
    P.frame t g *ᵥ pack4 s y w =
      fderiv ℝ (Function.uncurry P.point) (t, SO.ang g) ((s,y), SO.up g *ᵥ w) := by
  rw [← pin_center] at hp
  rw [frame, jacmat_mulVec,
    show P.map g = Function.uncurry P.point ∘ pin g from rfl,
    fderiv_comp _ hp ((cd_pin (k := 1) g).differentiable one_ne_zero _),
    ContinuousLinearMap.comp_apply, d_pin, head2_pack4, tail2_pack4, tail2_center4,
    SO.c_zero, SO.r_zero, mul_one, one_smul, pin_center]

theorem jacmat_map
    (hp : DifferentiableAt ℝ (Function.uncurry P.point)
      (head2 z, SO.param g (tail2 z))) :
    jacmat (P.map g) z =
      P.frame (head2 z) (g * SO.r (tail2 z)) * SO.zoom (tail2 z) := by
  change DifferentiableAt ℝ _ (pin g z) at hp
  refine ext_mulVec_pack4 fun s y w => ?_
  rw [← mulVec_mulVec, SO.zoom_mulVec, frame_mulVec hp, jacmat_mulVec,
    show P.map g = Function.uncurry P.point ∘ pin g from rfl,
    fderiv_comp _ hp ((cd_pin (k := 1) g).differentiable one_ne_zero _),
    ContinuousLinearMap.comp_apply, d_pin, head2_pack4, tail2_pack4, mulVec_smul]
  rfl

theorem det_jacmat_map
    (hp : P.RegularAt 1 (head2 z) (g * SO.r (tail2 z))) :
    (jacmat (P.map g) z).det ≠ 0 := by
  rw [jacmat_map hp.smooth.differentiableAt_one, det_mul]
  exact mul_ne_zero hp.det (SO.det_zoom_ne _)

theorem pullback_map
    (hp : DifferentiableAt ℝ (Function.uncurry P.point)
      (head2 z, SO.param g (tail2 z))) (G : V 4 → Mat 4 4) :
    Coord.pullback (P.map g) G z =
      pull (P.read G (head2 z) (g * SO.r (tail2 z))) (SO.zoom (tail2 z)) := by
  rw [Coord.pullback, jacmat_map hp, pull_mul]
  rfl

theorem pullback_model {G : V 4 → Mat 4 4} {a q : ℝ}
    (hp : DifferentiableAt ℝ (Function.uncurry P.point)
      (head2 z, SO.param g (tail2 z)))
    (he : P.read G (head2 z) (g * SO.r (tail2 z)) = a • baseMat q) :
    Coord.pullback (P.map g) G z =
      a • blocks (2*q) (-1) (-1) 0 (SO.c (tail2 z) ^ 2 • 1) := by
  rw [pullback_map hp, he, smul_pull, SO.pull_baseMat_zoom]

/-! ## Transition and tensor encoding -/

section
variable {h : SO}

theorem atFrame_congr (e : SO.ang g = SO.ang h) :
    P.atFrame t g = P.atFrame t h := congrArg (P.point t) e

theorem frame_rel (e : SO.ang g = SO.ang h)
    (hp : DifferentiableAt ℝ (Function.uncurry P.point) (t, SO.ang g)) :
    P.frame t g * angBlock (SO.rel g h) = P.frame t h := by
  refine ext_mulVec_pack4 fun s y w => ?_
  rw [← mulVec_mulVec, angBlock_mulVec, frame_mulVec hp, mulVec_mulVec,
    SO.up_mul_rel e, frame_mulVec (by rwa [← e]), e]

theorem RegularAt.congr (hp : P.RegularAt k t g) (hk : k ≠ 0) (e : SO.ang g = SO.ang h) :
    P.RegularAt k t h := by
  refine ⟨by rw [← e]; exact hp.smooth, fun h0 => hp.det ?_⟩
  rw [← frame_rel e.symm (by rw [← e]; exact hp.smooth.differentiableAt hk),
    det_mul, h0, zero_mul]

theorem read_rel (e : SO.ang g = SO.ang h)
    (hp : DifferentiableAt ℝ (Function.uncurry P.point) (t, SO.ang g))
    (G : V 4 → Mat 4 4) :
    pull (P.read G t g) (angBlock (SO.rel g h)) = P.read G t h := by
  rw [read, ← pull_mul, frame_rel e hp, atFrame_congr e]
  rfl

theorem RegularAt.read_inj (hp : P.RegularAt k t g) {G H : V 4 → Mat 4 4} :
    P.read G t g = P.read H t g ↔ G (P.atFrame t g) = H (P.atFrame t g) :=
  pull_eq_iff hp.det

end

section

variable (P) (D : Set (ℝ × ℝ))

/-- No overlap between different radial-times or angular points. -/
def InjectiveOn : Prop :=
  ∀ ⦃t u : ℝ × ℝ⦄ ⦃g h : SO⦄, t ∈ D → u ∈ D →
    P.atFrame t g = P.atFrame u h → t = u ∧ SO.ang g = SO.ang h

/-- Transfer invariant data from frames to the spacetime region. -/
def descend {α : Type*} (f : ℝ × ℝ → SO → α) (x : V 4) : α :=
  let z := Classical.epsilon (fun z : (ℝ × ℝ) × SO => z.1 ∈ D ∧ x = P.atFrame z.1 z.2)
  f z.1 z.2

/-- Tensor field from its encoding in frames. -/
def write (f : ℝ × ℝ → SO → Mat 4 4) : V 4 → Mat 4 4 :=
  P.descend D (fun t g => pull (f t g) (P.frame t g)⁻¹)

variable {P D}

theorem descend_eq {α : Type*} {f : ℝ × ℝ → SO → α}
    (hi : P.InjectiveOn D) (ht : t ∈ D)
    (hf : ∀ h : SO, SO.ang g = SO.ang h → f t g = f t h) :
    P.descend D f (P.atFrame t g) = f t g := by
  let p (z : (ℝ × ℝ) × SO) := z.1 ∈ D ∧ P.atFrame t g = P.atFrame z.1 z.2
  let z := Classical.epsilon p
  have hz : p z := Classical.epsilon_spec ⟨(t,g), ht, rfl⟩
  obtain ⟨e,eh⟩ := hi ht hz.1 hz.2
  change f z.1 z.2 = _
  rw [← e, hf _ eh]

theorem read_write {f : ℝ × ℝ → SO → Mat 4 4}
    (hi : P.InjectiveOn D) (ht : t ∈ D)
    (hp : P.RegularAt 1 t g)
    (hf : ∀ h : SO, SO.ang g = SO.ang h →
      pull (f t g) (angBlock (SO.rel g h)) = f t h) :
    P.read (P.write D f) t g = f t g := by
  rw [read, write, descend_eq hi ht _, pull_inv_pull _ hp.det]
  intro h e
  apply (pull_eq_iff (hp.congr one_ne_zero e).det).mp
  rw [pull_inv_pull _ (hp.congr one_ne_zero e).det,
    ← frame_rel e hp.smooth.differentiableAt_one, pull_mul,
    pull_inv_pull _ hp.det, hf h e]

end

/-! ## Composition -/

section

def post (P : Panel) (f : V 4 → V 4) : Panel where
  point t θ := f (P.point t θ)

theorem post_atFrame (P : Panel) (f : V 4 → V 4) (t) (g : SO) :
    (P.post f).atFrame t g = f (P.atFrame t g) := rfl

variable {f : V 4 → V 4}

theorem post_frame (hp : DifferentiableAt ℝ (P.map g) (center4 t))
    (hf : DifferentiableAt ℝ f (P.atFrame t g)) :
    (P.post f).frame t g = jacmat f (P.atFrame t g) * P.frame t g := by
  rw [← map_center4] at hf ⊢
  exact jacmat_comp hf hp

theorem RegularAt.post (hp : P.RegularAt k t g) (hk : k ≠ 0)
    (hf : ContDiffAt ℝ k f (P.atFrame t g))
    (hd : (jacmat f (P.atFrame t g)).det ≠ 0) :
    (P.post f).RegularAt k t g where
  smooth := ContDiffAt.comp (t, SO.ang g) (f := Function.uncurry P.point) hf hp.smooth
  det := by
    rw [post_frame (hp.map.differentiableAt hk) (hf.differentiableAt hk), det_mul]
    exact mul_ne_zero hd hp.det

theorem post_read (hp : DifferentiableAt ℝ (P.map g) (center4 t))
    (hf : DifferentiableAt ℝ f (P.atFrame t g)) (G : V 4 → Mat 4 4) :
    (P.post f).read G t g = P.read (Coord.pullback f G) t g := by
  rw [read, post_frame hp hf, pull_mul]
  rfl

theorem frame_congr {Q : Panel}
    (h : ∀ᶠ u in 𝓝 t, ∀ h, P.atFrame u h = Q.atFrame u h) :
    P.frame t g = Q.frame t g := by
  refine Filter.EventuallyEq.jacmat_eq ?_
  rw [← head2_center4 t] at h
  filter_upwards [(contDiff_head2 (k := 1)).continuous.continuousAt.eventually h] with z hz
  exact hz _

/-- Covariance for radial-time translation and/or angular rotation. -/
theorem frame_shift {Q : Panel} {R : SO} {v : ℝ × ℝ}
    (h : ∀ᶠ u in 𝓝 t, ∀ h, P.atFrame u h = Q.atFrame (u + v) (R * h)) :
    P.frame t g = Q.frame (t + v) (R * g) := by
  have ht (z : V 4) : head2 (z + center4 v) = head2 z + v := rfl
  have hu (z : V 4) : tail2 (z + center4 v) = tail2 z := by
    change tail2 z + tail2 (center4 v) = _
    rw [tail2_center4, add_zero]
  rw [← head2_center4 t] at h
  have e : P.map g =ᶠ[𝓝 (center4 t)] fun z => Q.map (R * g) (z + center4 v) := by
    filter_upwards [(contDiff_head2 (k := 1)).continuous.continuousAt.eventually h] with z hz
    rw [map_eq, map_eq, ht, hu, hz, _root_.mul_assoc]
  rw [frame, e.jacmat_eq, frame]
  refine ext_mulVec_pack4 fun a b w => ?_
  rw [jacmat_mulVec, jacmat_mulVec, fderiv_comp_add_right, center4, center4, add_pack4,
    add_zero]
  rfl

end

end Panel

/-! ## Smooth change of variables at a point -/

structure DiffeoAt (k : ℕ∞ω) (f : E → F) (x : E) : Prop where
  order : k ≠ 0
  smooth : ContDiffAt ℝ k f x
  invertible : (fderiv ℝ f x).IsInvertible

theorem diffeoAt_jacmat {d : ℕ} {f : V d → V d} {x : V d}
    (hf : ContDiffAt ℝ k f x) (hk : k ≠ 0) (hd : (jacmat f x).det ≠ 0) :
    DiffeoAt k f x := by
  have e : ((matCL d d).symm (fderiv ℝ f x)).det = (fderiv ℝ f x).det :=
    LinearMap.det_toMatrix' _
  rw [← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply, matCL_jacmat] at e
  rw [e] at hd
  exact ⟨hk, hf, (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hd, rfl⟩

namespace DiffeoAt

variable {f : E → F} {x : E} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem fiber {g : X × E → F} {a : X}
    (hg : ContDiffAt ℝ k g (a,x))
    (h : DiffeoAt k (fun u => g (a,u)) x) :
    DiffeoAt k (fun u => (u.1, g u)) (a,x) := by
  refine ⟨h.order, contDiffAt_fst.prodMk hg, ?_⟩
  have d := hg.differentiableAt h.order
  rw [differentiableAt_fst.fderiv_prodMk d, fderiv_fst]
  apply invertible_triangular
  rw [← fderiv_slice2 d]
  exact h.invertible

variable [CompleteSpace E]

theorem nhds (h : DiffeoAt k f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e,he⟩ := h.invertible
  have hd := h.smooth.hasStrictFDerivAt h.order
  rw [← he] at hd
  exact hd.map_nhds_eq_of_equiv

theorem inverse (h : DiffeoAt k f x) :
    ∃ g, ContDiffAt ℝ k g (f x) ∧
      (∀ᶠ u in 𝓝 x, g (f u) = u) ∧ (∀ᶠ v in 𝓝 (f x), f (g v) = v) := by
  obtain ⟨e,he⟩ := h.invertible
  have hd := h.smooth.hasStrictFDerivAt h.order
  rw [← he] at hd
  exact ⟨_, h.smooth.to_localInverse hd.hasFDerivAt h.order,
    hd.eventually_left_inverse, hd.eventually_right_inverse⟩

theorem smooth_iff (h : DiffeoAt k f x) (hn : n ≤ k) (g : F → X) :
    ContDiffAt ℝ n g (f x) ↔ ContDiffAt ℝ n (g ∘ f) x := by
  refine ⟨fun hg => hg.comp x (h.smooth.of_le hn), fun hg => ?_⟩
  obtain ⟨s,hs,hl,hr⟩ := h.inverse
  rw [← hl.self_of_nhds] at hg
  exact (hg.comp _ (hs.of_le hn)).congr_of_eventuallyEq
    (hr.mono fun _ e => congrArg g e.symm)

end DiffeoAt

/-! ## Smoothness, including parameters -/

namespace Panel
open Sphere.Extensions

/-- Smooth dependence on a parameter and ambient location jointly. -/
def SmoothAt (k : ℕ∞ω) (H : E → Panel) (a : E) (t : ℝ × ℝ) (θ : V 3) : Prop :=
  ContDiffAt ℝ k (fun p : E × (ℝ × ℝ) × V 3 => (H p.1).point p.2.1 p.2.2) (a,t,θ)

section

variable {H : E → Panel} {a : E} {t : ℝ × ℝ} {θ : V 3} {g : SO}

theorem smoothAt_const {P : Panel}
    (h : ContDiffAt ℝ k (Function.uncurry P.point) (t,θ)) :
    SmoothAt k (fun _ => P) a t θ :=
  h.comp (f := Prod.snd) (a,t,θ) contDiffAt_snd

theorem SmoothAt.of_le (h : SmoothAt k H a t θ) (hn : n ≤ k) :
    SmoothAt n H a t θ :=
  ContDiffAt.of_le h hn

theorem SmoothAt.point (h : SmoothAt k H a t θ) :
    ContDiffAt ℝ k (Function.uncurry (H a).point) (t,θ) :=
  ContDiffAt.comp (f := fun p => (a,p)) (t,θ) h (contDiffAt_const.prodMk contDiffAt_id)

theorem SmoothAt.map (h : SmoothAt k H a t (SO.ang g)) :
    ContDiffAt ℝ k (fun p : E × V 4 => (H p.1).map g p.2) (a, center4 t) := by
  rw [SmoothAt, ← pin_center] at h
  exact ContDiffAt.comp (f := fun p => (p.1, pin g p.2)) (a, center4 t) h
    (contDiffAt_fst.prodMk ((cd_pin g).contDiffAt.comp _ contDiffAt_snd))

theorem SmoothAt.diffeo (h : SmoothAt k H a t (SO.ang g))
    (hk : k ≠ 0) (hd : ((H a).frame t g).det ≠ 0) :
    DiffeoAt k (fun p : E × V 4 => (p.1, (H p.1).map g p.2)) (a, center4 t) :=
  DiffeoAt.fiber h.map (diffeoAt_jacmat (contDiffAt_map_center h.point) hk hd)

end

section

variable {H : E → Panel} {x : F} {a : F → E} {t : F → ℝ × ℝ} {g : F → SO}

theorem SmoothAt.atFrame (h : SmoothAt k H (a x) (t x) (SO.ang (g x)))
    (ha : ContDiffAt ℝ k a x) (ht : ContDiffAt ℝ k t x)
    (hg : ContDiffAt ℝ k (fun u => (g u).1) x) :
    ContDiffAt ℝ k (fun u => (H (a u)).atFrame (t u) (g u)) x :=
  ContDiffAt.comp (f := fun u => (a u, t u, SO.ang (g u))) x h (ha.prodMk (ht.prodMk (SO.contDiffAt_ang hg)))

theorem SmoothAt.frame (h : SmoothAt (k+1) H (a x) (t x) (SO.ang (g x)))
    (ha : ContDiffAt ℝ k a x) (ht : ContDiffAt ℝ k t x)
    (hg : ContDiffAt ℝ k (fun u => (g u).1) x) :
    ContDiffAt ℝ k (fun u => (H (a u)).frame (t u) (g u)) x := by
  let f (p : E × (ℝ × ℝ) × V 3) := (H p.1).point p.2.1 p.2.2
  let j (u : F) := (a u, t u, SO.ang (g u))
  have hj : ContDiffAt ℝ k j x := ha.prodMk (ht.prodMk (SO.contDiffAt_ang hg))
  change ContDiffAt ℝ (k+1) f (j x) at h
  suffices hmv : ∀ v : V 4,
      ContDiffAt ℝ k (fun u => (H (a u)).frame (t u) (g u) *ᵥ v) x by
    refine contDiffAt_matrix.mpr fun i j => ?_
    have hd := hmv (Pi.single j 1)
    simp only [mulVec_single_one] at hd
    exact contDiffAt_pi.mp hd i
  refine fun v => pack4_cases (fun s y w => ?_) v
  have hw : ContDiffAt ℝ k
      (fun u => fderiv ℝ f (j u) (0, (s,y), SO.up (g u) *ᵥ w)) x :=
    ((h.fderiv_right le_rfl).comp x hj).clm_apply (contDiffAt_const.prodMk
      (contDiffAt_const.prodMk ((SO.contDiffAt_up hg).matrix_mulVec contDiffAt_const)))
  apply hw.congr_of_eventuallyEq
  have he := (h.of_le (show 1 ≤ k+1 from le_add_self)).eventually (by decide)
  filter_upwards [hj.continuousAt.eventually he] with u hu
  have hh : SmoothAt 1 H (a u) (t u) (SO.ang (g u)) := hu
  rw [frame_mulVec hh.point.differentiableAt_one]
  change fderiv ℝ (fun z => f ((j u).1, z)) (j u).2 _ = _
  rw [fderiv_slice2 hu.differentiableAt_one]
  rfl

end

variable {t : ℝ × ℝ} {g : SO} {P : Panel}

theorem RegularAt.diffeo (h : P.RegularAt k t g) (hk : k ≠ 0) :
    DiffeoAt k (P.map g) (center4 t) :=
  diffeoAt_jacmat h.map hk h.det

theorem RegularAt.nhds (h : P.RegularAt k t g) (hk : k ≠ 0) :
    Filter.map (P.map g) (𝓝 (center4 t)) = 𝓝 (P.atFrame t g) := by
  rw [(h.diffeo hk).nhds, map_center4]

private theorem pull_smooth_iff {G A : E → Mat 4 4} {a : E}
    (ha : ContDiffAt ℝ k A a) (hd : (A a).det ≠ 0) :
    ContDiffAt ℝ k G a ↔ ContDiffAt ℝ k (fun p => pull (G p) (A p)) a := by
  constructor
  · intro h
    exact (ha.matrix_transpose.matrix_mul h).matrix_mul ha
  · intro h
    have hi := ha.matrix_inv hd
    apply ((hi.matrix_transpose.matrix_mul h).matrix_mul hi).congr_of_eventuallyEq
    filter_upwards [ha.matrix_det.continuousAt.eventually_ne hd] with p hp
    exact (pull_pull_inv _ hp).symm

theorem contDiff_section (g : SO) :
    ContDiff ℝ k (fun z => (g * SO.r (tail2 z)).1) :=
  contDiff_const.matrix_mul (SO.contDiff_r.comp contDiff_tail2)

/-- Testing tensor smoothness in frame components, with parameters. -/
theorem SmoothAt.read_iff [CompleteSpace E] {H : E → Panel} {a : E}
    (h : SmoothAt (k+1) H a t (SO.ang g)) (hd : ((H a).frame t g).det ≠ 0)
    (G : E → V 4 → Mat 4 4) :
    ContDiffAt ℝ k (Function.uncurry G) (a, (H a).atFrame t g) ↔
    ContDiffAt ℝ k (fun p : E × V 4 =>
      (H p.1).read (G p.1) (head2 p.2) (g * SO.r (tail2 p.2))) (a, center4 t) := by
  let f (p : E × V 4) := (p.1, (H p.1).map g p.2)
  have e : (a, (H a).atFrame t g) = f (a, center4 t) :=
    Prod.ext rfl (map_center4 _ _ _).symm
  have hf : DiffeoAt (k+1) f (a, center4 t) :=
    h.diffeo (by simp) hd
  rw [e, hf.smooth_iff le_self_add]
  simp only [f, Function.comp_def, Function.uncurry_apply_pair, map_eq, read]
  refine pull_smooth_iff (A := fun p : E × V 4 => (H p.1).frame (head2 p.2) (g * SO.r (tail2 p.2))) ?_ ?_
  · refine SmoothAt.frame ?_ contDiffAt_fst contDiffAt_snd.head2
      ((contDiff_section g).contDiffAt.comp _ contDiffAt_snd)
    simpa only [head2_center4, tail2_center4, SO.r_zero, mul_one] using h
  · simpa only [head2_center4, tail2_center4, SO.r_zero, mul_one] using hd

/-- Smoothness of the frame with no panel parameters. -/
theorem contDiffAt_frame {x : E} {u : E → ℝ × ℝ} {v : E → SO}
    (hp : ContDiffAt ℝ (k+1) (Function.uncurry P.point) (u x, SO.ang (v x)))
    (hu : ContDiffAt ℝ k u x)
    (hv : ContDiffAt ℝ k (fun y => (v y).1) x) :
    ContDiffAt ℝ k (fun y => P.frame (u y) (v y)) x :=
  (smoothAt_const (a := x) hp).frame contDiffAt_id hu hv

/-- Testing tensor smoothness in frame components. -/
theorem RegularAt.read_iff (h : P.RegularAt (k+1) t g) (G : V 4 → Mat 4 4) :
    ContDiffAt ℝ k G (P.atFrame t g) ↔
    ContDiffAt ℝ k (fun z => P.read G (head2 z) (g * SO.r (tail2 z))) (center4 t) := by
  rw [← map_center4, (h.diffeo (by simp)).smooth_iff le_self_add]
  simp only [Function.comp_def, map_eq, read]
  refine pull_smooth_iff (contDiffAt_frame ?_ contDiff_head2.contDiffAt
    (contDiff_section g).contDiffAt) ?_
  · simpa only [head2_center4, tail2_center4, SO.r_zero, mul_one] using h.smooth
  · simpa only [head2_center4, tail2_center4, SO.r_zero, mul_one] using h.det

end Panel

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
