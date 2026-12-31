module

public import OAI.NumberTheory.Langlands.ParabolicTop

/-!
# Levi decompositions

Parabolic and Borel coordinates, in unipotent-times-Levi order.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {R : Type} [CommRing R]

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

lemma conj_mem_unipotent {g u : MGL n R} (hg : g ∈ s.parabolic R)
    (hu : u ∈ s.unipotent R) : g * u * g⁻¹ ∈ s.unipotent R := by
  let g' : s.parabolic R := ⟨g, hg⟩
  let u' : s.parabolic R := ⟨u, s.unipotent_le_parabolic hu⟩
  apply (s.mem_unipotent_iff_proj (g' * u' * g'⁻¹)).mpr
  rw [map_mul, map_mul, map_inv, (s.mem_unipotent_iff_proj u').mp hu, mul_one, mul_inv_cancel]

lemma parabolic_le_normalizer :
    s.parabolic R ≤ Subgroup.normalizer (s.unipotent R : Set (MGL n R)) := by
  intro g hg u
  refine ⟨s.conj_mem_unipotent hg, fun h => ?_⟩
  simpa [mul_assoc] using s.conj_mem_unipotent ((s.parabolic R).inv_mem hg) h

/-- Unipotent factor on the left in Levi decomposition. -/
def unipotentPart (g : s.parabolic R) : s.unipotent R :=
  ⟨g.1 * (s.block (s.proj g))⁻¹,
    (s.mem_unipotent_iff_proj (g * (s.blockP (s.proj g))⁻¹)).mpr (by simp)⟩

lemma coe_unipotentPart (g : s.parabolic R) :
    (s.unipotentPart g).1 = g.1 * (s.block (s.proj g))⁻¹ := rfl

lemma unipotentPart_mul_block (g : s.parabolic R) :
    (s.unipotentPart g).1 * s.block (s.proj g) = g.1 :=
  inv_mul_cancel_right ..

lemma exists_mul_block {g : MGL n R} (hg : g ∈ s.parabolic R) :
    ∃ u ∈ s.unipotent R, ∃ d, u * s.block d = g :=
  ⟨_, (s.unipotentPart ⟨g,hg⟩).2, _, s.unipotentPart_mul_block _⟩

/-- Levi coordinates in unipotent-times-block order. -/
def parabolicEquiv : s.parabolic R ≃ s.unipotent R × (∀ i, MGL (s.size i) R) where
  toFun g := (s.unipotentPart g, s.proj g)
  invFun p := Subgroup.inclusion s.unipotent_le_parabolic p.1 * s.blockP p.2
  left_inv g := Subtype.ext (s.unipotentPart_mul_block g)
  right_inv := by
    rintro ⟨u,d⟩
    let i := Subgroup.inclusion (s.unipotent_le_parabolic (R := R))
    have h : s.proj (i u * s.blockP d) = d := by
      rw [map_mul, proj_blockP, (s.mem_unipotent_iff_proj (i u)).mp u.2, one_mul]
    refine Prod.ext (Subtype.ext ?_) h
    change (s.unipotentPart (i u * s.blockP d)).1 = u.1
    rw [coe_unipotentPart, h, Subgroup.coe_mul, coe_blockP, mul_inv_cancel_right]
    rfl

lemma parabolicEquiv_apply (g : s.parabolic R) :
    s.parabolicEquiv g = (s.unipotentPart g, s.proj g) := rfl

@[simp]
lemma coe_parabolicEquiv_symm (p : s.unipotent R × (∀ i, MGL (s.size i) R)) :
    (s.parabolicEquiv.symm p).1 = p.1.1 * s.block p.2 := rfl

variable [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop]
lemma continuous_unipotentPart : Continuous (s.unipotentPart (R := R)) :=
  (continuous_subtype_val.mul (s.continuous_block.comp s.continuous_proj).inv).subtype_mk _

@[fun_prop]
lemma continuous_parabolicEquiv : Continuous (s.parabolicEquiv (R := R)) :=
  s.continuous_unipotentPart.prodMk s.continuous_proj

@[fun_prop]
lemma continuous_parabolicEquiv_symm : Continuous (s.parabolicEquiv (R := R)).symm :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (s.continuous_block.comp continuous_snd)).subtype_mk _

/-- Homeomorphism giving Levi coordinates. -/
def parabolicHomeomorph :
    s.parabolic R ≃ₜ s.unipotent R × (∀ i, MGL (s.size i) R) where
  toEquiv := s.parabolicEquiv
  continuous_toFun := s.continuous_parabolicEquiv
  continuous_invFun := s.continuous_parabolicEquiv_symm

end Blocks

namespace MGL

lemma scalar_det_fin_one (g : MGL 1 R) : scalar (Fin 1) (det g) = g := by
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp

/-- Identification in rank one via determinant. -/
def rankOne : MGL 1 R ≃* Rˣ where
  toFun := det
  invFun := scalar (Fin 1)
  left_inv := scalar_det_fin_one
  right_inv _ := by simp
  map_mul' := map_mul det

@[simp] lemma rankOne_apply (g : MGL 1 R) : rankOne g = det g := rfl

@[simp] lemma rankOne_symm (x : Rˣ) : rankOne.symm x = scalar (Fin 1) x := rfl

lemma block_ones (d : Fin n → MGL 1 R) :
    (Blocks.ones n).block d = diag (fun i => det (d i)) := by
  ext i j
  rw [val_diag, Matrix.diagonal_apply]
  split
  · rename_i h; subst j
    simpa using (Blocks.ones n).block_apply d i (0 : Fin 1) (0 : Fin 1)
  · rename_i h
    simpa using (Blocks.ones n).block_apply_of_ne d h (0 : Fin 1) (0 : Fin 1)

/-- Unipotent factor on the left in Borel decomposition. -/
def unipPart : borel n R → unip n R :=
  (Blocks.ones n).unipotentPart

lemma coe_unipPart (g : borel n R) : (unipPart g).1 = g.1 * (diag (diagProj g))⁻¹ := by
  rw [unipPart, Blocks.coe_unipotentPart, block_ones]; rfl

lemma unipPart_mul_diag (g : borel n R) : (unipPart g).1 * diag (diagProj g) = g.1 := by
  rw [coe_unipPart, inv_mul_cancel_right]

lemma exists_mul_diag {g : MGL n R} (hg : g ∈ borel n R) :
    ∃ u ∈ unip n R, ∃ d, u * diag d = g :=
  ⟨_, (unipPart ⟨g,hg⟩).2, _, unipPart_mul_diag _⟩

/-- Borel coordinates in unipotent-times-diagonal order. -/
def borelEquiv : borel n R ≃ unip n R × (Fin n → Rˣ) where
  toFun g := (unipPart g, diagProj g)
  invFun p := Subgroup.inclusion unip_le_borel p.1 *
    (⟨diag p.2, diag_mem_borel p.2⟩ : borel n R)
  left_inv g := Subtype.ext (unipPart_mul_diag g)
  right_inv := by
    rintro ⟨u,d⟩
    let i : unip n R →* borel n R := Subgroup.inclusion unip_le_borel
    let g := i u * (⟨diag d, diag_mem_borel d⟩ : borel n R)
    have h : diagProj g = d := by
      unfold g
      rw [map_mul, diagProj_diag, (mem_unip_iff_diagProj (i u)).mp u.2,
        one_mul]
    refine Prod.ext (Subtype.ext ?_) h
    change (unipPart g).1 = u.1
    rw [coe_unipPart, h]
    exact mul_inv_cancel_right ..

lemma borelEquiv_apply (g : borel n R) : borelEquiv g = (unipPart g, diagProj g) := rfl

@[simp]
lemma coe_borelEquiv_symm (p : unip n R × (Fin n → Rˣ)) :
    (borelEquiv.symm p).1 = p.1.1 * diag p.2 := rfl

variable [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop]
lemma continuous_rankOne : Continuous (rankOne (R := R)) :=
  Matrix.GeneralLinearGroup.continuous_det

@[fun_prop]
lemma continuous_rankOne_symm : Continuous (rankOne (R := R)).symm := continuous_scalar

@[fun_prop]
lemma continuous_unipPart : Continuous (unipPart (n := n) (R := R)) :=
  (Blocks.ones n).continuous_unipotentPart

@[fun_prop]
lemma continuous_borelEquiv : Continuous (borelEquiv (n := n) (R := R)) :=
  continuous_unipPart.prodMk continuous_diagProj

@[fun_prop]
lemma continuous_borelEquiv_symm : Continuous (borelEquiv (n := n) (R := R)).symm :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_diag.comp continuous_snd)).subtype_mk _

/-- Homeomorphism giving Borel coordinates. -/
def borelHomeomorph : borel n R ≃ₜ unip n R × (Fin n → Rˣ) where
  toEquiv := borelEquiv
  continuous_toFun := continuous_borelEquiv
  continuous_invFun := continuous_borelEquiv_symm

end MGL

end OAI.NumberTheory.Langlands
