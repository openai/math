module
public import OAI.NumberTheory.BSD.AG.Stage.SubCoord
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.FMat.Vec

/-!
# Composition of stage substitutions

For admissible matrices, composition is multiplication. The scope
condition is that matrix multiplication may run over the middle scope
without losing any terms: we ask for either the outer or inner matrix to
have suitable support. We also ask for a root of -1 to interpret Gaussian
coefficients unless at least one matrix is real.

We also identify resize, level projection and transition as substitutions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)

variable {E : Geo} {A : Type} [CommRing A] {u : A} {R : LR}
variable {r s t : Bool} {I J K : Scope} {c : Color} {i : Axis}
variable {x : MarkRow} {M N : Width}

/-! ## Composition -/

private theorem vecMul_eq_sum (hs : x.support ⊆ J ∨ M.Rows J) :
    FMat.vecMul x M = ∑ i ∈ J, x i • M.rf i := by
  refine Finsupp.ext fun j => ?_
  rw [Finsupp.finsetSum_apply]
  rcases hs with h|h
  · exact (FMat.Cols.row h).mul_apply (B := M) () j
  · exact h.vecMul_apply x j

private theorem ag_smul_rf (hx : AGRow t c x) (hm : AGSubst s t M) (i : Axis) :
    AGRow s c (x i • M.rf i) := by
  by_cases h : i.color = c
  · subst c
    exact (coeff hx i).smul_rf hm fun hi => hx.real hi i
  · rw [hx.cross h, zero_smul]; exact .zero

section Turn
variable [Curve.TurnAPI]

theorem entry_comp_sub (hm : AGSubst s t M) (hi : i ∈ J) {z : ℂ}
    (hz : Coeff t i z) (hr : i.color = .E → z.im = 0)
    (hu : u^2 = -1 ∨ z.im = 0 ∨ RealMatrix M) :
    (entry E u t J i.color i z).comp (sub E u s I t J M) =
      row E u s I i.color (z • M.rf i) := by
  by_cases hi0 : z.im = 0
  · obtain ⟨a,ha,rfl⟩ := hz.real hi0
    rw [entry_ratCast, entryReal_self, coordQ_comp_sub hm hi ha, Rat.cast_smul_eq_qsmul]
  obtain ⟨a,b,ha,hb,rfl⟩ := hz.decomp
  have hrot : u^2 = -1 ∨ ∀ j, ((b • M.rf i) j).im = 0 :=
    hu.imp_right fun h => rf_qsmul_real (h.resolve_left hi0) i b
  have hag : AGRow s i.color (Complex.I • (b • M.rf i)) :=
    (hb.smul_rf hm).csmul I_mem_ZI fun hiE => (hi0 (hr hiE)).elim
  rw [entry_re_add_im, entryReal_self, entryReal_self, Hom.add_comp, rot_comp _ sub_isOver,
      coordQ_comp_sub hm hi ha, coordQ_comp_sub hm hi hb, add_smul, mul_smul,
      Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul,
      row_add (ha.smul_rf hm) hag, row_I (hb.smul_rf hm) hrot]

/-- A row after a substitution is just given by multiplying row by matrix. -/
theorem row_comp_sub (hx : AGRow t c x) (hm : AGSubst s t M)
    (hs : x.support ⊆ J ∨ M.Rows J)
    (hu : u^2 = -1 ∨ (∀ i, (x i).im = 0) ∨ RealMatrix M) :
    (row E u t J c x).comp (sub E u s I t J M) =
      row E u s I c (FMat.vecMul x M) := by
  rw [row, Hom.sum_comp, vecMul_eq_sum hs, row_sum (fun i _ => ag_smul_rf hx hm i)]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : i.color = c
  · subst c
    exact entry_comp_sub hm hi (coeff hx i) (fun h => hx.real h i)
      (hu.imp_right (fun h => h.imp_left (· i)))
  · rw [entry_cross h, Hom.zero_comp, hx.cross h, zero_smul, row_zero]

/-- Composition agrees with matrix multiplication. -/
theorem sub_comp_sub (hn : AGSubst s t N) (hm : AGSubst r s M)
    (hs : N.Cols J ∨ M.Rows J)
    (hu : u^2 = -1 ∨ RealMatrix N ∨ RealMatrix M) :
    (sub E u s J t K N).comp (sub E u r I s J M) =
      sub E u r I t K (N * M) := by
  refine hom_ext_adm rfl fun i hi q hq => ?_
  rw [← Hom.comp_assoc, coordQ_comp_sub hn hi hq,
      coordQ_comp_sub (hn.mul hm) hi hq, FMat.rf_mul, ← FMat.smul_vecMul]
  exact row_comp_sub (hq.smul_rf hn) hm
    (hs.imp_left fun h => (Finsupp.support_smul).trans (h.support_rf i))
    (hu.imp_right fun h => h.imp_left fun h => rf_qsmul_real h i q)

end Turn

/-! ## Restriction, identity and resize -/

@[simp] theorem row_vecMul_proj_self :
    row E u t J c (FMat.vecMul x (projW J)) = row E u t J c x :=
  row_congr fun i hi => by rw [FMat.vecMul_proj_apply, ite_eq_left hi]

theorem row_comp_resize_proj :
    (row E u t J c x).comp (resize E A t I J) =
      row E u t I c (FMat.vecMul x (projW J)) :=
  row_comp_resize_congr fun _ _ => FMat.vecMul_proj_apply ..

@[simp] theorem sub_restrict :
    sub E u s I t J (M.restrict J I) = sub E u s I t J M :=
  sub_congr fun _ hi _ hj => by rw [FMat.restrict_apply, ite_eq_left ⟨hi,hj⟩]

@[simp] theorem sub_mul_proj :
    sub E u s I t J (M * projW I) = sub E u s I t J M :=
  sub_congr fun _ _ _ hj => by rw [FMat.mul_proj_apply, ite_eq_left hj]

@[simp] theorem sub_proj_mul :
    sub E u s I t J (projW J * M) = sub E u s I t J M :=
  sub_congr fun _ hi _ _ => by rw [FMat.proj_mul_apply, ite_eq_left hi]

theorem sub_comp_resize_proj (hm : AGSubst s t M) :
    (sub E u s J t K M).comp (resize E A s I J) =
      sub E u s I t K (M * projW J) :=
  sub_comp_resize_congr hm (hm.mul .proj) fun _ _ _ _ => FMat.mul_proj_apply ..

theorem resize_comp_sub_proj (hm : AGSubst s t M) :
    (resize E A t J K).comp (sub E u s I t J M) =
      sub E u s I t K (projW J * M) :=
  resize_comp_sub_congr hm (AGSubst.proj.mul hm) fun _ _ _ _ => FMat.proj_mul_apply ..

@[simp] theorem sub_projW_target :
    sub E u t I t J (projW J) = resize E A t I J := by
  refine hom_ext_adm rfl fun i hi q hq => ?_
  have h : (projW J).rf i = i.row :=
    Finsupp.ext fun _ => by
      simp [projW, FMat.proj_apply, hi, Axis.row, Finsupp.single_apply]
  rw [coordQ_comp_sub .proj hi hq, h, row_rat_smul_axis, coordQ_comp_resize hi]

/-- A coordinate projection matrix, with support at least the overlap,
just resizes. -/
theorem sub_projW (h : I ∩ J ⊆ K) :
    sub E u t I t J (projW K) = resize E A t I J := by
  rw [← sub_projW_target (u := u)]
  refine sub_congr fun i hi j hj => ?_
  by_cases hij : i = j
  · subst j
    have hk := h (Finset.mem_inter.mpr ⟨hj,hi⟩)
    simp [projW, FMat.proj_apply, hi, hk]
  · simp [projW, FMat.proj_apply, hij]

@[simp] theorem sub_projW_source :
    sub E u t I t J (projW I) = resize E A t I J :=
  sub_projW Finset.inter_subset_left

theorem sub_projW_self : sub E u t J t J (projW J) = Hom.id _ := by simp

theorem sub_zsmul_projW (n : ℤ) :
    sub E u t J t J (n • projW J) = mul E A t J n := by
  rw [sub_zsmul_matrix .proj, sub_projW_self, Hom.comp_id]

theorem sub_nsmul_projW (n : ℕ) :
    sub E u t J t J (n • projW J) = mul E A t J n := by
  rw [sub_nsmul_matrix .proj, sub_projW_self, Hom.comp_id]

/-! ## Projection and transition -/

private theorem rf_lev (hi : i ∈ J) (q : ℚ) :
    (lev J q).rf i = (if i.div then q else 1) • i.row :=
  Finsupp.ext fun j => by
    cases h : i.div <;>
      simp [lev, FMat.diag_apply, hi, h, Axis.row, Finsupp.single_apply, Rat.smul_def]

theorem sub_lev_inv (d : ℕ+) :
    sub E u true J false J (lev J (d:ℚ)⁻¹) = proj E A J d := by
  refine hom_ext_false rfl fun i hi => ?_
  rw [coord_comp_sub_false hi, coord_comp_proj, rf_lev hi, row_rat_smul_axis]

theorem sub_lev (d : ℕ+) :
    sub E u false J false J (lev J d) = step E A J d := by
  refine hom_ext_false rfl fun i hi => ?_
  rw [coord_comp_sub_false hi, coord_comp_step, rf_lev hi, row_rat_smul_axis]
  split
  · rw [← natCast_zsmul, ← coordQ_intCast, Int.cast_natCast]
  · simp

theorem sub_projW_one :
    sub E u true J false J (projW J) = proj E A J 1 := by
  simpa [projW, FMat.proj, lev] using (sub_lev_inv (E := E) (u := u) (J := J) 1)

theorem proj_one_comp_sub (hm : AGSubst s true M) :
    (proj E A J 1).comp (sub E u s I true J M) = sub E u s I false J M := by
  refine hom_ext_false rfl fun i hi => ?_
  rw [← Hom.comp_assoc, coord_comp_proj_one, coord_comp_sub hm hi, coord_comp_sub_false hi]

theorem sub_comp_proj_one (hm : AGSubst false t M) :
    (sub E u false I t J M).comp (proj E A I 1) = sub E u true I t J M := by
  refine hom_ext_adm rfl fun i hi q hq => ?_
  have hm' : AGSubst true t M := hm.mode (by decide) le_rfl
  rw [← Hom.comp_assoc, coordQ_comp_sub hm hi hq, row_comp_proj_one (hq.smul_rf hm),
    coordQ_comp_sub hm' hi hq]

/-! ## Composition, without support -/

section Turn
variable [Curve.TurnAPI]

/-- In the absence of support one should insert the middle scope projection. -/
theorem row_comp_sub_proj (hx : AGRow t c x) (hm : AGSubst s t M)
    (hu : u^2 = -1 ∨ (∀ i, (x i).im = 0) ∨ RealMatrix M) :
    (row E u t J c x).comp (sub E u s I t J M) =
      row E u s I c (FMat.vecMul x (projW J * M)) := by
  rw [← sub_proj_mul]
  exact row_comp_sub hx (AGSubst.proj.mul hm)
    (.inr (FMat.Rows.mul FMat.In.proj.1))
    (hu.imp_right (fun h => h.imp_right (fun h => RealMatrix.proj.mul h)))

theorem sub_comp_sub_proj (hn : AGSubst s t N) (hm : AGSubst r s M)
    (hu : u^2 = -1 ∨ RealMatrix N ∨ RealMatrix M) :
    (sub E u s J t K N).comp (sub E u r I s J M) =
      sub E u r I t K (N * projW J * M) := by
  rw [← sub_mul_proj (M := N)]
  exact sub_comp_sub (hn.mul .proj) hm
    (.inl (FMat.Cols.mul FMat.In.proj.2))
    (hu.imp_right (fun h => h.imp_left (fun h => h.mul .proj)))

end Turn
end OAI.NumberTheory.BSD.AG.stage
