module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting

/-!
# Absolute and lattice parts of a marked motive

The canonical short exact sequence, and behavior under changes of
marking. We speak of short exactness on underlying lattices; in
particular it splits there. We also handle how a morphism acts on
blocks, especially if the logarithms are compatible.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix CategoryTheory

namespace BSD.Common.OneMotive

open P4

variable {Y Z W : GS ℚ} [Y.IsSemiAV] [Z.IsSemiAV] [W.IsSemiAV]
variable {a b c : Shape} (M : OneMotive Y a) (N : OneMotive Z b) (P : OneMotive W c)

/-! ## Maps -/

section

variable {M N P} {u u' : Y ⟶ Z} {v : Z ⟶ W}
variable {d d' : Matrix b a ℤ} {e : Matrix c b ℤ}

lemma map_congr (h : M.IsMap N u d) (h' : M.IsMap N u' d')
    (hu : u = u') (hd : d = d') :
    M.map N u d h = M.map N u' d' h' := by
  subst u' d'
  rfl

lemma comp_map_congr (h : M.IsMap N u d) (k : N.IsMap P v e)
    {w : Y ⟶ W} {f : Matrix c a ℤ} (l : M.IsMap P w f)
    (hw : u ≫ v = w) (hf : e * d = f) :
    M.map N u d h ≫ N.map P v e k = M.map P w f l := by
  rw [← comp_map_cof]
  exact map_congr _ _ hw hf

lemma comp_map_id (h : M.IsMap N u d) {v : Z ⟶ Y} {e : Matrix a b ℤ}
    (k : N.IsMap M v e) (hu : u ≫ v = 𝟙 _) (hd : e * d = 1) :
    M.map N u d h ≫ N.map M v e k = 𝟙 _ :=
  (comp_map_congr h k M.isMap_id hu hd).trans id_map_cof

lemma comp_map_zero (h : M.IsMap N u d) (k : N.IsMap P v e)
    (hu : u ≫ v = 0) (hd : e * d = 0) :
    M.map N u d h ≫ N.map P v e k = 0 :=
  (comp_map_congr h k (M.isMap_zero P) hu hd).trans zero_map_cof

lemma map_iso_hom (u : Y ≅ Z) {d' : Matrix a b ℤ}
    (ha : d' * d = 1) (hb : d * d' = 1) (h : M.IsMap N u.hom d) :
    (mapIso u d d' ha hb h).hom = M.map N u.hom d h := rfl

variable (h : M.IsMap N u d)

lemma map_mulVec_incl (w : Y.cofShape → ℤ) :
    (M.map N u d h).matrix *ᵥ M.incl w = N.incl (u.cof.matrix *ᵥ w) := by
  rw [map_matrix, GS.NatHom.cof_matrix]
  exact h.baseChange.incl w

lemma map_mul_inclMat :
    (M.map N u d h).matrix * M.inclMat ℤ = N.inclMat ℤ * u.cof.matrix := by
  rw [map_matrix, GS.NatHom.cof_matrix]
  exact h.baseChange.inclMat

lemma projMat_mul_map :
    N.projMat ℤ * (M.map N u d h).matrix = d * M.projMat ℤ := by
  rw [map_matrix]
  exact h.baseChange.projMat

variable {R : Type*} [Ring R]

lemma map_mulVec_incl_cast (w : Y.cofShape → R) :
    (M.map N u d h).matrix.castInt R *ᵥ M.incl w =
      N.incl (u.cof.matrix.castInt R *ᵥ w) := by
  rw [← mulVec_inclMat, ← castInt_inclMat, mulVec_mulVec, ← castInt_mul, map_mul_inclMat,
    castInt_mul, ← mulVec_mulVec, castInt_inclMat, mulVec_inclMat]

lemma proj_map_cast (w : M.shape → R) :
    N.proj ((M.map N u d h).matrix.castInt R *ᵥ w) =
      d.castInt R *ᵥ M.proj w := by
  rw [← mulVec_projMat, ← castInt_projMat, mulVec_mulVec, ← castInt_mul, projMat_mul_map,
    castInt_mul, ← mulVec_mulVec, castInt_projMat, mulVec_projMat]

variable (hl : ∀ i, u.lieOver ℂ (M.log i) = N.logs (d.col i))
include hl

lemma map_mulVec_lift (w : a → ℤ) :
    (M.map N u d h).matrix *ᵥ M.lift w = N.lift (d *ᵥ w) := by
  apply N.ext_perZ
  · rw [proj_map, proj_lift, proj_lift]
  · rw [perZ_map, perZ_lift, perZ_lift, logs_mulVec, logs_apply, map_sum]
    simp only [map_zsmul, hl]

lemma map_mul_liftMat :
    (M.map N u d h).matrix * (M.projMat ℤ)ᵀ = (N.projMat ℤ)ᵀ * d := by
  apply ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_projMat_transpose,
    mulVec_projMat_transpose, map_mulVec_lift h hl]

lemma map_mulVec_lift_cast (w : a → R) :
    (M.map N u d h).matrix.castInt R *ᵥ M.lift w =
      N.lift (d.castInt R *ᵥ w) := by
  rw [← mulVec_projMat_transpose, ← castInt_projMat, ← castInt_transpose,
    mulVec_mulVec, ← castInt_mul, map_mul_liftMat h hl, castInt_mul, castInt_transpose,
    ← mulVec_mulVec, castInt_projMat, mulVec_projMat_transpose]

lemma rest_map (w : M.shape → ℤ) :
    N.rest ((M.map N u d h).matrix *ᵥ w) = u.cof.matrix *ᵥ M.rest w := by
  nth_rw 1 [← M.incl_add_lift w]
  rw [mulVec_add, map_mulVec_incl, map_mulVec_lift h hl,
      map_add, rest_incl, rest_lift, add_zero]

lemma rest_map_cast (w : M.shape → R) :
    N.rest ((M.map N u d h).matrix.castInt R *ᵥ w) =
      u.cof.matrix.castInt R *ᵥ M.rest w := by
  nth_rw 1 [← M.incl_add_lift w]
  rw [mulVec_add, map_mulVec_incl_cast, map_mulVec_lift_cast h hl,
      map_add, rest_incl, rest_lift, add_zero]

end

/-- Comparison map when the marking is pulled back by an integer matrix. -/
def pullbackMap (d : Matrix a b ℤ) : (M.pullback d).cof ⟶ M.cof :=
  (M.pullback d).map M (𝟙 _) d (M.isMap_pullback d)

variable (d : Matrix a b ℤ)

lemma perZ_pullbackMap (w : (M.pullback d).shape → ℤ) :
    M.perZ ((M.pullbackMap d).matrix *ᵥ w) = (M.pullback d).perZ w :=
  perZ_map (M.isMap_pullback d) w

lemma per_pullbackMap (w : (M.pullback d).shape → ℂ) :
    M.per ((M.pullbackMap d).matrix.castInt ℂ *ᵥ w) = (M.pullback d).per w :=
  per_map (M.isMap_pullback d) w

lemma ι_pullbackMap : (M.pullback d).ι ≫ M.pullbackMap d = M.ι := by
  rw [pullbackMap, ι_map, GS.NatHom.id_cof, Category.id_comp]

lemma pullbackMap_lift (w : b → ℤ) :
    (M.pullbackMap d).matrix *ᵥ (M.pullback d).lift w = M.lift (d *ᵥ w) :=
  map_mulVec_lift (M.isMap_pullback d) (fun _ => rfl) w

/-- Push markings and logarithms forward. -/
def push (u : Y ⟶ Z) : OneMotive Z a where
  point i := u.onPts ℚ (M.point i)
  log i := u.lieOver ℂ (M.log i)
  exp_log i := (Inputs.exp_nat Y (u.baseChange ℂ) (M.log i)).trans
    ((congrArg (u.onPts ℂ) (M.exp_log i)).trans (u.onPts_mapPts _ _))

variable (u : Y ⟶ Z)

@[simp] lemma push_point (i : a) :
    (M.push u).point i = u.onPts ℚ (M.point i) := rfl

@[simp] lemma push_log (i : a) :
    (M.push u).log i = u.lieOver ℂ (M.log i) := rfl

lemma isMap_push : M.IsMap (M.push u) u 1 :=
  (M.isMap_one_iff ..).mpr (fun _ => rfl)

@[simp] lemma push_points (w : a → ℤ) :
    (M.push u).points w = u.onPts ℚ (M.points w) := by
  simp [points_apply]

@[simp] lemma push_logs (w : a → ℤ) :
    (M.push u).logs w = u.lieOver ℂ (M.logs w) := by
  simp [logs_apply]

lemma pullback_push : (M.push u).pullback d = (M.pullback d).push u := by
  ext1 <;> funext i <;> simp

@[simp] lemma push_id : M.push (𝟙 Y) = M := rfl

lemma push_comp (v : Z ⟶ W) : M.push (u ≫ v) = (M.push u).push v := rfl

@[simp] lemma push_zero : M.push (0 : Y ⟶ Z) = 0 := rfl

@[simp] lemma zero_push : (0 : OneMotive Y a).push u = 0 := by
  ext1 <;> funext i <;> simp

/-- The comparison map to a pushed-forward marking. -/
def pushMap : M.cof ⟶ (M.push u).cof :=
  M.map _ u 1 (M.isMap_push u)

omit [Y.IsSemiAV] in
lemma log_col_one (i : a) :
    M.logs ((1 : Matrix a a ℤ).col i) = M.log i := by
  rw [← mulVec_single_one, one_mulVec, logs_single, one_smul]

lemma pushMap_lift (w : a → ℤ) :
    (M.pushMap u).matrix *ᵥ M.lift w = (M.push u).lift w := by
  rw [pushMap, map_mulVec_lift _ (fun i => ((M.push u).log_col_one i).symm), one_mulVec]

/-- When u is an isomorphism. -/
def pushIso (e : Y ≅ Z) : M.cof ≅ (M.push e.hom).cof :=
  mapIso e 1 1 (one_mul _) (one_mul _) (M.isMap_push _)

lemma pushIso_hom (e : Y ≅ Z) : (M.pushIso e).hom = M.pushMap e.hom := rfl

section

variable (h : ∀ i, M.point i = 0)
include h

omit [Y.IsSemiAV] in
lemma isMap_toBase : M.IsMap Y.emptyMotive (𝟙 _) 0 := by
  intro v
  rw [zero_mulVec, map_zero, points_apply]
  simp [h]

/-- Projection to the absolute coefficient when marks are split. -/
def toBase : M.cof ⟶ Y.cof :=
  M.map _ (𝟙 _) 0 (M.isMap_toBase h)

lemma ι_toBase : M.ι ≫ M.toBase h = 𝟙 _ := by
  rw [toBase, ι_map, GS.NatHom.id_cof, ι_empty, Category.id_comp]

lemma perZ_toBase (v : M.shape → ℤ) :
    Y.perZ ((M.toBase h).matrix *ᵥ v) = M.perZ v :=
  perZ_map (M.isMap_toBase h) v

lemma per_toBase (v : M.shape → ℂ) :
    Y.per ((M.toBase h).matrix.castInt ℂ *ᵥ v) = M.per v :=
  per_map (M.isMap_toBase h) v

end

/-! ## Canonical sequence -/

/-- The projection to the lattice coefficient. -/
def π : M.cof ⟶ Coeff.triv a where
  matrix := M.projMat ℤ
  isEquivariant p σ := by
    rw [Coeff.triv_act, castInt_projMat, projMat_mul_act, Matrix.one_mul]

lemma π_matrix : M.π.matrix = M.projMat ℤ := rfl

lemma ι_π : M.ι ≫ M.π = 0 := by
  apply Coeff.hom_ext
  rw [Coeff.comp_matrix, ι_matrix, π_matrix, Coeff.zero_matrix, projMat_mul_inclMat]

/-- Matrix splitting, not claimed to be equivariant. -/
def splitting : Splitting M.ι.matrix M.π.matrix where
  r := (M.inclMat ℤ)ᵀ
  s := (M.projMat ℤ)ᵀ
  zero := by rw [ι_matrix, π_matrix, projMat_mul_inclMat]
  ri := by
    rw [ι_matrix]
    apply ext_of_mulVec_single
    intro
    rw [← mulVec_mulVec, mulVec_inclMat, mulVec_inclMat_transpose, rest_incl, one_mulVec]
  ps := by
    rw [π_matrix]
    apply ext_of_mulVec_single
    intro
    rw [← mulVec_mulVec, mulVec_projMat_transpose, mulVec_projMat, proj_lift, one_mulVec]
  id := by rw [ι_matrix, π_matrix, matrix_blocks]

lemma splitting_r : M.splitting.r = (M.inclMat ℤ)ᵀ := rfl

lemma splitting_s : M.splitting.s = (M.projMat ℤ)ᵀ := rfl

/-- A lattice morphism. -/
def latticeMap (d : Matrix b a ℤ) : Coeff.triv a ⟶ Coeff.triv b :=
  ⟨d, Coeff.isEquivariant_triv _ _ d⟩

lemma latticeMap_matrix (d : Matrix b a ℤ) : (latticeMap d).matrix = d := rfl

lemma map_π {u : Y ⟶ Z} {d : Matrix b a ℤ} (h : M.IsMap N u d) :
    M.map N u d h ≫ N.π = M.π ≫ latticeMap d := by
  apply Coeff.hom_ext
  rw [Coeff.comp_matrix, Coeff.comp_matrix, π_matrix, π_matrix,
      latticeMap_matrix, projMat_mul_map]

lemma pullbackMap_π :
    M.pullbackMap d ≫ M.π = (M.pullback d).π ≫ latticeMap d :=
  map_π _ _ _

lemma pushMap_π :
    M.pushMap u ≫ (M.push u).π = M.π := by
  rw [pushMap, map_π, show latticeMap (1 : Matrix a a ℤ) = 𝟙 _ from rfl,
      Category.comp_id]

lemma ι_zero (h : 𝟙 Y = (0 : Y ⟶ Y)) : M.ι = 0 := by
  have H : 𝟙 Y.cof = (0 : Y.cof ⟶ Y.cof) := by
    rw [← GS.NatHom.id_cof, h, GS.NatHom.zero_cof]
  rw [← Category.id_comp M.ι, H, Limits.zero_comp]

/-- Projection is an isomorphism for trivial Y. -/
def πIso (h : 𝟙 Y = (0 : Y ⟶ Y)) : M.cof ≅ Coeff.triv a :=
  M.π.iso M.splitting.s
    (by
      have H : M.ι.matrix * M.splitting.r = 0 := by
        rw [splitting_r, M.ι_zero h, Coeff.zero_matrix, Matrix.zero_mul]
      have t := M.splitting.id
      rw [H, zero_add] at t
      exact t)
    M.splitting.ps

lemma πIso_hom (h : 𝟙 Y = (0 : Y ⟶ Y)) : (M.πIso h).hom = M.π := rfl

/-- Inclusion is an isomorphism if there are no marks. -/
def ιIso [IsEmpty a] : Y.cof ≅ M.cof :=
  M.ι.iso M.splitting.r M.splitting.ri
    (by
      have H : M.splitting.s * M.π.matrix = 0 := by
        rw [splitting_s, π_matrix,
            show M.projMat ℤ = 0 from Matrix.ext fun i => isEmptyElim i,
            Matrix.mul_zero]
      have t := M.splitting.id
      rw [H, add_zero] at t
      exact t)

lemma ιIso_hom [IsEmpty a] : M.ιIso.hom = M.ι := rfl

instance mono_ι : Mono M.ι where
  right_cancellation f g h := by
    apply Coeff.hom_ext
    have h' := congrArg Coeff.Hom.matrix h
    rw [Coeff.comp_matrix, Coeff.comp_matrix] at h'
    have hh := congrArg (M.splitting.r * ·) h'
    simpa only [← Matrix.mul_assoc, M.splitting.ri, Matrix.one_mul] using hh

instance epi_π : Epi M.π where
  left_cancellation f g h := by
    apply Coeff.hom_ext
    have h' := congrArg Coeff.Hom.matrix h
    rw [Coeff.comp_matrix, Coeff.comp_matrix] at h'
    have hh := congrArg (· * M.splitting.s) h'
    simpa only [Matrix.mul_assoc, M.splitting.ps, Matrix.mul_one] using hh

end BSD.Common.OneMotive

end OAI.NumberTheory.BirchSwinnertonDyer
