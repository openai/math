import OAI.Geometry.Manifold.OrientedEmbeddings
import OAI.Geometry.Skein.FramedFamily.LocalDiffeomorphisms

/-!
Orientation-preserving continuous linear isomorphisms are characterized by the sign of their
determinant.
-/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology

open Manifold.TangentOrientation Manifold.Cutting Module

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : ℕ} {o : ModelOrientation E n} {p : ModelOrientation F n} {q : ModelOrientation G n}

def OrientedIso (o : ModelOrientation E n) (p : ModelOrientation F n) (L : E →L[ℝ] F) : Prop :=
  ∃ e : E ≃L[ℝ] F, L = e ∧ map e n o = p

namespace OrientedIso

variable {L : E →L[ℝ] F}

lemma bij (h : OrientedIso o p L) : Bijective L :=
  let ⟨e, d, _⟩ := h
  d ▸ e.bijective

lemma id : OrientedIso o o (.id ℝ _) :=
  ⟨.refl .., rfl, map_id _⟩

lemma comp {K : F →L[ℝ] G} (k : OrientedIso p q K) (h : OrientedIso o p L) :
    OrientedIso o q (K.comp L) := by
  obtain ⟨e, rfl, rfl⟩ := h
  obtain ⟨f, rfl, rfl⟩ := k
  exact ⟨e.trans f, rfl, (map_trans ..).symm⟩

lemma neg (h : OrientedIso o p L) : OrientedIso (-o) (-p) L := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨e, rfl, map_neg ..⟩

lemma shift_eq {e : E ≃L[ℝ] F} (h : OrientedIso o p e) : map e n o = p := by
  obtain ⟨f, eq, d⟩ := h
  have h := DFunLike.congr_fun eq
  exact (show e = f from DFunLike.ext _ _ h) ▸ d

lemma left (h : OrientedIso o p L) {K : F →L[ℝ] E} (k : LeftInverse K L) :
    OrientedIso p o K := by
  obtain ⟨e, rfl, rfl⟩ := h
  refine ⟨e.symm, ContinuousLinearMap.ext fun y => ?_, ?_⟩
  · exact (congrArg K (e.apply_symm_apply y)).symm.trans (k _)
  rw [map_symm, Equiv.symm_apply_apply]

variable [FiniteDimensional ℝ E]

lemma cases (dim : finrank ℝ E = n) (o : ModelOrientation E n) (p : ModelOrientation F n)
    (bij : Bijective L) :
    OrientedIso o p L ∨ OrientedIso (-o) p L := by
  let e := (LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv
  rcases Orientation.eq_or_eq_neg ((map e n).symm p) o (by simp [dim]) with h|h
  · exact .inl ⟨e, rfl, by rw [← h, Equiv.apply_symm_apply]⟩
  exact .inr ⟨e, rfl, by rw [← h, Equiv.apply_symm_apply]⟩

lemma iff_pos (dim : finrank ℝ E = n) {K : E →L[ℝ] E} :
    OrientedIso o o K ↔ 0 < K.det := by
  constructor
  · rintro ⟨e, rfl, h⟩
    exact (Orientation.map_eq_iff_det_pos o e.toLinearEquiv (by simp [dim])).mp h
  intro h
  let e := K.toContinuousLinearEquivOfDetNeZero h.ne'
  exact ⟨e, rfl, (Orientation.map_eq_iff_det_pos o e.toLinearEquiv (by simp [dim])).mpr h⟩

lemma iff_neg (dim : finrank ℝ E = n) {K : E →L[ℝ] E} :
    OrientedIso o (-o) K ↔ K.det < 0 := by
  constructor
  · rintro ⟨e, rfl, h⟩
    exact (Orientation.map_eq_neg_iff_det_neg o e.toLinearEquiv (by simp [dim])).mp h
  intro h
  let e := K.toContinuousLinearEquivOfDetNeZero h.ne
  exact ⟨e, rfl, (Orientation.map_eq_neg_iff_det_neg o e.toLinearEquiv (by simp [dim])).mpr h⟩

lemma det_one_rank (π : E →L[ℝ] ℝ) (x : E) :
    (ContinuousLinearMap.id ℝ E + π.smulRight x).det = 1 + π x := by
  let a := LinearMap.toSpanSingleton ℝ E x
  let b := finBasis ℝ E
  let c := finBasis ℝ ℝ
  change LinearMap.det (LinearMap.id + a.comp π.toLinearMap) = _
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b, Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id c, ← map_add, LinearMap.det_toMatrix,
    LinearMap.det_ring]
  exact congrArg _ (congrArg π (one_smul ℝ x))

omit [FiniteDimensional ℝ E] in
lemma peel (h : OrientedIso o p L) {R : G →L[ℝ] E} (k : OrientedIso q p (L.comp R)) :
    OrientedIso q o R := by
  obtain ⟨e, rfl, i⟩ := h
  have r : OrientedIso p o e.symm := ⟨_, rfl, by rw [← i, map_symm, Equiv.symm_apply_apply]⟩
  have d := r.comp k
  exact (show (e.symm : F →L[ℝ] E).comp ((e : E →L[ℝ] F).comp R) = R from
    ContinuousLinearMap.ext fun x => e.symm_apply_apply _) ▸ d

lemma pivot (dim : finrank ℝ E = n) (h : OrientedIso o p L)
    (π : E →L[ℝ] ℝ) (x : E) {M : E →L[ℝ] F}
    (m : ∀ y, M y = L y + π y • L x) :
    (OrientedIso o p M ↔ 0 < 1 + π x) ∧
    (OrientedIso o (-p) M ↔ 1 + π x < 0) := by
  let R := ContinuousLinearMap.id ℝ E + π.smulRight x
  have e : M = L.comp R :=
    ContinuousLinearMap.ext fun y => (m y).trans (by rw [← map_smul, ← map_add]; rfl)
  subst M
  rw [← det_one_rank, ← iff_pos (o := o) dim, ← iff_neg (o := o) dim]
  exact ⟨⟨fun k => h.peel k, fun k => h.comp k⟩,
    ⟨fun k => h.neg.peel k, fun k => h.neg.comp k⟩⟩

lemma blend (dim : finrank ℝ E = n) {M : E →L[ℝ] F}
    (h : OrientedIso o p L) (k : OrientedIso o p M)
    (π : E →L[ℝ] ℝ) (v : F)
    (m : ∀ y, M y = L y + π y • v)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a + b = 1) :
    OrientedIso o p (a • L + b • M) := by
  obtain ⟨x, rfl⟩ := h.bij.2 v
  have d := (h.pivot dim π x m).1.mp k
  refine (h.pivot dim π (b • x) ?_).1.mpr ?_
  · intro y
    change a • L y + b • M y = _
    rw [m y, smul_add, ← add_assoc, ← add_smul, e, one_smul, map_smul, smul_comm b]
  · rw [map_smul, smul_eq_mul]
    rcases hb.eq_or_lt with g|g
    · rw [← g, zero_mul, add_zero]
      exact one_pos
    linarith [mul_pos g d]

end OrientedIso
end

variable {n : ℕ} {A B : OpenManifold n} {o : Orientation.Field A} {p : Orientation.Field B}
  {f : A.X → B.X} {x}

lemma SmoothAt.positive_iff (h : SmoothAt A B f x) :
    Manifold.Orientation.PreservesOrientationAt o p f x ↔ OrientedIso (o.field x) (p.field (f x))
      (derivAt A B f x) :=
  ⟨fun k => ⟨AtlasOrientation.derivativeEquiv k.regular, rfl, k.preserves⟩, fun k =>
    ⟨h.localDiffeoAt k.bij, k.shift_eq⟩⟩

end

end OAI.Geometry.Skein.FramedFamily
