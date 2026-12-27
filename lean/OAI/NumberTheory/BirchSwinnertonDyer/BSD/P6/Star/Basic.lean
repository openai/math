module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic

/-!
# Point coordinates on cubics

Use `x P`, `y P` and `t P` also for `P : (ec V).pts K`.
For `rw` lemmas, confirming point arguments explicitly often
helps defeq. `simp` supports `mapPts` through `ec` and
abbreviations thereof.

See `xy_ext`, `chord`, `tangent`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

variable {K F R : Type} [Field K] [Field F] [CommRing R]
variable {V : WeierstrassCurve K}

open scoped Classical in
/-- First affine coordinate, zero at infinity. -/
def x (P : Point V) := if h : P.proj.InChart 2 then h.normed 0 else 0

open scoped Classical in
/-- Second affine coordinate, zero at infinity. -/
def y (P : Point V) := if h : P.proj.InChart 2 then h.normed 1 else 0

/-- Local parameter at infinity. -/
def t (P : Point V) := -x P / y P

@[simp] theorem x_affine (a b : K) (e : V.toAffine.Equation a b) :
    x (Point.affine _ _ e) = a := by
  have h := (Point.inChart_iff (Point.affine a b e)).mpr ⟨_,_,_,rfl⟩
  simpa [x,h,h.self] using h.coords.cross (Point.coords_affine a b e) 0 2

@[simp] theorem y_affine (a b : K) (e : V.toAffine.Equation a b) :
    y (Point.affine _ _ e) = b := by
  have h := (Point.inChart_iff (Point.affine a b e)).mpr ⟨_,_,_,rfl⟩
  simpa [y,h,h.self] using h.coords.cross (Point.coords_affine a b e) 1 2

theorem not_inChart : ¬ (Point.origin V).proj.InChart 2 := by
  rintro h
  obtain ⟨_,_,_,h⟩ := (Point.inChart_iff _).mp h
  exact Point.affine_ne_origin _ _ _ h.symm

@[simp] theorem x_origin : x (Point.origin V) = 0 := _root_.dite_eq_right not_inChart

@[simp] theorem y_origin : y (Point.origin V) = 0 := _root_.dite_eq_right not_inChart

section
variable {U : WeierstrassCurve F}

@[simp] theorem x_point_map (P : Point V) (i : K →+* F) (e : V.map i = U) :
    x (P.map i e) = i (x P) := by
  rcases P.cases_field with rfl | ⟨_,_,_,rfl⟩
  · simp [Point.map_origin]
  · simp [Point.map_affine]

@[simp] theorem y_point_map (P : Point V) (i : K →+* F) (e : V.map i = U) :
    y (P.map i e) = i (y P) := by
  rcases P.cases_field with rfl | ⟨_,_,_,rfl⟩
  · simp [Point.map_origin]
  · simp [Point.map_affine]

@[simp] theorem t_point_map (P : Point V) (i : K →+* F) (e : V.map i = U) :
    t (P.map i e) = i (t P) := by simp [t]

end

section
variable {U : WeierstrassCurve R} [U.IsElliptic] {f : R →+* K} {g : R →+* F}

@[simp] theorem x_aff (a b : K) (e : (U.map f).toAffine.Equation a b) :
    x (aff U f _ _ e) = a := x_affine _ _ e

@[simp] theorem y_aff (a b : K) (e : (U.map f).toAffine.Equation a b) :
    y (aff U f _ _ e) = b := y_affine _ _ e

@[simp] theorem x_map (i : K →+* F) (e : i.comp f = g) (P : (grp U).pt f) :
    x ((grp U).map i e P) = i (x P) := x_point_map P i (map_triangle U e)

@[simp] theorem y_map (i : K →+* F) (e : i.comp f = g) (P : (grp U).pt f) :
    y ((grp U).map i e P) = i (y P) := y_point_map P i (map_triangle U e)

@[simp] theorem t_map (i : K →+* F) (e : i.comp f = g) (P : (grp U).pt f) :
    t ((grp U).map i e P) = i (t P) := t_point_map P i (map_triangle U e)

end

/-! Convenience versions for the `ec` API. -/

section
variable {L : Type} [Field L] {U : WeierstrassCurve L} [U.IsElliptic]
variable [Algebra L K] [Algebra L F]

@[simp] theorem x_mapPts (i : K →ₐ[L] F) (P : (ec U).pts K) :
    x ((ec U).mapPts i P) = i (x P) := x_map (U := U) _ (by exact i.comp_algebraMap) P

@[simp] theorem y_mapPts (i : K →ₐ[L] F) (P : (ec U).pts K) :
    y ((ec U).mapPts i P) = i (y P) := y_map (U := U) _ (by exact i.comp_algebraMap) P

@[simp] theorem t_mapPts (i : K →ₐ[L] F) (P : (ec U).pts K) :
    t ((ec U).mapPts i P) = i (t P) := t_map (U := U) _ (by exact i.comp_algebraMap) P

@[simp] theorem x_extend [Algebra K F] [IsScalarTower L K F] (P : (ec U).pts K) :
    x ((ec U).extend K F P) = algebraMap K F (x P) := x_mapPts (IsScalarTower.toAlgHom L K F) P

@[simp] theorem y_extend [Algebra K F] [IsScalarTower L K F] (P : (ec U).pts K) :
    y ((ec U).extend K F P) = algebraMap K F (y P) := y_mapPts (IsScalarTower.toAlgHom L K F) P

@[simp] theorem t_extend [Algebra K F] [IsScalarTower L K F] (P : (ec U).pts K) :
    t ((ec U).extend K F P) = algebraMap K F (t P) := t_mapPts (IsScalarTower.toAlgHom L K F) P

@[simp] theorem x_smul (g : K ≃ₐ[L] K) (P : (ec U).pts K) :
    x (g • P) = g (x P) := x_mapPts g.toAlgHom P

@[simp] theorem y_smul (g : K ≃ₐ[L] K) (P : (ec U).pts K) :
    y (g • P) = g (y P) := y_mapPts g.toAlgHom P

@[simp] theorem t_smul (g : K ≃ₐ[L] K) (P : (ec U).pts K) :
    t (g • P) = g (t P) := t_mapPts g.toAlgHom P

end

variable [V.IsElliptic]

@[simp] theorem x_zero : x (0 : Point V) = 0 := by rw [Point.zero_eq_origin,x_origin]

@[simp] theorem y_zero : y (0 : Point V) = 0 := by rw [Point.zero_eq_origin,y_origin]

@[simp] theorem t_zero : t (0 : Point V) = 0 := by simp [t]

variable {P Q : Point V}

theorem exists_affine (h : P ≠ 0) : ∃ a b e, P = Point.affine a b e :=
  P.cases_field.resolve_left (by rw [← Point.zero_eq_origin]; exact h)

theorem equation (h : P ≠ 0) : V.toAffine.Equation (x P) (y P) := by
  obtain ⟨a,b,e,rfl⟩ := exists_affine h
  rwa [x_affine, y_affine]

theorem affine_xy (h : P ≠ 0) : Point.affine _ _ (equation h) = P := by
  obtain ⟨a,b,e,rfl⟩ := exists_affine h
  exact Point.affine_eq_affine.mpr ⟨x_affine .., y_affine ..⟩

theorem xy_ext (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : x P = x Q) (hy : y P = y Q) : P = Q :=
  (affine_xy hP).symm.trans ((Point.affine_eq_affine.mpr ⟨hx,hy⟩).trans (affine_xy hQ))

private def here [DecidableEq K] : V.toAffine.Point ≃+ Point V :=
  ofPt V (.id K)

private theorem here_some [DecidableEq K] {a b : K} (h : V.toAffine.Nonsingular a b) :
    here (.some a b h) = Point.affine a b h.1 := rfl

theorem neg_xy (h : P ≠ 0) :
    x (-P) = x P ∧ y (-P) = V.toAffine.negY (x P) (y P) := by
  classical
  let Q : V.toAffine.Point := .mk (equation h)
  have e : here Q = P := affine_xy h
  have := here.map_neg Q
  rw [e] at this
  rw [← this]
  simp [Q, WeierstrassCurve.Affine.Point.mk, here_some]

open WeierstrassCurve.Affine hiding Point

@[simp] theorem x_neg (P : Point V) : x (-P) = x P := by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  · exact (neg_xy h).1

@[simp] theorem x_neg_ec [Algebra K F] (P : (ec V).pts F) : x (-P) = x P :=
  x_neg P

theorem y_neg (h : P ≠ 0) : y (-P) = -y P - V.a₁ * x P - V.a₃ :=
  (neg_xy h).2

theorem x_eq_iff (hP : P ≠ 0) (hQ : Q ≠ 0) : x P = x Q ↔ P = Q ∨ P = -Q := by
  constructor
  · intro hx
    rcases Y_eq_of_X_eq (equation hP) (equation hQ) hx with hy|hy
    · exact Or.inl (xy_ext hP hQ hx hy)
    exact Or.inr (xy_ext hP (neg_ne_zero.mpr hQ) (by simpa) (hy.trans (neg_xy hQ).2.symm))
  · rintro (rfl|rfl) <;> simp

theorem dup_zero_iff (h : P ≠ 0) :
    P+P = 0 ↔ 2*y P + V.a₁*x P + V.a₃ = 0 := by
  rw [add_eq_zero_iff_eq_neg]
  have := y_neg h
  have := xy_ext h (neg_ne_zero.mpr h) (x_neg P).symm
  grind

def SumXY (P Q : Point V) (m : K) : Prop :=
  P+Q ≠ 0 ∧
  x (P+Q) = m^2 + V.a₁*m - V.a₂ - x P - x Q ∧
  y (P+Q) = m * (x P - x (P+Q)) - y P - V.a₁*x (P+Q) - V.a₃

private theorem slope_add [DecidableEq K] (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : ¬(x P = x Q ∧ y P = V.toAffine.negY (x Q) (y Q))) :
    SumXY P Q (V.toAffine.slope (x P) (x Q) (y P) (y Q)) := by
  have eq : here (.mk (equation hP) + .mk (equation hQ)) = P+Q := by
    rw [map_add]
    exact congrArg₂ (· + ·) (affine_xy hP) (affine_xy hQ)
  unfold WeierstrassCurve.Affine.Point.mk at eq
  rw [WeierstrassCurve.Affine.Point.add_some h, here_some] at eq
  rw [SumXY, ← eq, x_affine, y_affine]
  refine ⟨?_,rfl,?_⟩
  · rw [Point.zero_eq_origin]
    apply Point.affine_ne_origin
  · simp only [addY, negY, negAddY]
    ring

/-- Chord formula. -/
theorem chord (m : K) (hP : P ≠ 0) (hQ : Q ≠ 0) (hne : x P ≠ x Q)
    (hm : m * (x P - x Q) = y P - y Q) : SumXY P Q m := by
  classical
  have := slope_add hP hQ (fun e => hne e.1)
  rwa [slope_of_X_ne hne, ← (eq_div_iff (sub_ne_zero.mpr hne)).mpr hm] at this

/-- Tangent formula. -/
theorem tangent (m : K) (hP : P ≠ 0) (hne : 2*y P + V.a₁*x P + V.a₃ ≠ 0)
    (hm : m * (2*y P + V.a₁*x P + V.a₃) =
      3*x P^2 + 2*V.a₂*x P + V.a₄ - V.a₁*y P) : SumXY P P m := by
  classical
  have ne : y P ≠ V.toAffine.negY (x P) (y P) := by
    unfold negY
    grind
  have := slope_add hP hP (fun e => ne e.2)
  have e : y P - V.toAffine.negY (x P) (y P) = 2*y P + V.a₁*x P + V.a₃ := by
    unfold negY
    ring
  rw [slope_of_Y_ne rfl ne, e] at this
  rw [(eq_div_iff hne).mpr hm]
  exact this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
