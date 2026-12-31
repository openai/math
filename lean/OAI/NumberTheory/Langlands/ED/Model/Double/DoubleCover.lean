module

public import OAI.NumberTheory.Langlands.ED.Model
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Fiber of the double cover

After a frame choice on the base point, the fiber is given by
the quadratic algebra.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Model.Double

open _root_.CategoryTheory AG QC Line QuadraticAlgebra

variable {A B D' : CommAlgCat.{0} K0}

abbrev Quad (a : A) := CommAlgCat.of K0 (QuadraticAlgebra A a 0)

def extend (a : A) : A ⟶ Quad a :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom ..)

lemma omega_sq (a : A) : (ω : Quad a) ^ 2 = extend a a := by
  rw [sq, omega_mul_omega_eq_mk]
  change _ = algebraMap _ (QuadraticAlgebra A a 0) _
  ext <;> simp

lemma decomp (a x y : A) :
    extend a x + extend a y * ω = (⟨x, y⟩ : Quad a) := by
  rw [mk_eq_add_smul_omega, Algebra.smul_def]
  rfl

lemma ext {a : A} (φ ψ : Quad a ⟶ B)
    (h : extend a ≫ φ = extend a ≫ ψ) (k : φ ω = ψ ω) :
    φ = ψ := by
  have e (x) : φ (extend a x) = ψ (extend a x) :=
    congrArg (fun g => g.hom x) h
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  rintro ⟨x, y⟩
  change φ _ = ψ _
  rw [← decomp, map_add, map_add, map_mul, map_mul, e, e, k]

lemma lift {a : A} (φ : A ⟶ B) (y : B) (h : y ^ 2 = φ a) :
    ∃ ψ : Quad a ⟶ B, extend a ≫ ψ = φ ∧ ψ ω = y := by
  let := φ.hom.toRingHom.toAlgebra
  let : IsScalarTower K0 A B := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x =>
    (φ.hom.commutes x).symm)
  let z : {u : B // u*u = a • (1 : B) + (0 : A) • u} :=
    ⟨y, by rw [← sq, h, zero_smul, add_zero, Algebra.smul_def, mul_one]; rfl⟩
  let f := QuadraticAlgebra.lift z
  exact ⟨CommAlgCat.ofHom (f.restrictScalars K0),
    CommAlgCat.hom_ext (AlgHom.ext f.commutes),
    congrArg Subtype.val (QuadraticAlgebra.lift.symm_apply_apply z)⟩

variable {p : P A} (e : H.Frame p)

def val := branch (e.coeff ((ProjSpace.coord BasePt 0).eval p))
    (e.coeff ((ProjSpace.coord BasePt 1).eval p))

abbrev R := Quad (val e)
abbrev ι := extend (val e)

-- Function giving the y-coordinate in a specified frame at the projection.
def ycoeff (q : C A) (d : H.Frame (π.app q)) : A :=
  (d.mul d).coeff (ys.eval q)

/-- Coordinate as we extend the base. -/
def ycoord (φ : A ⟶ B) (q : C B) (h : P.map φ p = π.app q) :=
  ycoeff q (e.map φ h)

lemma rep (φ : A ⟶ B) (q : C B) (h : P.map φ p = π.app q) :
    Rep q (φ (e.coeff ((ProjSpace.coord BasePt 0).eval p)))
      (φ (e.coeff ((ProjSpace.coord BasePt 1).eval p))) (ycoord e φ q h) :=
  ⟨(e.map φ h).pull π, e.coeff_eval_map (ProjSpace.coord BasePt 0) φ h,
    e.coeff_eval_map (ProjSpace.coord BasePt 1) φ h, rfl⟩

lemma val_map (φ : A ⟶ B) {z} (h : P.map φ p = z) :
    val (e.map φ h) = φ (val e) := by
  simp only [val, Frame.coeff_eval_map, branch, map_mul, map_sub]

lemma ycoeff_sq (q : C A) (d : H.Frame (π.app q)) :
    ycoeff q d ^ 2 = val d :=
  (equation_zero q.val (d.pull pr)).mp q.property

lemma ycoord_sq (φ : A ⟶ B) (q : C B) (h : P.map φ p = π.app q) :
    ycoord e φ q h ^ 2 = φ (val e) := by rw [ycoord, ycoeff_sq, val_map]

lemma pull_map (q : C A) (d : H.Frame (π.app q)) (ψ : A ⟶ B) :
    (d.map ψ (π.naturality ψ q).symm).pull π =
      (d.pull π).map ψ (rfl : C.map ψ q = _) := rfl

lemma ycoeff_map (q : C A) (d : H.Frame (π.app q)) (ψ : A ⟶ B) :
    ycoeff (C.map ψ q) (d.map ψ (π.naturality ψ q).symm) = ψ (ycoeff q d) := by
  let d' := d.pull π
  change ((d'.map ψ rfl).mul (d'.map ψ rfl)).coeff (ys.eval (C.map ψ q)) = _
  erw [← Frame.mul_map, Frame.coeff_eval_map]
  rfl

lemma ycoord_map (φ : A ⟶ B) (q : C B) (h : P.map φ p = π.app q) (ψ : B ⟶ D') :
    ycoord e (φ ≫ ψ) (C.map ψ q) (by rw [P.map_comp, h, π.naturality]) = ψ (ycoord e φ q h) := by
  rw [ycoord, ycoord, ← Frame.map_map e φ ψ h (π.naturality ψ q).symm, ycoeff_map]

lemma exists_sq (φ : A ⟶ B) (y : B) (hy : y^2 = φ (val e)) :
    ∃ (q : C B) (h : P.map φ p = π.app q), ycoord e φ q h = y := by
  let d := e.map φ rfl
  let r : D B := ⟨_, (d.mul d).coeffL.symm y⟩
  have ha : (d.mul d).coeff r.2 = y := (d.mul d).coeffL.apply_symm_apply y
  have hr : equation.eval r = 0 := by
    rw [equation_zero _ (d.pull pr)]
    change (d.mul d).coeff r.2 ^ 2 = val (e.map φ rfl)
    rw [ha, hy, val_map]
  exact ⟨⟨r, hr⟩, rfl, ha⟩

def univ : C (R e) := (exists_sq e (ι e) _ (omega_sq _)).choose

lemma hu : P.map (ι e) p = π.app (univ e) :=
  (exists_sq e (ι e) _ (omega_sq _)).choose_spec.choose

lemma coord_u : ycoord e (ι e) (univ e) (hu e) = ω :=
  (exists_sq e (ι e) _ (omega_sq _)).choose_spec.choose_spec

lemma coord_of_univ (ψ : R e ⟶ B) (φ : A ⟶ B) (q : C B)
    (h : P.map φ p = π.app q) (hψ : ι e ≫ ψ = φ) (hq : C.map ψ (univ e) = q) :
    ycoord e φ q h = ψ ω := by
  subst φ q
  rw [ycoord_map _ _ _ (hu e), coord_u]

lemma univ_lift (φ : A ⟶ B) (q : C B) (h : P.map φ p = π.app q) :
    ∃ ψ : R e ⟶ B, ι e ≫ ψ = φ ∧ C.map ψ (univ e) = q := by
  obtain ⟨ψ, rfl, w⟩ := lift _ _ (ycoord_sq e _ _ h)
  refine ⟨ψ, rfl, Rep.eq ?_ (rep e _ _ h)⟩
  have k := rep e (ι e ≫ ψ) (C.map ψ (univ e)) (by rw [P.map_comp, hu, π.naturality])
  rwa [ycoord_map _ _ _ (hu e), coord_u, w] at k

lemma pb : IsPullback (Space.ofPoint (univ e)) (Spec.map (ι e)) π (Space.ofPoint p) := by
  refine Space.isPullback_of_app (Space.hom_ext fun _ ψ => ?_) ?_ ?_
  · change π.app (C.map ψ _) = P.map (_ ≫ ψ) _
    erw [P.map_comp, hu, π.naturality]
  · intro B φ ψ he w
    apply ext _ _ w
    have h : P.map (ι e ≫ φ) p = π.app (C.map φ (univ e)) := by
      erw [P.map_comp, hu, π.naturality]
    exact (coord_of_univ e φ _ _ h rfl rfl).symm.trans
      (coord_of_univ e ψ _ _ h w.symm he.symm)
  · intro B q φ h
    obtain ⟨ψ, a, b⟩ := univ_lift e φ q h.symm
    exact ⟨ψ, b, a⟩

end OAI.NumberTheory.Langlands.ED.Model.Double
