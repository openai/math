module

public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.QuotientPoint

/-!
# Grassmannians

Functor of rank-`r` quotient bundles of an arbitrary QC module. The points
are defined using kernels (so there is no choice of representative involved).
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {A B C : CommAlgCat.{0} k} {M : QC X} {r : ℕ}

namespace Grass

/-- Points on the relative Grassmannian. -/
structure Point (M : QC X) (r : ℕ) (A : CommAlgCat.{0} k) where
  base : X A
  pt : QuotientPoint A (M.obj base) r

namespace Point

/-- Pullback on points. -/
def map (φ : A ⟶ B) (x : Point M r A) : Point M r B :=
  ⟨X.map φ x.base, x.pt.map (M.isBC φ rfl)⟩

lemma map_eq_iff (φ : A ⟶ B) (x : Point M r A) (y : Point M r B) :
    map φ x = y ↔
      ∃ h : X.map φ x.base = y.base, x.pt.map (M.isBC φ h) = y.pt := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · obtain ⟨y, py⟩ := y
    simp only
    rintro ⟨rfl, h⟩
    exact congrArg (Point.mk _) h

lemma map_id (x : Point M r A) : map (𝟙 A) x = x := by
  have h := X.map_id x.base
  refine (map_eq_iff ..).mpr ⟨h, QuotientPoint.ext ?_⟩
  have : M.mapL (𝟙 A) h = LinearMap.id := LinearMap.ext (M.map_id _)
  rw [QuotientPoint.kernel_map, this]
  exact spanMap_id

lemma map_comp (φ : A ⟶ B) (ψ : B ⟶ C) (x : Point M r A) :
    map (φ ≫ ψ) x = map ψ (map φ x) := by
  have : RingHomCompTriple (φ.hom : A →+* B) (ψ.hom : B →+* C)
      ((φ ≫ ψ).hom : A →+* C) := ⟨rfl⟩
  have h := X.map_comp φ ψ x.base
  refine (map_eq_iff ..).mpr ⟨h, QuotientPoint.ext ?_⟩
  have : M.mapL (φ ≫ ψ) h =
      (M.mapL ψ rfl).comp (M.mapL φ rfl) :=
    LinearMap.ext fun _ ↦ (M.map_map ..).symm
  change spanMap (M.mapL (φ ≫ ψ) h) _ = _
  rw [this, spanMap_comp]
  rfl

end Point
end Grass

/-- Relative Grassmannian of rank-`r` quotients of `M`. -/
def Grass (M : QC X) (r : ℕ) : Space k where
  obj := Grass.Point M r
  map := Grass.Point.map
  map_id := Grass.Point.map_id
  map_comp := Grass.Point.map_comp

/-- Projectivization (quotient convention). -/
abbrev ProjB (M : QC X) : Space k := Grass M 1

namespace Grass

/-- Projection. -/
def π (M : QC X) (r : ℕ) : Grass M r ⟶ X :=
  ⟨fun x ↦ x.base, fun _ _ ↦ rfl⟩

@[simp] lemma π_app (x : Grass M r A) : (π M r).app x = x.base := rfl

@[simp] lemma base_map (φ : A ⟶ B) (x : Grass M r A) :
    ((Grass M r).map φ x).base = X.map φ x.base := rfl

lemma map_eq_iff {φ : A ⟶ B} {x : Grass M r A} {y : Grass M r B} :
    (Grass M r).map φ x = y ↔
      ∃ h : X.map φ x.base = y.base, x.pt.map (M.isBC φ h) = y.pt :=
  Point.map_eq_iff ..

variable {φ : A ⟶ B} {x : Grass M r A} {y : Grass M r B}

lemma base_map_eq (h : (Grass M r).map φ x = y) :
    X.map φ x.base = y.base := congrArg Point.base h

lemma pt_map_eq (h : (Grass M r).map φ x = y) :
    x.pt.map (M.isBC φ (base_map_eq h)) = y.pt :=
  (map_eq_iff.mp h).choose_spec

lemma kernel_map_eq (h : (Grass M r).map φ x = y) :
    spanMap (M.mapL φ (base_map_eq h)) x.pt.kernel = y.pt.kernel :=
  congrArg QuotientPoint.kernel (pt_map_eq h)

lemma kernel_le (h : (Grass M r).map φ x = y) :
    x.pt.kernel ≤ y.pt.kernel.comap (M.mapL φ (base_map_eq h)) :=
  spanMap_le.mp (kernel_map_eq h).le

/-- Tautological quotient bundle. -/
def Q (M : QC X) (r : ℕ) : QC (Grass M r) :=
  QC.mk'
    (fun x ↦ ModuleCat.of _ (_ ⧸ x.pt.kernel))
    (fun _ h ↦ Submodule.mapQ _ _ _ (kernel_le h))
    (by
      intro A x m
      obtain ⟨m, rfl⟩ := x.pt.kernel.mkQ_surjective m
      exact congrArg x.pt.kernel.mkQ (M.map_id _ m))
    (by
      intro A B C x y z φ ψ h h' m
      obtain ⟨m, rfl⟩ := x.pt.kernel.mkQ_surjective m
      exact congrArg z.pt.kernel.mkQ (M.map_map φ ψ (base_map_eq h) (base_map_eq h') m))
    (by
      rintro A B x _ φ rfl
      exact (M.isBC φ rfl).mapQ _)

lemma hasRank_Q (M : QC X) (r : ℕ) : (Q M r).HasRank r :=
  fun _ x ↦ x.pt.hasRank

/-- Tautological surjection. -/
def q (M : QC X) (r : ℕ) : (QC.pull (π M r)).obj M ⟶ Q M r :=
  QC.Hom.mk' (fun x ↦ x.pt.kernel.mkQ) (fun _ _ _ ↦ rfl)

lemma surjective_q_app (x : Grass M r A) : Function.Surjective ((q M r).app x) :=
  x.pt.kernel.mkQ_surjective

lemma ker_q (x : Grass M r A) :
    LinearMap.ker ((q M r).appL x) = x.pt.kernel :=
  x.pt.kernel.ker_mkQ

end Grass
end OAI.NumberTheory.Langlands.AG
