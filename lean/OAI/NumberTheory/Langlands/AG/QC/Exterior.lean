module

public import OAI.NumberTheory.Langlands.AG.QC.Surjective
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
public import OAI.NumberTheory.Langlands.ExteriorMap

import OAI.NumberTheory.Langlands.ExteriorRank

/-!
# Exterior powers and determinant of quasi-coherent modules

* `QC.exterior M n`, `QC.Hom.exterior f n`, `QC.exteriorFunctor X n`.
* `M.wedge` on a tuple over a point. `exterior_induction` and `exterior_hom_ext`.
* `QC.HasRank.det` determinant line, constant rank.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.QC

open CategoryTheory exteriorPower

variable {k : Type} [CommRing k] {X Y : Space k} {M N P : QC X}
variable {A B : CommAlgCat.{0} k} {x : X A} {y : X B} {m n : ℕ}

/-- Exterior power, strictly compatible with pullback. -/
def exterior (M : QC X) (n : ℕ) : QC X := by
  refine mk'
    (fun {A} x => ModuleCat.of A ↥(⋀[A]^n (M.obj x)))
    (fun φ h => Exterior.map n (M.mapL φ h)) ?_ ?_ (fun φ h => (M.isBC φ h).exterior n)
  · intro A x v
    have e : (M.mapL (𝟙 _) (X.map_id x) : M.obj x →ₗ[A] M.obj x) = LinearMap.id :=
      LinearMap.ext (M.map_id x)
    change Exterior.map n (σ := RingHom.id A) _ v = v
    rw [e, Exterior.map_id]; rfl
  · intro A B C x y z φ ψ h h' v
    let σ : A →+* B := φ.hom
    let τ : B →+* C := ψ.hom
    let : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
    have e : ((M.mapL ψ h').comp (M.mapL φ h) :
        M.obj x →ₛₗ[τ.comp σ] M.obj z) =
        M.mapL (φ ≫ ψ) (by rw [X.map_comp, h, h']) :=
      LinearMap.ext (M.map_map φ ψ h h')
    exact DFunLike.congr_fun ((Exterior.map_comp n (ρ := τ.comp σ) _ _).symm.trans
      (congrArg (Exterior.map n) e)) v

lemma exterior_obj (M : QC X) (n : ℕ) (x : X A) :
    (M.exterior n).obj x = ModuleCat.of A ↥(⋀[A]^n (M.obj x)) := rfl

lemma exterior_map (M : QC X) (n : ℕ) (φ : A ⟶ B) (h : X.map φ x = y)
    (v : (M.exterior n).obj x) :
    (M.exterior n).map φ h v = Exterior.map n (M.mapL φ h) v := rfl

/-- Wedging vectors at a point. -/
def wedge (M : QC X) : M.obj x [⋀^Fin n]→ₗ[A] (M.exterior n).obj x :=
  ιMulti A n

@[simp]
lemma exterior_map_wedge (φ : A ⟶ B) (h : X.map φ x = y) (v : Fin n → M.obj x) :
    (M.exterior n).map φ h (M.wedge v) = M.wedge (M.map φ h ∘ v) :=
  Exterior.map_ιMulti n (M.mapL φ h) v
@[elab_as_elim]
lemma exterior_induction {p : (M.exterior n).obj x → Prop} (t : (M.exterior n).obj x)
    (wedge : ∀ v, p (M.wedge v)) (zero : p 0)
    (add : ∀ a b, p a → p b → p (a + b))
    (smul : ∀ (r : A) a, p a → p (r • a)) : p t :=
  Exterior.induction t wedge zero add smul

lemma exterior_hom_ext {f g : M.exterior n ⟶ N}
    (h : ∀ ⦃A⦄ (x : X A) v, f.app x (M.wedge v) = g.app x (M.wedge v)) :
    f = g :=
  hom_ext fun _ x => DFunLike.congr_fun
    (show f.appL x = g.appL x from Exterior.ext (h x))

section Lift

variable (f : ∀ ⦃A⦄ (x : X A), M.obj x [⋀^Fin n]→ₗ[A] N.obj x)
    (hf : ∀ ⦃A B⦄ ⦃x : X A⦄ ⦃y : X B⦄ (φ : A ⟶ B) (h : X.map φ x = y) v,
      f y (M.map φ h ∘ v) = N.map φ h (f x v))

/-- Lift an alternating map. -/
def exteriorLift (hf : ∀ ⦃A B⦄ ⦃x : X A⦄ ⦃y : X B⦄ (φ : A ⟶ B) (h : X.map φ x = y) v,
      f y (M.map φ h ∘ v) = N.map φ h (f x v)) : M.exterior n ⟶ N := by
  refine Hom.mk' (fun x => alternatingMapLinearEquiv (f x)) ?_
  intro A B x y φ h t
  have e : (alternatingMapLinearEquiv (f y)).comp (Exterior.map n (M.mapL φ h)) =
      (N.mapL φ h).comp (alternatingMapLinearEquiv (f x)) := by
    apply Exterior.ext
    intro v
    rw [LinearMap.comp_apply, Exterior.map_ιMulti, LinearMap.comp_apply,
      alternatingMapLinearEquiv_apply_ιMulti, alternatingMapLinearEquiv_apply_ιMulti]
    exact hf φ h v
  exact DFunLike.congr_fun e t

@[simp]
lemma exteriorLift_app_wedge (v : Fin n → M.obj x) :
    (exteriorLift f hf).app x (M.wedge v) = f x v :=
  alternatingMapLinearEquiv_apply_ιMulti ..

end Lift

/-- Functoriality on morphisms. -/
def Hom.exterior (f : M ⟶ N) (n : ℕ) : M.exterior n ⟶ N.exterior n :=
  exteriorLift (fun _ x => N.wedge.compLinearMap (f.appL x)) (by
    intro A B x y φ h v
    change N.wedge (f.app y ∘ M.map φ h ∘ v) =
      (N.exterior n).map φ h (N.wedge (f.app x ∘ v))
    rw [exterior_map_wedge]
    congr 1
    funext i
    exact f.naturality φ h (v i))

lemma Hom.exterior_app (f : M ⟶ N) (t : (M.exterior n).obj x) :
    (f.exterior n).app x t = exteriorPower.map n (f.appL x) t := rfl

@[simp]
lemma Hom.exterior_app_wedge (f : M ⟶ N) (v : Fin n → M.obj x) :
    (f.exterior n).app x (M.wedge v) = N.wedge (f.app x ∘ v) :=
  map_apply_ιMulti (f.appL x) _
@[simp]
lemma exterior_id (M : QC X) (n : ℕ) : Hom.exterior (𝟙 M) n = 𝟙 _ :=
  exterior_hom_ext fun _ _ _ => Hom.exterior_app_wedge ..

lemma exterior_comp (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    (f ≫ g).exterior n = f.exterior n ≫ g.exterior n := by
  apply exterior_hom_ext
  intro A x v
  rw [comp_app, Hom.exterior_app_wedge, Hom.exterior_app_wedge, Hom.exterior_app_wedge]
  rfl

/-- Exterior power functor. -/
@[simps]
def exteriorFunctor (X : Space k) (n : ℕ) : QC X ⥤ QC X where
  obj M := M.exterior n
  map f := f.exterior n
  map_id _ := exterior_id ..
  map_comp _ _ := exterior_comp ..

lemma pull_exterior (g : Y ⟶ X) (M : QC X) (n : ℕ) :
    (pull g).obj (M.exterior n) = ((pull g).obj M).exterior n := rfl

lemma pull_exterior_hom (g : Y ⟶ X) (f : M ⟶ N) (n : ℕ) :
    (pull g).map (f.exterior n) = ((pull g).map f).exterior n := rfl

lemma pull_exteriorFunctor (g : Y ⟶ X) (n : ℕ) :
    exteriorFunctor X n ⋙ pull g = pull g ⋙ exteriorFunctor Y n := rfl
lemma Surjective.exterior {f : M ⟶ N} (h : Surjective f) (n : ℕ) :
    Surjective (f.exterior n) :=
  fun _ x => map_surjective (f := f.appL x) (h x)

lemma IsBundle.exterior (h : M.IsBundle) (n : ℕ) : (M.exterior n).IsBundle :=
  fun _ x => (h x).exterior n

lemma HasRank.exterior (h : M.HasRank m) (n : ℕ) :
    (M.exterior n).HasRank (m.choose n) :=
  fun _ x => (h x).exterior n

lemma HasRank.isLine_det (h : M.HasRank m) : (M.exterior m).IsLine :=
  fun _ x => (h x).det

/-- Determinant of a vector bundle of constant rank. -/
def HasRank.det (h : M.HasRank m) : Line X :=
  ⟨_, h.isLine_det⟩

@[simp]
lemma HasRank.det_sheaf (h : M.HasRank m) :
    h.det.sheaf = M.exterior m := rfl

lemma HasRank.pull_det (h : M.HasRank m) (g : Y ⟶ X) :
    h.det.pull g = (h.pull g).det := rfl

end OAI.NumberTheory.Langlands.AG.QC
