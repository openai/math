module

import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Correction
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Pullback.Hood.SmoothLifting
import all OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Pullback.Hood.SmoothLifting
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.RegularCoordinate

noncomputable section
open CategoryTheory Limits OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Pullback
open Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Correction

variable {A B C R S : CommRingCat.{0}}
private lemma regular {t : A} (ht : IsRegular t) (I : Ideal A) :
    IsRegular ((Hood.φ I).hom t) := by
  let F := Hood.sys I
  rw [Commute.isRegular_iff (.all _)]
  intro x y e
  obtain ⟨i,x,rfl⟩ := Hood.from_stage x
  obtain ⟨j,y,rfl⟩ := Hood.from_stage y
  have map {a b : Under A} (f : a ⟶ b) (x) :
      f.right.hom (a.hom.hom t * x) = b.hom.hom t * f.right.hom x := by
    rw [map_mul, ← Under.w f]
    rfl
  obtain ⟨k,f,g,h⟩ := Concrete.isColimit_exists_of_rep_eq (i := i) (j := j) _
    (isColimitOfPreserves (Under.forget A) (colimit.isColimit F))
    ((F.obj i).hom.hom t * x) ((F.obj j).hom.hom t * y)
    ((map (colimit.ι F i) x).trans (e.trans (map (colimit.ι F j) y).symm))
  change (F.map f).right.hom _ = (F.map g).right.hom _ at h
  rw [map,map] at h
  have sm : (F.obj k).hom.hom.Smooth := by
    let := (F.obj k).hom.hom.toAlgebra
    have : Algebra.Etale A (F.obj k).right := (Hood.hood k).etale
    exact inferInstanceAs (Algebra.Smooth ..)
  change (colimit.ι F i).right.hom x = (colimit.ι F j).right.hom y
  rw [← colimit.w F f, ← colimit.w F g]
  exact congrArg (colimit.ι F k).right.hom ((sm.flat.map_regular ht).1 h)

private abbrev away (s : R ⟶ S) (p : R) :=
  (algebraMap S (Localization.Away (s.hom p))).comp s.hom

private def solution (p : A) (s : R ⟶ S) (r : R ⟶ A)
    (q : A ⟶ B) (x : S ⟶ B) (φ : A ⟶ C) (y : S ⟶ C) :=
  s ≫ y = r ≫ φ ∧ ∀ {D} (c : C ⟶ D) (b : B ⟶ D),
    φ ≫ c = q ≫ b → (φ ≫ c).hom p = 0 → y ≫ c = x ≫ b

private lemma hens (s : R ⟶ S) (p : R)
    (fp : s.hom.FinitePresentation) (sm : (away s p).Smooth) :
    ∃ n : ℕ, ∀ {A B} (r : R ⟶ A) (q : A ⟶ B) (x : S ⟶ B),
      IsRegular (r.hom p) → Surjective q.hom →
      (∀ a, q.hom a = 0 → (r.hom p)^n ∣ a) → s ≫ x = r ≫ q →
      ∃ y, solution (r.hom p) s r q x (Hood.φ (Ideal.span {r.hom p})) y := by
  let := s.hom.toAlgebra
  have sm' : Algebra.Smooth R (Localization.Away (s.hom p)) := by
    rw [← RingHom.smooth_algebraMap, IsScalarTower.algebraMap_eq R S]
    exact sm
  let M : Model R p := { A := S, smooth := sm', fp := fp }
  obtain ⟨e⟩ := equations M
  obtain ⟨n,h⟩ := correct_uniform.{0} e
  refine ⟨n, ?_⟩

  intro A B r q x reg sur ker hx
  let t := r.hom p
  let I := Ideal.span {t}
  let C := Hood.H I
  let φ := Hood.φ I
  let := r.hom.toAlgebra
  let := (r ≫ q).hom.toAlgebra
  let := (r ≫ φ).hom.toAlgebra
  let f : A →ₐ[R] C := ⟨φ.hom,fun _ => rfl⟩
  let g : A →ₐ[R] B := ⟨q.hom,fun _ => rfl⟩
  let u : M.A →ₐ[R] B := ⟨x.hom,fun z => congr($(hx).hom z)⟩
  choose a ha using fun i => (show Surjective g from sur) (u (e.x i))
  have hn : e.Near n (f ∘ a) := by
    intro i
    rw [ev_map, ← f.commutes, ← map_pow]
    refine map_dvd f (ker _ ?_)
    change g _ = 0
    rw [← ev_map,show g ∘ a = u ∘ e.x from funext ha]
    exact e.map e.zero u i
  have := Hood.henselian I
  have hs : Solve p C := solve (Hood.J I)
    (Ideal.mem_map_of_mem φ.hom (Ideal.subset_span (Set.mem_singleton t)))
  obtain ⟨w,hw,dvd⟩ := h C (regular reg I) hs _ hn
  obtain ⟨y,rfl⟩ := e.lift hw
  refine ⟨CommRingCat.ofHom y.toRingHom, CommRingCat.hom_ext (RingHom.ext y.commutes), ?_⟩

  intro D c b eq z
  let := (r ≫ φ ≫ c).hom.toAlgebra
  let k : C →ₐ[R] D := ⟨c.hom,fun _ => rfl⟩
  let l : B →ₐ[R] D := ⟨b.hom,fun j => congr($(eq.symm).hom (r.hom j))⟩
  suffices h : k.comp y = l.comp u from CommRingCat.hom_ext congr($(h).toRingHom)
  apply e.ext
  funext i
  have h := map_dvd k (dvd i)
  rw [show k (algebraMap _ _ p) = 0 from z, map_sub,zero_dvd_iff,sub_eq_zero] at h
  exact h.trans ((show k (f (a i)) = l (g (a i)) from congr($(eq).hom (a i))).trans
    (congrArg l (ha i)))

/-- Approximation over a base R, equation p ∈ R. If S/R smooth away from p,
points modulo a sufficiently deep power lift (mod p) up to étale neighbourhood.
-/
public theorem approximate (s : R ⟶ S) (p : R) (fp : s.hom.FinitePresentation)
    (sm : ((algebraMap S (Localization.Away (s.hom p))).comp s.hom).Smooth) :
    ∃ n : ℕ, ∀ {A B} (r : R ⟶ A) (q : A ⟶ B) (x : S ⟶ B),
      IsRegular (r.hom p) → Surjective q.hom →
      (∀ a, q.hom a = 0 → (r.hom p)^n ∣ a) → s ≫ x = r ≫ q →
      ∃ (C : CommRingCat) (φ : A ⟶ C) (y : S ⟶ C), Hood.IsHood (Ideal.span {r.hom p}) φ ∧
        s ≫ y = r ≫ φ ∧ ∀ {D} (c : C ⟶ D) (b : B ⟶ D),
          φ ≫ c = q ≫ b → (φ ≫ c).hom (r.hom p) = 0 → y ≫ c = x ≫ b := by
  obtain ⟨n,h⟩ := hens s p fp sm
  refine ⟨n, ?_⟩
  intro A B r q x reg sur ker hx
  let I := Ideal.span {r.hom p}
  obtain ⟨y,hy,eq⟩ := h r q x reg sur ker hx
  obtain ⟨i,w,hw,rfl⟩ := Hood.descend (Hood.sys I) _ (colimit.isColimit _) r s fp y hy
  refine ⟨_,_,w,Hood.hood i, hw, ?_⟩
  intro D c b e z
  have le : I ≤ RingHom.ker (Hood.leg i ≫ c).hom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr z)
  obtain ⟨k,hk,_⟩ := Hood.thin I _ le
  have hk' : Hood.inc i ≫ k = c := (Hood.hood i).thin _ le |>.unique
    (by rw [← Category.assoc,show Hood.leg i ≫ Hood.inc i = _ from Under.w ..]; exact hk) rfl
  rw [← hk', ← Category.assoc]
  exact eq k b (hk.trans e) (hk.symm ▸ z)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Correction
