module

public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.QC.Surjective

import OAI.NumberTheory.Langlands.ChangeMap
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.FpqcTools
import OAI.NumberTheory.Langlands.HasRank.Away

/-!
# Testing and constructing morphisms of QC modules on perfect algebras

The perfect-locality hypothesis is enough, no scheme or sheaf hypothesis needed.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} {A : CommAlgCat.{0} k}

lemma PerfectLocal.locally [PerfectLocal p X] (x : X A) :
    ZLocal A fun {B} φ => ∃ (P : CommAlgCat.{0} k) (_ : PerfectRing P p)
      (y : X P) (ψ : P ⟶ B), X.map ψ y = X.map φ x :=
  ((PerfectLocal.zarEquiv (p := p)).surj x).mono fun _ ⟨y,h⟩ =>
    ⟨_, inferInstance, y, core.proj p _, h⟩

namespace QC
variable {M N : QC X}

lemma HasRank.of_perfect [PerfectLocal p X] {n : ℕ}
    (h : ∀ (P : CommAlgCat.{0} k) [PerfectRing P p] (x : X P),
      Langlands.HasRank P (M.obj x) n) :
    M.HasRank n := by
  intro A x
  refine HasRank.of_principal_locus fun q => ?_
  obtain ⟨s,hs,P,_,y,ψ,e⟩ := ((PerfectLocal.locally p x) q).exists_away
  exact ⟨s,hs,HasRank.to_principal_locus s
    ((h _ y).baseChange (M.isBC ψ e)) (M.isBC (toAway s) rfl)⟩

lemma Surjective.of_perfect [PerfectLocal p X] {f : M ⟶ N}
    (h : ∀ (P : CommAlgCat.{0} k) [PerfectRing P p] (x : X P),
      Function.Surjective (f.app x)) : Surjective f := by
  intro A x
  refine f.app_surjective_of_fLocal x ((PerfectLocal.locally p x).fpqc.mono ?_)
  rintro B φ ⟨P,_,y,ψ,e⟩ m
  change m ∈ (f.appL _).range
  induction m using (N.isBC ψ e).inductionOn with
  | mem m =>
    obtain ⟨m,rfl⟩ := h _ y m
    exact ⟨_, f.naturality ψ e m⟩
  | add _ _ ha hb => exact add_mem ha hb
  | smul _ _ ha => exact Submodule.smul_mem _ _ ha

lemma perfect_ext [PerfectLocal p X] {f g : M ⟶ N}
    (h : ∀ (P : CommAlgCat.{0} k) [PerfectRing P p] (x : X P) (m : M.obj x),
      f.app x m = g.app x m) :
    f = g := by
  have := (PerfectLocal.zarEquiv (p := p) (X := X)).pull_isEquivalence
  apply (pull (X.coreProj p)).map_injective
  refine hom_ext fun A x m => ?_
  change X (core p A) at x
  let y := X.map (core.proj p A) x
  suffices f.appL y = g.appL y from DFunLike.congr_fun this m
  apply (M.isBC (x := x) (core.proj p A) rfl).ext
  exact fun m => by simp [y,h]

section

variable [PerfectLocal p X]
    (f : ∀ {P : CommAlgCat.{0} k} [PerfectRing P p] (x : X P),
      M.obj x →ₗ[P] N.obj x)
    (hf : ∀ {P Q : CommAlgCat.{0} k} [PerfectRing P p] [PerfectRing Q p]
      {x : X P} {y : X Q} (φ : P ⟶ Q) (h : X.map φ x = y) (m : M.obj x),
      f y (M.map φ h m) = N.map φ h (f x m))

include hf in
lemma exists_perfectHom :
    ∃ g : M ⟶ N, ∀ {P : CommAlgCat.{0} k} [PerfectRing P p]
      (x : X P) (m : M.obj x), g.app x m = f x m := by
  have := (PerfectLocal.zarEquiv (p := p) (X := X)).pull_isEquivalence
  let b {A} (x : X (core p A)) := X.map (core.proj p A) x
  let l {A} (x : X (core p A)) : M.obj (b x) →ₗ[A] N.obj (b x) :=
    (M.isBC (core.proj p A) rfl).lift ((N.mapL (core.proj p A) rfl).comp (f x))
  have e {A} (x : X (core p A)) (m : M.obj x) :
      l x (M.map (core.proj p A) rfl m) = N.map (core.proj p A) rfl (f x m) :=
    (M.isBC _ rfl).lift_apply ..
  have nat {A B} {x : X (core p A)} {y : X (core p B)}
      (φ : A ⟶ B) (h : X.map (core.map p φ) x = y)
      (w : X.map φ (b x) = b y)
      (m : M.obj (b x)) :
      l y (M.map φ w m) = N.map φ w (l x m) := by
    suffices (l y).comp (M.mapL φ w) = (N.mapL φ w).comp (l x)
        from DFunLike.congr_fun this m
    apply (M.isBC (x := x) (core.proj p A) rfl).ext
    intro u
    simp only [LinearMap.comp_apply,mapL_apply]
    have step : M.map φ w (M.map (core.proj p A) rfl u) =
        M.map (core.proj p B) rfl (M.map _ h u) := by
      rw [map_map,map_map]; exact map_congr (core.map_proj p φ).symm
    rw [step,e,e,hf,map_map,map_map]
    exact map_congr (core.map_proj p φ)
  let F := pull (X.coreProj p)
  let d : F.obj M ⟶ F.obj N := Hom.mk' l (fun φ h => nat φ h _)
  refine ⟨F.preimage d, ?_⟩
  intro P _ x
  obtain ⟨x,rfl⟩ : ∃ z, b z = x :=
    ⟨X.map (inv (core.proj p P)) x, by simp [b, ← X.map_comp]⟩
  intro m
  have h : F.map (F.preimage d) = d := F.map_preimage _
  refine (congrArg (·.app x m) h).trans ?_
  have : l x = f (b x) :=
    (M.isBC (x := x) (core.proj p P) rfl).ext
      fun m => (e x m).trans (hf _ rfl m).symm
  exact DFunLike.congr_fun this m

/-- Morphism given on perfect tests. -/
def perfectHom : M ⟶ N :=
  (exists_perfectHom p f hf).choose

lemma perfectHom_app {P : CommAlgCat.{0} k} [PerfectRing P p] (x : X P) (m : M.obj x) :
    (perfectHom p f hf).app x m = f x m :=
  (exists_perfectHom p f hf).choose_spec x m

end

lemma isIso_of_perfect [PerfectLocal p X] (f : M ⟶ N)
    (h : ∀ (P : CommAlgCat.{0} k) [PerfectRing P p] (x : X P),
      Function.Bijective (f.app x)) :
    IsIso f := by
  let e {P : CommAlgCat.{0} k} [PerfectRing P p] (x : X P) :=
    LinearEquiv.ofBijective (f.appL x) (h P x)
  obtain ⟨g,hg⟩ := exists_perfectHom p (M := N) (N := M)
    (fun x => (e x).symm.toLinearMap) (by
      intro P Q _ _ x y φ h m
      apply (e y).injective
      suffices (e y) (M.map φ h ((e x).symm m)) = N.map φ h m by simpa using this.symm
      exact (f.naturality ..).trans (congrArg _ ((e x).apply_symm_apply m)))
  refine ⟨g,perfect_ext p (fun _ _ x m => ?_),perfect_ext p (fun _ _ x m => ?_)⟩
  · rw [comp_app,hg]
    exact (e x).symm_apply_apply m
  · rw [comp_app,hg]
    exact (e x).apply_symm_apply m

/-- A QC module specified on perfect tests only. -/
structure OnPerfect (X : Space k) where
  obj : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], X A → ModuleCat.{0} A
  map : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    {x : X A} {y : X B} (φ : A ⟶ B), X.map φ x = y →
      obj x →ₛₗ[φ.hom.toRingHom] obj y
  map_id {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (m : obj x) :
    map (𝟙 A) (X.map_id _) m = m
  map_map {A B C : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    [PerfectRing C p] {x : X A} {y : X B} {z : X C} (φ : A ⟶ B) (ψ : B ⟶ C)
    (h : X.map φ x = y) (j : X.map ψ y = z) (m : obj x) :
    map ψ j (map φ h m) = map (φ ≫ ψ) (by rw [X.map_comp,h,j]) m
  isBC {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) :
    IsBC (map φ h)

namespace OnPerfect
variable {p} (M : OnPerfect p X)

structure Model where
  sheaf : QC X
  equiv {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    M.obj x ≃ₗ[A] sheaf.obj x
  naturality {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) (m : M.obj x) :
    equiv y (M.map φ h m) = sheaf.map φ h (equiv x m)

omit [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] in
lemma map_congr {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    {x : X A} {y : X B} {φ ψ : A ⟶ B} (e : φ = ψ)
    {h : X.map φ x = y} {j : X.map ψ x = y} {m : M.obj x} :
    M.map φ h m = M.map ψ j m := by cases e; rfl

end OnPerfect
end QC
end OAI.NumberTheory.Langlands.AG
end
end

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.QC.OnPerfect
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} (M : OnPerfect p X) {A B : CommAlgCat.{0} k}

/-- First extend to core points by base change. -/
def coreQC : QC (X.onCore p) :=
  QC.mk'
    (fun {A} x => ModuleCat.of _ (Change (core.proj p A).hom.toRingHom
      (M.obj (A := core p A) x)))
    (fun φ h => Change.map (congrArg (·.hom.toRingHom) (core.map_proj p φ).symm)
      (M.map (core.map p φ) h))
    (by
      intro A x m
      change X (core p A) at x
      induction m using (isBC_toChange _ (M.obj x)).inductionOn with
      | add _ _ h j => rw [map_add,h,j]
      | smul _ _ h => rw [map_smulₛₗ,h]; rfl
      | mem m =>
        erw [Change.map_toChange]
        exact congrArg _ ((M.map_congr (core.map_id ..)).trans (M.map_id x m)))
    (by
      intro A B C x y z φ ψ h j m
      change X (core p A) at x
      induction m using (isBC_toChange _ (M.obj x)).inductionOn with
      | add _ _ h j => rw [map_add,map_add,map_add,h,j]
      | smul _ _ h => rw [map_smulₛₗ,map_smulₛₗ,map_smulₛₗ,h]; rfl
      | mem m =>
        erw [Change.map_toChange, Change.map_toChange, Change.map_toChange, M.map_map]
        exact congrArg _ (M.map_congr (core.map_comp p φ ψ).symm))
    (fun _ _ => (M.isBC ..).change _)

section
variable {N : QC X} (e : M.coreQC ≅ (pull (X.coreProj p)).obj N)

def toN (x : X (core p A)) :
    M.obj x →ₛₗ[(core.proj p A).hom.toRingHom] N.obj (X.map (core.proj p A) x) :=
  (e.hom.appL x).comp (toChange (core.proj p A).hom.toRingHom _)

lemma bc_toN (x : X (core p A)) :
    IsBC (toN M e x) :=
  (IsBC.bijective_iff.mpr (show Function.Bijective (e.hom.appL x) from
    e.hom.app_bijective _)).comp (isBC_toChange ..)

lemma toN_map {x : X (core p A)} {y : X (core p B)} (φ : A ⟶ B)
    (h : X.map (core.map p φ) x = y) (m : M.obj x) :
    toN M e y (M.map _ h m) =
      N.map φ (by rw [← X.map_comp, ← core.map_proj, X.map_comp,h]) (toN M e x m) := by
  refine Eq.trans ?_ (e.hom.naturality (x := x) φ h
    (toChange (core.proj p A).hom.toRingHom _ m))
  exact congrArg (e.hom.app y) (Change.map_toChange ..).symm

private lemma select [PerfectRing A p] :
    ∃ g : ∀ x : X A, M.obj x ≃ₗ[A] N.obj x,
      ∀ x m, g _ (M.map (core.proj p A) rfl m) = toN M e x m := by
  have bij : Function.Bijective (X.map (core.proj p A)) := by
    rw [Function.bijective_iff_has_inverse]
    exact ⟨X.map (inv (core.proj p A)),fun x => by simp [← X.map_comp],
      fun x => by simp [← X.map_comp]⟩
  let P (x : X A) := M.obj x ≃ₗ[A] N.obj x
  let g (x : X (core p A)) : P (X.map (core.proj p A) x) :=
    (M.isBC _ rfl).compare (bc_toN M e x)
  have aux : ∃ l : ∀ x, P x, ∀ x, l _ = g x := by
    let f := Equiv.ofBijective _ bij
    exact ⟨Equiv.piCongrLeft P f g,Equiv.piCongrLeft_apply_apply P f g⟩
  obtain ⟨l,hl⟩ := aux
  refine ⟨l,fun x m => ?_⟩
  rw [hl]
  exact (M.isBC _ rfl).compare_apply ..

end

public lemma exists_model [PerfectLocal p X] : Nonempty M.Model := by
  have := (PerfectLocal.zarEquiv (p := p) (X := X)).pull_isEquivalence
  obtain ⟨N,⟨e⟩⟩ : ∃ N, Nonempty ((pull (X.coreProj p)).obj N ≅ M.coreQC) :=
    ⟨_,⟨(pull (X.coreProj p)).objObjPreimageIso M.coreQC⟩⟩
  let l {A : CommAlgCat.{0} k} [PerfectRing A p] := (select (A := A) M e.symm).choose
  have hl {A : CommAlgCat.{0} k} [PerfectRing A p] :=
    (select (A := A) M e.symm).choose_spec
  refine ⟨N,l,?_⟩
  intro A B _ _ x y φ h
  obtain ⟨z,rfl⟩ : ∃ z, X.map (core.proj p A) z = x :=
    ⟨X.map (inv (core.proj p A)) x, by simp [← X.map_comp]⟩
  let u := X.map (core.map p φ) z
  obtain rfl : y = X.map (core.proj p B) u := by
    simp only [u, ← X.map_comp, core.map_proj, ← h]
  intro m
  induction m using (M.isBC (x := z) (core.proj p A) rfl).inductionOn with
  | add _ _ a b => rw [map_add,map_add,a,b,map_add,QC.map_add']
  | smul _ _ a => rw [map_smulₛₗ,map_smul,a,map_smul,QC.map_smul']; rfl
  | mem m =>
    have w : M.map φ h (M.map (core.proj p A) rfl m) =
        M.map (core.proj p B) rfl (M.map (core.map p φ) rfl m) := by
      rw [M.map_map,M.map_map]
      exact M.map_congr (core.map_proj p φ).symm
    unfold l
    rw [w,hl,hl]
    exact toN_map ..

/-- Extension to all tests. -/
public def model [PerfectLocal p X] : M.Model :=
  M.exists_model.some

end OAI.NumberTheory.Langlands.AG.QC.OnPerfect
