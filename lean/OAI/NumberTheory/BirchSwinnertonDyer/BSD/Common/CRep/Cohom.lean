module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree

/-!
# Additive and semilinear coefficient maps on continuous group cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {M M' : CRep R G} {N N' : CRep S G} {P : CRep T G}
    {σ : R →+* S} {τ : S →+* T}

section

variable {K : CochainComplex (ModuleCat.{0} R) ℤ}
    {L : CochainComplex (ModuleCat.{0} S) ℤ}
    (f : ∀ i, K.X i →+ L.X i)
    (hf : ∀ i j x, L.d i j (f i x) = f j (K.d i j x))

include hf

lemma addClass_closed (i : ℤ) (x : K.X i) (hx : K.d i (i+1) x = 0) :
    L.d i (i+1) (f i x) = 0 := by
  rw [hf, hx, map_zero]

lemma addClass_exists (i : ℤ) :
    ∃ g : K.homology i →+ L.homology i, ∀ x hx,
      g (K.cls i x hx) = L.cls i (f i x) (addClass_closed f hf i x hx) := by
  let P (x : K.X i) (hx : K.d i (i+1) x = 0) :=
    L.cls i (f i x) (addClass_closed f hf i x hx)
  choose X hX h using K.exists_cls i
  let g (c) := P (X c) (hX c)
  have hg (x hx) : g (K.cls i x hx) = P x hx := by
    obtain ⟨y, hy⟩ := (K.cls_eq_iff i _ _).mp (h (K.cls i x hx))
    exact (L.cls_eq_iff i _ _).mpr ⟨f _ y, by rw [hf, hy, map_sub]⟩
  refine ⟨⟨⟨g, ?_⟩, ?_⟩, hg⟩

  · rw [← K.cls_zero i, hg, ← L.cls_zero i]
    exact L.cls_congr i (map_zero _)
  · intro c c'
    change g _ = g _ + g _
    obtain ⟨x, hx, rfl⟩ := K.exists_cls i c
    obtain ⟨y, hy, rfl⟩ := K.exists_cls i c'
    rw [← K.cls_add, hg, hg, hg]
    unfold P
    rw [← L.cls_add]
    exact L.cls_congr i (map_add ..)

end

variable [IsTopologicalGroup G] [IsTopologicalGroup G']

lemma cochains_eq_neg {i : ℤ} (hi : i < 0) (x y : M.cochains.X i) : x = y :=
  (ModuleCat.isZero_iff_subsingleton.mp (cochains_isZero_neg hi)).allEq x y

namespace AHom

variable (f : AHom M N)

/-- Action on cochains. -/
def C (i : ℤ) : M.cochains.X i →+ N.cochains.X i := match i with
  | .ofNat n => (f.ab.cochains.f n).hom.toAddMonoidHom
  | .negSucc _ => 0

lemma C_apply (n : ℕ) (x : M.cochains.X n) (g) :
    f.C n x g = f (x g) := rfl

lemma d_C (i j : ℤ) (x : M.cochains.X i) :
    N.cochains.d i j (f.C i x) = f.C j (M.cochains.d i j x) := by
  by_cases h : (ComplexShape.up ℤ).Rel i j
  · change i + 1 = j at h
    subst j
    cases i with
    | negSucc n => rw [cochains_eq_neg (by omega) x 0]; simp
    | ofNat n =>
      change N.cochains.d n ↑(n+1) (f.C n x) = f.C ↑(n+1) (M.cochains.d n ↑(n+1) x)
      rw [cochains_d, cochains_d]
      exact d_map (M := M.ab) (.id _) f.ab x
  · rw [N.cochains.shape _ _ h, M.cochains.shape _ _ h]; simp

lemma closed_C (i : ℤ) (x : M.cochains.X i) (hx : M.cochains.d i (i+1) x = 0) :
    N.cochains.d i (i+1) (f.C i x) = 0 :=
  addClass_closed f.C f.d_C i x hx

/-- Induced map in cohomology. -/
def H (i : ℤ) : M.H i →+ N.H i := (addClass_exists f.C f.d_C i).choose

lemma H_cls (i : ℤ) (x : M.cochains.X i) (hx : M.cochains.d i (i+1) x = 0) :
    f.H i (M.cochains.cls i x hx) = N.cochains.cls i (f.C i x) (f.closed_C i x hx) :=
  (addClass_exists f.C f.d_C i).choose_spec x hx

@[simp] lemma comp_C (g : AHom N P) (i : ℤ) (x : M.cochains.X i) :
    (g.comp f).C i x = g.C i (f.C i x) := by
  cases i with
  | negSucc _ => exact cochains_eq_neg (by omega) ..
  | ofNat _ => rfl

@[simp] lemma comp_H (g : AHom N P) (i : ℤ) (x : M.H i) :
    (g.comp f).H i x = g.H i (f.H i x) := by
  obtain ⟨z, hz, rfl⟩ := M.cochains.exists_cls i x
  rw [H_cls, H_cls, H_cls]
  exact P.cochains.cls_congr i (comp_C ..)

lemma res_H (φ : G' →ₜ* G) (i : ℤ) (x : M.H i) :
    (f.res φ).H i (M.restH φ i x) = N.restH φ i (f.H i x) := by
  obtain ⟨z, hz, rfl⟩ := M.cochains.exists_cls i x
  unfold restH
  rw [CochainComplex.homologyMap_cls, H_cls, H_cls, CochainComplex.homologyMap_cls]
  apply CochainComplex.cls_congr
  cases i with
  | negSucc _ => exact cochains_eq_neg (by omega) ..
  | ofNat _ => rfl

lemma h0Equiv_symm (x : M.invariants) :
    N.h0Equiv.symm (f.invts x) = f.H 0 (M.h0Equiv.symm x) := by
  rw [h0Equiv_symm_apply, h0Equiv_symm_apply, H_cls]; rfl

lemma h1Equiv_symm (x : M.H1) :
    N.h1Equiv.symm (f.H1 x) = f.H 1 (M.h1Equiv.symm x) := by
  cases x
  rw [H1_mk, h1Equiv_symm_mk, h1Equiv_symm_mk, H_cls]; rfl

lemma h0Equiv_H (x : M.H 0) :
    N.h0Equiv (f.H 0 x) = f.invts (M.h0Equiv x) := by
  apply N.h0Equiv.symm.injective; rw [h0Equiv_symm]; simp

lemma h1Equiv_H (x : M.H 1) :
    N.h1Equiv (f.H 1 x) = f.H1 (M.h1Equiv x) := by
  apply N.h1Equiv.symm.injective; rw [h1Equiv_symm]; simp

end AHom

@[simp] lemma Hom.toAHom_C (e : M ⟶ M') (i : ℤ) (x : M.cochains.X i) :
    e.toAHom.C i x = e.cochains.f i x := by
  cases i with
  | negSucc _ => exact cochains_eq_neg (by omega) ..
  | ofNat _ => rfl

@[simp] lemma Hom.toAHom_H (e : M ⟶ M') (i : ℤ) (x : M.H i) :
    e.toAHom.H i x = e.H i x := by
  obtain ⟨z, hz, rfl⟩ := M.cochains.exists_cls i x
  unfold Hom.H
  rw [AHom.H_cls, CochainComplex.homologyMap_cls]
  exact M'.cochains.cls_congr i (e.toAHom_C ..)

namespace SHom

variable (f : SHom σ M N)

/-- Action on cochains. -/
def C (i : ℤ) : M.cochains.X i →ₛₗ[σ] N.cochains.X i where
  __ := f.toAHom.C i
  map_smul' r x := by
    cases i with
    | negSucc _ => exact cochains_eq_neg (by omega) ..
    | ofNat _ => exact ContinuousMap.ext fun _ => f.hom.map_smulₛₗ _ _

lemma C_apply (n : ℕ) (x : M.cochains.X n) (g) :
    f.C n x g = f (x g) := rfl

lemma d_C (i j : ℤ) (x : M.cochains.X i) :
    N.cochains.d i j (f.C i x) = f.C j (M.cochains.d i j x) := f.toAHom.d_C i j x

lemma closed_C (i : ℤ) (x : M.cochains.X i) (hx : M.cochains.d i (i+1) x = 0) :
    N.cochains.d i (i+1) (f.C i x) = 0 := f.toAHom.closed_C i x hx

@[simp] lemma toAHom_C (i : ℤ) (x : M.cochains.X i) :
    f.toAHom.C i x = f.C i x := rfl

/-- Induced map in cohomology. -/
def H (i : ℤ) : M.H i →ₛₗ[σ] N.H i where
  __ := f.toAHom.H i
  map_smul' r x := by
    change f.toAHom.H i (r • x) = σ r • f.toAHom.H i x
    obtain ⟨z, hz, rfl⟩ := M.cochains.exists_cls i x
    rw [← M.cochains.cls_smul, AHom.H_cls, AHom.H_cls, ← N.cochains.cls_smul]
    exact N.cochains.cls_congr i ((f.C i).map_smulₛₗ _ _)

lemma H_cls (i : ℤ) (x : M.cochains.X i) (hx : M.cochains.d i (i+1) x = 0) :
    f.H i (M.cochains.cls i x hx) = N.cochains.cls i (f.C i x) (f.closed_C i x hx) :=
  f.toAHom.H_cls i x hx

@[simp] lemma toAHom_H (i : ℤ) (x : M.H i) : f.toAHom.H i x = f.H i x := rfl

@[simp] lemma comp_C (g : SHom τ N P) (i : ℤ) (x : M.cochains.X i) :
    (g.comp f).C i x = g.C i (f.C i x) := f.toAHom.comp_C g.toAHom i x

@[simp] lemma comp_H (g : SHom τ N P) (i : ℤ) (x : M.H i) :
    (g.comp f).H i x = g.H i (f.H i x) := f.toAHom.comp_H g.toAHom i x

lemma res_H (φ : G' →ₜ* G) (i : ℤ) (x : M.H i) :
    (f.res φ).H i (M.restH φ i x) = N.restH φ i (f.H i x) :=
  f.toAHom.res_H φ i x

lemma h0Equiv_symm (x : M.invariants) :
    N.h0Equiv.symm (f.invts x) = f.H 0 (M.h0Equiv.symm x) := f.toAHom.h0Equiv_symm x

lemma h1Equiv_symm (x : M.H1) :
    N.h1Equiv.symm (f.H1 x) = f.H 1 (M.h1Equiv.symm x) := f.toAHom.h1Equiv_symm x

lemma h0Equiv_H (x : M.H 0) :
    N.h0Equiv (f.H 0 x) = f.invts (M.h0Equiv x) := f.toAHom.h0Equiv_H x

lemma h1Equiv_H (x : M.H 1) :
    N.h1Equiv (f.H 1 x) = f.H1 (M.h1Equiv x) := f.toAHom.h1Equiv_H x

end SHom

@[simp] lemma Hom.toSHom_C (e : M ⟶ M') (i : ℤ) (x : M.cochains.X i) :
    e.toSHom.C i x = e.cochains.f i x := e.toAHom_C i x

@[simp] lemma Hom.toSHom_H (e : M ⟶ M') (i : ℤ) (x : M.H i) :
    e.toSHom.H i x = e.H i x := e.toAHom_H i x

namespace SHom

variable (f : SHom σ M N)

@[simp] lemma pre_C (e : M' ⟶ M) (i : ℤ) (x : M'.cochains.X i) :
    (f.pre e).C i x = f.C i (e.cochains.f i x) := by
  rw [← e.toSHom_C]
  exact e.toSHom.comp_C f i x

@[simp] lemma post_C (g : N ⟶ N') (i : ℤ) (x : M.cochains.X i) :
    (f.post g).C i x = g.cochains.f i (f.C i x) := by
  rw [← g.toSHom_C]
  exact f.comp_C g.toSHom i x

@[simp] lemma pre_H (e : M' ⟶ M) (i : ℤ) (x : M'.H i) :
    (f.pre e).H i x = f.H i (e.H i x) := by
  rw [← e.toSHom_H]
  exact e.toSHom.comp_H f i x

@[simp] lemma post_H (g : N ⟶ N') (i : ℤ) (x : M.H i) :
    (f.post g).H i x = g.H i (f.H i x) :=
  (f.comp_H g.toSHom i x).trans (g.toSHom_H i (f.H i x))

end SHom

namespace AHom

variable (f : AHom M N)

lemma leftInverse_H (g : AHom N M) (hg : Function.LeftInverse g f) (i : ℤ) :
    Function.LeftInverse (g.H i) (f.H i) := by
  have h : g.comp f = Hom.toAHom (𝟙 M) := AHom.ext hg
  intro x
  rw [← comp_H, h, Hom.toAHom_H]
  exact ConcreteCategory.congr_hom ((HFunctor R G i).map_id M) x

lemma H_bijective (hf : Function.Bijective f) (ht : Topology.IsInducing f) (i : ℤ) :
    Function.Bijective (f.H i) := by
  let e := AddEquiv.ofBijective f.hom hf
  have h (y) : f (e.symm y) = y := e.apply_symm_apply _
  let g : AHom N M := {
    hom := e.symm.toAddMonoidHom
    comm := by
      intro g y
      apply hf.1
      change f (e.symm _) = f (M.ρ g (e.symm y))
      rw [h, f.comm, h]
    cont := ht.continuous_iff.mpr (continuous_id.congr (fun y => (h y).symm))
  }
  exact ⟨(f.leftInverse_H g e.symm_apply_apply i).injective,
    (g.leftInverse_H f h i).surjective⟩

lemma H1_bijective (hf : Function.Bijective f) (ht : Topology.IsInducing f) :
    Function.Bijective f.H1 := by
  have h : ⇑f.H1 = N.h1Equiv ∘ f.H 1 ∘ M.h1Equiv.symm := by
    funext; simp [h1Equiv_H]
  rw [h]
  exact N.h1Equiv.bijective.comp ((f.H_bijective hf ht 1).comp M.h1Equiv.symm.bijective)

end AHom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
