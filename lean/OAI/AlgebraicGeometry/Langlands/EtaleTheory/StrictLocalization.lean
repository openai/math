module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingLimit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictSystem

/-! # Strict localization -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y : Spc} {K : Type} [Field K]

namespace StrictLocal

variable {R : Type} [CommRing R] [IsLocalRing R] [StrictLocal R]
variable (p : R →+* K) [IsLocalHom p]

lemma section_affine {B : Type} [CommRing B] {f : spec B ⟶ spec R} (hf : Etale f)
    (x : B →+* K) (h : sp x ≫ f = sp p) :
    ∃ g, sp p ≫ g = sp x ∧ g ≫ f = 𝟙 _ := by
  obtain ⟨f, rfl⟩ := spec.sp_surjective f
  have he := spec.sp_injective ((sp_comp ..).trans h)
  let := f.toAlgebra
  have : Algebra.Etale R B := hf.spec
  let := p.toAlgebra
  have : IsLocalHom (algebraMap R K) := inferInstanceAs (IsLocalHom p)
  obtain ⟨g, hg⟩ := lift_etale (⟨x, DFunLike.congr_fun he⟩ : B →ₐ[R] K)
  refine ⟨sp g.toRingHom, ?_, ?_⟩
  · rw [← sp_comp]; exact congrArg sp (RingHom.ext hg)
  · rw [← sp_comp, ← sp_id]; exact congrArg sp (RingHom.ext (g.commutes))

lemma lift {f : X ⟶ Y} (hf : Etale f)
    (x : spec K ⟶ X) (y : spec R ⟶ Y) (h : x ≫ f = sp p ≫ y) :
    ∃ g, sp p ≫ g = x ∧ g ≫ f = y := by
  have sq := pb.isPullback f y
  have := hf.representable sq
  obtain ⟨A, _, i, z, hi, e⟩ := spec.chart_at (pb.lift x (sp p) h)
  obtain ⟨s, hs, hs'⟩ := section_affine p (hi.etale.comp (hf.base sq))
    z (by rw [← Category.assoc, e]; rfl)
  refine ⟨s ≫ i ≫ pb.fst _ _, ?_, ?_⟩
  · rw [← Category.assoc, hs, ← Category.assoc, e]; rfl
  · rw [Category.assoc, Category.assoc, sq.w,
      ← Category.assoc i, ← Category.assoc, hs', Category.id_comp]

lemma split {f : X ⟶ spec R} (hf : Etale f)
    (x : spec K ⟶ X) (h : x ≫ f = sp p) :
    ∃ g, sp p ≫ g = x ∧ g ≫ f = 𝟙 _ :=
  lift p hf x (𝟙 _) h

lemma uniq [Concrete] {f : X ⟶ Y} (hf : Etale f)
    (g g' : spec R ⟶ X) (h : g ≫ f = g' ≫ f)
    (h' : sp p ≫ g = sp p ≫ g') : g = g' := by
  obtain ⟨N, e⟩ := etale.exists_equalizer (etChart hf) _ _ h _ h'
  obtain ⟨s, -, hs⟩ := split p (Concrete.et N.chart) _ N.w
  rw [← Category.id_comp g, ← hs, Category.assoc, e, ← Category.assoc, hs, Category.id_comp]

end StrictLocal

/-- An affine inverse-limit model of the strict localization at a point. -/
structure StrictLocalization (p : spec K ⟶ X) where
  R : Type
  [ring : CommRing R]
  [isLocal : IsLocalRing R]
  [strict : StrictLocal R]
  q : R →+* K
  [localHom : IsLocalHom q]
  u : spec R ⟶ X
  fac : sp q ≫ u = p
  I : Type
  [preorder : Preorder I]
  [nonempty : Nonempty I]
  [directed : IsDirectedOrder I]
  s : InvSystem ℤ I
  affine (i) : IsAffine (s.obj i)
  π (i : I) : spec R ⟶ s.obj i
  lim : s.IsAffineLimit π
  b (i : I) : s.obj i ⟶ X
  et (i) : Etale (b i)
  comm {i j} (a : i ≤ j) : s.map a ≫ b i = b j
  cone (i) : π i ≫ b i = u

namespace StrictLocalization

attribute [instance] ring isLocal strict localHom preorder nonempty directed

private lemma sp_alg {A : Type} [CommRing A] {B C : CommAlgCat.{0} A} (f : B ⟶ C) :
    sp f.hom.toRingHom ≫ sp (algebraMap A B) = sp (algebraMap A C) := by
  rw [← sp_comp]
  exact congrArg sp (RingHom.ext f.hom.commutes)

theorem exists_model [IsScheme X] [IsSepClosed K] (p : spec K ⟶ X) :
    Nonempty (StrictLocalization p) := by
  obtain ⟨A, _, v, z, hv, hz⟩ := spec.chart_at p
  let := z.toAlgebra
  obtain ⟨I, _, _, _, D, c, hc, _, q, het, _, _⟩ := StrictLocal.exists_system A K
  exact ⟨{
    R := c.pt
    q := q.toRingHom
    u := sp (algebraMap A c.pt) ≫ v
    fac := by
      rw [← Category.assoc, ← sp_comp, ← hz]
      rw [show q.toRingHom.comp (algebraMap A c.pt) = z from RingHom.ext q.commutes]
    I := I
    s := spec.system D
    affine _ := .spec _
    π := spec.systemProj c
    lim := spec.limit hc
    b i := sp (algebraMap A (D.obj i)) ≫ v
    et i := Locally.comp (locally_spec.mpr (RingHom.etale_algebraMap.mpr (het i))) hv.etale
    comm a := by erw [← Category.assoc]; exact congrArg (· ≫ v) (sp_alg _)
    cone _ := by erw [← Category.assoc]; exact congrArg (· ≫ v) (sp_alg _)
  }⟩

variable {p : spec K ⟶ X} (L : StrictLocalization p)

private lemma refine_aux [AffineLimitLaw] (i : L.I)
    {Z : Spc} {f : Y ⟶ Z} (hf : Etale f) (y : spec K ⟶ Y)
    (g : L.s.obj i ⟶ Z) (hy : y ≫ f = sp L.q ≫ L.π i ≫ g) :
    ∃ (j : L.I) (a : i ≤ j) (z : L.s.obj j ⟶ Y),
      sp L.q ≫ L.π j ≫ z = y ∧ z ≫ f = L.s.map a ≫ g := by
  obtain ⟨w, h, h'⟩ := StrictLocal.lift L.q hf _ _ hy
  obtain ⟨j, a, z, rfl, hz⟩ :=
    (L.lim.law.approx_lfp hf.smooth.locallyFinitePresentation).lift _ _ h'
  exact ⟨j, a, z, h, hz⟩

lemma refine [AffineLimitLaw] {f : Y ⟶ X} (hf : Etale f)
    (y : spec K ⟶ Y) (hy : y ≫ f = p) :
    ∃ (i : L.I) (z : L.s.obj i ⟶ Y),
      sp L.q ≫ L.π i ≫ z = y ∧ z ≫ f = L.b i := by
  obtain ⟨i⟩ := L.nonempty
  obtain ⟨j, a, z, h, h'⟩ := L.refine_aux i hf y (L.b i) (by rw [hy, L.cone, L.fac])
  exact ⟨j, z, h, h'.trans (L.comm a)⟩

lemma refine_stage [AffineLimitLaw] (i : L.I) {f : Y ⟶ L.s.obj i} (hf : Etale f)
    (y : spec K ⟶ Y) (hy : y ≫ f = sp L.q ≫ L.π i) :
    ∃ (j : L.I) (a : i ≤ j) (z : L.s.obj j ⟶ Y),
      sp L.q ≫ L.π j ≫ z = y ∧ z ≫ f = L.s.map a :=
  L.refine_aux i hf y (𝟙 _) hy

end StrictLocalization
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
