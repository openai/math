module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Locally
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Rational points of schemes -/

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {A : CommAlgCat.{0} k} {X Y : Space k}

@[expose] public def Space.ratPt (x : X (.of k k)) : X.Pt :=
  point x ⊥

public lemma ptMap_ratPt (f : X ⟶ Y) (x : X (.of k k)) :
    ptMap f (ratPt x) = ratPt (f.app x) := rfl

public lemma ratPt_map (x : X A) (φ : A ⟶ .of k k) :
    ratPt (X.map φ x) = point x (primeMap φ ⊥) :=
  point_map ..

public lemma IsChart.factor_rat {x : X A} (hx : IsChart x) (p : X (.of k k))
    (hp : ratPt p ∈ Set.range (point x)) : ∃ φ, X.map φ x = p :=
  hx.factor p (by rintro _ ⟨q, rfl⟩; rwa [Subsingleton.elim q ⊥])

public lemma isClosed_ratPt [IsScheme X] (p : X (.of k k)) : IsClosed {ratPt p} := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨A, x, hx, t, rfl⟩ := IsScheme.exists_chart y
  rw [← specializes_iff_mem_closure] at hy
  obtain ⟨φ, rfl⟩ := hx.factor_rat p (hy.mem_open hx.isOpen_range ⟨_, rfl⟩)
  have hc : IsClosed {primeMap φ ⊥} := by
    rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    exact Ideal.comap_isMaximal_of_surjective (K := ⊥) φ.hom.toRingHom
      (fun a => ⟨_, φ.hom.commutes a⟩)
  rw [ratPt_map] at hy ⊢
  rw [hx.point_isOpenEmbedding.isInducing.specializes_iff,
    specializes_iff_mem_closure, hc.closure_eq, Set.mem_singleton_iff] at hy
  exact congrArg _ hy

lemma primeMap_mem (φ : A ⟶ .of k k) (x : A) :
    x ∈ (primeMap φ ⊥).asIdeal ↔ φ x = 0 := Iff.rfl

public lemma ratPt_injective (X : Space k) [IsScheme X] :
    Function.Injective (ratPt (X := X)) := by
  intro p q e
  obtain ⟨A, x, hx, h⟩ := IsScheme.exists_chart (ratPt p)
  obtain ⟨φ, rfl⟩ := hx.factor_rat p h
  obtain ⟨ψ, rfl⟩ := hx.factor_rat q (e ▸ h)
  rw [ratPt_map, ratPt_map] at e
  suffices φ = ψ from by rw [this]
  ext a
  apply Eq.symm
  have mem : a - algebraMap k A (φ a) ∈ (primeMap ψ ⊥).asIdeal := by
    rw [← hx.point_isOpenEmbedding.injective e, primeMap_mem, map_sub]
    exact sub_eq_zero.mpr (φ.hom.commutes _).symm
  rw [primeMap_mem, map_sub, sub_eq_zero] at mem
  exact mem.trans (ψ.hom.commutes _)

public lemma Locally.ft_chart_rat (h : LocallyFiniteType (toPt X))
    {x : X A} (hx : IsChart x) : Algebra.FiniteType k A := by
  have h' : LocallyFiniteType (toPt X ≫ (ptIso k).hom) :=
    h.comp ((OpenImm.of_isIso _).locally _)
  exact RingHom.finiteType_algebraMap.mp (h'.onCharts x hx)

public lemma Separated.ext_dense_rat (h : Separated (toPt Y)) (hr : Reduced X)
    {s : Set (X (.of k k))} (hs : Dense (ratPt '' s)) {f g : X ⟶ Y}
    (he : ∀ x ∈ s, f.app x = g.app x) : f = g := by
  let a := pb.lift (f := toPt Y) (g := toPt Y) f g rfl
  obtain ⟨u, hu⟩ := h.diagonal.exists_lift_of_dense hr a (hs.mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ratPt (f.app x), congrArg ratPt (Subtype.ext (Prod.ext rfl (he x hx)))⟩))
  change a ≫ pb.fst _ _ = a ≫ pb.snd _ _
  rw [← hu]
  rfl

variable [IsAlgClosed k]

section Nullstellensatz

open scoped Ideal.Quotient
variable [Algebra.FiniteType k A]

public lemma nullstellensatz_rat (I : Ideal A) [I.IsMaximal] :
    ∃ φ : A ⟶ .of k k, I = (primeMap φ ⊥).asIdeal := by
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  let τ : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨CommAlgCat.ofHom (τ.comp (Ideal.Quotient.mkₐ k I)), ?_⟩
  ext x
  change _ ↔ τ (x : A ⧸ I) = 0
  rw [map_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

public lemma eq_of_rat [IsReduced A] {x y : A}
    (h : ∀ φ : A ⟶ .of k k, φ x = φ y) : x = y := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  apply sub_eq_zero.mp
  suffices x-y ∈ nilradical A from by rwa [nilradical_eq_zero] at this
  rw [nilradical, Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  rintro I ⟨_, hI⟩
  obtain ⟨φ, e⟩ := nullstellensatz_rat I
  rw [e, primeMap_mem, map_sub, h, sub_self]

public lemma coprime_of_rat {x y : A}
    (h : ∀ φ : A ⟶ .of k k, IsCoprime (φ x) (φ y)) : IsCoprime x y := by
  suffices Ideal.span {x, y} = ⊤ from Submodule.mem_span_pair.mp ((Ideal.eq_top_iff_one _).mp this)
  by_contra hn
  obtain ⟨I, hI, hi⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨φ, e⟩ := nullstellensatz_rat I
  rw [e, Ideal.span_le, Set.pair_subset_iff] at hi
  simpa [show φ x = 0 from hi.1, show φ y = 0 from hi.2] using h φ

end Nullstellensatz

public lemma Locally.exists_ratPt (h : LocallyFiniteType (toPt X))
    {s : Set X.Pt} (hs : IsLocallyClosed s) (hne : s.Nonempty) :
    ∃ x, ratPt x ∈ s := by
  have := h.representable.scheme
  obtain ⟨y, hy⟩ := hne
  obtain ⟨A, x, hx, t, rfl⟩ := IsScheme.exists_chart y
  have := h.ft_chart_rat hx
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨p, hp, hp'⟩ := nonempty_inter_closedPoints ⟨t, hy⟩ (hs.preimage (continuous_point x))
  have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hp'
  obtain ⟨φ, e⟩ := nullstellensatz_rat p.asIdeal
  exact ⟨X.map φ x, by rw [ratPt_map, ← PrimeSpectrum.ext e]; exact hp⟩

public lemma Locally.denseRange_ratPt (h : LocallyFiniteType (toPt X)) :
    DenseRange (ratPt (X := X)) := by
  rw [DenseRange, dense_iff_inter_open]
  intro s hs hne
  obtain ⟨x, hx⟩ := h.exists_ratPt hs.isLocallyClosed hne
  exact ⟨_, hx, x, rfl⟩

public lemma Separated.ext_rat (h : Separated (toPt Y)) (hr : Reduced X)
    (ht : LocallyFiniteType (toPt X)) {f g : X ⟶ Y}
    (he : ∀ x : X (.of k k), f.app x = g.app x) : f = g :=
  h.ext_dense_rat hr (s := Set.univ) (by rw [Set.image_univ]; exact ht.denseRange_ratPt)
    (fun x _ => he x)

section Product
open TensorProduct

lemma tensor_reduced_ft (A B : CommAlgCat.{0} k) [Algebra.FiniteType k B]
    [IsReduced A] [IsReduced B] : IsReduced (A ⊗[k] B) := by
  classical
  let b := Module.Free.chooseBasis k A
  refine ⟨fun x hx => (equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)⟩
  rw [map_zero, Finsupp.zero_apply]
  apply eq_of_rat
  intro φ
  let f : A ⊗[k] B →ₐ[k] A :=
    Algebra.TensorProduct.lift (AlgHom.id _ _) ((Algebra.ofId k A).comp φ.hom)
      (fun _ _ => Commute.all ..)
  have eq (z : A ⊗[k] B) : φ.hom (equivFinsuppOfBasisLeft b z i) = b.repr (f z) i := by
    induction z with
    | add _ _ h g => simp only [map_add, Finsupp.add_apply, h, g]
    | tmul a d =>
      rw [equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul,
        show f (a ⊗ₜ d) = (φ.hom d : k) • a from by simp [f, Algebra.smul_def, mul_comm],
        map_smul, Finsupp.smul_apply]
      exact mul_comm _ _
  change φ.hom _ = φ.hom 0
  rw [eq, (hx.map f).eq_zero]
  simp

lemma tensor_reduced (A B : CommAlgCat.{0} k) [IsReduced A] [IsReduced B] :
    IsReduced (A ⊗[k] B) := by
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro C h
  have := C.fg_iff_finiteType.mp h
  have : IsReduced C := isReduced_of_injective C.val Subtype.val_injective
  exact tensor_reduced_ft A (.of k C)

public lemma Reduced.prod (hx : Reduced X) (hy : Reduced Y) : Reduced (X ×ₛ Y) := by
  rintro C ⟨x, y⟩
  erw [mem_red]
  apply (((mem_red _).mp (hx x)).and ((mem_red _).mp (hy y))).mono
  rintro D φ ⟨⟨A, hA, x', _, f, hf⟩, B, hB, y', _, g, hg⟩
  let T := CommAlgCat.of k (A ⊗[k] B)
  let i : A ⟶ T := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let j : B ⟶ T := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let h : T ⟶ D := CommAlgCat.ofHom
    (Algebra.TensorProduct.lift f.hom g.hom (fun _ _ => Commute.all ..))
  have hi : i ≫ h = f := by ext; simp [i, h, T]
  have hj : j ≫ h = g := by ext; simp [j, h, T]
  refine ⟨T, tensor_reduced A B, ⟨X.map i x', Y.map j y'⟩, fun _ => trivial, h, ?_⟩
  change (X.map h (X.map i x'), Y.map h (Y.map j y')) = (X.map φ x, Y.map φ y)
  rw [← Space.map_comp, ← Space.map_comp, hi, hj, hf, hg]

end Product

end OAI.NumberTheory.Langlands.AG
