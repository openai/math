module

public import OAI.AlgebraicGeometry.ZilberPink.AG.DegreeBase
public import OAI.AlgebraicGeometry.ZilberPink.AG.CPSlice
import OAI.AlgebraicGeometry.ZilberPink.AG.CPPoly
import OAI.NumberTheory.Transcendence.Groups.Affine.IrredCert

/-!
# Projective Hilbert polynomial
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace Degree

open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner Groups Filter MvPolynomial

open PSpace

private lemma finrank_map {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]
    (V : Submodule ℂ A)
    (f : A →ₗ[ℂ] B) (g : A →ₗ[ℂ] C)
    (h : ∀ x ∈ V, f x = 0 ↔ g x = 0) :
    Module.finrank ℂ (V.map f) = Module.finrank ℂ (V.map g) := by
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict,
    ← (f.domRestrict V).quotKerEquivRange.finrank_eq,
    ← (g.domRestrict V).quotKerEquivRange.finrank_eq]
  have e : (f.domRestrict V).ker = (g.domRestrict V).ker :=
    SetLike.ext fun (x : V) => h x x.property
  rw [e]

variable {I : Type} [Finite I] {s : Set (CP I)} {l : MvPolynomial I ℂ}

private def sectionSet (s : Set (CP I)) (l : MvPolynomial I ℂ) : Set (I → ℂ) :=
  {v ∈ repSet (zcl s) | aeval v l = 1}

private lemma hilbert_section (hl : l.IsHomogeneous 1)
    (hd : zcl (zcl s ∩ cpD l) = zcl s) (d : ℕ) :
    projHilbert s d = hilbert ℂ (tuple (sectionSet s l)) d := by
  let t := sectionSet s l
  have e : aeval (tuple t) l = (1 : coords t) := by
    ext v
    rw [tuple_eval]
    exact v.property.2
  have one : 1 ∈ products ℂ (tuple t) 1 := by
    rw [← map_homogeneous]
    exact ⟨l,hl,e⟩
  rw [products,pow_one] at one
  have eq : productsLe ℂ (tuple t) d = products ℂ (tuple t) d := by
    rw [productsLe,products,Submodule.span_insert_eq_span one]
  change _ = hilbert ℂ (tuple t) d
  rw [hilbert, eq, ← map_homogeneous]
  unfold projHilbert
  refine finrank_map _ _ _ fun p (hp : p.IsHomogeneous d) => ?_
  constructor
  · intro h
    ext v
    rw [AlgHom.toLinearMap_apply,tuple_eval]
    exact congrFun h ⟨v.val, v.property.1⟩
  · intro h
    have k (v) (hv : v ∈ t) : aeval v p = 0 := by
      rw [← tuple_eval (⟨v,hv⟩ : t)]
      exact congrArg (fun z => z.val ⟨v,hv⟩) h
    have H : zcl s ⊆ (cpD p)ᶜ := by
      rw [← hd]
      refine zcl_minimal ?_ (zo_cpD p).compl
      rintro x ⟨hx,v,r,nz⟩
      have rw' := CP.rep_smul r (inv_ne_zero nz)
      have mem : (aeval v l)⁻¹ • v ∈ t :=
        ⟨⟨_,hx,rw'⟩, by rw [homog_aeval_smul hl,pow_one,inv_mul_cancel₀ nz]⟩
      exact fun y => (mem_cpD hp rw').mp y (k _ mem)
    funext v
    obtain ⟨x,hx,r⟩ := v.property
    exact not_not.mp (mt (mem_cpD hp r).mpr (H hx))

private lemma exists_hilbert (s : Set (CP I)) :
    ∃ t : Set (I → ℂ), ∀ d, projHilbert s d = hilbert ℂ (tuple t) d := by
  let := Fintype.ofFinite I
  choose x hx using fun u : {u // Comp (zcl s) u} => u.property.nonempty
  choose v hv using fun u => exists_rep (x u)
  obtain ⟨a,ha⟩ := dot_separation (fun u => CP.rep_ne_zero (hv u))
  let l : MvPolynomial I ℂ := ∑ i, C (a i) * X i
  have hl : l.IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun _ _ => IsHomogeneous.C_mul (isHomogeneous_X ..) _
  refine ⟨_, hilbert_section hl ?_⟩
  apply (zcl_minimal inter_subset_left zc_zcl).antisymm
  intro y hy
  obtain ⟨u,h,hy⟩ := exists_mem_comp hy
  have m : x ⟨u,h⟩ ∈ cpD l :=
    ⟨_,hv _,by simpa [l,dotProduct] using ha ⟨u,h⟩⟩
  exact zcl_mono (inter_subset_inter_left _ h.subset)
    (h.zi.subset_zcl_inter (zo_cpD l) ⟨_,hx ⟨u,h⟩,m⟩ hy)

lemma projHilbertPoly_spec (s : Set (CP I)) :
    ∀ᶠ d : ℕ in atTop, (projHilbertPoly s).eval (d : ℚ) = projHilbert s d := by
  obtain ⟨t,h⟩ := exists_hilbert s
  exact Classical.epsilon_spec
    (show ∃ p : Polynomial ℚ, ∀ᶠ d : ℕ in atTop, p.eval (d : ℚ) = projHilbert s d from
      ⟨HP t,(hp t).mono fun d hd => by rwa [h]⟩)

lemma projHilbertPoly_unique {p : Polynomial ℚ}
    (h : ∀ᶠ d : ℕ in atTop, p.eval (d : ℚ) = projHilbert s d) :
    projHilbertPoly s = p := by
  obtain ⟨t,k⟩ := exists_hilbert s
  exact IsHilbertPoly.unique ℂ (y := tuple t)
    ((projHilbertPoly_spec s).mono fun d hd => by rwa [← k]) (h.mono fun d hd => by rwa [← k])

lemma projDegree_cast (s : Set (CP I)) :
    (projDegree s : ℚ) =
      (projHilbertPoly s).leadingCoeff * (projHilbertPoly s).natDegree.factorial := by
  obtain ⟨t,k⟩ := exists_hilbert s
  have e : projHilbertPoly s = HP t := projHilbertPoly_unique
    ((hp t).mono fun d hd => by rwa [k])
  rw [projDegree]
  rw [e,mul_comm]
  exact deg_cast t

lemma poly_slice (hs : ZI s) {i} (hne : (slice i s).Nonempty) :
    projHilbertPoly s = HP (slice i (zcl s)) := by
  have hl := isHomogeneous_X ℂ i
  have eq : sectionSet s (X i) = slice i (zcl s) := by simp [sectionSet,slice]
  have k := hilbert_section (s := s) hl (by
    apply (hs.zcl.zcl_inter (zo_cpD _) _).trans zcl_zcl
    rw [cpD_X, ← slice_nonempty]
    exact hne.mono (slice_mono _ subset_zcl))
  rw [eq] at k
  exact projHilbertPoly_unique ((hp _).mono fun d hd => by rwa [k])

lemma deg_slice (hs : ZI s) {i} (hne : (slice i s).Nonempty) :
    deg (slice i (zcl s)) = projDegree s := by
  rw [← Nat.cast_inj (R := ℚ), deg_cast, projDegree_cast,
    poly_slice hs hne, projectiveDegree, mul_comm]

lemma projDegree_pos (hs : ZI s) : 0 < projDegree s := by
  obtain ⟨i,h⟩ := exists_slice_nonempty hs.nonempty
  rw [← deg_slice hs h]
  exact deg_pos (h.mono (slice_mono _ subset_zcl))

lemma projHilbertPoly_dim (hs : ZI s) : (projHilbertPoly s).natDegree = dimZ s := by
  obtain ⟨i,h⟩ := exists_slice_nonempty hs.nonempty
  rw [poly_slice hs h,hp_dim,slice_zcl,dimZ_zcl,hs.dimZ_slice h]

end Degree

end OAI.AlgebraicGeometry.ZilberPink.AG
