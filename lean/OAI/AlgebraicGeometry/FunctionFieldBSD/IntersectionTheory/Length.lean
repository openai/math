module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Difference
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global

/-!
# Euler characteristic computed by lengths for finite support
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {X : Scheme.{0}}

namespace AlgebraicGeometry.Scheme.Hom

@[implicit_reducible] def pointAlgebra (f : X ⟶ Sp k) (x : X) : Algebra k (X.residueField x) :=
  (Sp.pre (B := X.residueField x) (X.fromSpecResidueField x ≫ f)).toAlgebra

/-- Degree over the base field. -/
def pointDegree (f : X ⟶ Sp k) (x : X) : ℕ :=
  letI := f.pointAlgebra x
  Module.finrank k (X.residueField x)

lemma finite_point (f : X ⟶ Sp k) [LocallyOfFiniteType f] {x : X}
    (hx : IsClosed ({x} : Set X)) :
    letI := f.pointAlgebra x; Module.Finite k (X.residueField x) := by
  let := f.pointAlgebra x
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  let g : Sp (X.residueField x) ⟶ Sp k := X.fromSpecResidueField x ≫ f
  have h : LocallyOfFiniteType (Sp.map (Sp.pre g)) := by rw [Sp.map_pre]; unfold g; infer_instance
  have : Algebra.FiniteType k (X.residueField x) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
  exact finite_of_finite_type_of_isJacobsonRing ..

lemma pointDegree_pos (f : X ⟶ Sp k) [LocallyOfFiniteType f] {x : X}
    (hx : IsClosed ({x} : Set X)) : 0 < f.pointDegree x := by
  let := f.pointAlgebra x
  have := f.finite_point hx
  exact Module.finrank_pos

end AlgebraicGeometry.Scheme.Hom

lemma AlgebraicGeometry.Scheme.height_eq_zero_iff (x : X) :
    Order.height x = 0 ↔ IsClosed ({x} : Set X) := by
  rw [Order.height_eq_zero, ← closure_subset_iff_isClosed]
  constructor
  · intro hx y hy
    have h := specializes_iff_mem_closure.mpr hy
    exact (h.antisymm (hx h)).eq.symm
  · intro hx y hy
    have : y = x := hx (specializes_iff_mem_closure.mp hy)
    exact this.ge

namespace OAI.NumberTheory.Transcendence.ModSh

lemma h_self_of_spSections (f : X ⟶ Sp k) (hf : Function.Bijective f.spSections) :
    X.𝒪.self.h f 0 = 1 := by
  let := Module.compHom X.𝒪.self.Sections f.spSections
  let g : k →ₗ[k] X.𝒪.self.Sections :=
    { toFun := f.spSections
      map_add' := map_add f.spSections
      map_smul' := map_mul f.spSections }
  rw [← finrank_sections, ← (LinearEquiv.ofBijective g hf).finrank_eq]
  simp

lemma euler_self_sp (k : Type) [Field k] :
    (Sp k).𝒪.self.euler (𝟙 (Sp k)) = 1 := by
  have h := h_self_of_spSections (𝟙 (Sp k))
    ((Scheme.Hom.spSections_bijective_iff _).mpr (by simp; exact Function.bijective_id))
  rw [euler_eq_sum _ _ (d := 0) (by rw [Order.krullDim_eq_zero]; simp)]
  simp [h]

variable (f : X ⟶ Sp k)

lemma euler_residue (x : X) : (Sp (X.residueField x)).𝒪.self.euler
    (X.fromSpecResidueField x ≫ f) = f.pointDegree x := by
  let := f.pointAlgebra x
  conv_lhs =>
    rw [show X.fromSpecResidueField x ≫ f = 𝟙 _ ≫ Sp.map (algebraMap k (X.residueField x)) from
      ((Category.id_comp _).trans (Sp.map_pre _)).symm]
  rw [euler_restrict, euler_self_sp (X.residueField x), mul_one]
  rfl

lemma euler_residueSky {x : X} (hx : IsClosed ({x} : Set X)) :
    (X.residueSky x).euler f = f.pointDegree x := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  rw [Scheme.residueSky, euler_fwd f (Spec _).𝒪.vb_self.fp.qc]
  exact euler_residue f x

variable {M : X.Mod}

lemma DimLT.closed (hd : M.DimLT 1) {x : X} (h : M.length x ≠ 0) :
    IsClosed ({x} : Set X) := by
  rw [← Scheme.height_eq_zero_iff]
  by_contra hx
  exact h ((M.length_zero_iff x).mpr (hd x (by simpa only [Nat.cast_one, Order.one_le_iff_ne_zero, ne_eq])))

lemma DimLT.finite_length [TopologicalSpace.NoetherianSpace X]
    (hd : M.DimLT 1) (hm : M.FP) : (Function.support M.length).Finite := by
  refine (hd.finite (n := 0) hm).subset fun x hx => ⟨?_,hx⟩
  simpa only [Nat.cast_zero, Scheme.height_eq_zero_iff] using hd.closed hx

lemma DimLT.euler [IsProper f] (hd : M.DimLT 1) (hm : M.FP) :
    M.euler f = ∑ᶠ x, ((M.length x).toNat : ℤ) * f.pointDegree x := by
  classical
  have := f.noetherian_dom
  obtain ⟨w, hw⟩ := (dimInvariant_euler f).weights
  let s := (hd.finite_length hm).toFinset
  have hs x : x ∈ s ↔ M.length x ≠ 0 := Set.Finite.mem_toFinset _
  have he x (hx : x ∈ s) : Order.height x = ↑(0 : ℕ) := by
    rw [Nat.cast_zero, Scheme.height_eq_zero_iff]
    exact hd.closed ((hs x).mp hx)
  rw [hw hm hd s he (fun x _ => (hs x).mpr), finsum_eq_sum_of_support_subset _ ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hc := hd.closed ((hs x).mp hx)
    have sub {y : X} (h : y ≠ x) : Subsingleton (X.residueSky x y) :=
      Scheme.residueSky_subsingleton x (fun hy => h (show y ∈ ({x} : Set X) by
        rw [← hc.closure_eq]; exact specializes_iff_mem_closure.mp hy))
    have low : (X.residueSky x).DimLT 1 := by
      intro y hy
      apply sub
      rintro rfl
      simp [he _ hx] at hy
    have eq := hw (Scheme.residueSky_fp x hc) low {x} (by simpa using he x hx) (by
      intro y _ hy
      rw [Finset.mem_singleton]; exact by_contra fun h => hy ((length_zero_iff _ _).mpr (sub h)))
    rw [euler_residueSky f hc, Finset.sum_singleton,
      show (X.residueSky x).length x = 1 from Scheme.residueSky_length x,
      ENat.toNat_one, one_smul] at eq
    rw [← eq, nsmul_eq_mul]
  · intro x hx
    exact (hs x).mpr (fun h => hx (by simp [h]))

variable [IsProper f]

lemma DimLT.euler_nonneg (hd : M.DimLT 1) (hm : M.FP) : 0 ≤ M.euler f := by
  rw [hd.euler f hm]
  exact finsum_nonneg fun _ => by positivity

lemma DimLT.single_le_euler (hd : M.DimLT 1) (hm : M.FP) (x : X) :
    ((M.length x).toNat : ℤ) * f.pointDegree x ≤ M.euler f := by
  have := f.noetherian_dom
  rw [hd.euler f hm]
  refine single_le_finsum x
    (f := fun x => ((M.length x).toNat : ℤ) * f.pointDegree x) ?_ fun _ => by positivity
  exact (hd.finite_length hm).subset fun y hy h => hy (by simp [h])

lemma DimLT.pointDegree_le (hd : M.DimLT 1) (hm : M.FP) {x : X} (h : M.length x ≠ 0) :
    f.pointDegree x ≤ M.euler f := by
  have := f.noetherian_dom
  have fin := hd.length_ne_top (n := 0) hm (x := x) (by simp)
  have ne : (M.length x).toNat ≠ 0 := by simp [ENat.toNat_eq_zero, h, fin]
  exact (le_mul_of_one_le_left (by positivity) (by omega)).trans (hd.single_le_euler f hm x)

lemma DimLT.euler_pos (hd : M.DimLT 1) (hm : M.FP) {x : X} (h : M.length x ≠ 0) :
    0 < M.euler f :=
  lt_of_lt_of_le (by exact_mod_cast f.pointDegree_pos (hd.closed h)) (hd.pointDegree_le f hm h)

end OAI.NumberTheory.Transcendence.ModSh
