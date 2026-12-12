module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid

open Set Submodule Module Matrix

variable {k I J L V W U : Type} [Field k]
variable [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
variable [Module k V] [Module k W] [Module k U]

private def Spans (S : Set V) (P : Submodule k V) : Prop :=
  P ≤ span k (S ∩ (P : Set V))

private theorem spans_univ (P : Submodule k V) : Spans univ P := by simp [Spans]

private theorem adapt {P Q : Submodule k V} (b : Basis I k V) (le : P ≤ Q)
    {S : Set V} (p : Spans S P) (q : Spans S Q) (v : Spans S (⊤ : Submodule k V)) :
    ∃ c : Basis I k V, Spans (range c) P ∧ Spans (range c) Q ∧ range c ⊆ S := by
  obtain ⟨s,hs,gs,l⟩ := exists_linearIndependent k (S ∩ (P : Set V))
  change LinearIndepOn k id s at l
  have h := hs.trans (inter_subset_inter (Subset.refl S) (show (P : Set V) ⊆ Q from le))
  have e := l.extend_subset h
  have m := l.linearIndepOn_extend h
  have j := e.trans inter_subset_left
  let u := m.extend j
  have li : LinearIndependent k (Subtype.val : u → V) := m.linearIndepOn_extend j
  have sp : ⊤ ≤ span k (range (Subtype.val : u → V)) := by
    rw [Subtype.range_val]
    exact v.trans (span_le.mpr (inter_subset_left.trans (m.subset_span_extend j)))
  let d := Basis.mk li sp
  use d.reindex (d.indexEquiv b)
  simp only [Basis.range_reindex,d,Basis.coe_mk,Subtype.range_val]

  refine ⟨?_,?_,m.extend_subset j⟩
  · exact (p.trans_eq gs.symm).trans (span_mono (subset_inter
      ((l.subset_extend h).trans (m.subset_extend j)) (hs.trans inter_subset_right)))
  · exact (q.trans (span_le.mpr (l.subset_span_extend h))).trans (span_mono (subset_inter
      (m.subset_extend j) (e.trans inter_subset_right)))

private theorem Spans.pre {P : Submodule k V} {f : V →ₗ[k] W} {S : Set W}
    (h : Spans S (P.map f)) : Spans (f ⁻¹' insert 0 S) P := by
  let D := span k ((f ⁻¹' insert 0 S) ∩ P)
  have le : D ≤ P := span_le.mpr inter_subset_right
  have g : P.map f ≤ D.map f := by
    apply h.trans (span_le.mpr ?_)
    rintro y ⟨ys,x,xp,rfl⟩
    exact ⟨x,subset_span ⟨Or.inr ys,xp⟩,rfl⟩
  intro x xp
  obtain ⟨z,zd,e⟩ := g (show f x ∈ P.map f from ⟨x,xp,rfl⟩)
  have : x - z ∈ D := subset_span
    ⟨Or.inl (show f (x-z) = 0 by rw [map_sub,e,sub_self]),P.sub_mem xp (le zd)⟩
  simpa using D.add_mem this zd

private theorem triple (s : Basis I k V) (t : Basis J k W) (u : Basis L k U)
    (f : V →ₗ[k] W) (g : W →ₗ[k] U) :
    ∃ (p : Basis I k V) (q : Basis J k W) (r : Basis L k U),
      (range p ⊆ f ⁻¹' insert 0 (range q)) ∧ range q ⊆ g ⁻¹' insert 0 (range r) := by
  let F := (⊤ : Submodule k V).map f
  obtain ⟨r,h,e,-⟩ := adapt u
    (map_mono (f := g) (show F ≤ ⊤ from le_top))
    (spans_univ _) (spans_univ _) (spans_univ _)
  obtain ⟨q,h,-,i⟩ := adapt t le_top h.pre e.pre e.pre
  obtain ⟨p,-,-,j⟩ := adapt s le_top h.pre h.pre h.pre
  exact ⟨p,q,r,j,i⟩

variable [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]
variable {R : Type} [Semiring R]

private theorem bidi (p s : Basis I k V) :
    (p.toMatrix s).det ≠ 0 := by
  have h := congrArg Matrix.det (p.toMatrix_mul_toMatrix_flip s)
  rw [det_mul,det_one] at h
  exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)

private theorem match_one (φ : R →+* k) {p : Basis I k V} {q : Basis J k W}
    (s : Basis I k V) (t : Basis J k W) {f : V →ₗ[k] W} (h : range p ⊆ f ⁻¹' insert 0 (range q)) :
    ∃ m : Matrix J I R, (m.map φ) * p.toMatrix s = q.toMatrix t * LinearMap.toMatrix s t f := by
  have ex (j i) : ∃ x, φ x = LinearMap.toMatrix p q f j i := by
    rw [LinearMap.toMatrix_apply]
    rcases h (mem_range_self i) with e|⟨j',e⟩
    · exact ⟨0,by simp [show f (p i) = 0 from e]⟩
    · rw [← e,Basis.repr_self,Finsupp.single_apply]
      exact ⟨if j' = j then 1 else 0, by split_ifs <;> simp⟩
  choose m hm using ex
  have e : (Matrix.of m).map φ = LinearMap.toMatrix p q f := Matrix.ext hm
  exact ⟨Matrix.of m,by rw [e,basis_toMatrix_mul_linearMap_toMatrix,linearMap_toMatrix_mul_basis_toMatrix]⟩

/-- Straighten two successive maps: after frame changes, both matrices
can be taken with entries in the image of R (even zero/one). -/
theorem rectify (φ : R →+* k) (f : Matrix J I k) (g : Matrix L J k) :
    ∃ (p : Matrix I I k) (q : Matrix J J k) (r : Matrix L L k)
      (m : Matrix J I R) (n : Matrix L J R),
      p.det ≠ 0 ∧ q.det ≠ 0 ∧ r.det ≠ 0 ∧
      m.map φ * p = q * f ∧ n.map φ * q = r * g := by
  let s := Pi.basisFun k I
  let t := Pi.basisFun k J
  let u := Pi.basisFun k L
  obtain ⟨f,rfl⟩ := (LinearMap.toMatrix s t).surjective f
  obtain ⟨g,rfl⟩ := (LinearMap.toMatrix t u).surjective g
  obtain ⟨p,q,r,h,e⟩ := triple s t u f g
  obtain ⟨m,d⟩ := match_one φ s t h
  obtain ⟨n,l⟩ := match_one φ t u e
  exact ⟨_,_,_,m,n,bidi p s,bidi q t,bidi r u,d,l⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid
