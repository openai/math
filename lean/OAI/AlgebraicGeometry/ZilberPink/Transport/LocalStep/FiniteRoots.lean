module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.BaseChange

/-!
# Split when finitely many roots, inverses descend
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

open Polynomial

variable {A R : Type} [CommRing A] [CommRing R]

def poly (P : Plane E) (k : E →+* A) (s : A) : A[X] :=
  P.value (C.comp k) (C s) X

lemma eval_poly (k : E →+* A) (s : A) (j : A →+* R) (z : R) :
    (poly P k s).eval₂ j z = P.value (j.comp k) (j s) z := by
  change eval₂RingHom j z (poly P k s) = _
  simp [poly,Plane.map_value,← RingHom.comp_assoc]

lemma map_poly (k : E →+* A) (s : A) (j : A →+* R) :
    (poly P k s).map j = poly P (j.comp k) (j s) := eval_poly _ _ (C.comp j) _

lemma unit_value [IsDomain A] {k : E →+* A} {s : A} (spl : (poly P k s).Splits)
    (l : IsUnit (poly P k s).leadingCoeff) (j : A →+* R) (z : R) :
    IsUnit (P.value (j.comp k) (j s) z) ↔ ∀ i ∈ (poly P k s).roots, IsUnit (z - j i) := by
  rw [← eval_poly]
  conv_lhs => rw [spl.eq_prod_roots,eval₂_mul,eval₂_C,IsUnit.mul_iff,and_iff_right (l.map j)]
  generalize (poly P k s).roots = t
  induction t using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [eval₂_mul,IsUnit.mul_iff,ih]

lemma recover_unit {i : A →+* ℂ} (hi : Function.Injective i) (x : A)
    (hx : i x ≠ 0) (r : (i x)⁻¹ ∈ i.range) : IsUnit x := by
  obtain ⟨y,h⟩ := r
  exact isUnit_iff_exists_inv.mpr ⟨y,hi (by simp [h,hx])⟩

lemma laces (h : Anchor P) (k : E →+* ℂ) (s : ℂ) :
    ∃ S : Finset ℂ,
      ∀ {A : Type} [CommRing A] (i : A →+* ℂ), Function.Injective i →
        (∀ x ∈ S, x ∈ i.range) →
        ∀ (k' : E →+* A) (s' : A), i.comp k' = k → i s' = s →
        ∃ d : Split P A, d.k = k' ∧ d.s = s' := by
  classical
  let p := poly P k s
  let t := p.roots.toFinset
  refine ⟨insert (P.value k s 1)⁻¹ (insert p.leadingCoeff⁻¹
    (t ∪ (t ×ˢ t).image fun (z,w) => (z-w)⁻¹)),?_⟩
  have ne : p ≠ 0 := fun e => h k s <| by
    have := eval_poly (P := P) k s (.id _) 1
    rw [show poly P k s = 0 from e, eval₂_zero] at this
    exact this.symm
  intro A _ i hi r k' s' ke se
  let q := poly P k' s'
  have e : q.map i = p := by unfold q; rw [map_poly,ke,se]
  have := hi.isDomain i
  have spl : q.Splits := (IsAlgClosed.splits (q.map i)).of_splits_map_of_injective hi
    (by rw [e]; exact fun x hx => r x <| by simp [t,hx])
  have l : IsUnit q.leadingCoeff := by
    apply recover_unit hi <;> rw [← leadingCoeff_map_of_injective hi,e]
    · exact leadingCoeff_ne_zero.mpr ne
    · exact r _ (by simp)
  have clear : IsUnit (P.value k' s' 1) := by
    apply recover_unit hi <;> rw [Plane.map_value,ke,se,map_one]
    · exact h k s
    · exact r _ (by simp)
  have mem x (hx : x ∈ q.roots.toFinset) : i x ∈ t := by
    have root := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    exact Multiset.mem_toFinset.mpr <| (mem_roots ne).mpr (by rw [← e]; exact root.map)
  refine ⟨⟨⟨q.roots.toFinset,1,?_,?_⟩,k',s',?_⟩,rfl,rfl⟩
  · intro x hx y hy n
    apply recover_unit hi <;> rw [map_sub]
    · exact sub_ne_zero.mpr (hi.ne n)
    · exact r _ (Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
        Finset.mem_union_right _ <| Finset.mem_image.mpr
          ⟨(i x,i y),Finset.mem_product.mpr ⟨mem _ hx,mem _ hy⟩,rfl⟩)
  · intro x hx
    exact (unit_value spl l (.id A) 1).mp clear x (Multiset.mem_toFinset.mp hx)
  · intro R _ j z
    simpa [q] using unit_value spl l j z

lemma arch_split (h : Anchor P) (k : E →+* ℂ) (s : ℂ) :
    ∃ d : Split P ℂ, d.k = k ∧ d.s = s := by
  obtain ⟨_,l⟩ := laces h k s
  exact l (.id ℂ) (fun _ _ => id) (fun _ _ => ⟨_,rfl⟩) k s rfl rfl

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
