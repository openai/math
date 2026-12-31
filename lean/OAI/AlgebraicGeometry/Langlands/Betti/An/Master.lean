module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Axis
import OAI.AlgebraicGeometry.Langlands.Betti.An.Point
import OAI.AlgebraicGeometry.Langlands.Betti.An.Topology
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# A very affine open with units restricting to axes
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open NumberTheory.Langlands

open EtaleTheory _root_.CategoryTheory AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

variable {n : ℕ}

public structure Master (X : Over (spec ℂ)) (n : ℕ) where
  A : CommAlgCat.{0} ℂ
  domain : IsDomain A
  f : ofAlg A ⟶ X
  chart : OpenImm f.left
  dense : DenseRange (ptMap f.left)
  pure : AG.PureDim (ofAlg A).left n
  I : Type
  finite : Finite I
  g : I → A
  gen : Algebra.adjoin ℂ (Set.range g) = ⊤
  units (i) : IsUnit (g i)
  axes (x : X.left.Pt) :
    ∃ (B : CommAlgCat.{0} ℂ) (t : ofAlg B ⟶ X) (z : Fin n → B) (φ : B →ₐ[ℂ] A)
      (k : Fin n → I),
      OpenImm t.left ∧ x ∈ Set.range (ptMap t.left) ∧ Axis z ∧
      spAlg φ ≫ t = f ∧ φ ∘ z = g ∘ k

@[expose] public def Clear (X : Over (spec ℂ)) :=
  ∀ {A : CommAlgCat.{0} ℂ} (f : ofAlg A ⟶ X), OpenImm f.left →
    (ofAlg A).left.Pt → IsDomain A

section Ring

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]

lemma move (a : A) : ∃ c : ℂ, a - algebraMap ℂ A c ≠ 0 := by
  by_cases ha : a = 0
  · exact ⟨1, by simp [ha]⟩
  · exact ⟨0, by simpa⟩

lemma add_generators [Algebra.FiniteType ℂ A] {K : Type} [Finite K]
    (v : K → A) (hne : ∀ k, v k ≠ 0) :
    ∃ (J : Type) (_ : Finite J) (g : J → A) (l : K → J),
      Algebra.adjoin ℂ (Set.range g) = ⊤ ∧ (∀ i, g i ≠ 0) ∧ ∀ k, v k = g (l k) := by
  obtain ⟨I, _, f, gen⟩ := generators (A := A)
  choose c hc using fun i ↦ move (f i)
  let d i := f i - algebraMap ℂ A (c i)
  let g := Sum.elim v d
  refine ⟨_, inferInstance, g, Sum.inl, top_unique ?_, ?_, fun k ↦ rfl⟩
  · rw [← gen, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    let S := Algebra.adjoin ℂ (Set.range g)
    have := S.add_mem (show d i ∈ S from Algebra.subset_adjoin ⟨.inr i, rfl⟩)
      (S.algebraMap_mem (c i))
    simpa only [d, sub_add_cancel]
  · rintro (k | i)
    · exact hne _
    · exact hc _

lemma add_units [Algebra.FiniteType ℂ A] {K : Type} [Finite K]
    (v : K → A) (hne : ∀ k, v k ≠ 0) :
    ∃ (a : A) (I : Type) (_ : Finite I) (g : I → Away a) (l : K → I),
      a ≠ 0 ∧ Algebra.adjoin ℂ (Set.range g) = ⊤ ∧
      (∀ i, IsUnit (g i)) ∧ ∀ k, aw a (v k) = g (l k) := by
  obtain ⟨J, _, f, j, gen, nz, e⟩ := add_generators v hne
  let := Fintype.ofFinite J
  let a := ∏ i, f i
  have u : IsUnit (aw a a) := IsLocalization.Away.algebraMap_isUnit a
  let b : Away a := ↑u.unit⁻¹
  let g (i : Option J) := i.elim b (aw a ∘ f)
  refine ⟨a, _, inferInstance, g, some ∘ j, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ nz i),
    ?_, ?_, fun k ↦ congrArg (aw a) (e k)⟩
  · let S := Algebra.adjoin ℂ (Set.range g)
    have H : ⊤ ≤ S.comap (aw a) := by
      rw [← gen, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin ⟨some i, rfl⟩
    refine top_unique (fun z _ ↦ ?_)
    obtain ⟨n, r, h⟩ := IsLocalization.Away.surj a z
    change z * (aw a a)^n = aw a r at h
    have zm : aw a r * b^n = z := by
      rw [← h, mul_assoc, ← mul_pow, show aw a a * b = 1 from u.unit.mul_inv, one_pow, mul_one]
    rw [← zm]
    exact S.mul_mem (H (show r ∈ (⊤ : Subalgebra ℂ A) from trivial))
      (S.pow_mem (Algebra.subset_adjoin ⟨none, rfl⟩) _)
  · rintro (_|i)
    · exact (u.unit⁻¹).isUnit
    · exact isUnit_of_dvd_unit
        (map_dvd (aw a) (Finset.dvd_prod_of_mem f (Finset.mem_univ i))) u

lemma shrink_nonempty (a : A) (ha : a ≠ 0) :
    Nonempty (ofAlg (Away a)).left.Pt := by
  have : (toSpec A).symm ⊥ ∈ Set.range (ptMap (shrink a).left) := by
    rw [shrink_range, Set.mem_preimage, Homeomorph.apply_symm_apply]
    exact ha
  obtain ⟨x, _⟩ := this
  exact ⟨x⟩

end Ring

lemma narrow (s : IsScheme X.left) {x : X.left.Pt} {U : Set X.left.Pt}
    (o : IsOpen U) (m : x ∈ U) :
    ∃ (A : CommAlgCat.{0} ℂ) (f : ofAlg A ⟶ X),
      OpenImm f.left ∧ (Set.range (ptMap f.left)).Nonempty ∧
      Set.range (ptMap f.left) ⊆ U := by
  obtain ⟨A, f, h, v, rfl⟩ := through_pt s x
  obtain ⟨a, ⟨y, _⟩, e⟩ := exists_shrink (x := v)
    (o.preimage (continuous_ptMap f.left)) m
  refine ⟨.of ℂ (Away a), shrink a ≫ f, (shrink_open a).comp h, ⟨_, y, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [Over.comp_left, ptMap_comp]
  exact e (Set.mem_range_self _)

variable [IrreducibleSpace X.left.Pt]

lemma meet {J : Type} [Finite J] {U : J → Set X.left.Pt}
    (o : ∀ j, IsOpen (U j)) (m : ∀ j, (U j).Nonempty) : (⋂ j, U j).Nonempty := by
  classical
  let := Fintype.ofFinite J
  suffices ∀ t : Finset J, (⋂ j ∈ t, U j).Nonempty by simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t _ ih =>
    have w : IsOpen (⋂ i ∈ t, U i) :=
      t.finite_toSet.isOpen_biInter fun k _ ↦ o k
    simp
    exact (((o j).dense (m j)).inter_of_isOpen_left (w.dense ih) (o j)).nonempty

lemma make (s : Smooth X.hom) (clear : Clear X)
    {J : Type} [Finite J] {B : J → CommAlgCat.{0} ℂ}
    (t : ∀ j, ofAlg (B j) ⟶ X)
    (z : ∀ j, Fin n → B j)
    (o : ∀ j, OpenImm (t j).left)
    (m : ∀ j, (Set.range (ptMap (t j).left)).Nonempty)
    (c : ∀ x : X.left.Pt, ∃ j, x ∈ Set.range (ptMap (t j).left))
    (h : ∀ j, Axis (z j)) :
    Nonempty (Master X n) := by
  obtain ⟨x, hx⟩ := meet (fun j ↦ (o j).isOpen) m
  obtain ⟨A, f, F, ⟨_, y, _⟩, W⟩ := narrow s.representable.scheme
    (isOpen_iInter_of_finite fun j ↦ (o j).isOpen) hx
  have := clear f F y
  have := chart_ft s.locallyFinitePresentation.locallyFiniteType F
  have extend (j) : ∃ φ : B j →ₐ[ℂ] A, spAlg φ ≫ t j = f := by
    obtain ⟨r, e⟩ := factor f (o j) (W.trans (Set.iInter_subset _ j))
    obtain ⟨φ, rfl⟩ := spAlg_surjective r
    exact ⟨_, e⟩
  choose φ e using extend
  choose b nz using fun j i ↦ move (φ j (z j i))
  let w j i := z j i - algebraMap ℂ _ (b j i)
  let v (u : J × Fin n) := φ u.1 (w u.1 u.2)
  have vn (u) : v u ≠ 0 := by unfold v w; rw [map_sub, AlgHom.commutes]; apply nz
  obtain ⟨a, I, _, g, l, ha, gen, units, rel⟩ := add_units v vn
  let p := shrink a ≫ f
  have P : OpenImm p.left := (shrink_open a).comp F
  obtain ⟨q⟩ := shrink_nonempty a ha
  let ψ j := (aw a).comp (φ j)
  have eq (j) : spAlg (ψ j) ≫ t j = p := by
    unfold ψ; rw [spAlg_comp, Category.assoc, e]
  refine ⟨⟨.of ℂ (Away a), clear p P q, p, P, P.isOpen.dense ⟨_, q, rfl⟩,
    ?_, I, inferInstance, g, gen, units, ?_⟩⟩
  · obtain ⟨j, _⟩ := c x
    have : OpenImm (spAlg (ψ j)).left := by
      have := (o j).mono
      exact OpenImm.of_comp (g := (t j).left) (by rw [← Over.comp_left, eq]; exact P)
    exact ((h j).restrict this.etale).pure
  · intro r
    obtain ⟨j, jm⟩ := c r
    exact ⟨B j, t j, w j, ψ j, fun i ↦ l (j, i), o j, jm,
      (h j).translate (b j), eq j, funext fun i ↦ rel (j, i)⟩

public lemma master (s : Smooth X.hom) (d : AG.PureDim X.left n)
    (q : QuasiCompact X.hom) (clear : Clear X) : Nonempty (Master X n) := by
  have one (x : X.left.Pt) :
      ∃ (A : CommAlgCat.{0} ℂ) (f : ofAlg A ⟶ X) (z : Fin n → A),
        OpenImm f.left ∧ x ∈ Set.range (ptMap f.left) ∧ Axis z := by
    obtain ⟨n', A, f, z, o, ⟨y, rfl⟩, h⟩ := exists_axis s x
    obtain rfl := h.dimension o s d y
    exact ⟨_, _, _, o, ⟨y, rfl⟩, h⟩
  choose A f z o m h using one
  obtain ⟨r, k, c⟩ := finite_cover q _ (fun x ↦ (o x).isOpen) (fun x ↦ ⟨_, m x⟩)
  exact make s clear (fun i ↦ f (k i)) (fun i ↦ z (k i))
    (fun _ ↦ o _) (fun _ ↦ ⟨_, m _⟩) c (fun _ ↦ h _)

end OAI.AlgebraicGeometry.Langlands.Betti.An
