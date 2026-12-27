module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightExact
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Split representations and their invariants -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
open Common Hodge Function _root_.CategoryTheory CategoryTheory

section linear
variable {R : Type} [CommRing R] {X Y Z : Type}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

def IsSum (f : X →ₗ[R] Z) (g : Y →ₗ[R] Z) : Prop := Bijective (f.coprod g)

namespace IsSum
variable {f : X →ₗ[R] Z} {g : Y →ₗ[R] Z}

lemma mk {r : Z →ₗ[R] X} {s : Z →ₗ[R] Y}
    (h₁ : r.comp f = .id) (h₂ : s.comp g = .id)
    (h₃ : r.comp g = 0) (h₄ : s.comp f = 0) (he : f.comp r + g.comp s = .id) :
    IsSum f g := by
  refine bijective_iff_has_inverse.mpr ⟨r.prod s, ?_, fun z => DFunLike.congr_fun he z⟩
  rintro ⟨x,y⟩
  change (r (f x + g y), s (f x + g y)) = _
  simp only [map_add, ← LinearMap.comp_apply, h₁,h₂,h₃,h₄,
    LinearMap.zero_apply, LinearMap.id_apply, add_zero, zero_add]

def equiv (h : IsSum f g) : (X × Y) ≃ₗ[R] Z :=
  LinearEquiv.ofBijective _ h

lemma equiv_apply (h : IsSum f g) (v) : h.equiv v = f v.1 + g v.2 := rfl

lemma injective_left (h : IsSum f g) : Injective f := by
  intro x y he
  have : (x, (0 : Y)) = (y,0) := h.equiv.injective (by simpa [equiv_apply])
  exact (Prod.mk.inj this).1

lemma injective_right (h : IsSum f g) : Injective g := by
  intro x y he
  have : ((0 : X), x) = (0,y) := h.equiv.injective (by simpa [equiv_apply])
  exact (Prod.mk.inj this).2

open Module

def basis (h : IsSum f g) {ι κ : Type} (b : Basis ι R X) (c : Basis κ R Y) :
    Basis (ι ⊕ κ) R Z := (b.prod c).map h.equiv

lemma basis_apply (h : IsSum f g) {ι κ : Type} (b : Basis ι R X) (c : Basis κ R Y) (i) :
    h.basis b c i = Sum.elim (f ∘ b) (g ∘ c) i := by
  rw [basis, Basis.map_apply, Basis.prod_apply, equiv_apply]
  cases i <;> simp

variable {a : X →ₗ[R] X} {b : Y →ₗ[R] Y} {c : Z →ₗ[R] Z}

lemma conj (h : IsSum f g) (ha : ∀ x, c (f x) = f (a x)) (hb : ∀ y, c (g y) = g (b y)) :
    h.equiv.conj (a.prodMap b) = c := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := h.equiv.surjective z
  change h.equiv ((a.prodMap b) (h.equiv.symm _)) = _
  rw [h.equiv.symm_apply_apply]
  change f (a x) + g (b y) = c (f x + g y)
  rw [map_add, ha, hb]

lemma restrictPair (h : IsSum f g)
    (B : Z →ₗ[R] Z →ₗ[R] R) (hb : Bijective B)
    (C : Y →ₗ[R] Y →ₗ[R] R) (hc : ∀ u v, B (g u) (g v) = C u v)
    (h₁ : ∀ u v, B (f u) (g v) = 0)
    (h₂ : ∀ u v, B (g u) (f v) = 0) :
    Bijective C := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    apply h.injective_right
    apply hb.1
    rw [map_zero, map_zero]
    apply LinearMap.ext
    intro z
    obtain ⟨⟨x,u⟩,rfl⟩ := h.equiv.surjective z
    rw [equiv_apply, map_add, h₂, zero_add, hc, hy]
    rfl
  · intro w
    obtain ⟨z,hz⟩ := hb.2 (w.comp ((LinearMap.snd R X Y).comp h.equiv.symm.toLinearMap))
    obtain ⟨⟨x,y⟩,rfl⟩ := h.equiv.surjective z
    refine ⟨y, LinearMap.ext fun v => ?_⟩
    have e : C y v = B (h.equiv (x,y)) (g v) := by
      rw [equiv_apply, map_add, LinearMap.add_apply, h₁, zero_add, hc]
    rw [e,hz]
    have gv : h.equiv (0,v) = g v := by simp [equiv_apply]
    change w (h.equiv.symm (g v)).2 = _
    rw [← gv, h.equiv.symm_apply_apply]

variable [Free R X] [Module.Finite R X] [Free R Y] [Module.Finite R Y]

lemma trace (h : IsSum f g) (ha : ∀ x, c (f x) = f (a x)) (hb : ∀ y, c (g y) = g (b y)) :
    LinearMap.trace R _ c = LinearMap.trace R _ a + LinearMap.trace R _ b := by
  rw [← h.conj ha hb, LinearMap.trace_conj', LinearMap.trace_prodMap']

lemma charpoly [Free R Z] [Module.Finite R Z]
    (h : IsSum f g) (ha : ∀ x, c (f x) = f (a x)) (hb : ∀ y, c (g y) = g (b y)) :
    c.charpoly = a.charpoly * b.charpoly := by
  rw [← h.conj ha hb]
  exact (h.equiv.charpoly_conj _).trans (a.charpoly_prodMap b)

end IsSum
end linear

section
open CRep
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    {X Y Z : CRep R G}

def Split (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  ∃ (r : Z ⟶ X) (s : Z ⟶ Y), f ≫ r = 𝟙 X ∧ g ≫ s = 𝟙 Y ∧ g ≫ r = 0 ∧ f ≫ s = 0 ∧
    r ≫ f + s ≫ g = 𝟙 Z

variable {f : X ⟶ Z} {g : Y ⟶ Z}

lemma Split.sum (h : Split f g) : IsSum f.hom g.hom := by
  obtain ⟨r,s,h₁,h₂,h₃,h₄,he⟩ := h
  exact IsSum.mk (r := r.hom) (s := s.hom)
    (congrArg Hom.hom h₁) (congrArg Hom.hom h₂)
    (congrArg Hom.hom h₃) (congrArg Hom.hom h₄) (congrArg Hom.hom he)

lemma Split.H1 (h : Split f g) : IsSum f.H1 g.H1 := by
  obtain ⟨r,s,h₁,h₂,h₃,h₄,he⟩ := h
  refine IsSum.mk (r := r.H1) (s := s.H1) ?_ ?_ ?_ ?_ ?_
  · rw [← Hom.H1_comp, h₁, Hom.H1_id]
  · rw [← Hom.H1_comp, h₂, Hom.H1_id]
  · rw [← Hom.H1_comp, h₃, Hom.H1_zero]
  · rw [← Hom.H1_comp, h₄, Hom.H1_zero]
  · rw [← Hom.H1_comp, ← Hom.H1_comp, ← Hom.H1_add, he, Hom.H1_id]

lemma Split.kernel {q : Z ⟶ X} {c : R} (hc : IsUnit c) (he : ∀ x, q (f x) = c • x) :
    Split f q.kerι := by
  obtain ⟨u,rfl⟩ := hc
  let r := (↑(u⁻¹) : R) • q
  have hr x : r (f x) = x := by
    change u⁻¹ • q (f x) = _
    rw [he]
    exact inv_smul_smul _ _
  have hz (y : q.ker) : r y.val = 0 := by
    change (↑(u⁻¹) : R) • q y.val = 0
    rw [show q _ = 0 from y.property, smul_zero]
  let s := liftSub _ q.stable_ker (𝟙 Z - r ≫ f) (fun x => by
    change q (x - f (r x)) = 0
    rw [map_sub, he, sub_eq_zero]
    exact (smul_inv_smul u _).symm)
  refine ⟨r,s,hom_ext hr, ?_, hom_ext hz, ?_, ?_⟩
  · refine hom_ext (fun y => Subtype.ext ?_)
    change y.val - f (r y.val) = y.val
    rw [hz, map_zero, sub_zero]
  · refine hom_ext (fun x => Subtype.ext ?_)
    change f x - f (r (f x)) = 0
    rw [hr, sub_self]
  · refine hom_ext fun x => ?_
    change f (r x) + (x - f (r x)) = x
    abel
end

variable {p : Nat.Primes}

lemma Split.twist {K R : Type} [Field K] [CommRing R] [TopologicalSpace R]
    [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]
    {X Y Z : CRep R (GalAbs K)}
    [ContinuousSMul R X] [ContinuousSMul R Y] [ContinuousSMul R Z]
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : Split f g) (n : ℤ) :
    Split (f.tateTwist p n) (g.tateTwist p n) := by
  obtain ⟨r,s,h₁,h₂,h₃,h₄,he⟩ := h
  exact ⟨r.tateTwist p n, s.tateTwist p n,
    congrArg (CRep.Hom.tateTwist p n) h₁, congrArg (CRep.Hom.tateTwist p n) h₂,
    congrArg (CRep.Hom.tateTwist p n) h₃, congrArg (CRep.Hom.tateTwist p n) h₄,
    congrArg (CRep.Hom.tateTwist p n) he⟩

lemma Split.periods (k : Kind) {K : Base p} {X Y Z : CRep ℚ_[p] (GalAbs K)}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : Split f g) :
    IsSum (D.map k K f) (D.map k K g) := by
  obtain ⟨r,s,h₁,h₂,h₃,h₄,he⟩ := h
  apply IsSum.mk (r := D.map k K r) (s := D.map k K s) <;>
    simp [← D.map_comp, ← D.map_add, h₁, h₂, h₃, h₄, he, D.map_id, D.map_zero]

section weight
open ZWeight

lemma IsSum.weight_add
    {Xi Yi Zi X Y Z : Type}
    [AddCommGroup Xi] [AddCommGroup Yi] [AddCommGroup Zi]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℤ_[p] Xi] [Module ℤ_[p] Yi] [Module ℤ_[p] Zi]
    [Module ℚ_[p] X] [Module ℚ_[p] Y] [Module ℚ_[p] Z]
    {fi : Xi →ₗ[ℤ_[p]] Zi} {gi : Yi →ₗ[ℤ_[p]] Zi}
    {f : X →ₗ[ℚ_[p]] Z} {g : Y →ₗ[ℚ_[p]] Z}
    (h : IsSum f g) (hi : IsSum fi gi)
    {x : Xi →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] X}
    {y : Yi →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] Y}
    (z : Zi →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] Z)
    (hx : ∀ t, z (fi t) = f (x t))
    (hy : ∀ t, z (gi t) = g (y t))
    {ι κ : Type} [Finite ι] [Finite κ] {u : ι → X} {v : κ → Y}
    (hu : Based p x u) (hv : Based p y v) :
    weight p z (Sum.elim (f ∘ u) (g ∘ v)) =
      weight p x u + weight p y v := by
  let E := h.equiv.toLinearMap
  have he (t) : z (hi.equiv t) = E (duo x y t) := by
    rw [equiv_apply, map_add, hx, hy]
    rfl
  have ha : Sum.elim (f ∘ u) (g ∘ v) = E ∘ adjoin u v := by
    ext i; cases i <;> simp [adjoin, E, equiv_apply]
  rw [ha, ← hu.weight_adjoin hv]
  exact (hu.adjoin' hv).weight_transport hi.equiv E he
    ((hu.adjoin' hv).indep.map' E (LinearMap.ker_eq_bot.mpr h.equiv.injective))

end weight

section gram

open Module

variable {X Y Z : Type}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℚ_[p] X] [Module ℚ_[p] Y] [Module ℚ_[p] Z]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

-- Formula not requiring linearity.
def gram (Q : X → X → ℚ_[p]) (b : ι → X) : ℚ_[p] :=
  (Matrix.of fun i j => Q (b i) (b j)).det

lemma IsSum.gram_block
    {f : X →ₗ[ℚ_[p]] Z} {g : Y →ₗ[ℚ_[p]] Z}
    (h : IsSum f g)
    (x : X → X → ℚ_[p]) (y : Y → Y → ℚ_[p]) (z : Z → Z → ℚ_[p])
    (a : ℚ_[p]) (ha : ∀ u v, z (f u) (f v) = a * x u v)
    (hb : ∀ u v, z (g u) (g v) = y u v)
    (ho : ∀ u v, z (f u) (g v) = 0)
    (b : Basis ι ℚ_[p] X) (c : Basis κ ℚ_[p] Y) :
    gram z (h.basis b c) =
      (a ^ Fintype.card ι * gram x b) * gram y c := by
  unfold gram
  let A := Matrix.of (fun i j => x (b i) (b j))
  let D := Matrix.of (fun i j => y (c i) (c j))
  let C := Matrix.of (fun i j => z (g (c i)) (f (b j)))
  have e : Matrix.of (fun i j => z (h.basis b c i) (h.basis b c j)) =
      Matrix.fromBlocks (a • A) 0 C D := by
    ext i j
    cases i <;> cases j <;> simp [basis_apply, A, C, D, ha, hb, ho]
  rw [e, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul]

end gram

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
