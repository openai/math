module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Viewpoint for geometric Galois over a field in ℂ

`B : Vista k` specifies compatible embeddings of k and its algebraic closure in ℂ.
This fixes the points at which Betti cohomology will be taken. `B.Turn` is the
group of automorphisms of ℂ over k; it surjects onto `GalAbs k`. One usage for
turns: they act on *all* complex points of k-varieties.

For strict base change, `s : C.Step k` where `C : Vista l` presents a viewpoint
for k over which C lies; the composite through C is the embedding of k by definition.
In particular the spaces of complex points for a base change square agree by definition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

variable {k l m : Type} [Field k] [Field l] [Field m]

structure Vista (k : Type) [Field k] where
  emb : k →+* ℂ
  inc : AlgebraicClosure k →+* ℂ
  comp : inc.comp (algebraMap k _) = emb

namespace Vista

variable (B : Vista k) (C : Vista l) (D : Vista m)

@[ext]
lemma ext {B B' : Vista k} (h : B.inc = B'.inc) : B = B' := by
  have e : B.emb = B'.emb := by rw [← B.comp, ← B'.comp, h]
  cases B; cases B'
  cases e; cases h; rfl

@[simp]
lemma inc_algebraMap (x : k) : B.inc (algebraMap k _ x) = B.emb x :=
  DFunLike.congr_fun B.comp x

/-- Standard viewpoint for ℚ. -/
def qq : Vista ℚ where
  emb := qbarComplex.toRingHom.comp (algebraMap ℚ _)
  inc := qbarComplex.toRingHom
  comp := rfl

/-- Step ending at C, with k inserted below it. -/
structure Step (C : Vista l) (k : Type) [Field k] where
  map : k →+* l
  inc : AlgebraicClosure k →+* ℂ
  comp : inc.comp (algebraMap k _) = C.emb.comp map

/-- Turns: automorphisms of ℂ over k. -/
def turns : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | ∀ x, σ (B.emb x) = B.emb x}
  one_mem' _ := rfl
  mul_mem' ha hb x := (congrArg _ (hb x)).trans (ha x)
  inv_mem' := by
    intro σ h x
    apply σ.injective
    exact (σ.apply_symm_apply _).trans (h x).symm

abbrev Turn := ↥B.turns

namespace Turn
variable {B} (t : B.Turn)

abbrev ring : ℂ →+* ℂ := t.1

@[simp]
lemma ring_emb (x) : t.ring (B.emb x) = B.emb x := t.2 x

@[simp]
lemma mul_ring (s t : B.Turn) (x) : (s*t).ring x = s.ring (t.ring x) := rfl

@[simp]
lemma one_ring (x) : (1 : B.Turn).ring x = x := rfl

@[simp]
lemma inv_ring_ring (x) : t⁻¹.ring (t.ring x) = x := t.1.symm_apply_apply _

@[simp]
lemma ring_inv_ring (x) : t.ring (t⁻¹.ring x) = x := t.1.apply_symm_apply _

/-- Restriction along B.inc. -/
def res : GalAbs k :=
  letI := B.emb.toAlgebra
  galRestrictHom (L := k) ⟨B.inc, B.inc_algebraMap⟩
    {t.1 with commutes' := t.2}

@[simp]
lemma inc_res (x) : B.inc (t.res x) = t.ring (B.inc x) := by
  let := B.emb.toAlgebra
  exact galRestrictHom_apply (L := k) ⟨B.inc, B.inc_algebraMap⟩ {t.1 with commutes' := t.2} x

@[simp]
lemma mul_res (s t : B.Turn) : (s*t).res = s.res*t.res := by
  ext x
  apply B.inc.injective
  simp

@[simp]
lemma one_res : (1 : B.Turn).res = 1 := by
  ext x
  apply B.inc.injective
  simp

@[simp]
lemma inv_res : (t⁻¹).res = t.res⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← mul_res, inv_mul_cancel, one_res]

private lemma extendAux [Algebra k ℂ] (g : k ≃+* k) :
    ∃ t : ℂ ≃+* ℂ, ∀ x, t (algebraMap k ℂ x) = algebraMap k ℂ (g x) := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis k ℂ
  let v := (Subtype.val : s → ℂ)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v h
  let A := ↥(Algebra.adjoin k (Set.range v))
  let e := h.1.aevalEquiv
  let f : A ≃+* A := (e.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s g)).trans e.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv _ _ f, fun x => ?_⟩
  have e0 : f (algebraMap k A x) = algebraMap k A (g x) := by
    change e ((MvPolynomial.mapEquiv s g) (e.symm _)) = _
    erw [e.symm.commutes, ← e.commutes]
    simp only [MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rfl
  rw [IsScalarTower.algebraMap_apply k A ℂ, IsScalarTower.algebraMap_apply k A ℂ, ←e0]
  exact DFunLike.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap ℂ ℂ f) _

lemma surjective_res : Function.Surjective (res (B := B)) := by
  intro g
  let := B.inc.toAlgebra
  obtain ⟨t,ht⟩ := extendAux g.toRingEquiv
  change ∀ x, t (B.inc x) = B.inc (g x) at ht
  have ht' : t ∈ B.turns := by
    intro x
    rw [← B.inc_algebraMap, ht, g.commutes]
  refine ⟨⟨t,ht'⟩, ?_⟩
  ext x
  apply B.inc.injective
  rw [inc_res]
  exact ht x

lemma injective_res (h : Function.Surjective B.inc) :
    Function.Injective (res (B := B)) := by
  intro s t e
  apply Subtype.ext
  ext x
  obtain ⟨x,rfl⟩ := h x
  change s.ring _ = t.ring _
  rw [← inc_res, ← inc_res, e]

end Turn

/-- Chosen lift. -/
def turn (g : GalAbs k) : B.Turn :=
  (Turn.surjective_res (B := B) g).choose

@[simp]
lemma res_turn (g) : (B.turn g).res = g := (Turn.surjective_res (B := B) g).choose_spec

@[simp]
lemma turn_ring_inc (g) (x) : (B.turn g).ring (B.inc x) = B.inc (g x) := by
  rw [← Turn.inc_res, res_turn]

lemma turn_res (h : Function.Surjective B.inc) (t : B.Turn) : B.turn t.res = t := by
  apply Turn.injective_res h; simp

lemma turn_mul (h : Function.Surjective B.inc) (g g') : B.turn (g*g') = B.turn g * B.turn g' := by
  apply Turn.injective_res h; simp

lemma turn_one (h : Function.Surjective B.inc) : B.turn 1 = 1 := by
  apply Turn.injective_res h; simp

lemma turn_inv (h : Function.Surjective B.inc) (g) : B.turn g⁻¹ = (B.turn g)⁻¹ := by
  apply Turn.injective_res h; simp

namespace Step
variable {C} (s : C.Step k)

def src : Vista k := ⟨C.emb.comp s.map, s.inc, s.comp⟩

def unturn (t : C.Turn) : s.src.Turn :=
  ⟨t.1, fun _ => t.2 _⟩

@[simp] lemma unturn_ring (t) : (s.unturn t).ring = t.ring := rfl

@[simp] lemma inc_algebraMap (x : k) :
    s.inc (algebraMap k _ x) = C.emb (s.map x) := DFunLike.congr_fun s.comp x

lemma exists_prolong :
    ∃ p : AlgebraicClosure k →+* AlgebraicClosure l, C.inc.comp p = s.inc := by
  let := s.map.toAlgebra
  let := s.src.emb.toAlgebra
  let f : AlgebraicClosure l →ₐ[k] ℂ := ⟨C.inc, by
    intro x
    rw [IsScalarTower.algebraMap_apply k l (AlgebraicClosure l)]
    exact C.inc_algebraMap _⟩
  let i : AlgebraicClosure k →ₐ[k] ℂ := ⟨s.inc, s.inc_algebraMap⟩
  let j : AlgebraicClosure k →ₐ[k] AlgebraicClosure l := IsAlgClosed.lift
  let := (f.comp j).toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) ℂ :=
    .of_algebraMap_eq (fun x => ((f.comp j).commutes x).symm)
  let a := Normal.algHomEquivAut k ℂ (AlgebraicClosure k)
  refine ⟨(j.comp (a i).toAlgHom).toRingHom, ?_⟩
  exact RingHom.ext fun x => DFunLike.congr_fun (a.symm_apply_apply i) _

def prolong := s.exists_prolong.choose

@[simp]
lemma inc_prolong (x) : C.inc (s.prolong x) = s.inc x :=
  DFunLike.congr_fun s.exists_prolong.choose_spec x

@[simp]
lemma prolong_algebraMap (x) :
    s.prolong (algebraMap k _ x) = algebraMap l _ (s.map x) := by
  apply C.inc.injective
  simp

def res : GalAbs l →ₜ* GalAbs k :=
  letI := s.map.toAlgebra
  GalAbs.restrict ⟨s.prolong, fun x =>
    (s.prolong_algebraMap x).trans (IsScalarTower.algebraMap_apply k l _ x).symm⟩

lemma prolong_res (g x) : s.prolong (s.res g x) = g (s.prolong x) := by
  let := s.map.toAlgebra
  exact GalAbs.restrict_apply ⟨s.prolong, fun x =>
    (s.prolong_algebraMap x).trans (IsScalarTower.algebraMap_apply k l _ x).symm⟩ g x


lemma unturn_res (t : C.Turn) : (s.unturn t).res = s.res t.res := by
  ext x
  apply s.src.inc.injective
  rw [Turn.inc_res, unturn_ring]
  change t.ring (s.inc x) = s.inc _
  rw [←s.inc_prolong, ←s.inc_prolong, s.prolong_res, t.inc_res]

lemma res_eq_restrict [Algebra k l] (i : AlgebraicClosure k →ₐ[k] AlgebraicClosure l)
    (h : ∀ x, C.inc (i x) = s.inc x) :
    s.res = GalAbs.restrict i := by
  have e x : i x = s.prolong x := C.inc.injective (by rw [h,inc_prolong])
  ext g x
  apply s.prolong.injective
  rw [prolong_res, ←e, ←e, GalAbs.restrict_apply]

variable {D}

def refl (B : Vista k) : B.Step k := ⟨.id _, B.inc, B.comp⟩

def chain (s : D.Step l) (t : s.src.Step k) : D.Step k :=
  ⟨s.map.comp t.map, t.inc, t.comp⟩

lemma refl_res (g : GalAbs k) : (refl B).res g = g := by
  obtain ⟨t,rfl⟩ := Turn.surjective_res (B := B) g
  rw [← unturn_res]; rfl

lemma chain_res (s : D.Step l) (t : s.src.Step k) (g : GalAbs m) :
    (chain s t).res g = t.res (s.res g) := by
  obtain ⟨u,rfl⟩ := Turn.surjective_res (B := D) g
  rw [← unturn_res, ← unturn_res, ← unturn_res]; rfl

end Step

end Vista
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
