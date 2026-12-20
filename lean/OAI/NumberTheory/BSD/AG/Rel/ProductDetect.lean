module
public import OAI.NumberTheory.BSD.AG.Rel.Irreducible
public import OAI.NumberTheory.BSD.AG.Rel.Closed
public import OAI.NumberTheory.BSD.AG.Space.QCS
import OAI.NumberTheory.BSD.AG.Coh.ProductBC
import OAI.NumberTheory.BSD.AG.Rel.AffineProduct
import OAI.NumberTheory.BSD.AG.Nary.ProductInduction
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.FiniteStability

/-!
# Rational sample detection and products

Finite-type charts, detecting rational samples, and irreducibility are
preserved by finite products over the base (a field for the latter two; for
irreducibility we also assume detection).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space}


section
variable {A : Type} [CommRing A] {P : Space} [Over A P] [Over A X] [Over A Y]

theorem LFT.affine [Affine X] (hf : Algebra.FiniteType A (O X)) : LFT A X := by
  let U : Open X := ⊤
  have e : U.incl.IsIso :=
    U.isOpenImmersion_incl.isIso (fun x => ⟨⟨x,trivial⟩,rfl⟩)
  intro p
  exact ⟨U, trivial, e.affine_iff.mpr inferInstance,
    Algebra.FiniteType.of_surjective ⟨U.incl.reg,fun _ => rfl⟩ e.bijective_reg.2⟩

theorem LFT.of_terminal (h : (base A X).IsIso) : LFT A X := by
  have : Affine X := h.affine_iff.mpr inferInstance
  apply affine
  refine Algebra.FiniteType.of_surjective (Algebra.ofId A (O X)) ?_
  intro a
  obtain ⟨b,rfl⟩ := h.bijective_reg.2 a
  obtain ⟨c,rfl⟩ := Spec.scalar_bijective.2 b
  exact ⟨c,rfl⟩

theorem IsProd.finiteType [Affine X] [Affine Y]
    {f : Hom P X} {g : Hom P Y} (e : IsProd A f g)
    (hx : Algebra.FiniteType A (O X)) (hy : Algebra.FiniteType A (O Y)) :
    Algebra.FiniteType A (O P) :=
  haveI : Algebra.FiniteType A (TensorProduct A (O X) (O Y)) :=
    Algebra.FiniteType.trans hx inferInstance
  Algebra.FiniteType.of_surjective e.OTensor e.bijective_OTensor.2

theorem IsProd.lft {f : Hom P X} {g : Hom P Y} (e : IsProd A f g)
    (hx : LFT A X) (hy : LFT A Y) : LFT A P := by
  intro p
  obtain ⟨U,hp,_,hU⟩ := hx (f.point p)
  obtain ⟨V,hp',_,hV⟩ := hy (g.point p)
  have e' := e.restrict_both U V
  exact ⟨f.pre U ⊓ g.pre V, ⟨hp,hp'⟩, e'.cart.affine_of_affine, e'.finiteType hU hV⟩

theorem IsPi.lft {ι : Type} [Finite ι] {Z : ι → Space} [∀ i, Over A (Z i)]
    {f : ∀ i, Hom P (Z i)} (e : IsPi A f) (h : ∀ i, LFT A (Z i)) : LFT A P :=
  e.property (fun T _ => LFT A T) LFT.of_terminal (fun r => r.lft) h

end

section field
variable {K : Type} [Field K]
local notation "𝕜" => LR.of K

namespace IsProd
variable {P : Space} [Over K P] [Over K X] [Over K Y]
variable {f : Hom P X} {g : Hom P Y}
variable {s : Set (Point X)} {t : Set (Point Y)}

private theorem affine_detect [Affine X] [Affine Y] (e : IsProd K f g)
    (hs : s ⊆ rational K X) (ht : t ⊆ rational K Y)
    (ds : DetectZero s) (dt : DetectZero t) :
    DetectZero (f.point ⁻¹' s ∩ g.point ⁻¹' t) := by
  have := e.cart.affine_of_affine
  apply DetectZero.of_rational (K := K) (fun p hp => e.left.mem_rational.mp (hs hp.1))
  let b := Module.Free.chooseBasis K (O X)
  intro a
  obtain ⟨z,rfl⟩ := e.bijective_OTensor.2 a
  obtain ⟨c,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  simp only [Finsupp.sum,map_sum,OTensor_tmul]
  intro h0
  apply Finset.sum_eq_zero
  intro i hi
  suffices c i = 0 by rw [this,map_zero,mul_zero]
  apply dt.eq_zero
  intro q hq
  obtain ⟨y,ey,rfl⟩ := mem_rational.mp (ht hq)
  refine linearIndependent_iff'.mp b.linearIndependent c.support
    (fun j => (c j).val y) ?_ i hi
  apply ds.eq_zero
  intro p hp
  obtain ⟨x,ex,rfl⟩ := mem_rational.mp (hs hp)
  change O.rationalEval x (hs hp) _ = 0
  obtain ⟨z,fz,gz⟩ := e.cart.point_lift x y (ex.trans ey.symm)
  have hz : (O.eval z) _ = 0 := h0 z ⟨by
    change ⟨_,f z⟩ ∈ s
    rwa [fz], by
    change ⟨_,g z⟩ ∈ t
    rwa [gz]⟩
  rw [map_sum] at hz ⊢
  exact (Finset.sum_congr rfl fun j _ => by
    rw [map_smul,smul_eq_mul,mul_comm,map_mul,O.rationalEval_apply,
      ← fz,← gz]; rfl).trans hz

variable [QCS X] [QCS Y]

theorem detectZero (e : IsProd K f g)
    (hs : s ⊆ rational K X) (ht : t ⊆ rational K Y)
    (ds : DetectZero s) (dt : DetectZero t) :
    DetectZero (f.point ⁻¹' s ∩ g.point ⁻¹' t) := by
  apply DetectZero.cover_open
  intro p
  obtain ⟨U,hp,-,hU⟩ := QCS.affine_basis (p := f.point p) Filter.univ_mem
  obtain ⟨V,hp',-,hV⟩ := QCS.affine_basis (p := g.point p) Filter.univ_mem
  have eU : U.incl.IsOver K := fun _ => rfl
  have eV : V.incl.IsOver K := fun _ => rfl
  refine ⟨f.pre U ⊓ g.pre V, ⟨hp,hp'⟩,?_⟩
  exact (e.restrict_both U V).affine_detect
    (fun _ h => eU.mem_rational.mp (hs h)) (fun _ h => eV.mem_rational.mp (ht h))
    (ds.restrict U) (dt.restrict V)

theorem detect_rational (e : IsProd K f g)
    (ds : DetectZero (rational K X)) (dt : DetectZero (rational K Y)) :
    DetectZero (rational K P) :=
  (e.detectZero (by rfl) (by rfl) ds dt).mono
    (fun _ h => e.left.mem_rational.mp h.1)

theorem irreducibleSpace [IrreducibleSpace (Point X)] [IrreducibleSpace (Point Y)]
    (e : IsProd K f g)
    (ds : DetectZero (rational K X)) (dt : DetectZero (rational K Y)) :
    IrreducibleSpace (Point P) :=
  e.irreducible_of_dense (e.detect_rational ds dt).dense ds.dense

end IsProd

namespace IsPi
variable {P : Space} [Over K P] {ι : Type} [Finite ι]
variable {Z : ι → Space} [∀ i, Over K (Z i)] [∀ i, QCS (Z i)]
variable {f : ∀ i, Hom P (Z i)}

private theorem detectAux (e : IsPi K f) {s : ∀ i, Set (Point (Z i))}
    (hs : ∀ i, s i ⊆ rational K (Z i)) (ds : ∀ i, DetectZero (s i)) :
    QCS P ∧ DetectZero {p | p ∈ rational K P ∧ ∀ i, (f i).point p ∈ s i} := by
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing P ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      exact ⟨e.empty.qcs_iff.mpr inferInstance,
        (DetectZero.of_terminal e.empty).mono (fun p hp => ⟨hp,fun i => isEmptyElim i⟩)⟩
    | inr h =>
      obtain ⟨i⟩ := h
      have e' := RelPi.isPi K (fun j : {j // j ≠ i} => Z j)
      obtain ⟨g,eg,hg⟩ := e.split i e'
      obtain ⟨hQ,d⟩ := ih _ ((card_tail_lt i).trans_eq hn)
        e' (fun j => hs j) (fun j => ds j) rfl
      refine ⟨eg.cart.qcs, (eg.detectZero (hs i) (fun _ h => h.1) (ds i) d).mono ?_⟩
      rintro p ⟨hp,hq,h⟩
      refine ⟨eg.right.mem_rational.mp hq,fun j => ?_⟩
      by_cases hj : j = i
      · subst j; exact hp
      · rw [← hg ⟨j,hj⟩]
        exact h ⟨j,hj⟩

theorem detectZero (e : IsPi K f) {s : ∀ i, Set (Point (Z i))}
    (hs : ∀ i, s i ⊆ rational K (Z i)) (ds : ∀ i, DetectZero (s i)) :
    DetectZero {p | p ∈ rational K P ∧ ∀ i, (f i).point p ∈ s i} :=
  (e.detectAux hs ds).2

theorem detect_rational (e : IsPi K f) (ds : ∀ i, DetectZero (rational K (Z i))) :
    DetectZero (rational K P) :=
  (e.detectZero (fun _ => by rfl) ds).mono (fun _ h => h.1)

theorem irreducibleSpace [∀ i, IrreducibleSpace (Point (Z i))]
    (e : IsPi K f) (ds : ∀ i, DetectZero (rational K (Z i))) :
    IrreducibleSpace (Point P) :=
  (e.property (fun T _ => QCS T ∧ DetectZero (rational K T) ∧ IrreducibleSpace (Point T))
    (fun h => ⟨h.qcs_iff.mpr inferInstance, .of_terminal h, irreducible_of_terminal h⟩)
    (fun h ⟨_,b,_⟩ ⟨_,b',_⟩ => ⟨h.cart.qcs, h.detect_rational b b', h.irreducibleSpace b b'⟩)
    (fun i => ⟨inferInstance, ds i, inferInstance⟩)).2.2

end IsPi
end field
end OAI.NumberTheory.BSD.AG
