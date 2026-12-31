module

public import OAI.NumberTheory.Langlands.AG.GD.Trim
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-!
# Equations to vanish identically on affine product fibres
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space
open scoped TensorProduct

variable {k : Type} [Field k] {X : Space k}
variable {A B R : CommAlgCat.{0} k}

private abbrev T (A R : CommAlgCat.{0} k) := CommAlgCat.of k (A ⊗[k] R)

private def up (R : CommAlgCat.{0} k) (f : A ⟶ B) : T A R ⟶ T B R :=
  CommAlgCat.ofHom (Algebra.TensorProduct.map f.hom (.id ..))

private lemma coeff_up (f : A ⟶ B) {ι : Type} (b : Module.Basis ι k R)
    (x : A ⊗[k] R) (i : ι) :
    (b.baseChange B).repr (Algebra.TensorProduct.map f.hom (AlgHom.id k R) x) i =
      f.hom ((b.baseChange A).repr x i) := by
  induction x with
  | add x y h h' => rw [map_add, map_add, Finsupp.add_apply, h, h',
                        map_add, Finsupp.add_apply, map_add]
  | tmul => rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
                 Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul, map_smul]


private lemma coefficients {I : Ideal (T A R)} (h : I.FG) :
    ∃ J : Ideal A, J.FG ∧ ∀ {B} (f : A ⟶ B),
      J.map f.hom = ⊥ ↔ I.map (up R f).hom = ⊥ := by
  obtain ⟨s, hs, e⟩ := Submodule.fg_def.mp h
  change Ideal.span s = I at e
  let b := Module.Free.chooseBasis k R
  let t := ⋃ x ∈ s, Set.range ((b.baseChange A).repr x)
  refine ⟨Ideal.span t, Submodule.fg_def.mpr ⟨t, hs.biUnion (fun _ _ => Finsupp.finite_range _),
    rfl⟩, ?_⟩
  intro B f
  rw [ideal_map_bot_iff, ideal_map_bot_iff, ← e, Ideal.span_le, Ideal.span_le]
  constructor
  · intro hz x hx
    change Algebra.TensorProduct.map f.hom (AlgHom.id k R) x = 0
    apply (b.baseChange B).repr.injective
    ext i
    rw [coeff_up, map_zero]
    exact hz (Set.mem_biUnion hx (Set.mem_range_self i))
  · intro hz y hy
    obtain ⟨x, hx, i, rfl⟩ := Set.mem_iUnion₂.mp hy
    change f.hom _ = 0
    have : Algebra.TensorProduct.map f.hom (AlgHom.id k R) x = 0 := hz hx
    rw [← coeff_up, this, map_zero, Finsupp.coe_zero, Pi.zero_apply]


private def left (A R : CommAlgCat.{0} k) : A ⟶ T A R :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

private def right (A R : CommAlgCat.{0} k) : R ⟶ T A R :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeRight

private lemma square (R : CommAlgCat.{0} k) (f : A ⟶ B) :
    left A R ≫ up R f = f ≫ left B R ∧ right A R ≫ up R f = right B R := by
  constructor
  · ext a
    change Algebra.TensorProduct.map f.hom (AlgHom.id k R) (a ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  · ext r
    change Algebra.TensorProduct.map f.hom (AlgHom.id k R) (1 ⊗ₜ r) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl

private lemma cocart (f : A ⟶ B) (r : R ⟶ B) :
    ∃ g, left A R ≫ g = f ∧ right A R ≫ g = r := by
  refine ⟨CommAlgCat.ofHom (Algebra.TensorProduct.lift f.hom r.hom
    (fun _ _ => Commute.all ..)), ?_, ?_⟩
  all_goals
    ext a
    simp [left, right]


variable (I : QIdeal (X ×ₛ Spec R))

private def fiberIdeal (x : X A) : Ideal (T A R) :=
  I.val (X.map (left _ _) x, right _ _)

private lemma fiberIdeal_map (f : A ⟶ B) (x : X A) :
    fiberIdeal I (X.map f x) = (fiberIdeal I x).map (up R f).hom := by
  unfold fiberIdeal
  erw [← I.naturality]
  congr 1
  apply Prod.ext
  · exact show X.map _ _ = X.map _ _ by rw [← X.map_comp, ← X.map_comp, (square R f).1]
  · exact (square R f).2.symm

private lemma ideal_ext_aux {I J : Ideal A}
    (h : ∀ {B} (f : A ⟶ B), J.map f.hom = ⊥ → I.map f.hom = ⊥) : I ≤ J := by
  obtain ⟨B, f, -, rfl⟩ := exists_quotient J
  simpa [ideal_map_bot_iff] using h f

private lemma ideal_ext {I J : Ideal A}
    (h : ∀ {B} (f : A ⟶ B), I.map f.hom = ⊥ ↔ J.map f.hom = ⊥) : I = J :=
  (ideal_ext_aux fun f => (h f).mpr).antisymm (ideal_ext_aux fun f => (h f).mp)


/-- Fibrewise vanishing along an affine product is again cut out by a finite
type ideal (over the field). -/
public lemma QIdeal.fiber_fg (hi : I.FG) :
    ∃ J : QIdeal X, J.FG ∧ ∀ {A} (x : X A),
      J.val x = ⊥ ↔ ∀ {B} (f : A ⟶ B) (r : R ⟶ B), I.val (X.map f x, r) = ⊥ := by
  have ex {A} (x : X A) := coefficients (show (fiberIdeal I x).FG from hi _)
  choose J fg spec using @ex
  have rule {A B} (x : X A) (f : A ⟶ B) :
      (J x).map f.hom = ⊥ ↔ fiberIdeal I (X.map f x) = ⊥ := by rw [spec, fiberIdeal_map]
  refine ⟨⟨J, ?_⟩, fun _ x => fg x, ?_⟩
  · exact fun f x => ideal_ext fun g => by
      have e : ((J x).map f.hom).map g.hom = (J x).map (f ≫ g).hom := Ideal.map_map _ _
      rw [e, rule, rule, X.map_comp]
  · intro A x
    change J x = ⊥ ↔ _
    have e : J x = ⊥ ↔ fiberIdeal I x = ⊥ := by simpa using rule x (𝟙 _)
    rw [e]
    refine ⟨?_, fun h => h _ _⟩
    intro h B f r
    obtain ⟨g, rfl, rfl⟩ := cocart f r
    rw [X.map_comp]
    exact show I.val ((X ×ₛ Spec R).map g (_, _)) = ⊥ from
      (I.naturality ..).trans (show (fiberIdeal I x).map g.hom = ⊥ by rw [h, Ideal.map_bot])

end OAI.NumberTheory.Langlands.AG
