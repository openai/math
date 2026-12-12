import OAI.CategoryTheory.DG.DGCat.Limits

/-!
Taking opposites is a symmetric monoidal functor on DG categories.
-/

/-! DG opposites as strong symmetric monoidal functor. -/

namespace OAI.CategoryTheory.DG

noncomputable section

section
namespace DGCat

open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat _root_.CategoryTheory MonoidalCategory

structure HomFiber (A : DG.DGCat) where
  src : A.Obj
  tgt : A.Obj
  complex : Cochain
  eq : A.homComplex src tgt = complex

variable {A B C D : DG.DGCat}

abbrev homFiber (A : DG.DGCat) (s t : A.Obj) : HomFiber A := ⟨s, t, _, rfl⟩

lemma HomFiber.ind {motive : HomFiber A → Prop} (h : ∀ s t, motive (homFiber A s t)) (x) :
    motive x := by
  obtain ⟨s, t, c, hx⟩ := x
  subst c
  exact h s t

structure MapsHomFiber (f : A ⟶ B) (x : HomFiber A) (y : HomFiber B) (φ : x.complex ⟶ y.complex) :
    Prop where
  map_src : f.obj x.src = y.src
  map_tgt : f.obj x.tgt = y.tgt
  map_hom : HEq (f.map x.src x.tgt) φ

lemma mapsHomFiber (f : A ⟶ B) (s t) :
    MapsHomFiber f (homFiber A s t) (homFiber B (f.obj s) (f.obj t)) (f.map s t) :=
  ⟨rfl, rfl, .refl _⟩

lemma MapsHomFiber.ind {f : A ⟶ B}
    {motive : (x : HomFiber A) → (y : HomFiber B) → (φ : x.complex ⟶ y.complex) →
        MapsHomFiber f x y φ → Prop}
    (h : ∀ s t, motive (homFiber A s t) (homFiber B (f.obj s) (f.obj t)) (f.map s t)
        (mapsHomFiber f s t))
    {x y φ} (r : MapsHomFiber f x y φ) : motive x y φ r := by
  induction x using HomFiber.ind with | _ s t =>
  induction y using HomFiber.ind with | _ u v =>
  have e : f.obj s = u := r.map_src
  have e' : f.obj t = v := r.map_tgt
  subst u; subst v
  have e : φ = f.map s t := eq_of_heq r.map_hom.symm
  subst φ
  exact h s t

lemma read_exists (f : A ⟶ B) (x : HomFiber A) : ∃ y φ, MapsHomFiber f x y φ := by
  induction x using HomFiber.ind with | _ s t =>
  exact ⟨_, _, mapsHomFiber f s t⟩

lemma MapsHomFiber.id (x : HomFiber A) : MapsHomFiber (𝟙 A) x x (𝟙 x.complex) := by
  induction x using HomFiber.ind with | _ s t =>
  exact mapsHomFiber (𝟙 A) s t

lemma MapsHomFiber.change {f : A ⟶ B} {x y φ ψ} (r : MapsHomFiber f x y φ) (e : φ = ψ) :
    MapsHomFiber f x y ψ := e ▸ r

lemma MapsHomFiber.comp {f : A ⟶ B} {g : B ⟶ C} {x y z φ ψ}
    (r : MapsHomFiber f x y φ) (r' : MapsHomFiber g y z ψ) : MapsHomFiber (f ≫ g) x z (φ ≫ ψ) := by
  induction x using HomFiber.ind with | _ s t =>
  induction y using HomFiber.ind with | _ u v =>
  have e : f.obj s = u := r.map_src
  have e' : f.obj t = v := r.map_tgt
  subst u; subst v
  have e : φ = f.map s t := eq_of_heq r.map_hom.symm
  subst φ
  induction z using HomFiber.ind with | _ p q =>
  have e : g.obj (f.obj s) = p := r'.map_src
  have e' : g.obj (f.obj t) = q := r'.map_tgt
  subst p; subst q
  have e : ψ = g.map _ _ := eq_of_heq r'.map_hom.symm
  subst ψ
  exact mapsHomFiber (f ≫ g) s t

lemma read_ext {f g : A ⟶ B}
    (h : ∀ x : HomFiber A, ∃ y φ, MapsHomFiber f x y φ ∧ MapsHomFiber g x y φ) : f = g := by
  have h₁ : f.obj = g.obj := funext fun s => by
    obtain ⟨_, _, r, r'⟩ := h (homFiber A s s)
    exact r.map_src.trans r'.map_src.symm
  have h₂ : ∀ s t, HEq (f.map s t) (g.map s t) := fun s t => by
    obtain ⟨_, _, r, r'⟩ := h (homFiber A s t)
    exact r.map_hom.trans r'.map_hom.symm
  cases f; cases g; cases h₁
  congr 1
  exact funext fun x => funext fun y => eq_of_heq (h₂ x y)

abbrev HomFiber.pair (x : HomFiber A) (y : HomFiber B) : HomFiber (A ⊗ B) :=
  ⟨(x.src, y.src), (x.tgt, y.tgt), x.complex ⊗ y.complex, congrArg₂ (· ⊗ ·) x.eq y.eq⟩

lemma HomFiber.paired (x : HomFiber (A ⊗ B)) : ∃ y z, x = HomFiber.pair y z := by
  induction x using HomFiber.ind with | _ s t =>
  exact ⟨homFiber A s.1 t.1, homFiber B s.2 t.2, rfl⟩

lemma MapsHomFiber.tensor {f : A ⟶ B} {g : C ⟶ D} {x y z w φ ψ}
    (r : MapsHomFiber f x y φ) (r' : MapsHomFiber g z w ψ) :
    MapsHomFiber (f ⊗ₘ g) (x.pair z) (y.pair w) (φ ⊗ₘ ψ) := by
  induction r using MapsHomFiber.ind with | _ s t =>
  induction r' using MapsHomFiber.ind with | _ u v =>
  exact mapsHomFiber (f ⊗ₘ g) (s, u) (t, v)

lemma MapsHomFiber.whisker_left (z : HomFiber C) {f : A ⟶ B} {x y φ} (r : MapsHomFiber f x y φ) :
    MapsHomFiber (C ◁ f) (z.pair x) (z.pair y) (z.complex ◁ φ) :=
  (MapsHomFiber.id z).tensor r

lemma MapsHomFiber.whisker_right {f : A ⟶ B} {x y φ} (r : MapsHomFiber f x y φ) (z : HomFiber C) :
    MapsHomFiber (f ▷ C) (x.pair z) (y.pair z) (φ ▷ z.complex) :=
  r.tensor (MapsHomFiber.id z)

abbrev oneHomFiber := homFiber (𝟙_ DG.DGCat) () ()

lemma HomFiber.is_one (x : HomFiber (𝟙_ DG.DGCat)) : x = oneHomFiber := by
  induction x using HomFiber.ind; rfl

lemma mapsHomFiber_left (x : HomFiber A) :
    MapsHomFiber (λ_ A).hom (oneHomFiber.pair x) x (λ_ x.complex).hom := by
  induction x using HomFiber.ind with | _ s t =>
  exact mapsHomFiber (λ_ A).hom ((), s) ((), t)

lemma mapsHomFiber_right (x : HomFiber A) :
    MapsHomFiber (ρ_ A).hom (x.pair oneHomFiber) x (ρ_ x.complex).hom := by
  induction x using HomFiber.ind with | _ s t =>
  exact mapsHomFiber (ρ_ A).hom (s, ()) (t, ())

lemma mapsHomFiber_braid (x : HomFiber A) (y : HomFiber B) :
    MapsHomFiber (β_ A B).hom (x.pair y) (y.pair x) (β_ x.complex y.complex).hom := by
  induction x using HomFiber.ind with | _ s t =>
  induction y using HomFiber.ind with | _ u v =>
  exact mapsHomFiber (β_ A B).hom (s, u) (t, v)

lemma mapsHomFiber_assoc (x : HomFiber A) (y : HomFiber B) (z : HomFiber C) :
    MapsHomFiber (α_ A B C).hom ((x.pair y).pair z) (x.pair (y.pair z))
      (α_ x.complex y.complex z.complex).hom := by
  induction x using HomFiber.ind with | _ s t =>
  induction y using HomFiber.ind with | _ u v =>
  induction z using HomFiber.ind with | _ p q =>
  exact mapsHomFiber (α_ A B C).hom ((s, u), p) ((t, v), q)

end DGCat
end

/-! DG opposite as a strong symmetric monoidal functor. -/

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat _root_.CategoryTheory MonoidalCategory
open _root_.OAI.CategoryTheory.DGCat

namespace DGCat

/-- Opposite dg category. -/
def opp : DG.DGCat ⥤ DG.DGCat where
  obj A := A.op
  map f := DGFunctor.op f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Double opposite naturally isomorphic to identity. -/
def oppSquare : 𝟭 DG.DGCat ≅ opp ⋙ opp where
  hom := { app A := @toDoubleOpposite A, naturality := by intros; rfl }
  inv := { app A := @fromDoubleOpposite A, naturality := by intros; rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

instance : opp.IsEquivalence :=
  inferInstanceAs ((CategoryTheory.Equivalence.mk opp opp oppSquare
        oppSquare.symm).functor.IsEquivalence)

open DGCat.TensorUnit

private lemma op_unit (x y) : TensorUnit.mul.braided.e x y = TensorUnit.mul.e x y := by
  rw [Pairing.braided_apply _ (mem_degree_zero y) (mem_degree_zero x), koszulSign_zero, one_smul]
  exact mul_comm (y : ℂ) (x : ℂ)

private def oppUnit : 𝟙_ DG.DGCat ≅ opp.obj (𝟙_ DG.DGCat) where
  hom := {
    obj := fun x => x
    map := fun _ _ => scalarComplex.id
    map_unit := fun _ => rfl
    map_comp := fun x y => (op_unit x y).symm
  }
  inv := {
    obj := fun x => x
    map := fun _ _ => scalarComplex.id
    map_unit := fun _ => rfl
    map_comp := op_unit
  }
  hom_inv_id := rfl
  inv_hom_id := rfl

private lemma op_tensor {A B C U V W : Cochain}
    (p : Pairing A B C) (q : Pairing U V W) (x y) :
    (Tensor.pair p q).braided.e x y = (Tensor.pair p.braided q.braided).e x y := by
  induction x using Tensor.ind with
  | ha => simp [*]
  | hp x x' i j hx hx' =>
    induction y using Tensor.ind with
    | ha => simp [*]
    | hp y y' k l hy hy' =>
      rw [Pairing.braided_apply _ ((product _ _).deg hy hy') ((product _ _).deg hx hx'),
          Tensor.pair_eq _ _ hy' hx, Tensor.pair_eq _ _ hx' hy,
          p.braided_apply hy hx, q.braided_apply hy' hx', map_smul, map_smul, LinearMap.smul_apply]
      simp only [koszulSign_add, add_koszulSign, smul_smul]
      congr 1
      rw [koszulSign_comm j k]
      calc
        _ = (koszulSign l i * koszulSign l i) * (koszulSign k j * (koszulSign l j * koszulSign k i)) := by ac_rfl
        _ = _ := by rw [koszulSign_sq,one_mul]; try ac_rfl

private def oppTensor (A B : DG.DGCat) : opp.obj A ⊗ opp.obj B ≅ opp.obj (A ⊗ B) where
  hom := {
    obj := fun x => x
    map := fun _ _ => (tensor _ _).id
    map_unit := fun _ => rfl
    map_comp := fun x y => (op_tensor _ _ x y).symm
  }
  inv := {
    obj := fun x => x
    map := fun _ _ => (tensor _ _).id
    map_unit := fun _ => rfl
    map_comp := op_tensor _ _
  }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {A B : DG.DGCat}

abbrev HomFiber.rev (x : HomFiber A) : HomFiber (opp.obj A) :=
  ⟨x.tgt, x.src, x.complex, x.eq⟩

lemma HomFiber.reversed (x : HomFiber (opp.obj A)) : ∃ y, x = HomFiber.rev y := by
  induction x using HomFiber.ind with | _ s t =>
  exact ⟨homFiber A t s, rfl⟩

lemma MapsHomFiber.opp {f : A ⟶ B} {x y φ} (r : MapsHomFiber f x y φ) :
    MapsHomFiber (opp.map f) x.rev y.rev φ := by
  induction r using MapsHomFiber.ind with | _ s t =>
  exact mapsHomFiber (DGCat.opp.map f) t s

private lemma mapsHomFiber_opUnit :
    MapsHomFiber oppUnit.hom oneHomFiber oneHomFiber.rev (𝟙 oneHomFiber.complex) :=
  mapsHomFiber oppUnit.hom () ()

private lemma mapsHomFiber_opTensor (x : HomFiber A) (y : HomFiber B) :
    MapsHomFiber (oppTensor A B).hom (x.rev.pair y.rev) (x.pair y).rev
      (𝟙 (x.complex ⊗ y.complex)) := by
  induction x using HomFiber.ind with | _ s t =>
  induction y using HomFiber.ind with | _ u v =>
  exact mapsHomFiber (oppTensor A B).hom (t, v) (s, u)

private lemma mapsHomFiber_opUnit_r (x : HomFiber A) :
    MapsHomFiber (oppUnit.hom ▷ A) (oneHomFiber.pair x) (oneHomFiber.rev.pair x)
      (𝟙 (oneHomFiber.complex ⊗ x.complex)) :=
  (mapsHomFiber_opUnit.whisker_right x).change (id_whiskerRight _ _)

private lemma mapsHomFiber_opUnit_l (x : HomFiber A) :
    MapsHomFiber (A ◁ oppUnit.hom) (x.pair oneHomFiber) (x.pair oneHomFiber.rev)
      (𝟙 (x.complex ⊗ oneHomFiber.complex)) :=
  (mapsHomFiber_opUnit.whisker_left x).change (whiskerLeft_id _ _)

private def oppCore : opp.CoreMonoidal where
  εIso := oppUnit
  μIso := oppTensor
  μIso_hom_natural_left _ _ := rfl
  μIso_hom_natural_right _ _ := rfl
  associativity X Y Z := by
    apply read_ext
    intro w
    obtain ⟨xy', z', rfl⟩ := w.paired
    obtain ⟨x', y', rfl⟩ := xy'.paired
    obtain ⟨x, rfl⟩ := x'.reversed
    obtain ⟨y, rfl⟩ := y'.reversed
    obtain ⟨z, rfl⟩ := z'.reversed
    have L := ((mapsHomFiber_opTensor x y).whisker_right z.rev).change (id_whiskerRight _ _)
    have R := ((mapsHomFiber_opTensor y z).whisker_left x.rev).change (whiskerLeft_id _ _)
    exact ⟨_, _, L.comp ((mapsHomFiber_opTensor _ _).comp (mapsHomFiber_assoc x y z).opp),
      (mapsHomFiber_assoc x.rev y.rev z.rev).comp (R.comp (mapsHomFiber_opTensor _ _))⟩
  left_unitality X := by
    apply read_ext
    intro w
    obtain ⟨e, x', rfl⟩ := w.paired
    obtain ⟨x, rfl⟩ := x'.reversed
    rw [e.is_one]
    exact ⟨_, _, mapsHomFiber_left x.rev,
      (mapsHomFiber_opUnit_r x.rev).comp ((mapsHomFiber_opTensor _ _).comp (mapsHomFiber_left x).opp)⟩
  right_unitality X := by
    apply read_ext
    intro w
    obtain ⟨x', e, rfl⟩ := w.paired
    obtain ⟨x, rfl⟩ := x'.reversed
    rw [e.is_one]
    exact ⟨_, _, mapsHomFiber_right x.rev,
      (mapsHomFiber_opUnit_l x.rev).comp ((mapsHomFiber_opTensor _ _).comp (mapsHomFiber_right x).opp)⟩

instance : opp.Monoidal := oppCore.toMonoidal

instance : opp.Braided where
  braided := by intros; rfl

lemma mapsHomFiber_oppSquare (x : HomFiber A) :
    MapsHomFiber (oppSquare.hom.app A) x x.rev.rev (𝟙 x.complex) := by
  induction x using HomFiber.ind with | _ s t =>
  exact mapsHomFiber (oppSquare.hom.app A) s t

instance : oppSquare.hom.IsMonoidal where
  unit := rfl
  tensor X Y := by
    apply read_ext
    intro w
    obtain ⟨x, y, rfl⟩ := w.paired
    refine ⟨_, _, (MapsHomFiber.id _).comp (mapsHomFiber_oppSquare _), ?_⟩
    have h := ((mapsHomFiber_oppSquare x).tensor (mapsHomFiber_oppSquare y)).change
      (id_tensorHom_id x.complex y.complex)
    exact h.comp ((mapsHomFiber_opTensor x.rev y.rev).comp (mapsHomFiber_opTensor x y).opp)

end DGCat

end

end

end OAI.CategoryTheory.DG
