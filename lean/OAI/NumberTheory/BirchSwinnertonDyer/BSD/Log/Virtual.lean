module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Virtual and presented categories

For the bounds on matrices defined by a Plot and support,
`Plot.Trivialization.forget` is the canonical comparison functor from the
strictly presented category (controlled idempotents) to the virtually presented
category (`VP`); it is an additive equivalence.

To realize virtual data by actual matrix families one can use any
quasi-inverse, and track it by postcomposing with `forget`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
open CategoryTheory

variable {I : Type} {R : Type*} [Ring R]

namespace Plot
variable (L : Plot R) (b : Budget I) (S : I → Subring R)

/-- Bounds on matrices from budget, support and tameness. -/
@[instance_reducible]
def bounds : Bounds (fun _ : I => R) where
  Size := b.Fits
  size_zero := Budget.Fits.const b 0
  size_one := Budget.Fits.const b 1
  size_add := Budget.Fits.add
  Good a := L.Good b a ∧ ∀ i u v, a i u v ∈ S i
  size_of_good h := ⟨h.1.row, h.1.col⟩
  good_bit hm hn h := ⟨.bit hm hn h, fun i u v => by
    rcases h i u v with e|e <;> rw [e]
    · exact (S i).zero_mem
    · exact (S i).one_mem⟩
  good_sub h k := ⟨h.1.sub k.1, fun i u v => (S i).sub_mem (h.2 i u v) (k.2 i u v)⟩
  good_mul h k := ⟨h.1.mul k.1, fun i u v =>
    (S i).sum_mem fun w _ => (S i).mul_mem (h.2 i u w) (k.2 i w v)⟩

/-- Associated exact control. -/
abbrev ctrl := (L.bounds b S).strict

/-- Criterion for a control to give a concrete version of VP: its
allowable matrices are exactly those satisfying the VP bounds. -/
structure Trivialization (C : Control (fun _ : I => R)) [C.Exact] : Prop where
  iff : ∀ {m n} {a : CMat R m n}, C.Good a ↔ (L.bounds b S).Good a

lemma trivialization : L.Trivialization b S (L.ctrl b S) := ⟨Iff.rfl⟩

namespace Trivialization
variable {L b S} {C : Control (fun _ : I => R)} [C.Exact]
  (h : L.Trivialization b S C)

include h in
@[instance_reducible]
def forgetObj (X : Proj C) : VP L b S :=
  .concrete (fun i => (Proj.eval C i).obj X)
    (h.iff.mp X.good).2 (h.iff.mp X.good).1

lemma isConcrete (X : Proj C) : (h.forgetObj X).IsConcrete := rfl

@[instance_reducible]
def forget : Proj C ⥤ VP L b S where
  obj := h.forgetObj
  map {X Y} f := ⟨fun i => (Proj.eval C i).map f,
    (h.iff.mp f.good).2,
    (VP.good_iff_concrete (h.isConcrete X) (h.isConcrete Y) _).mpr (h.iff.mp f.good).1⟩
  map_id _ := VP.Hom.ext fun i => (Proj.eval C i).map_id _
  map_comp _ _ := VP.Hom.ext fun i => (Proj.eval C i).map_comp _ _

instance : h.forget.Additive where
  map_add := VP.Hom.ext fun i => (Proj.eval C i).map_add

variable {X Y : Proj C}

@[simp] lemma forget_raw (f : X ⟶ Y) (i : I) :
    (h.forget.map f).raw i = (Proj.eval C i).map f := rfl

instance : h.forget.Faithful where
  map_injective {_ _ _ _} e :=
    Proj.Hom.ext <| MF.ext fun i => congrArg (fun f => (VP.Hom.raw f i).matrix) e

instance : h.forget.Full where
  map_surjective {X Y} f := by
    let rep : Proj.Rep X Y :=
      { mat := VP.matrices f.raw
        good := h.iff.mpr ⟨(VP.good_iff_concrete (h.isConcrete X) (h.isConcrete Y) _).mp f.good, f.over⟩
        right := .of_eq Y.size X.size (MF.ext fun i => (f.raw i).right_matrix)
        left := .of_eq Y.size X.size (MF.ext fun i => (f.raw i).left_matrix) }
    refine ⟨rep.arrow, VP.Hom.ext fun i => Proj.Hom.ext_matrix ?_⟩
    exact congrArg (fun a => a i) rep.mat_arrow

end Trivialization
end Plot

/-! ## Realizing a licensed presentation -/

namespace Presentation
variable {X : Raw R} (p : Presentation X)

/-- Idempotent in the presentation. -/
def matrix : Matrix p.n p.n R := p.encode p (𝟙 X)

lemma matrix_idem : p.matrix * p.matrix = p.matrix := by
  rw [matrix, ← encode_comp, Category.id_comp]

lemma matrix_eq : p.matrix = p.i.matrix * p.p.matrix := by
  simp [matrix, encode]

/-- Presentation as concrete idempotent object. -/
@[instance_reducible]
def change : Raw R := Raw.mk p.n p.matrix p.matrix_idem

def iso : X ≅ p.change where
  hom := Raw.hom p.i.matrix p.i.right_matrix (by
    change p.matrix * p.i.matrix = _
    rw [matrix_eq, Matrix.mul_assoc, ← Proj.Hom.matrix_comp, p.ip, Proj.Hom.matrix_id]
    exact p.i.right_matrix)
  inv := Raw.hom p.p.matrix (by
    change p.p.matrix * p.matrix = _
    rw [matrix_eq, ← Matrix.mul_assoc, ← Proj.Hom.matrix_comp, p.ip, Proj.Hom.matrix_id]
    exact p.p.left_matrix) p.p.left_matrix
  hom_inv_id :=
    Proj.Hom.ext_matrix (congrArg Proj.Hom.matrix p.ip)
  inv_hom_id :=
    Proj.Hom.ext_matrix p.matrix_eq.symm

lemma encode_iso_hom :
    p.encode (.taut _) p.iso.hom = p.matrix := by
  change (p.matrix * p.i.matrix) * p.p.matrix = _
  rw [Matrix.mul_assoc, ← p.matrix_eq, p.matrix_idem]

lemma encode_iso_inv :
    (taut _).encode p p.iso.inv = p.matrix := by
  change (p.i.matrix * p.p.matrix) * p.matrix = _
  rw [← p.matrix_eq, p.matrix_idem]

end Presentation

namespace Plot.Trivialization
variable {L : Plot R} {b : Budget I} {S : I → Subring R}
  {C : Control (fun _ : I => R)} [C.Exact]
  (h : L.Trivialization b S C)
  {X : VP L b S}
  {p : ∀ i, Presentation (X.raw i)}

include h in
theorem presenting_good (hp : X.Licensed p) :
    C.Good (VP.pmatrix fun i => (p i).change) := by
  refine h.iff.mpr ⟨X.compare hp hp, fun i => ?_⟩
  change ∀ u v, (p i).matrix u v ∈ S i
  rw [Presentation.matrix_eq]
  exact (X.supported hp i).2.comp (X.supported hp i).1

include h in
/-- Lift of a VP object using a licensed presentation. -/
@[instance_reducible]
def presentObj (hp : X.Licensed p) : Proj C where
  n i := (p i).n
  e i := (p i).matrix
  good := h.presenting_good hp
  idem := by
    obtain ⟨s,_⟩ := C.size_of_good (h.presenting_good hp)
    exact Control.Rel.of_eq s s (MF.ext fun i => (p i).matrix_idem)

/-- Its comparison isomorphism in VP. -/
def presentIso (hp : X.Licensed p) : X ≅ h.forget.obj (h.presentObj hp) where
  hom := ⟨fun i => (p i).iso.hom, fun i => (X.supported hp i).1,
    VP.Good.test hp (h.isConcrete _) <|
      (X.compare hp hp).congr fun i => (p i).encode_iso_hom.symm⟩
  inv := ⟨fun i => (p i).iso.inv, fun i => (X.supported hp i).2,
    VP.Good.test (h.isConcrete _) hp <|
      (X.compare hp hp).congr fun i => (p i).encode_iso_inv.symm⟩
  hom_inv_id := VP.Hom.ext fun i => (p i).iso.hom_inv_id
  inv_hom_id := VP.Hom.ext fun i => (p i).iso.inv_hom_id

instance : h.forget.EssSurj where
  mem_essImage Y := by
    obtain ⟨p,hp⟩ := Y.has
    exact ⟨h.presentObj hp, ⟨(h.presentIso hp).symm⟩⟩

instance : h.forget.IsEquivalence where

/-- Equivalence VP ≅ strict control category. -/
abbrev equiv : VP L b S ≌ Proj C := h.forget.asEquivalence.symm

/-- Presentation functor choosing arbitrary representatives.
Use `equiv.unitIso` for coherence. -/
@[instance_reducible] def realize : VP L b S ⥤ Proj C := h.equiv.functor

instance : h.realize.Additive :=
  letI : h.forget.asEquivalence.functor.Additive :=
    inferInstanceAs h.forget.Additive
  Equivalence.inverse_additive h.forget.asEquivalence

end Plot.Trivialization

namespace VP
open CategoryTheory.Idempotents CategoryTheory.Limits
variable {L : Plot R} {b : Budget I} {S : I → Subring R}

instance : HasFiniteBiproducts (VP L b S) :=
  letI : HasFiniteProducts (VP L b S) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence
      (L.trivialization b S).equiv.functor⟩
  HasFiniteBiproducts.of_hasFiniteProducts

instance : IsIdempotentComplete (VP L b S) :=
  (isIdempotentComplete_iff_of_equivalence (L.trivialization b S).equiv).mpr inferInstance

end VP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
