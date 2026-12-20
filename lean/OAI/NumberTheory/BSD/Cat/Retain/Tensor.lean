module

public import OAI.NumberTheory.BSD.Cat.Retain
public import OAI.NumberTheory.BSD.Cat.FiberTensor
public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Tensor category of retained intervals

Assume a tensor seed, monoidal model into a stage with exact tensor, and
choice of retained cuts closed under right cylinders. We construct a tensor
structure on the category of intervals of retained cuts.

We check the crucial condition on morphisms by spanning witnesses: a map has
retained graph iff it has a span (`Rep.Span`) from the seed data; two spans
can be tensored literally. Thus we can lift the given tensor structure on the
ambient stage, using its exactness/coherence as is.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Stage Stage.Obj

section

-- Two grid identities; we give short arguments to keep the construction
-- independent of the rest of the grid API.

variable {G : Stage} [G.Tensor] [G.TensorFlat]
variable {X Y X' Y' : G.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y')

private theorem tens_range_eq :
    (f ⊗ₕ g).range = Y'.tensRight.cut f.range ⊓ X'.tensLeft.cut g.range := by
  have e : f ⊗ₕ g = f.range.incl ⊗ₕ Y'.id ∘ₒ f.range.sub.id ⊗ₕ g ∘ₒ f.toRange ⊗ₕ Y.id := by
    rw [← Hom.tens_comp, ← Hom.tens_comp]; rfl
  rw [e, Hom.range_comp, Hom.range_comp,
      Hom.range_eq_top.mpr (Hom.tens_id_surjective f.toRange_surjective _), Hom.map_top]
  let i := f.range.incl ⊗ₕ Y'.id
  change i.map _ = i.range ⊓ _
  rw [← Hom.map_comap]
  congr 1
  change (f.range.sub.tensLeft.map g).range = _
  let p := g.range.proj
  have ep : g.range = p.ker := g.range.ker_proj.symm
  rw [← AddFun.cut_range, ep, AddFun.cut_ker, AddFun.cut_ker, ← Hom.ker_comp]
  have sq : X'.tensLeft.map p ∘ₒ i =
      f.range.incl ⊗ₕ g.range.quot.id ∘ₒ f.range.sub.tensLeft.map p := by
    change X'.id ⊗ₕ p ∘ₒ f.range.incl ⊗ₕ Y'.id =
      f.range.incl ⊗ₕ g.range.quot.id ∘ₒ f.range.sub.id ⊗ₕ p
    rw [← Hom.tens_comp, ← Hom.tens_comp]; rfl
  rw [sq, Hom.ker_comp, Hom.ker_eq_bot.mpr
    (Hom.tens_id_injective f.range.incl_injective g.range.quot.flat), Hom.comap_bot]

private theorem tens_ker_eq (hf : Function.Surjective f) :
    (f ⊗ₕ g).ker =
      (f.ker.incl ⊗ₕ Y.id).range ⊔ (X.id ⊗ₕ g.ker.incl).range := by
  let h := f ⊗ₕ Y.id
  have m : h.map (X.id ⊗ₕ g.ker.incl).range = (X'.id ⊗ₕ g).ker := by
    have sq : h ∘ₒ X.id ⊗ₕ g.ker.incl =
        X'.id ⊗ₕ g.ker.incl ∘ₒ f ⊗ₕ g.ker.sub.id := by
      unfold h; rw [← Hom.tens_comp, ← Hom.tens_comp]; rfl
    rw [← Hom.range_comp, sq, Hom.range_comp,
      Hom.range_eq_top.mpr (Hom.tens_id_surjective hf _), Hom.map_top]
    exact X'.tensLeft.cut_ker g
  have e : f ⊗ₕ g = X'.id ⊗ₕ g ∘ₒ h := by
    unfold h; rw [← Hom.tens_comp]; rfl
  have k : (f.ker.incl ⊗ₕ Y.id).range = h.ker := Y.tensRight.cut_ker f
  rw [e, Hom.ker_comp, ← m, Hom.comap_map, k]

end

namespace AddSeed.Model.Retain

@[expose] public section

variable {S : AddSeed} {G : Stage} {M : S.Model G}
variable [S.Tensor] [G.Tensor] [M.Monoidal]

/-- Closure of retained cuts under cylinders. -/
class Tensor (R : M.Retain) : Prop where
  right (R) (b : S.Obj) {a U} : R.ok a U → R.ok (a ⊗ₚ b) (M.rightCut b U)

export Tensor (right)

variable (R : M.Retain) [R.Tensor]
variable {a b c : S.Obj}

theorem left (a : S.Obj) {V} (h : R.ok b V) : R.ok (a ⊗ₚ b) (M.leftCut a V) := by
  have rt := R.map (S.braid b a).hom (Tensor.right R a h)
  suffices e : (M.map (S.braid b a).hom).map (M.rightCut a V) = M.leftCut a V by
    exact e ▸ rt
  have e : M.map (S.braid b a).hom ∘ₒ (M.tensIso b a).symm.hom =
      (M.tensIso a b).symm.hom ∘ₒ ((M.obj b).braid (M.obj a)).hom := by
    have sq : (M.tensIso a b).hom ∘ₒ M.map (S.braid b a).hom =
        ((M.obj b).braid (M.obj a)).hom ∘ₒ (M.tensIso b a).hom :=
      Monoidal.braid b a
    apply (Hom.cancel_left (M.tensIso a b).bijective.1).mp
    rw [← Hom.assoc, sq, Hom.assoc, Iso.hom_symm_comp,
        ← Hom.assoc (M.tensIso a b).hom, Iso.hom_symm_comp]
    rfl
  rw [rightCut, ← Hom.comp_map, e, Hom.comp_map, leftCut]
  congr 1
  change Hom.map _ (V.incl ⊗ₕ (M.obj a).id).range = ((M.obj a).id ⊗ₕ V.incl).range
  rw [← Hom.range_comp, Obj.braid_nat, Hom.range_comp, Iso.range_hom, Hom.map_top]

variable [G.TensorFlat]
variable {X Y Z : G.Obj}

theorem ok_tens_range (f : X ⟶ₒ M.obj a) (g : Y ⟶ₒ M.obj b)
    (hf : R.ok a f.range) (hg : R.ok b g.range) :
    R.ok (a ⊗ₚ b) ((M.tensIso a b).symm.hom ∘ₒ f ⊗ₕ g).range := by
  rw [Hom.range_comp, tens_range_eq,
      ← Hom.comap_map_of_injective (M.tensIso a b).symm.bijective.1
        ((M.obj a).tensLeft.cut g.range), Hom.map_inf_comap]
  exact R.inf (Tensor.right R b hf) (R.left a hg)

namespace Rep

variable {R}
variable (x : R.Rep a X) (y : R.Rep b Y) (z : R.Rep c Z)

@[implicit_reducible] def tens : R.Rep (a ⊗ₚ b) (X ⊗ₒ Y) where
  C := x.C ⊗ₒ y.C
  i := (M.tensIso a b).symm.hom ∘ₒ x.i ⊗ₕ y.i
  p := x.p ⊗ₕ y.p
  inj := by exact (M.tensIso a b).symm.injective.comp (Stage.Obj.Hom.tens_injective x.inj y.inj)
  surj := by exact Hom.tens_surjective x.surj y.surj
  ok_dom := R.ok_tens_range x.i y.i x.ok_dom y.ok_dom
  ok_null := by
    rw [tens_ker_eq x.p y.p x.surj, Hom.map_sup]
    apply R.sup
    · rw [← Hom.range_comp, Hom.assoc, ← Hom.tens_comp, Hom.comp_id]
      refine R.ok_tens_range _ _ ?_ y.ok_dom
      rw [Hom.range_comp, Cut.range_incl]
      exact x.ok_null
    · rw [← Hom.range_comp, Hom.assoc, ← Hom.tens_comp, Hom.comp_id]
      refine R.ok_tens_range _ _ x.ok_dom ?_
      rw [Hom.range_comp, Cut.range_incl]
      exact y.ok_null

theorem tens_i :
    (M.tensIso a b).hom ∘ₒ (x.tens y).i = x.i ⊗ₕ y.i := by
  change _ ∘ₒ (M.tensIso a b).symm.hom ∘ₒ _ = _
  rw [← Hom.assoc, Iso.hom_symm_comp]
  rfl

theorem tens_leg {D E : G.Obj} {d e : S.Obj}
    (α : d ⟶ₚ a) (β : e ⟶ₚ b) (i : D ⟶ₒ M.obj d) (j : E ⟶ₒ M.obj e)
    (f : D ⟶ₒ x.C) (g : E ⟶ₒ y.C)
    (h : x.i ∘ₒ f = M.map α ∘ₒ i)
    (k : y.i ∘ₒ g = M.map β ∘ₒ j) :
    (x.tens y).i ∘ₒ f ⊗ₕ g =
      M.map (α ⊗ₘₚ β) ∘ₒ (M.tensIso d e).symm.hom ∘ₒ i ⊗ₕ j := by
  apply (Hom.cancel_left (M.tensIso a b).bijective.1).mp
  rw [← Hom.assoc, x.tens_i,
      ← Hom.assoc (M.tensIso a b).hom, M.tensIso_nat, Hom.assoc,
      ← Hom.assoc (M.tensIso d e).hom, Iso.hom_symm_comp, Hom.id_comp,
      ← Hom.tens_comp, h, k, Hom.tens_comp]

variable {a' b' : S.Obj} {X' Y' : G.Obj}

theorem Wire.tens {x : R.Rep a X} {x' : R.Rep a' X'}
    {y : R.Rep b Y} {y' : R.Rep b' Y'}
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (hf : x.Wire x' f) (hg : y.Wire y' g) :
    (x.tens y).Wire (x'.tens y') (f ⊗ₕ g) := by
  obtain ⟨u⟩ := hf.span
  obtain ⟨v⟩ := hg.span
  refine Span.wire {
    d := u.d ⊗ₚ v.d
    D := u.D ⊗ₒ v.D
    j := (M.tensIso u.d v.d).symm.hom ∘ₒ u.j ⊗ₕ v.j
    α := u.α ⊗ₘₚ v.α
    β := u.β ⊗ₘₚ v.β
    s := u.s ⊗ₕ v.s
    t := u.t ⊗ₕ v.t
    ok := R.ok_tens_range _ _ u.ok v.ok
    surj := Hom.tens_surjective u.surj v.surj
    left := x.tens_leg y _ _ _ _ _ _ u.left v.left
    right := x'.tens_leg y' _ _ _ _ _ _ u.right v.right
    comm := ?_ }
  change f ⊗ₕ g ∘ₒ x.p ⊗ₕ y.p ∘ₒ _ = x'.p ⊗ₕ y'.p ∘ₒ _
  rw [← Hom.tens_comp (f' := x.p), ← Hom.tens_comp, u.comm, v.comm, Hom.tens_comp]

theorem wire_braid : (x.tens y).Wire (y.tens x) (X.braid Y).hom := by
  refine Wire.of_map _ _ _ (S.braid a b).hom (x.C.braid y.C).hom ?_ ?_
  · have sq : (M.tensIso b a).hom ∘ₒ M.map (S.braid a b).hom =
        ((M.obj a).braid (M.obj b)).hom ∘ₒ (M.tensIso a b).hom := Monoidal.braid a b
    apply (Hom.cancel_left (M.tensIso b a).bijective.1).mp
    rw [← Hom.assoc, tens_i,
        ← Hom.assoc (M.tensIso b a).hom, sq, Hom.assoc, tens_i, Obj.braid_nat]
  · exact Obj.braid_nat x.p y.p

theorem wire_assoc :
    ((x.tens y).tens z).Wire (x.tens (y.tens z)) (X.assoc Y Z).hom := by
  let A := M.obj a
  let B := M.obj b
  let C := M.obj c
  let r := A.id ⊗ₕ (M.tensIso b c).hom ∘ₒ (M.tensIso a (b ⊗ₚ c)).hom
  let l := (M.tensIso a b).hom ⊗ₕ C.id ∘ₒ (M.tensIso (a ⊗ₚ b) c).hom
  have sq : r ∘ₒ M.map (S.associator a b c).hom = (A.assoc B C).hom ∘ₒ l :=
    Monoidal.assoc a b c
  have inj : Function.Injective r :=
    (Hom.tens_injective Function.injective_id (M.tensIso b c).injective).comp
      (M.tensIso a _).injective
  have er : r ∘ₒ (x.tens (y.tens z)).i = x.i ⊗ₕ y.i ⊗ₕ z.i := by
    unfold r
    rw [Hom.assoc, tens_i, ← Hom.tens_comp, tens_i]
    rfl
  have el : l ∘ₒ ((x.tens y).tens z).i = (x.i ⊗ₕ y.i) ⊗ₕ z.i := by
    unfold l
    rw [Hom.assoc, tens_i, ← Hom.tens_comp, tens_i]
    rfl
  refine Wire.of_map _ _ _ (S.associator a b c).hom (x.C.assoc y.C z.C).hom ?_ ?_
  · apply (Hom.cancel_left inj).mp
    rw [← Hom.assoc, er, ← Hom.assoc r, sq, Hom.assoc, el]
    exact (Obj.assoc_nat x.i y.i z.i).symm
  · exact Obj.assoc_nat x.p y.p z.p

variable (R)

omit [G.TensorFlat] [R.Tensor] in
def one : R.Rep S.unit G.unit := (R.seed S.unit).trans M.unitIso

omit [G.TensorFlat] [R.Tensor] in
theorem wire_unitIso : (R.seed S.unit).Wire (one R) M.unitIso.hom :=
  (R.seed S.unit).wire_trans _

variable {R}

set_option backward.isDefEq.respectTransparency false in
theorem wire_unitLeft : ((one R).tens x).Wire x X.unitLeft.hom := by
  refine Wire.of_map _ _ _ (S.unitLeft a).hom
    (x.C.unitLeft.hom ∘ₒ M.unitIso.hom ⊗ₕ x.C.id) ?_ ?_
  · have eu : M.map (S.unitLeft a).hom = (M.obj a).unitLeft.hom ∘ₒ
        M.unitIso.hom ⊗ₕ (M.obj a).id ∘ₒ (M.tensIso S.unit a).hom := Monoidal.unitLeft a
    rw [eu, ← Hom.assoc, ← Obj.unitLeft_nat, Hom.assoc, ← Hom.tens_comp]
    rw [Hom.assoc, Hom.assoc, tens_i, ← Hom.tens_comp]
    rfl
  · rw [← Hom.assoc x.p, ← Obj.unitLeft_nat, Hom.assoc, ← Hom.tens_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem wire_unitRight : (x.tens (one R)).Wire x X.unitRight.hom := by
  refine Wire.of_map _ _ _ (S.unitRight a).hom
    (x.C.unitRight.hom ∘ₒ x.C.id ⊗ₕ M.unitIso.hom) ?_ ?_
  · have eu : M.map (S.unitRight a).hom = (M.obj a).unitRight.hom ∘ₒ
        (M.obj a).id ⊗ₕ M.unitIso.hom ∘ₒ (M.tensIso a S.unit).hom := Monoidal.unitRight a
    rw [eu, ← Hom.assoc, ← Obj.unitRight_nat, Hom.assoc, ← Hom.tens_comp]
    rw [Hom.assoc, Hom.assoc, tens_i, ← Hom.tens_comp]
    rfl
  · rw [← Hom.assoc x.p, ← Obj.unitRight_nat, Hom.assoc, ← Hom.tens_comp]
    rfl

theorem wire_tensIso (R : M.Retain) [R.Tensor] (a b : S.Obj) :
    (R.seed _).Wire ((R.seed a).tens (R.seed b)) (M.tensIso a b).hom := by
  let t := M.tensIso a b
  refine Wire.of_map _ _ _ (S.id _) t.hom ?_ ?_
  · change (t.symm.hom ∘ₒ (M.obj a).id ⊗ₕ (M.obj b).id) ∘ₒ t.hom = _
    rw [M.map_id, Obj.id_tens_id, Hom.comp_id, Iso.symm_hom_comp]
    rfl
  · change t.hom = (M.obj a).id ⊗ₕ (M.obj b).id ∘ₒ t.hom
    rw [Obj.id_tens_id]; rfl

theorem Wire.tens_id {x : R.Rep a X} {x' : R.Rep a' X}
    {y : R.Rep b Y} {y' : R.Rep b' Y}
    (hx : x.Wire x' X.id) (hy : y.Wire y' Y.id) :
    (x.tens y).Wire (x'.tens y') (X ⊗ₒ Y).id := by
  rw [← Obj.id_tens_id]
  exact hx.tens hy

end Rep

variable [S.Sized]

instance : R.kit.Tensor :=
  FiberKit.Binary.extend {
    munit := (Rep.one R).mark
    mtens x y := (x.rep.tens y.rep).mark
    wtens hf hg := (Rep.Wire.tens hf hg).mark_src.mark_tgt
    wassoc x y z := by
      have l := (x.rep.tens y.rep).wire_unmark.tens_id z.rep.wire_id
      have r := x.rep.wire_id.tens_id (y.rep.tens z.rep).wire_mark
      exact (r.comp ((x.rep.wire_assoc y.rep z.rep).comp l)).mark_src.mark_tgt
    wbraid x y := (x.rep.wire_braid y.rep).mark_src.mark_tgt
    wunitLeft x :=
      (x.rep.wire_unitLeft.comp ((Rep.one R).wire_unmark.tens_id x.rep.wire_id)).mark_src
    wunitRight x :=
      (x.rep.wire_unitRight.comp (x.rep.wire_id.tens_id (Rep.one R).wire_unmark)).mark_src }

instance : R.model.Monoidal where
  tens a b :=
    R.kit.liftIso _ _ (M.tensIso a b)
      ((((R.seed a).wire_mark.tens_id (R.seed b).wire_mark).comp
        (Rep.wire_tensIso R a b)).mark_src.mark_tgt)
  unit := R.kit.liftIso _ _ M.unitIso (Rep.wire_unitIso R).mark_src.mark_tgt
  naturality f g := R.forget.injective_map (M.tensIso_nat f g)
  assoc a b c := R.forget.injective_map (Monoidal.assoc (F := M) a b c)
  braid a b := R.forget.injective_map (Monoidal.braid (F := M) a b)
  unitLeft a := R.forget.injective_map (Monoidal.unitLeft (F := M) a)
  unitRight a := R.forget.injective_map (Monoidal.unitRight (F := M) a)

-- Concrete compatibility: definitional even for the model's tensor
-- coherence isomorphisms and cylinders.
theorem map_tensIso (a b : S.Obj) :
    R.forget.map (R.model.tensIso a b).hom = (M.tensIso a b).hom := rfl

theorem map_unitIso : R.forget.map R.model.unitIso.hom = M.unitIso.hom := rfl

theorem cut_rightCut (b : S.Obj) (U : (R.model.obj a).Cut) :
    R.cut (R.model.rightCut b U) = M.rightCut b (R.cut U) := rfl

end
end AddSeed.Model.Retain
end OAI.NumberTheory.ShaFiniteness
