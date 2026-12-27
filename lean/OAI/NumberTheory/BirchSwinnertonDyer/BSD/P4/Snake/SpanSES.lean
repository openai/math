module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.SpanMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleSES

/-!
# Scalar SES of a span

For evaluation (dually coevaluation), the backward arrow comes
from a surjection of systems on the outer list. The kernel system
is `E.scalar`, with vertex at i equal to a negative twist of the roof.
A span comparison (`Eval.Link`) induces a comparison of these
systems; its component at i is just the comparison on roofs translated,
with an increase to account for change of the inner list.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {I I' J J' : Finset ι} {i j k : ι} {F : List (Edge ι)}

namespace Scene

lemma div_eq (S : Scene ι T) (I : Finset ι) (i : ι) :
    S.div I i = ∑ x ∈ I, S.cut (x, i) := by
  rw [div, cuts, arms, List.map_map, ← List.sum_toFinset _ (by simp)]
  simp

@[simp] lemma div_empty (S : Scene ι T) (i : ι) : S.div ∅ i = 0 := by simp [div_eq]

lemma div_insert (S : Scene ι T) (h : i ∉ I) (j : ι) :
    S.div (insert i I) j = S.cut (i,j) + S.div I j := by
  simp [div_eq, h]

lemma div_le (S : Scene ι T) (s : I' ⊆ I) (i : ι) :
    S.div I' i ≤ S.div I i := by
  rw [div_eq, div_eq, ← Finset.sum_sdiff s]
  exact le_add_self

end Scene

section

variable {X Y : T ⥤ C} {d e : T}

/-- Translate, incorporating an increase. -/
def twLE (f : X ⟶ Y) (h : d ≤ e) : tw X d ⟶ tw Y e where
  app t := f.app _ ≫ Y.map (homOfLE (add_le_add_right h t))
  naturality s t g := by
    dsimp [tw]
    erw [f.naturality_assoc, Category.assoc, ← Y.map_comp, ← Y.map_comp]
    rfl

omit [Abelian C]

lemma twLE_app (f : X ⟶ Y) (h : d ≤ e) (t : T) :
    (twLE f h).app t = f.app _ ≫ Y.map (homOfLE (add_le_add_right h t)) := rfl

@[reassoc]
lemma twLE_in (f : X ⟶ Y) {p q : Cut T} (h : -(p : T) ≤ -(q : T)) :
    twLE f h ≫ inMul Y q = inMul X p ≫ f := by
  ext t
  change (f.app _ ≫ Y.map _) ≫ Y.map _ = X.map _ ≫ f.app _
  rw [Category.assoc, ← Y.map_comp, f.naturality]
  rfl

@[reassoc]
lemma twLE_out (f : X ⟶ Y) {p q : Cut T} (h : (p : T) ≤ q) :
    outMul X p ≫ twLE f h = f ≫ outMul Y q := by
  ext t
  change X.map _ ≫ f.app _ ≫ Y.map _ = f.app _ ≫ Y.map _
  rw [f.naturality_assoc, ← Y.map_comp]
  rfl

end

namespace Eval

variable {G : PGrid S C I J} {G' : PGrid S C I' J}
  {W W' : NegSys S C J}

section

variable (E : Eval G W)

abbrev kernel : NegSys.Kernel E.short where
  v {i} hi := (W.v hi).twist (-(S.div I i : T))
  u hi := .ofHom (E.atRow hi).shape.gr
  ses hi := by
    rw [On.ofHom_hom]
    exact (E.atRow hi).shape.ses

/-- Scalar system with vertices the twists of the roof. -/
abbrev scalar : NegSys S C J :=
  E.kernel.sys

/-- Map exhibiting the scalar as the kernel of the short map. -/
abbrev gr : NegSys.Hom [] E.scalar E.pair :=
  E.kernel.hom

lemma ses : NegSys.TermSES E.gr E.short :=
  E.kernel.exact

lemma tuple_ses : IsSES (E.gr.map .nil).hom E.back.hom :=
  E.ses.tuple

lemma gr_hom (hi : i ∈ J) : (E.gr.v hi).hom = (E.atRow hi).shape.gr :=
  On.ofHom_hom _

@[reassoc]
lemma gr_top (hi : i ∈ J) :
    (E.gr.v hi).hom ≫ (E.atRow hi).top.hom =
      inMul (W.v hi).obj (S.div I i) := by
  rw [gr_hom]
  exact (E.atRow hi).shape.comm

end

namespace Link

variable {E : Eval G W} {E' : Eval G' W'} (l : Link [] E E')

@[reassoc]
lemma v_short_hom (hi : i ∈ J) :
    (l.v hi).hom ≫ (E'.atRow hi).short.hom =
      (E.atRow hi).short.hom ≫ (l.base.v hi).hom :=
  l.v_short hi .refl

@[reassoc]
lemma v_top_hom (hi : i ∈ J) :
    (l.v hi).hom ≫ (E'.atRow hi).top.hom =
      (E.atRow hi).top.hom ≫ (l.roof.v hi).hom :=
  l.v_top hi .refl

include l

lemma le (i : ι) :
    -(S.div I i : T) ≤ -(S.div I' i : T) :=
  neg_le_neg_iff.mpr (S.div_le l.sub i)

def gradeV (hi : i ∈ J) : On [] (E.scalar.v hi) (E'.scalar.v hi) :=
  .ofHom (twLE (l.roof.v hi).hom (l.le i))

@[reassoc]
lemma gr_v (hi : i ∈ J) :
    (E.gr.v hi).hom ≫ (l.v hi).hom =
      (l.gradeV hi).hom ≫ (E'.gr.v hi).hom := by
  have s := (E.ses hi).zero
  have s' := (E'.ses hi).zero
  apply (E'.atRow hi).hom_ext
  · rw [Category.assoc, Category.assoc, v_short_hom, ← Category.assoc, s, s']
    simp
  · rw [Category.assoc, Category.assoc, v_top_hom, gr_top_assoc, gr_top, gradeV,
      On.ofHom_hom]
    exact (twLE_in _ _).symm

/-- Comparison on scalar systems. -/
abbrev scalar : NegSys.Hom [] E.scalar E'.scalar where
  v := l.gradeV
  sq hi hj lt _ _ e :=
    (E'.ses.square l.pair (fun _ h => l.gradeV h) (f := E.gr)
      (fun _ h => (l.gr_v h).symm) hi hj lt e)

lemma scalar_v (hi : i ∈ J) :
    (l.scalar.v hi).hom = twLE (l.roof.v hi).hom (l.le i) :=
  On.ofHom_hom (X := E.scalar.v hi) (Y := E'.scalar.v hi) _

/-- Square with short as systems. -/
lemma short :
    l.pair.comp E'.short = E.short.comp l.base :=
  NegSys.Hom.ext fun _ hi => On.hom_ext (l.v_short_hom hi)

/-- Square with gr as systems. -/
lemma gr :
    E.gr.comp l.pair = l.scalar.comp E'.gr :=
  NegSys.Hom.ext fun _ hi => On.hom_ext (l.gr_v hi)

@[reassoc]
lemma tuple_gr :
    (E.gr.map .nil).hom ≫ (l.pair.map .nil).hom =
      (l.scalar.map .nil).hom ≫ (E'.gr.map .nil).hom := by
  rw [← On.comp_hom, ← On.comp_hom, ← NegSys.Hom.map_comp, ← NegSys.Hom.map_comp, l.gr]

section

variable {I'' : Finset ι} {G'' : PGrid S C I'' J} {W'' : NegSys S C J}
    {E'' : Eval G'' W''}
    (m : Link [] E' E'') (n : Link [] E E'')
    (base : NegSys.Hom.comp l.base m.base = n.base)
    (roof : NegSys.Hom.comp l.roof m.roof = n.roof)
include base roof

lemma pair_comp : NegSys.Hom.comp l.pair m.pair = n.pair := by
  apply NegSys.Hom.ext
  intro i hi
  apply On.hom_ext
  rw [NegSys.Hom.comp_v, On.comp_hom]
  apply (E''.atRow hi).hom_ext
  · rw [Category.assoc, m.v_short_hom, l.v_short_hom_assoc, n.v_short_hom]
    rw [← base]
    rfl
  · rw [Category.assoc, m.v_top_hom, l.v_top_hom_assoc, n.v_top_hom]
    rw [← roof]
    rfl

lemma scalar_comp : NegSys.Hom.comp l.scalar m.scalar = n.scalar := by
  apply NegSys.Hom.ext
  intro i hi
  apply On.hom_ext
  have := (E''.ses hi).mono
  have h : (l.v hi).hom ≫ (m.v hi).hom = (n.v hi).hom :=
    congrArg (fun a => (a.v hi).hom) (l.pair_comp m n base roof)
  rw [← cancel_mono (E''.gr.v hi).hom, NegSys.Hom.comp_v, On.comp_hom]
  rw [Category.assoc, ← m.gr_v, ← l.gr_v_assoc, ← n.gr_v, h]

end

end Link

end Eval

namespace Coeval

variable {G : NGrid S C I J} {G' : NGrid S C I' J}
  {W W' : PosSys S C J}

section

variable (E : Coeval G W)

abbrev cokernel : PosSys.Cokernel E.short where
  v {i} hi := (W.v hi).twist ((S.div I i : T))
  u hi := .ofHom (E.atRow hi).shape.gr
  ses hi := by
    rw [On.ofHom_hom]
    exact (E.atRow hi).shape.ses

/-- Scalar system with vertices the twists of the roof. -/
abbrev scalar : PosSys S C J :=
  E.cokernel.sys

/-- Map exhibiting the scalar as the cokernel of the short map. -/
abbrev gr : PosSys.Hom [] E.pair E.scalar :=
  E.cokernel.hom

lemma ses : PosSys.TermSES E.short E.gr :=
  E.cokernel.exact

lemma tuple_ses : IsSES E.back.hom (E.gr.map .nil).hom :=
  E.ses.tuple

lemma gr_hom (hi : i ∈ J) : (E.gr.v hi).hom = (E.atRow hi).shape.gr :=
  On.ofHom_hom _

@[reassoc]
lemma gr_top (hi : i ∈ J) :
    (E.atRow hi).top.hom ≫ (E.gr.v hi).hom =
      outMul (W.v hi).obj (S.div I i) := by
  rw [gr_hom]
  exact (E.atRow hi).shape.comm

end

namespace Link

variable {E : Coeval G W} {E' : Coeval G' W'} (l : Link [] E' E)

@[reassoc]
lemma v_short_hom (hi : i ∈ J) :
    (E'.atRow hi).short.hom ≫ (l.v hi).hom =
      (l.base.v hi).hom ≫ (E.atRow hi).short.hom :=
  l.v_short hi .refl

@[reassoc]
lemma v_top_hom (hi : i ∈ J) :
    (E'.atRow hi).top.hom ≫ (l.v hi).hom =
      (l.roof.v hi).hom ≫ (E.atRow hi).top.hom :=
  l.v_top hi .refl

include l

lemma le (i : ι) :
    (S.div I' i : T) ≤ (S.div I i : T) :=
  (S.div_le l.sub i)

def gradeV (hi : i ∈ J) : On [] (E'.scalar.v hi) (E.scalar.v hi) :=
  .ofHom (twLE (l.roof.v hi).hom (l.le i))

@[reassoc]
lemma gr_v (hi : i ∈ J) :
    (l.v hi).hom ≫ (E.gr.v hi).hom =
      (E'.gr.v hi).hom ≫ (l.gradeV hi).hom := by
  have s := (E.ses hi).zero
  have s' := (E'.ses hi).zero
  apply (E'.atRow hi).hom_ext
  · rw [v_short_hom_assoc, s, ← Category.assoc, s']
    simp
  · rw [v_top_hom_assoc, gr_top, gr_top_assoc, gradeV, On.ofHom_hom]
    exact (twLE_out _ _).symm

/-- Comparison on scalar systems. -/
abbrev scalar : PosSys.Hom [] E'.scalar E.scalar where
  v := l.gradeV
  sq hi hj lt _ _ e :=
    (E'.ses.square l.pair (fun _ h => l.gradeV h) (f := E.gr)
      (fun _ h => (l.gr_v h).symm) hi hj lt e).symm

lemma scalar_v (hi : i ∈ J) :
    (l.scalar.v hi).hom = twLE (l.roof.v hi).hom (l.le i) :=
  On.ofHom_hom (X := E'.scalar.v hi) (Y := E.scalar.v hi) _

/-- Square with short as systems. -/
lemma short :
    E'.short.comp l.pair = l.base.comp E.short :=
  PosSys.Hom.ext fun _ hi => On.hom_ext (l.v_short_hom hi)

/-- Square with gr as systems. -/
lemma gr :
    l.pair.comp E.gr = E'.gr.comp l.scalar :=
  PosSys.Hom.ext fun _ hi => On.hom_ext (l.gr_v hi)

@[reassoc]
lemma tuple_gr :
    (l.pair.map .nil).hom ≫ (E.gr.map .nil).hom =
      (E'.gr.map .nil).hom ≫ (l.scalar.map .nil).hom := by
  rw [← On.comp_hom, ← On.comp_hom, ← PosSys.Hom.map_comp, ← PosSys.Hom.map_comp, l.gr]

section

variable {I'' : Finset ι} {G'' : NGrid S C I'' J} {W'' : PosSys S C J}
    {E'' : Coeval G'' W''}
    (m : Link [] E'' E') (n : Link [] E'' E)
    (base : PosSys.Hom.comp m.base l.base = n.base)
    (roof : PosSys.Hom.comp m.roof l.roof = n.roof)
include base roof

lemma pair_comp : PosSys.Hom.comp m.pair l.pair = n.pair := by
  apply PosSys.Hom.ext
  intro i hi
  apply On.hom_ext
  rw [PosSys.Hom.comp_v, On.comp_hom]
  apply (E''.atRow hi).hom_ext
  · rw [m.v_short_hom_assoc, l.v_short_hom, n.v_short_hom, ← Category.assoc]
    rw [← base]
    rfl
  · rw [m.v_top_hom_assoc, l.v_top_hom, n.v_top_hom, ← Category.assoc]
    rw [← roof]
    rfl

lemma scalar_comp : PosSys.Hom.comp m.scalar l.scalar = n.scalar := by
  apply PosSys.Hom.ext
  intro i hi
  apply On.hom_ext
  have := (E''.ses hi).epi
  have h : (m.v hi).hom ≫ (l.v hi).hom = (n.v hi).hom :=
    congrArg (fun a => (a.v hi).hom) (l.pair_comp m n base roof)
  rw [← cancel_epi (E''.gr.v hi).hom, PosSys.Hom.comp_v, On.comp_hom]
  rw [← m.gr_v_assoc, ← l.gr_v, ← n.gr_v, ← Category.assoc, h]

end

end Link

end Coeval

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
