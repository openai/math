module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Specs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.NProd

/-!
# Native interpretation of some scalar rectangular arrows

Pulling back the rectangle calculus along the fixed embedding of
named axes in physical axes, and a criterion that suffices to
identify formulae made by addition and composition of increases
and projections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Box
variable {I J : Type} {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable (e : I ↪ J)
variable {C : Type*} [Category C] [Preadditive C]
variable (V : Box J r ⥤ C) [Binary V]

@[instance_reducible] def pulled : Box I r ⥤ C where
  obj D := V.obj (D.onAxes e)
  map f := inc V (onAxes_mono e f.le)
  map_id _ := inc_id ..
  map_comp f g := (inc_trans V (onAxes_mono e f.le) (onAxes_mono e g.le)).symm

instance : Binary (pulled e V) where
  vanishes _ i h := Binary.vanishes (V:=V) _ (e i) (by simpa)
  split h := Binary.split (V:=V) (h.onAxes e)

lemma Split.proj_pulled {i : I} {D E F : Box I r} (h : Split i D E F) :
    h.proj (pulled e V) = (h.onAxes e).proj V := rfl
end BSD.P2.Box

namespace BSD.P4.Context
open P2 P2.Box
variable (C : Context)

instance : Binary C.specs := inferInstanceAs (Binary (pulled realAxis C.R.rectW))

abbrev native := pulled realAxis C.R.VDiagram

variable {D E F : C.R.Rect}

structure Sim (a : C.specs.obj D ⟶ C.specs.obj E) (f : C.native.obj D ⟶ C.native.obj E) : Prop where
  hits : C.R.rep.Hits (D := D.physical) (E := E.physical) a f

namespace Sim

lemma id (D) : C.Sim (𝟙 (C.specs.obj D)) (𝟙 _) :=
  ⟨Rep.Hits.id _ D.physical⟩

lemma zero (D E) : C.Sim (D:=D) (E:=E) 0 0 :=
  ⟨Rep.Hits.zero _ D.physical E.physical⟩

lemma inc (j : D ≤ E) : C.Sim (inc C.specs j) (inc C.native j) :=
  ⟨C.R.rep.hits_inc (Box.physical_mono j)⟩

lemma proj {i} (j : Split i D E F) : C.Sim (j.proj C.specs) (j.proj C.native) :=
  ⟨C.R.rep.hits_proj (j.onAxes realAxis)⟩

variable {C}
variable {a b : C.specs.obj D ⟶ C.specs.obj E} {f g : C.native.obj D ⟶ C.native.obj E}

lemma add (h : C.Sim a f) (k : C.Sim b g) : C.Sim (a+b) (f+g) :=
  ⟨Rep.Hits.add h.hits k.hits⟩

lemma comp (h : C.Sim a f) {b : _ ⟶ C.specs.obj F} {g} (k : C.Sim b g) :
    C.Sim (a ≫ b) (f ≫ g) :=
  ⟨Rep.Hits.comp h.hits k.hits⟩


variable {ι : Type*}

lemma sum {a : ι → (C.specs.obj D ⟶ C.specs.obj E)}
    {f : ι → (C.native.obj D ⟶ C.native.obj E)}
    (s : Finset ι) (h : ∀ i, C.Sim (a i) (f i)) :
    C.Sim (∑ i ∈ s, a i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero ..
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

open P5

lemma nprod {a : ι → End (C.specs.obj D)} {f : ι → End (C.native.obj D)}
    (s : Finset ι) (h : ∀ i, C.Sim (a i) (f i)) :
    C.Sim (nprod s a) (nprod s f) := by
  unfold P5.nprod
  induction s.toList with
  | nil => exact id ..
  | cons i _ ih =>
    simp only [List.map_cons,List.prod_cons]
    exact ih.comp (h i)

end Sim
end BSD.P4.Context

end OAI.NumberTheory.BirchSwinnertonDyer
