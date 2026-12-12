import OAI.CategoryTheory.HorizontalBar.Restriction

/-!
Composition with the graph of an algebra map extends a bimodule class. A commuting square gives a
comparison between the resulting classes.
-/

/-!
## `BarAlgebra` changes at a seam

For arbitrary derived changes there's a cast respecting placements. For changes through weak
equivalences we have sharp compatibility.
-/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' : BigradedDG.Morita.DGAlgebra}

abbrev AlgebraIso (A B : BarAlgebra) := Ho.of A ≅ Ho.of B

def evalOneIso (e : AlgebraIso A B) : Marking (A.obj 1) (B.obj 1) :=
  derivedEvalOne.mapIso e

def AlgebraIso.turn (e : AlgebraIso A B) : AlgebraIso A.rev B.rev :=
  reverseMapFunctor.mapIso e

inductive ZigzagIso : ∀ {A B : BarAlgebra}, AlgebraIso A B → Prop where
  | weakEq {A B : BarAlgebra} {f : A ⟶ B} (w : WeakEq f) : ZigzagIso w.isoHo
  | symm {A B : BarAlgebra} {e : AlgebraIso A B} (b : ZigzagIso e) : ZigzagIso e.symm
  | trans {A B C : BarAlgebra} {e : AlgebraIso A B} {d : AlgebraIso B C}
      (b : ZigzagIso e) (c : ZigzagIso d) : ZigzagIso (e.trans d)

namespace ZigzagIso

variable {e : AlgebraIso A B} (b : ZigzagIso e)

lemma refl (A : BarAlgebra) : ZigzagIso (Iso.refl (Ho.of A)) := by
  have d : (WeakEq.id A).isoHo = Iso.refl _ := Iso.ext (ho_id A)
  exact d ▸ weakEq (.id _)

end ZigzagIso

variable [HasUniversalBars]
open BimoduleClass

namespace BimoduleClass

lemma restrictLeft_cancel (r : BimoduleClass A B X) (e : AlgebraIso C A) :
    (r.restrictLeft e.hom).restrictLeft e.inv = r := by
  rw [restrictLeft_restrictLeft, Iso.inv_hom_id, restrictLeft_id]

lemma restrictLeft_cancel' (r : BimoduleClass A B X) (e : AlgebraIso A C) :
    (r.restrictLeft e.inv).restrictLeft e.hom = r :=
  restrictLeft_cancel r e.symm

lemma unit_zigzagIso {e : AlgebraIso A B} (b : ZigzagIso e) :
    (unit B).pull (reverseMap e.hom) e.hom = (unit A).rename (evalOneIso e) := by
  induction b with
  | @weakEq _ _ f w =>
    have d : evalOneIso w.isoHo = (f.weakEq_app w 1).isoHo := Iso.ext (evalOne_ho _)
    rw [d, WeakEq.isoHo_hom, reverseMap_ho, pull_ho]
    exact restrictStrict_unit w
  | @symm A B e _ h =>
    have : unit A = ((unit B).pull e.turn.hom e.hom).rename (evalOneIso e).symm :=
      (rename_cancel (unit A) (evalOneIso e)).symm.trans (by rw [←h]; rfl)
    rw [this, pull_rename]
    change ((pull e.turn.inv e.inv _).rename _) = _
    rw [pull_cancel]; rfl
  | @trans _ _ _ e d _ _ g h =>
    have q : evalOneIso (e.trans d) = (evalOneIso e).trans (evalOneIso d) :=
      Iso.ext (evalOne_comp ..)
    rw [q, Iso.trans_hom, reverseMap_comp, ←pull_pull, h, pull_rename, g, rename_rename]

end BimoduleClass

open DG.DerivedBimodule

lemma IsClassMap.unit_pull [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra]
    (f : DerivedHom A B) :
    IsClassMap (unit A) ((unit B).pull (reverseMap f) f) (evalOne f) := by
  induction f using DerivedHom.induct with
  | arr f =>
    rw [evalOne_ho, reverseMap_ho, pull_ho]
    exact IsClassMap.restrictStrict_unit f
  | rev w =>
    change IsClassMap _ ((unit _).pull (reverseMap w.isoHo.symm.hom) w.isoHo.symm.hom) _

    rw [unit_zigzagIso (ZigzagIso.weakEq w).symm]
    exact IsClassMap.rename _ (evalOneIso _)
  | comp _ _ p q =>
    rw [evalOne_comp, reverseMap_comp, ←pull_pull]
    exact p.comp (q.pull ..)

namespace IsComposite

variable {r : BimoduleClass A B X} {s : BimoduleClass B.rev C Y} {t : BimoduleClass A C Z}
variable {i : DerivedHom X Z} {j : DerivedHom Y Z}

lemma zigzagIso_seam (k : IsComposite r s t i j)
    {e : AlgebraIso D B} (b : ZigzagIso e) :
    IsComposite (r.restrictRight e.hom) (s.restrictLeft (reverseMap e.hom)) t i j := by
  induction b generalizing Z with
  | weakEq w =>
    rw [WeakEq.isoHo_hom, reverseMap_ho, restrictRight_ho, restrictLeft_ho]
    exact k.seam _ w
  | @symm _ _ e _ h =>
    obtain ⟨Z', t', i', j', k'⟩ :=
      exists_composite (r.restrictRight e.inv) (s.restrictLeft e.turn.inv)
    have g := h k'
    change IsComposite _ ((s.restrictLeft e.turn.inv).restrictLeft e.turn.hom) _ _ _ at g
    rw [restrictRight_cancel', restrictLeft_cancel'] at g
    obtain ⟨d, p, q, w⟩ := g.unique k
    rw [←p, ←q, ←w]
    exact k'.post d
  | trans _ _ g h =>
    rw [Iso.trans_hom, reverseMap_comp, ←restrictRight_restrictRight, ←restrictLeft_restrictLeft]
    exact g (h k)

lemma pull (k : IsComposite r s t i j)
    (f : DerivedHom A' A) (h : DerivedHom C' C) {e : AlgebraIso B' B} (b : ZigzagIso e) :
    IsComposite (r.pull f e.hom) (s.pull (reverseMap e.hom) h) (t.pull f h) i j := by
  have := (k.zigzagIso_seam b).outside f h
  rw [commute] at this
  exact this

lemma switch (k : IsComposite r s t i j) (g : DerivedHom D B)
    {t' : BimoduleClass A C Z'} {i' : DerivedHom X Z'} {j' : DerivedHom Y Z'}
    (k' : IsComposite (r.restrictRight g) (s.restrictLeft (reverseMap g)) t' i' j') :
    ∃ d : DerivedHom Z' Z, IsClassMap t' t d ∧ i' ≫ d = i ∧ j' ≫ d = j := by
  induction g using DerivedHom.induct generalizing Z Z' with
  | arr g =>
    rw [restrictRight_ho, reverseMap_ho, restrictLeft_ho] at k'
    exact k.narrow g k'
  | rev w =>
    obtain ⟨e, p, h, l⟩ := k'.unique (k.zigzagIso_seam (ZigzagIso.weakEq w).symm)
    rw [←p]
    exact ⟨_, .rename .., h, l⟩
  | comp _ g p q =>
    rw [reverseMap_comp, ←restrictRight_restrictRight, ←restrictLeft_restrictLeft] at k'
    obtain ⟨_, _, _, _, v⟩ := exists_composite (r.restrictRight g) (s.restrictLeft (reverseMap g))
    obtain ⟨a, c, d, e⟩ := q k v
    obtain ⟨a', c', d', e'⟩ := p v k'
    exact ⟨_, c'.comp c, by rw [←assoc, d', d], by rw [←assoc, e', e]⟩

end IsComposite

end

end OAI.CategoryTheory.HorizontalBar

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' : BigradedDG.Morita.DGAlgebra}

variable [HasUniversalBars]
open BimoduleClass DG.DerivedBimodule

def graphClass (f : DerivedHom B C) : BimoduleClass B.rev C (C.obj 1) :=
  (unit C).restrictLeft (reverseMap f)

namespace graphClass

lemma id (B : BarAlgebra) : graphClass (𝟙 (Ho.of B)) = unit B := by
  rw [graphClass, reverseMap_id, restrictLeft_id]

lemma left (f : DerivedHom B C) : (graphClass f).left = evalOne f := by
  rw [graphClass, left_restrictLeft, left_unit, comp_id, evalOne_reverseMap]

lemma right (f : DerivedHom B C) : (graphClass f).right = 𝟙 _ := by
  rw [graphClass, right_restrictLeft, right_unit]

private lemma restrictLeft_eq {r r' : BimoduleClass A B X} {f f' : DerivedHom C A}
    (hr : r = r') (hf : f = f') : r.restrictLeft f = r'.restrictLeft f' :=
  congrArg₂ (fun (s : BimoduleClass A B X) (k : DerivedHom C A) => s.restrictLeft k) hr hf

lemma extTensor (f : DerivedHom B C) (g : DerivedHom B' C') :
    (graphClass f).extTensor (graphClass g) = graphClass (f ⊗ₘ g) :=
  (extTensor_restrictLeft (unit C) (unit C') (reverseMap f) (reverseMap g)).trans
    (restrictLeft_eq (extTensor_unit C C') (reverseMap_tensor f g).symm)

lemma pull (f : DerivedHom B C) (f' : DerivedHom B' C') (b : DerivedHom B' B)
    {c : AlgebraIso C' C} (k : ZigzagIso c)
    (e : b ≫ f = f' ≫ c.hom) :
    (graphClass f).pull (reverseMap b) c.hom = (graphClass f').rename (evalOneIso c) := by

  rw [graphClass, graphClass, pull_restrictLeft, ←reverseMap_comp, e, reverseMap_comp,
    ←restrictLeft_pull, unit_zigzagIso k, restrictLeft_rename]

end graphClass

def IsRightExtension (f : DerivedHom B C) (r : BimoduleClass A B X) (t : BimoduleClass A C Y)
    (i : DerivedHom X Y) :
    Prop :=
  IsComposite r (graphClass f) t i t.right

namespace IsRightExtension

variable {r : BimoduleClass A B X} {t : BimoduleClass A C Y} {i : DerivedHom X Y}
    {f : DerivedHom B C}

lemma isComposite (h : IsRightExtension f r t i) : IsComposite r (graphClass f) t i t.right := h

lemma via {j} (k : IsComposite r (graphClass f) t i j) : IsRightExtension f r t i := by
  have := k.right
  rw [graphClass.right, id_comp] at this
  rwa [IsRightExtension, ←this]

lemma id (r : BimoduleClass A B X) : IsRightExtension (𝟙 _) r r (𝟙 _) := by
  rw [IsRightExtension, graphClass.id]
  exact IsComposite.unit_right r

lemma extTensor {r' : BimoduleClass A' B' X'} {t' : BimoduleClass A' C' Y'}
    {i' : DerivedHom X' Y'} {g : DerivedHom B' C'}
    (h : IsRightExtension f r t i) (k : IsRightExtension g r' t' i') :
    IsRightExtension (f ⊗ₘ g) (r.extTensor r') (t.extTensor t') (i ⊗ₘ i') := by
  have := h.isComposite.extTensor k.isComposite
  rw [graphClass.extTensor] at this
  exact IsRightExtension.via this

lemma pre (h : IsRightExtension f r t i) (e : Marking X X') :
    IsRightExtension f (r.rename e) t (e.inv ≫ i) :=
  h.isComposite.pre_left _

lemma post (h : IsRightExtension f r t i) (e : Marking Y Y') :
    IsRightExtension f r (t.rename e) (i ≫ e.hom) :=
  IsRightExtension.via (h.isComposite.post _)

lemma pull (h : IsRightExtension f r t i)
    (f' : DerivedHom B' C') (a : DerivedHom A' A) {b : AlgebraIso B' B} {c : AlgebraIso C' C}
    (kb : ZigzagIso b) (kc : ZigzagIso c)
    (e : b.hom ≫ f = f' ≫ c.hom) :
    IsRightExtension f' (r.pull a b.hom) (t.pull a c.hom) i := by
  have k := h.isComposite.pull a c.hom kb
  rw [graphClass.pull f f' _ kc e] at k
  have d := k.pre_right (evalOneIso c).symm
  rw [rename_cancel] at d
  exact IsRightExtension.via d

lemma identity {t : BimoduleClass A B Y}
    (h : IsRightExtension (𝟙 _) r t i) :
    ∃ e : Marking X Y, r.rename e = t ∧ i = e.hom := by
  obtain ⟨e, p, q, _⟩ := (id r).isComposite.unique h.isComposite
  rw [id_comp] at q
  exact ⟨e, p, q.symm⟩

end IsRightExtension

def IsExtension (a : DerivedHom A C) (b : DerivedHom B D)
    (r : BimoduleClass A B X) (t : BimoduleClass C D Y) (i : DerivedHom X Y) : Prop :=

  ∃ (Z : BigradedDG.Morita.DGAlgebra) (s : BimoduleClass A D Z) (j : DerivedHom X Z) (k : DerivedHom Z Y),
    IsRightExtension b r s j ∧ IsRightExtension a s.swap t.swap k ∧ j ≫ k = i

variable {a : DerivedHom A C} {b : DerivedHom B D}
    {r : BimoduleClass A B X} {t : BimoduleClass C D Y} {i : DerivedHom X Y}
    {a' : DerivedHom A' C'} {b' : DerivedHom B' D'}
    {r' : BimoduleClass A' B' X'} {t' : BimoduleClass C' D' Y'} {i' : DerivedHom X' Y'}

namespace IsExtension

lemma extTensor (h : IsExtension a b r t i) (h' : IsExtension a' b' r' t' i') :
    IsExtension (a ⊗ₘ a') (b ⊗ₘ b') (r.extTensor r') (t.extTensor t') (i ⊗ₘ i') := by
  obtain ⟨_, _, _, k, p, q, rfl⟩ := h
  obtain ⟨_, _, _, k', p', q', rfl⟩ := h'
  refine ⟨_, _, _, k ⊗ₘ k', p.extTensor p', ?_, tensorHom_comp_tensorHom ..⟩
  rw [swap_extTensor, swap_extTensor]
  exact q.extTensor q'

lemma pre (h : IsExtension a b r t i) (e : Marking X X') :
    IsExtension a b (r.rename e) t (e.inv ≫ i) := by
  obtain ⟨_, _, _, _, p, q, rfl⟩ := h
  exact ⟨_, _, _, _, p.pre _, q, assoc ..⟩

lemma post (h : IsExtension a b r t i) (e : Marking Y Y') :
    IsExtension a b r (t.rename e) (i ≫ e.hom) := by
  obtain ⟨_, _, _, _, p, q, rfl⟩ := h
  refine ⟨_, _, _, _, p, ?_, (assoc ..).symm⟩
  rw [swap_rename]
  exact q.post _

lemma pull (h : IsExtension a b r t i)
    {x : AlgebraIso A' A} {y : AlgebraIso B' B} {z : AlgebraIso C' C} {w : AlgebraIso D' D}
    (kx : ZigzagIso x) (ky : ZigzagIso y) (kz : ZigzagIso z) (kw : ZigzagIso w)
    (xa : x.hom ≫ a = a' ≫ z.hom)
    (yb : y.hom ≫ b = b' ≫ w.hom) :
    IsExtension a' b' (r.pull x.hom y.hom) (t.pull z.hom w.hom) i := by
  obtain ⟨_, _, _, _, p, q, rfl⟩ := h
  refine ⟨_, _, _, _, p.pull _ x.hom ky kw yb, ?_, rfl⟩
  rw [swap_pull, swap_pull]
  exact q.pull _ w.hom kx kz xa

lemma pure {t : BimoduleClass A D Y}
    (h : IsExtension (𝟙 _) b r t i) :
    IsRightExtension b r t i := by
  obtain ⟨_, s, _, _, p, q, rfl⟩ := h
  obtain ⟨e, h, rfl⟩ := q.identity
  have := congrArg swap h
  rw [swap_rename, swap_swap, swap_swap] at this
  rw [←this]
  exact p.post e

end IsExtension

def FactorsThroughExtension (a : DerivedHom A C) (b : DerivedHom B D)
    (r : BimoduleClass A B X) (v : BimoduleClass C D Z) (i : DerivedHom X Y) (j : DerivedHom Y Z) :
      Prop :=
  ∃ t : BimoduleClass C D Y, IsExtension a b r t i ∧ IsClassMap t v j

namespace FactorsThroughExtension

variable {v : BimoduleClass C D Z} {j : DerivedHom Y Z}
    {v' : BimoduleClass C' D' Z'} {j' : DerivedHom Y' Z'}

lemma extTensor (h : FactorsThroughExtension a b r v i j)
    (h' : FactorsThroughExtension a' b' r' v' i' j') :
    FactorsThroughExtension (a ⊗ₘ a') (b ⊗ₘ b') (r.extTensor r') (v.extTensor v') (i ⊗ₘ i')
      (j ⊗ₘ j') := by
  obtain ⟨_, p, q⟩ := h
  obtain ⟨_, p', q'⟩ := h'
  exact ⟨_, p.extTensor p', q.extTensor q'⟩

lemma change (h : FactorsThroughExtension a b r v i j)
    (x : Marking X X') (y : Marking Y Y') (z : Marking Z Z')
    (p : i ≫ y.hom = x.hom ≫ i') (q : j ≫ z.hom = y.hom ≫ j') :
    FactorsThroughExtension a b (r.rename x) (v.rename z) i' j' := by
  obtain ⟨_, e, f⟩ := h
  refine ⟨_, ?_, f.across y z _ q⟩
  have := (e.post y).pre x
  rwa [p, Iso.inv_hom_id_assoc] at this

lemma pull [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra]
    (h : FactorsThroughExtension a b r v i j)
    {x : AlgebraIso A' A} {y : AlgebraIso B' B} {z : AlgebraIso C' C} {w : AlgebraIso D' D}
    (kx : ZigzagIso x) (ky : ZigzagIso y) (kz : ZigzagIso z) (kw : ZigzagIso w)
    (xa : x.hom ≫ a = a' ≫ z.hom)
    (yb : y.hom ≫ b = b' ≫ w.hom) :
    FactorsThroughExtension a' b' (r.pull x.hom y.hom) (v.pull z.hom w.hom) i j := by
  obtain ⟨_, p, q⟩ := h
  exact ⟨_, p.pull kx ky kz kw xa yb, q.pull ..⟩

end FactorsThroughExtension

end

end OAI.CategoryTheory.HorizontalBar

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho
open DG.DerivedBimodule BimoduleClass

variable {X Y J E X' Y' J' E' : BarAlgebra} {D D' : BigradedDG.Morita.DGAlgebra}
variable [HasUniversalBars]

def cographClass (g : DerivedHom Y E) : BimoduleClass E.rev Y (E.obj 1) :=
  (unit E).restrictRight g

namespace cographClass

lemma left (g : DerivedHom Y E) : (cographClass g).left = 𝟙 _ := by
  rw [cographClass, left_restrictRight, left_unit]

lemma right (g : DerivedHom Y E) : (cographClass g).right = evalOne g := by
  rw [cographClass, right_restrictRight, right_unit, comp_id]

lemma extTensor (g : DerivedHom Y E) (g' : DerivedHom Y' E') :
    (cographClass g).extTensor (cographClass g') = cographClass (g ⊗ₘ g') := by
  rw [cographClass, cographClass, extTensor_restrictRight, extTensor_unit]
  rfl

lemma swap_graphClass (g : DerivedHom Y E) :
    (graphClass (reverseMap g)).swap = cographClass g := by
  rw [graphClass, swap_restrictLeft, swap_unit, reverseMap_twice]
  rfl

end cographClass

/-- A regular restricted along a cospan. -/
def restrictedRegular (f : DerivedHom X E) (g : DerivedHom Y E) : BimoduleClass X.rev Y (E.obj 1) :=
  (graphClass f).restrictRight g

namespace restrictedRegular

lemma left (f : DerivedHom X E) (g : DerivedHom Y E) :
    (restrictedRegular f g).left = evalOne f := by
  rw [restrictedRegular, left_restrictRight, graphClass.left]

lemma right (f : DerivedHom X E) (g : DerivedHom Y E) :
    (restrictedRegular f g).right = evalOne g := by
  rw [restrictedRegular, right_restrictRight, graphClass.right, comp_id]

lemma extTensor (f : DerivedHom X E) (g : DerivedHom Y E) (f' : DerivedHom X' E')
    (g' : DerivedHom Y' E') :
    (restrictedRegular f g).extTensor (restrictedRegular f' g') = restrictedRegular (f ⊗ₘ f')
      (g ⊗ₘ g') := by
  rw [restrictedRegular, restrictedRegular, extTensor_restrictRight, graphClass.extTensor]
  rfl

lemma isComposite (f : DerivedHom X E) (g : DerivedHom Y E) :
    IsComposite (graphClass f) (cographClass g) (restrictedRegular f g) (𝟙 _) (𝟙 _) := by
  have h := (IsComposite.unit_right (graphClass f)).restrictRight g
  rw [graphClass.right] at h
  exact h

end restrictedRegular

lemma IsComposite.cographClass (s : BimoduleClass Y E D) (l : DerivedHom J E) :
    IsComposite s (cographClass l) (s.restrictRight l) (𝟙 _) s.right :=
  (IsComposite.unit_right s).restrictRight _

lemma IsComposite.graphClass (s : BimoduleClass E.rev Y D) (r : DerivedHom J E) :
    IsComposite (graphClass r) s (s.restrictLeft (reverseMap r)) s.left (𝟙 _) :=
  (IsComposite.unit_left s).restrictLeft _

lemma IsRightExtension.cographClass
    {s : BimoduleClass Y.rev X D} {t : BimoduleClass E.rev X D'}
    {g : DerivedHom Y E} {i : DerivedHom D D'}
    (h : IsRightExtension (reverseMap g) s.swap t.swap i) :
    IsComposite (cographClass g) s t t.left i := by
  have := h.isComposite.flip
  rwa [cographClass.swap_graphClass, swap_swap, swap_swap] at this

/-- The bridge sits above a deck arrow. -/
structure ComparisonSquare (l : DerivedHom J X) (r : DerivedHom J Y) (f : DerivedHom X E)
    (g : DerivedHom Y E)
    (d : BimoduleClass X.rev Y D) (deck : DerivedHom D (E.obj 1)) : Prop where
  commute : l ≫ f = r ≫ g
  isComposite : IsComposite (cographClass l) (graphClass r) d d.left d.right
  isClassMap : IsClassMap d (restrictedRegular f g) deck

namespace ComparisonSquare

variable {l : DerivedHom J X} {r : DerivedHom J Y} {f : DerivedHom X E} {g : DerivedHom Y E}
    {d : BimoduleClass X.rev Y D} {deck : DerivedHom D (E.obj 1)}

lemma left (p : ComparisonSquare l r f g d deck) : d.left ≫ deck = evalOne f := by
  rw [p.isClassMap.left, restrictedRegular.left]

lemma right (p : ComparisonSquare l r f g d deck) : d.right ≫ deck = evalOne g := by
  rw [p.isClassMap.right, restrictedRegular.right]

lemma bc [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra]
    (p : ComparisonSquare l r f g d deck) :
    DerivedBaseChange (evalOne r) (evalOne l) d.right d.left := by
  rw [←cographClass.right l, ←graphClass.left]
  exact p.isComposite.bc

lemma extTensor {l' : DerivedHom J' X'} {r' : DerivedHom J' Y'} {f' : DerivedHom X' E'}
    {g' : DerivedHom Y' E'}
    {d' : BimoduleClass X'.rev Y' D'} {deck' : DerivedHom D' (E'.obj 1)}
    (p : ComparisonSquare l r f g d deck)
    (p' : ComparisonSquare l' r' f' g' d' deck') :
    ComparisonSquare (l ⊗ₘ l') (r ⊗ₘ r') (f ⊗ₘ f') (g ⊗ₘ g') (d.extTensor d') (deck ⊗ₘ deck') := by

  constructor
  · rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, p.commute, p'.commute]
  · rw [←cographClass.extTensor, ←graphClass.extTensor, left_extTensor, right_extTensor]
    exact p.isComposite.extTensor p'.isComposite
  · rw [←restrictedRegular.extTensor]
    exact p.isClassMap.extTensor p'.isClassMap

lemma make [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra]
    (c : l ≫ f = r ≫ g) :
    ∃ (D : BigradedDG.Morita.DGAlgebra) (d : BimoduleClass X.rev Y D)
      (deck : DerivedHom D (E.obj 1)), ComparisonSquare l r f g d deck := by
  obtain ⟨D, d, _, _, p⟩ := IsComposite.exists_composite (cographClass l) (graphClass r)
  have a := p.left
  have b := p.right
  rw [cographClass.left, id_comp] at a
  rw [graphClass.right, id_comp] at b
  rw [a, b] at p
  let m := l ≫ f
  have h := (IsClassMap.unit_pull f).restrictRight l
  rw [restrictRight_pull] at h
  have i := (IsClassMap.unit_pull g).restrictLeft (reverseMap r)
  rw [restrictLeft_pull, ←reverseMap_comp, ←c] at i
  have i' :
      IsClassMap (graphClass r) ((cographClass g).restrictLeft (reverseMap m)) (evalOne g) := by
    rw [cographClass]

    rw [←pull_right, restrictLeft_pull, comp_id]
    exact i

  obtain ⟨_, _, _, _, t⟩ :=
    IsComposite.exists_composite ((graphClass f).restrictRight m) (graphClass r)
  obtain ⟨_, _, _, _, t'⟩ :=
    IsComposite.exists_composite ((graphClass f).restrictRight m) ((cographClass g).restrictLeft (reverseMap m))
  obtain ⟨_, w, _⟩ := p.move_left t h
  obtain ⟨_, w', _⟩ := t.move_right t' i'
  obtain ⟨_, w'', _⟩ := (restrictedRegular.isComposite f g).switch m t'
  exact ⟨D, d, _, c, p, w.comp (w'.comp w'')⟩

end ComparisonSquare

end

end OAI.CategoryTheory.HorizontalBar
