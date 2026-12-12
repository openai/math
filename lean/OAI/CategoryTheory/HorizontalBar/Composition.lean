import OAI.CategoryTheory.HorizontalBar.BaseChange
import OAI.CategoryTheory.HorizontalBar.MarkedBimodules

/-!
Composition of marked bimodule classes records both inclusions and satisfies associativity and unit
laws.
-/

/-! Composition as a relation involving placements. -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' : BigradedDG.Morita.DGAlgebra}
open BimoduleClass
variable [HasUniversalBars]
attribute [local irreducible] Realization.functor

def RepresentsComposite (a : MarkedBimodule A B X) (b : MarkedBimodule B.rev C Y)
    (t : BimoduleClass A C Z)
    (i : DerivedHom X Z) (j : DerivedHom Y Z) : Prop :=
  ∃ e : Marking (barTensor a.bimodule b.bimodule).vertex Z,
    (ofBimodule (barTensor a.bimodule b.bimodule)).rename e = t ∧
    ho (barTensor.inLeft a.bimodule b.bimodule) ≫ e.hom = a.marking.hom ≫ i ∧
    ho (barTensor.inRight a.bimodule b.bimodule) ≫ e.hom = b.marking.hom ≫ j

def IsComposite (r : BimoduleClass A B X) (s : BimoduleClass B.rev C Y) (t : BimoduleClass A C Z)
    (i : DerivedHom X Z) (j : DerivedHom Y Z) : Prop :=
  ∀ (a : MarkedBimodule A B X) (b : MarkedBimodule B.rev C Y),
    a.bimoduleClass = r → b.bimoduleClass = s → RepresentsComposite a b t i j

variable {r : BimoduleClass A B X} {s : BimoduleClass B.rev C Y} {t : BimoduleClass A C Z}
variable {i : DerivedHom X Z} {j : DerivedHom Y Z}

namespace RepresentsComposite

variable {a a' : MarkedBimodule A B X} {b b' : MarkedBimodule B.rev C Y}

lemma step (ea : a.WeakEquiv a') (eb : b.WeakEquiv b') :
    RepresentsComposite a b t i j ↔ RepresentsComposite a' b' t i j := by
  obtain ⟨u, x, h⟩ := ea
  obtain ⟨v, y, k⟩ := eb
  let f : barTensor a.bimodule b.bimodule ⟶ barTensor a'.bimodule b'.bimodule := barTensor.map u v
  have wf : WeakEq f := barTensor.map_weakEq u v (.id _) x y
  let e : Marking _ _ := (show WeakEq (f.app 0 0) from wf).isoHo
  have p : (ofBimodule _).rename e = ofBimodule _ := rename_weakEq f wf
  have l : ho (barTensor.inLeft a.bimodule b.bimodule) ≫ e.hom =
      ho (u.app 0 0) ≫ ho (barTensor.inLeft a'.bimodule b'.bimodule) := by
    change _ ≫ ho ((barTensor.map u v).app _ _) = _
    rw [←ho_comp, barTensor.inLeft_map, ho_comp]
  have r : ho (barTensor.inRight a.bimodule b.bimodule) ≫ e.hom =
      ho (v.app 0 0) ≫ ho (barTensor.inRight a'.bimodule b'.bimodule) := by
    change _ ≫ ho ((barTensor.map u v).app _ _) = _
    rw [←ho_comp, barTensor.inRight_map, ho_comp]
  have := (show WeakEq (u.app 0 0) from x).isIso
  have := (show WeakEq (v.app 0 0) from y).isIso
  constructor
  · rintro ⟨d, p', l', r'⟩
    refine ⟨e.symm.trans d, by rw [←rename_rename, ←p, rename_cancel, p'], ?_, ?_⟩
    · rw [←cancel_epi (ho (u.app 0 0)), ←assoc, ←l, assoc, Iso.trans_hom,
        Iso.symm_hom, Iso.hom_inv_id_assoc, l', ←h, assoc]

    · rw [←cancel_epi (ho (v.app 0 0)), ←assoc, ←r, assoc, Iso.trans_hom,
        Iso.symm_hom, Iso.hom_inv_id_assoc, r', ←k, assoc]
  · rintro ⟨d, p', l', r'⟩
    refine ⟨e.trans d, by rw [←rename_rename, p, p'], ?_, ?_⟩
    · rw [Iso.trans_hom, ←assoc, l, assoc, l', ←h, assoc]
    · rw [Iso.trans_hom, ←assoc, r, assoc, r', ←k, assoc]

lemma isComposite (h : RepresentsComposite a b t i j) :
    IsComposite a.bimoduleClass b.bimoduleClass t i j := by
  rintro c d ea eb
  refine (via (fun p => RepresentsComposite p d t i j)
    (fun _ _ e => step e (.refl _)) ea).mpr ?_
  exact (via (fun p => RepresentsComposite a p t i j)
    (fun _ _ e => step (.refl _) e) eb).mpr h

end RepresentsComposite

namespace IsComposite

lemma barTensor (M : Bimodule A B) (N : Bimodule B.rev C) :
    IsComposite (ofBimodule M) (ofBimodule N) (ofBimodule (HorizontalBar.barTensor M N))
      (ho (barTensor.inLeft M N)) (ho (barTensor.inRight M N)) :=
  RepresentsComposite.isComposite ⟨.refl _, rename_refl _, (comp_id _).trans (id_comp _).symm,
    (comp_id _).trans (id_comp _).symm⟩

lemma change (h : IsComposite r s t i j)
    (x : Marking X X') (y : Marking Y Y') (z : Marking Z Z')
    {k : DerivedHom X' Z'} {l : DerivedHom Y' Z'}
    (e : i ≫ z.hom = x.hom ≫ k) (f : j ≫ z.hom = y.hom ≫ l) :
    IsComposite (r.rename x) (s.rename y) (t.rename z) k l := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, rfl⟩ := represented s

  obtain ⟨d, p, h, g⟩ := h a b rfl rfl
  refine RepresentsComposite.isComposite (a := a.rename x) (b := b.rename y)
    ⟨d.trans z, ?_, ?_, ?_⟩
  · exact (rename_rename _ d z).symm.trans (congrArg (·.rename z) p)
  · change _ ≫ d.hom ≫ z.hom = (a.marking.hom ≫ x.hom) ≫ k
    erw [←assoc, h, assoc, e, assoc]
  · change _ ≫ d.hom ≫ z.hom = (b.marking.hom ≫ y.hom) ≫ l
    erw [←assoc, g, assoc, f, assoc]

lemma pre_left (h : IsComposite r s t i j) (e : Marking X X') :
    IsComposite (r.rename e) s t (e.inv ≫ i) j := by
  simpa only [rename_refl] using h.change e (.refl _) (.refl _)
    (k := e.inv ≫ i) (l := j)
    (by rw [Iso.hom_inv_id_assoc]; exact comp_id _) ((comp_id _).trans (id_comp _).symm)

lemma pre_right (h : IsComposite r s t i j) (e : Marking Y Y') :
    IsComposite r (s.rename e) t i (e.inv ≫ j) := by
  simpa only [rename_refl] using h.change (.refl _) e (.refl _)
    (k := i) (l := e.inv ≫ j)
    ((comp_id _).trans (id_comp _).symm) (by rw [Iso.hom_inv_id_assoc]; exact comp_id _)

lemma post (h : IsComposite r s t i j) (e : Marking Z Z') :
    IsComposite r s (t.rename e) (i ≫ e.hom) (j ≫ e.hom) := by
  simpa only [rename_refl] using h.change (.refl _) (.refl _) e
    (k := i ≫ e.hom) (l := j ≫ e.hom) (id_comp _).symm (id_comp _).symm

lemma on_ofBimodule (M : Bimodule A B) (N : Bimodule B.rev C) {i : DerivedHom M.vertex Z}
    {j : DerivedHom N.vertex Z} :
    IsComposite (ofBimodule M) (ofBimodule N) t i j ↔
      ∃ e : Marking (HorizontalBar.barTensor M N).vertex Z,
        (ofBimodule (HorizontalBar.barTensor M N)).rename e = t ∧
        ho (barTensor.inLeft M N) ≫ e.hom = i ∧ ho (barTensor.inRight M N) ≫ e.hom = j := by
  constructor
  · intro h
    obtain ⟨e, g, k, l⟩ := h (MarkedBimodule.here M) (MarkedBimodule.here N) rfl rfl
    exact ⟨e, g, k.trans (id_comp _), l.trans (id_comp _)⟩
  · rintro ⟨e, rfl, rfl, rfl⟩
    exact (IsComposite.barTensor _ _).post _

lemma exists_composite (r : BimoduleClass A B X) (s : BimoduleClass B.rev C Y) :
    ∃ (Z : BigradedDG.Morita.DGAlgebra) (t : BimoduleClass A C Z), ∃ i j,
      IsComposite r s t i j := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, rfl⟩ := represented s
  rw [as_rename a, as_rename b]
  exact ⟨_, _, _, _, ((IsComposite.barTensor a.bimodule b.bimodule).pre_left a.marking).pre_right
      b.marking⟩

lemma unique {t' : BimoduleClass A C Z'} {i' : DerivedHom X Z'} {j' : DerivedHom Y Z'}
    (h : IsComposite r s t i j) (g : IsComposite r s t' i' j') :
    ∃ e : Marking Z Z', t.rename e = t' ∧ i ≫ e.hom = i' ∧ j ≫ e.hom = j' := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, rfl⟩ := represented s
  obtain ⟨d, p, v, w⟩ := h a b rfl rfl
  obtain ⟨d', p', v', w'⟩ := g a b rfl rfl
  refine ⟨d.symm.trans d', by rw [←rename_rename, ←p, rename_cancel, p'], ?_, ?_⟩
  · rw [←cancel_epi a.marking.hom, ←assoc, ←v, assoc, Iso.trans_hom, Iso.symm_hom,
        Iso.hom_inv_id_assoc, v']

  · rw [←cancel_epi b.marking.hom, ←assoc, ←w, assoc, Iso.trans_hom, Iso.symm_hom,
        Iso.hom_inv_id_assoc, w']

lemma induction
    {P : ∀ {X Y Z : BigradedDG.Morita.DGAlgebra}, BimoduleClass A B X → BimoduleClass B.rev C Y →
        BimoduleClass A C Z →
      DerivedHom X Z → DerivedHom Y Z → Prop}
    (sew : ∀ M N, P (ofBimodule M) (ofBimodule N) (ofBimodule (HorizontalBar.barTensor M N))
      (ho (barTensor.inLeft M N)) (ho (barTensor.inRight M N)))
    (change : ∀ {X Y Z X' Y' Z' : BigradedDG.Morita.DGAlgebra}
      {r : BimoduleClass A B X} {s : BimoduleClass B.rev C Y} {t : BimoduleClass A C Z}
      {i : DerivedHom X Z} {j : DerivedHom Y Z}
      (x : Marking X X') (y : Marking Y Y') (z : Marking Z Z')
      {k : DerivedHom X' Z'} {l : DerivedHom Y' Z'},
      i ≫ z.hom = x.hom ≫ k → j ≫ z.hom = y.hom ≫ l →
      P r s t i j → P (r.rename x) (s.rename y) (t.rename z) k l)
    (h : IsComposite r s t i j) :
    P r s t i j := by
  obtain ⟨a, rfl⟩ := represented r
  obtain ⟨b, rfl⟩ := represented s
  obtain ⟨z, e, f, g⟩ := h a b rfl rfl
  rw [←e, as_rename a, as_rename b]
  exact change a.marking b.marking z f g (sew ..)

lemma left (h : IsComposite r s t i j) : r.left ≫ i = t.left := by
  refine IsComposite.induction (P := fun r _ t i _ => r.left ≫ i = t.left) ?_ ?_ h
  · intro M N
    rw [left_ofBimodule, left_ofBimodule]
    exact barTensor.legL M N
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e _ ih
    rw [left_rename, left_rename, assoc, ←e, ←assoc, ih]

/-! ## Reflection -/

private lemma flip_barTensor (M : Bimodule A B) (N : Bimodule B.rev C) :
    IsComposite (ofBimodule N.swap) (ofBimodule M.swap)
      (ofBimodule (HorizontalBar.barTensor M N).swap)
      (ho (barTensor.inRight M N)) (ho (barTensor.inLeft M N)) := by
  obtain ⟨e, z, h⟩ := markedZigzag (barTensor.reflection M N)
  refine (on_ofBimodule ..).mpr ⟨e.symm, by erw [←z, rename_cancel], ?_, ?_⟩
  · change ho (inLeft _ _ ≫ _) ≫ e.inv = ho (inRight _ _ ≫ _)
    have d : inRight M.vertex N.vertex ≫ (β_ _ _).hom = inLeft _ _ := by
      unfold inRight inLeft
      monoidal_diagram_light
    erw [←d, assoc, ho_comp, assoc, ←h, assoc, Iso.hom_inv_id, comp_id, ←ho_comp]; rfl

  · change ho (inRight _ _ ≫ _) ≫ e.inv = ho (inLeft _ _ ≫ _)
    have d : inLeft M.vertex N.vertex ≫ (β_ _ _).hom = inRight _ _ := by
      unfold inLeft inRight
      monoidal_diagram_light
    erw [←d, assoc, ho_comp, assoc, ←h, assoc, Iso.hom_inv_id, comp_id, ←ho_comp]; rfl

lemma flip (h : IsComposite r s t i j) : IsComposite s.swap r.swap t.swap j i := by
  refine IsComposite.induction (P := fun r s t i j => IsComposite s.swap r.swap t.swap j i)
    flip_barTensor ?_ h
  intro _ _ _ _ _ _ _ _ _ _ _ x y z _ _ e f ih
  rw [swap_rename, swap_rename, swap_rename]
  exact ih.change y x z f e

lemma right (h : IsComposite r s t i j) : s.right ≫ j = t.right := by
  have g := h.flip.left
  rw [BimoduleClass.left, swap_swap, BimoduleClass.left, swap_swap] at g
  exact g

/-! ## Unit -/

private lemma right_unit_ofBimodule (M : Bimodule A B) :
    IsComposite (ofBimodule M) (unit B) (ofBimodule M) (𝟙 _) M.legR := by
  obtain ⟨e, h, g⟩ := markedZigzag (barTensor.right_identity M)
  rw [ho_id, id_comp] at g
  refine (on_ofBimodule M (regular B)).mpr
    ⟨e.symm, by rw [←h, rename_cancel], ?_, ?_⟩
  · rw [←g, Iso.symm_hom, Iso.hom_inv_id]
  · rw [←barTensor.regular_leg, ←g, Iso.symm_hom, assoc, Iso.hom_inv_id, comp_id]

lemma unit_right (r : BimoduleClass A B X) :
    IsComposite r (unit B) r (𝟙 _) r.right := by
  obtain ⟨a, rfl⟩ := represented r
  rw [as_rename a, right_rename, right_ofBimodule]
  have h := ((right_unit_ofBimodule a.bimodule).post a.marking).pre_left a.marking
  rwa [id_comp, Iso.inv_hom_id] at h

lemma unit_left (s : BimoduleClass B.rev C Y) :
    IsComposite (unit B) s s s.left (𝟙 _) := by
  have h := (unit_right s.swap).flip
  rwa [swap_unit, swap_swap] at h

open DG.DerivedBimodule

lemma bc [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra]
    (h : IsComposite r s t i j) :
    DerivedBaseChange s.left r.right j i := by
  refine IsComposite.induction (P := fun r s _ i j => DerivedBaseChange s.left r.right j i) ?_ ?_ h
  · intro M N
    rw [right_ofBimodule, left_ofBimodule]
    exact barTensor.seam M N
  · intro _ _ _ _ _ _ r s _ _ _ x y z k l e f g
    rw [right_rename, left_rename]
    refine g.pre ⟨.refl _, y.symm, ?_⟩ ⟨x.symm, z.symm, ?_⟩ ?_ ?_
    · change (s.left ≫ _) ≫ _ = 𝟙 _ ≫ _
      rw [assoc, Iso.symm_hom, Iso.hom_inv_id, comp_id, id_comp]
    · change k ≫ z.inv = x.inv ≫ _
      rw [←cancel_mono z.hom, assoc, Iso.inv_hom_id, comp_id, assoc, e, Iso.inv_hom_id_assoc]
    · change (r.right ≫ _) ≫ x.inv = 𝟙 _ ≫ _
      rw [assoc, Iso.hom_inv_id, comp_id, id_comp]
    · change l ≫ z.inv = y.inv ≫ _
      rw [←cancel_mono z.hom, assoc, Iso.inv_hom_id, comp_id, assoc, f, Iso.inv_hom_id_assoc]

lemma balance [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra]
    (h : IsComposite r s t i j) :
    s.left ≫ j = r.right ≫ i := h.bc.comm

lemma preservesAdNilpotence_left [RealizationBaseChange] (h : IsComposite r s t i j) :
    PreservesAdNilpotence i := by
  refine IsComposite.induction (P := fun _ _ _ i _ => PreservesAdNilpotence i)
    barTensor.preservesAdNilpotence_inLeft ?_ h
  intro _ _ _ _ _ _ _ _ _ _ _ x _ z k _ e _ g

  have := (PreservesAdNilpotence.iso x.inv).comp (g.comp (PreservesAdNilpotence.iso z.hom))
  rwa [e, Iso.inv_hom_id_assoc] at this

lemma preservesAdNilpotence_right [RealizationBaseChange] (h : IsComposite r s t i j) :
    PreservesAdNilpotence j :=
  h.flip.preservesAdNilpotence_left

lemma joint (h : IsComposite r s t i j) :
    ∃ g : DerivedHom (X ⊗ Y) Z, inLeft _ _ ≫ g = i ∧ inRight _ _ ≫ g = j := by
  refine IsComposite.induction (P := fun _ _ _ i j =>
    ∃ g : DerivedHom (_ ⊗ _) _, inLeft _ _ ≫ g = i ∧ inRight _ _ ≫ g = j) ?_ ?_ h
  · intro M N
    refine ⟨ho (barTensor.joint M N), ?_, ?_⟩
    · rw [←ho_inLeft, ←ho_comp]; rfl
    · rw [←ho_inRight, ←ho_comp]; rfl
  · intro _ _ _ _ _ _ _ _ _ _ _ x y z _ _ e f ih
    obtain ⟨g, k, l⟩ := ih
    refine ⟨(x.inv ⊗ₘ y.inv) ≫ g ≫ z.hom, ?_, ?_⟩
    · rw [←assoc, inLeft_to, assoc, ←assoc _ g, k, e, Iso.inv_hom_id_assoc]
    · rw [←assoc, inRight_to, assoc, ←assoc _ g, l, f, Iso.inv_hom_id_assoc]

/-! ## Change of vertex -/

variable [RealizationBaseChange] [HasCofModel BigradedDG.Morita.DGAlgebra]
variable {r' : BimoduleClass A B X'} {t' : BimoduleClass A C Z'}
variable {f : DerivedHom X X'}
variable {i' : DerivedHom X' Z'}

private lemma move_ofBimodule
    {N : Bimodule B.rev C} {j : DerivedHom N.vertex Z} {j' : DerivedHom N.vertex Z'}
    (a : IsClassMap r r' f)
    (h : IsComposite r (ofBimodule N) t i j)
    (g : IsComposite r' (ofBimodule N) t' i' j') :
    ∃ k : DerivedHom Z Z', IsClassMap t t' k ∧ DerivedBaseChange f i i' k ∧ j ≫ k = j' := by
  induction a generalizing Z Z' with
  | rename r e =>
    have d := h.pre_left e
    obtain ⟨z, p, l, b⟩ := d.unique g
    rw [←p]
    exact ⟨z.hom, .rename .., .horiz (by infer_instance) (by infer_instance)
      (by rw [←l,assoc,Iso.hom_inv_id_assoc]),b⟩
  | @comp _ _ _ _ q _ _ _ _ _ a b =>
    obtain ⟨_, _, _, _, d⟩ := exists_composite q (ofBimodule N)
    obtain ⟨k, kc, ka, kb⟩ := a h d
    obtain ⟨l, lc, la, lb⟩ := b d g
    exact ⟨_, kc.comp lc, ka.horizontal la, by rw [←assoc, kb, lb]⟩
  | @map M M' u =>
    obtain ⟨z, p, a, b⟩ := (on_ofBimodule M N).mp h
    obtain ⟨z', p', a', b'⟩ := (on_ofBimodule M' N).mp g
    rw [←p, ←p', ←a, ←a', ←b, ←b']

    let w := barTensor.map u (𝟙 N)
    refine ⟨z.inv ≫ ho (w.app 0 0) ≫ z'.hom,
      (IsClassMap.back _ z).comp ((IsClassMap.map w).comp (.rename ..)), ?_, ?_⟩
    · refine (DerivedBaseChange.strict (barTensor.isBaseChange_inLeft u (𝟙 N) (.id _)
            (.id _)).bc).vertical ?_
      exact .vert (by infer_instance) (by infer_instance)
        (Iso.hom_inv_id_assoc z _).symm
    · unfold w
      rw [assoc, Iso.hom_inv_id_assoc, ←assoc, ←ho_comp, barTensor.inRight_map, Bimodule.id_app,
          id_comp]

lemma move_left {j' : DerivedHom Y Z'}
    (h : IsComposite r s t i j) (g : IsComposite r' s t' i' j')
    (a : IsClassMap r r' f) :
    ∃ k : DerivedHom Z Z', IsClassMap t t' k ∧ DerivedBaseChange f i i' k ∧ j ≫ k = j' := by
  obtain ⟨b, rfl⟩ := represented s
  rw [as_rename b] at h g
  have p := h.pre_right b.marking.symm
  have q := g.pre_right b.marking.symm
  rw [rename_cancel] at p q
  obtain ⟨k, u, v, w⟩ := move_ofBimodule a p q
  rw [assoc, cancel_epi] at w
  exact ⟨k, u, v, w⟩

lemma move_right {s' : BimoduleClass B.rev C Y'} {f : DerivedHom Y Y'}
    {i' : DerivedHom X Z'} {j' : DerivedHom Y' Z'}
    (h : IsComposite r s t i j) (g : IsComposite r s' t' i' j')
    (a : IsClassMap s s' f) :
    ∃ k : DerivedHom Z Z', IsClassMap t t' k ∧ DerivedBaseChange f j j' k ∧ i ≫ k = i' := by
  obtain ⟨k, d, v, w⟩ := h.flip.move_left g.flip a.swap

  have d' := d.swap
  rw [swap_swap, swap_swap] at d'
  exact ⟨k, d', v, w⟩

end IsComposite

end

end OAI.CategoryTheory.HorizontalBar

/-! ## Composition laws -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D A' B' C' D' : BarAlgebra}
variable {X Y Z W X' Y' Z' W' : BigradedDG.Morita.DGAlgebra}
attribute [local irreducible] Realization.functor

lemma ho_barTensor_inLeft [HasUniversalBars] (M : Bimodule A B) (N : Bimodule B.rev C) :
    ho (barTensor.inLeft M N) = inLeft _ _ ≫ ho (barTensor.joint M N) := by
  rw [←ho_inLeft, ←ho_comp]; rfl

lemma ho_barTensor_inRight [HasUniversalBars] (M : Bimodule A B) (N : Bimodule B.rev C) :
    ho (barTensor.inRight M N) = inRight _ _ ≫ ho (barTensor.joint M N) := by
  rw [←ho_inRight, ←ho_comp]; rfl

namespace IsComposite
open BimoduleClass

section
variable {U V : BigradedDG.Morita.DGAlgebra}

private lemma tensor_unitMap_comp (f : DerivedHom (X ⊗ Y) Z) :
    (λ_ _).inv ≫ (unitMap _ ⊗ₘ unitMap _) ≫ f = unitMap _ := InitialUnit.uniq ..

private lemma assoc_inclusions
    (a : DerivedHom (X ⊗ Y) W) (b : DerivedHom (Y ⊗ Z) V)
    (c : DerivedHom (W ⊗ Z) U) (d : DerivedHom (X ⊗ V) X')
    (e : Marking U X')
    (h : a ▷ₘ _ ≫ c ≫ e.hom = (α_ _ _ _).hom ≫ _ ◁ₘ b ≫ d) :
    (inLeft _ _ ≫ a) ≫ (inLeft _ _ ≫ c) ≫ e.hom = inLeft _ _ ≫ d ∧
    (inRight _ _ ≫ a) ≫ (inLeft _ _ ≫ c) ≫ e.hom = (inLeft _ _ ≫ b) ≫ inRight _ _ ≫ d ∧
    (inRight _ _ ≫ c) ≫ e.hom = (inRight _ _ ≫ b) ≫ inRight _ _ ≫ d := by

  unfold inLeft inRight
  refine ⟨?_, ?_, ?_⟩
  · monoidal_diagram +ho [h, tensor_unitMap_comp b]
  · monoidal_diagram +ho [h]
  · monoidal_diagram +ho [← tensor_unitMap_comp a, h]

variable [HasUniversalBars]

private lemma barTensor_assoc_inclusions (M : Bimodule A B) (N : Bimodule B.rev C)
    (P : Bimodule C.rev D) :
    ∃ e : Marking (HorizontalBar.barTensor (HorizontalBar.barTensor M N) P).vertex
      (HorizontalBar.barTensor M (HorizontalBar.barTensor N P)).vertex,
      (ofBimodule (HorizontalBar.barTensor (HorizontalBar.barTensor M N) P)).rename e =
        ofBimodule (HorizontalBar.barTensor M (HorizontalBar.barTensor N P)) ∧
      ho (barTensor.inLeft M N) ≫ ho (barTensor.inLeft (HorizontalBar.barTensor M N) P) ≫ e.hom =
        ho (barTensor.inLeft M (HorizontalBar.barTensor N P)) ∧
      ho (barTensor.inRight M N) ≫ ho (barTensor.inLeft (HorizontalBar.barTensor M N) P) ≫ e.hom =
        ho (barTensor.inLeft N P) ≫ ho (barTensor.inRight M (HorizontalBar.barTensor N P)) ∧
      ho (barTensor.inRight (HorizontalBar.barTensor M N) P) ≫ e.hom =
        ho (barTensor.inRight N P) ≫ ho (barTensor.inRight M (HorizontalBar.barTensor N P)) := by
  obtain ⟨e, q, h⟩ := markedZigzag (barTensor.associate M N P)
  refine ⟨e, q, ?_⟩
  simp only [ho_barTensor_inLeft, ho_barTensor_inRight]
  simp only [ho_comp, ho_right, ho_assoc_hom, ho_left] at h
  exact assoc_inclusions _ _ _ _ _ ((assoc ..).symm.trans h)

lemma rotate {r : BimoduleClass A B X} {s : BimoduleClass B.rev C Y} {t : BimoduleClass C.rev D Z}
    {u : BimoduleClass A C U} {v : BimoduleClass B.rev D V} {w : BimoduleClass A D W}
    {a : DerivedHom X U} {b : DerivedHom Y U} {c : DerivedHom Y V} {d : DerivedHom Z V}
      {f : DerivedHom U W} {g : DerivedHom Z W}
    (h : IsComposite r s u a b) (k : IsComposite s t v c d) (p : IsComposite u t w f g) :
    ∃ l, IsComposite r v w (a ≫ f) l ∧ c ≫ l = b ≫ f ∧ d ≫ l = g := by
  obtain ⟨m, rfl⟩ := represented r
  obtain ⟨n, rfl⟩ := represented s
  obtain ⟨o, rfl⟩ := represented t
  obtain ⟨x, ex, h₁, h₂⟩ := h m n rfl rfl
  obtain ⟨y, ey, k₁, k₂⟩ := k n o rfl rfl
  obtain ⟨z, ez, p₁, p₂⟩ := p ⟨_, x⟩ o ((as_rename _).trans ex) rfl

  obtain ⟨e, q, r, s, t⟩ := barTensor_assoc_inclusions m.bimodule n.bimodule o.bimodule

  let R := HorizontalBar.barTensor m.bimodule (HorizontalBar.barTensor n.bimodule o.bimodule)
  let e' : Marking R.vertex W := e.symm.trans z
  have hq : (ofBimodule R).rename e' = w := by
    change (ofBimodule (HorizontalBar.barTensor m.bimodule
          (HorizontalBar.barTensor n.bimodule o.bimodule))).rename (e.symm.trans _) = _
    rw [←rename_rename, ←q, rename_cancel]; exact ez

  have sq : e.hom ≫ e'.hom = z.hom := e.hom_inv_id_assoc _
  change ho (barTensor.inLeft (HorizontalBar.barTensor m.bimodule n.bimodule) o.bimodule) ≫ z.hom =
    x.hom ≫ f at p₁
  change ho (barTensor.inRight (HorizontalBar.barTensor m.bimodule n.bimodule) o.bimodule) ≫ z.hom =
    o.marking.hom ≫ g at p₂
  let l : DerivedHom V W :=
    y.inv ≫ ho (barTensor.inRight m.bimodule (HorizontalBar.barTensor n.bimodule o.bimodule)) ≫
      e'.hom
  have hl :
      y.hom ≫ l = ho (barTensor.inRight m.bimodule (HorizontalBar.barTensor n.bimodule
            o.bimodule)) ≫ e'.hom :=
    y.hom_inv_id_assoc _
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [←hq, ←ey, as_rename m]
    exact (IsComposite.barTensor m.bimodule (HorizontalBar.barTensor n.bimodule o.bimodule)).change
      m.marking y e'
      (by rw [←r, assoc, assoc, sq, p₁, ←assoc, h₁, assoc]) hl.symm
  · rw [←cancel_epi n.marking.hom, ←assoc _ c, ←k₁, assoc, hl, ←assoc,
      ←s, assoc, assoc, sq, p₁, ←assoc, h₂, assoc]
  · rw [←cancel_epi o.marking.hom, ←assoc _ d, ←k₂, assoc, hl, ←assoc,
      ←t, assoc, sq, p₂]

lemma rotate_left {r : BimoduleClass A B X} {s : BimoduleClass B.rev C Y}
    {t : BimoduleClass C.rev D Z}
    {u : BimoduleClass A C U} {v : BimoduleClass B.rev D V} {w : BimoduleClass A D W}
    {a : DerivedHom X U} {b : DerivedHom Y U} {c : DerivedHom Y V} {d : DerivedHom Z V}
      {k : DerivedHom X W} {l : DerivedHom V W}
    (h : IsComposite r s u a b) (p : IsComposite s t v c d) (q : IsComposite r v w k l) :
    ∃ f, IsComposite u t w f (d ≫ l) ∧ a ≫ f = k ∧ b ≫ f = c ≫ l := by
  obtain ⟨f, j, r, s⟩ := p.flip.rotate h.flip q.flip
  have := j.flip
  rw [swap_swap, swap_swap, swap_swap] at this
  exact ⟨f, this, s, r⟩

end

/-! ## External tensor -/

private lemma tensor_inclusions
    (a : DerivedHom (X ⊗ Y) Z) (b : DerivedHom (X' ⊗ Y') Z')
    (c : DerivedHom ((X ⊗ X') ⊗ (Y ⊗ Y')) W)
    (e : Marking (Z ⊗ Z') W)
    (h : (a ⊗ₘ b) ≫ e.hom = tensorμ _ _ _ _ ≫ c) :
    inLeft _ _ ≫ c ≫ e.inv =
      ((inLeft _ _ ≫ a) ⊗ₘ (inLeft _ _ ≫ b)) ∧
    inRight _ _ ≫ c ≫ e.inv =
      ((inRight _ _ ≫ a) ⊗ₘ (inRight _ _ ≫ b)) := by
  unfold inLeft inRight
  constructor
  · monoidal_diagram +ho [unitMap_tensor (Ho.of Y) (Ho.of Y'), ←h, e.hom_inv_id]
  · monoidal_diagram +ho [unitMap_tensor (Ho.of X) (Ho.of X'), ←h, e.hom_inv_id]

variable [HasUniversalBars]

lemma extTensor_barTensor (M : Bimodule A B) (N : Bimodule B.rev C)
    (M' : Bimodule A' B') (N' : Bimodule B'.rev C') :
    IsComposite ((ofBimodule M).extTensor (ofBimodule M')) ((ofBimodule N).extTensor
        (ofBimodule N'))
      ((ofBimodule (HorizontalBar.barTensor M N)).extTensor
          (ofBimodule (HorizontalBar.barTensor M' N')))
      (ho (barTensor.inLeft M N) ⊗ₘ ho (barTensor.inLeft M' N'))
      (ho (barTensor.inRight M N) ⊗ₘ ho (barTensor.inRight M' N')) := by
  obtain ⟨e, q, h⟩ := markedZigzag (barTensor.extTensor_comparison M N M' N')
  rw [extTensor_ofBimodule, extTensor_ofBimodule, extTensor_ofBimodule]
  refine (on_ofBimodule (M.extTensor M') (N.extTensor N')).mpr
    ⟨e.symm, by rw [←q, rename_cancel], ?_⟩
  simp only [ho_comp, ho_tensor, ho_tensorμ] at h
  simp only [ho_barTensor_inLeft, ho_barTensor_inRight, Iso.symm_hom]
  rw [assoc, assoc _ _ e.inv]
  exact tensor_inclusions _ _ _ _ h

lemma extTensor
    {r : BimoduleClass A B X} {s : BimoduleClass B.rev C Y} {t : BimoduleClass A C Z}
    {i : DerivedHom X Z} {j : DerivedHom Y Z}
    {r' : BimoduleClass A' B' X'} {s' : BimoduleClass B'.rev C' Y'} {t' : BimoduleClass A' C' Z'}
    {i' : DerivedHom X' Z'} {j' : DerivedHom Y' Z'}
    (h : IsComposite r s t i j) (g : IsComposite r' s' t' i' j') :
    IsComposite (r.extTensor r') (s.extTensor s') (t.extTensor t') (i ⊗ₘ i') (j ⊗ₘ j') := by
  obtain ⟨m, rfl⟩ := represented r
  obtain ⟨n, rfl⟩ := represented s
  obtain ⟨m', rfl⟩ := represented r'

  obtain ⟨n', rfl⟩ := represented s'
  obtain ⟨z, e, k, l⟩ := h m n rfl rfl
  obtain ⟨z', e', k', l'⟩ := g m' n' rfl rfl
  rw [as_rename m, as_rename m', extTensor_rename, as_rename n, as_rename n', extTensor_rename,
    ←e, ←e', extTensor_rename]
  refine (extTensor_barTensor m.bimodule n.bimodule m'.bimodule n'.bimodule).change _ _ _ ?_ ?_
  · change _ ≫ (z.hom ⊗ₘ z'.hom) = (m.marking.hom ⊗ₘ m'.marking.hom) ≫ _
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, k, k']
  · change _ ≫ (z.hom ⊗ₘ z'.hom) = (n.marking.hom ⊗ₘ n'.marking.hom) ≫ _
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, l, l']

end IsComposite

end

end OAI.CategoryTheory.HorizontalBar

/-! ## Splice and take the diagonal -/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho
open DG.SimplicialTotal Realization BimoduleClass

attribute [local irreducible] functor
local notation "ice" => Functor.const HorizontalBar.SimplexOp
local notation "O" => simplex 0

namespace Realization.Diagonal

universe u v
variable {C : Type u} [Category.{v} C]

def includeFirstRow (X : Bisimplicial C) : X.obj O ⟶ diagonal X where
  app i := (X.map (degeneracy i)).app i
  naturality i j f := by
    change _ = _ ≫ (X.map f).app _ ≫ _
    rw [←assoc, ←NatTrans.comp_app, ←X.map_comp, eq_degeneracy (degeneracy i ≫ f)]
    exact (X.map _).naturality f

lemma includeFirstRow_O (X : Bisimplicial C) : (includeFirstRow X).app O = 𝟙 _ := by
  change (X.map _).app O = _
  rw [←eq_degeneracy (𝟙 O), X.map_id]; rfl

/-- Lift into slope, via degeneracy from 0. -/

def includeFirstDecalageRow (X : Bisimplicial C) : X.obj O ⟶ (decalage X).obj O where
  app i := (X.map (degeneracy (Opposite.op (OrdinalSum.join (O).unop i.unop)))).app i
  naturality i j f := by
    change _ = _ ≫ (X.map (OrdinalSum.joinMap (𝟙 (O).unop) f.unop).op).app _ ≫ _
    rw [←assoc, ←NatTrans.comp_app, ←X.map_comp, eq_degeneracy (degeneracy _ ≫ _)]
    exact (X.map _).naturality f

lemma includeFirstDecalageRow_left (X : Bisimplicial C) :
    includeFirstDecalageRow X ≫ ((early X) ≫ projectRows X).app O = 𝟙 _ := by
  ext i
  change (X.map (degeneracy _)).app i ≫ (X.map (OrdinalSum.l (O).unop i.unop).op).app i ≫ 𝟙 _ = _
  rw [comp_id, ←NatTrans.comp_app, degeneracy_face]

lemma includeFirstDecalageRow_right (X : Bisimplicial C) :
    includeFirstDecalageRow X ≫ (late X).app O = includeFirstRow X := by
  ext i
  change (X.map (degeneracy _)).app i ≫ (X.map (OrdinalSum.r (O).unop i.unop).op).app i = _
  rw [←NatTrans.comp_app, ←X.map_comp, eq_degeneracy (degeneracy _ ≫ _)]
  rfl

variable [Relative C] {T : (HorizontalBar.SimplexOp ⥤ C) ⥤ C} (v : VertexData T)

lemma zero_diagonal (X : Bisimplicial C) :
    ZigzagUnder (v.includeZero.app (X ⋙ T)) (T.map (includeFirstRow X)) := by
  let pivot := T.map (includeFirstDecalageRow X) ≫ v.includeZero.app (decalage X ⋙ T)

  let w := early X ≫ projectRows X
  have ww : WeakEq ((iteratedRealization T).map w) := by
    unfold w
    rw [Functor.map_comp]
    exact (v.rows _ (rows X)).comp (.iso _)
  have l : ZigzagUnder pivot _ := ZigzagUnder.step _ ww (by
    change (_ ≫ _) ≫ T.map (Functor.whiskerRight w T) = v.includeZero.app _
    rw [assoc, v.includeZero_nat, ←assoc]
    change (T.map _ ≫ T.map _) ≫ _ = _
    unfold w
    rw [←T.map_comp, includeFirstDecalageRow_left, T.map_id, id_comp])
  refine l.symm.trans (ZigzagUnder.step _ ( (v.columns _ (columns X)).comp
    (.iso (T.map (SimplicialTotal.constantComparison T (diagonal X)) ≫ v.constantIso.app _))) ?_)
  change (_ ≫ _) ≫ T.map (Functor.whiskerRight _ T) ≫ _ = _
  rw [assoc, v.includeZero_nat_assoc]
  erw [v.includeZero_nat_assoc, v.includeZero_constantIso, comp_id]
  change T.map _ ≫ T.map _ ≫ 𝟙 _ = _
  rw [comp_id, ←T.map_comp, includeFirstDecalageRow_right]

end Realization.Diagonal

variable {A B C : BarAlgebra}

lemma IsComposite.via_joint [HasUniversalBars] {M : Bimodule A B} {N : Bimodule B.rev C}
    {P : Bimodule A C} {X : BigradedDG.Morita.DGAlgebra}
    {c : X ⟶ M.vertex ⊗ N.vertex} {q : X ⟶ P.vertex}
    (h : MarkedZigzag (HorizontalBar.barTensor M N) P (c ≫ barTensor.joint M N) q)
    {i : M.vertex ⟶ X} {j : N.vertex ⟶ X}
    (l : i ≫ c = inLeft _ _) (r : j ≫ c = inRight _ _) :
    IsComposite (ofBimodule M) (ofBimodule N) (ofBimodule P) (ho (i ≫ q)) (ho (j ≫ q)) := by
  obtain ⟨e, a, b⟩ := markedZigzag h
  rw [ho_comp, ho_comp, ←b, ←assoc, ←ho_comp, ←assoc, l,
    ← assoc (ho j), ←ho_comp, ←assoc j, r, ←a]
  exact (IsComposite.barTensor M N).post _

namespace DiagonalComposition
variable {M : Bimodule A B} {Y : SimplicialBimodule B.rev C} {Z : BisimplicialBimodule A C}

local notation "Y0" => row Y 0 0
local notation "base" => Z.flip.obj O
local notation "Z0" => row base 0 0
local notation "diag" => diagonal Z.flip

def includeColumn (Z : BisimplicialBimodule A C) :
    row (Z.flip.obj O) 0 0 ⟶ row (diagonal Z.flip) 0 0 :=
  Functor.whiskerRight (Diagonal.includeFirstRow Z.flip) _

lemma includeColumn_zero :
    includeZero Z0 ≫ functor.map (includeColumn Z) = includeZero (row diag 0 0) := by
  rw [includeZero_map]
  change ((Diagonal.includeFirstRow Z.flip).app O).app 0 0 ≫ _ = _
  rw [Diagonal.includeFirstRow_O]
  exact id_comp _

variable (d : BarFamily ((ice).obj M) Y Z)

def realizedFamily := realizeFamily d (constantModel M) (realizationModel Y)

lemma markedZigzag [HasUniversalBars] :
    MarkedZigzag (barTensor M (realizeBimodule Y)) (realizeBimodule diag)
      ((realizedFamily d).cut 0 0 0 0 rfl ≫ barTensor.joint _ _)
      (functor.map (includeColumn Z)) := by
  have l := barTensor.via M (realizeBimodule Y) (realizedFamily d) (𝟙 _) (id_comp _)
  have r := MarkedZigzag.tie (𝟙 _) (Diagonal.zero_diagonal (vertexData A C) Z.flip)
  rw [id_comp] at l
  rw [id_comp, id_comp] at r
  exact l.symm.trans r

lemma inLeftCut (i : M.vertex ⟶ (corner Z).vertex)
    (l : i ≫ (d.presentation O).cut 0 0 0 0 rfl = inLeft _ _) :
    (i ≫ includeZero Z0) ≫ (realizedFamily d).cut 0 0 0 0 rfl = inLeft _ _ := by
  rw [assoc, realizedFamily]
  erw [realizeFamily_includeBimoduleZero d (constantModel M) (realizationModel Y) 0 0 0 0 rfl
    (includeZeroConstantComparison _) (includeZeroIdentityComparison _)]
  rw [←assoc, l, inLeft_to]
  exact id_comp _

lemma inRightCut (j : Y0 ⟶ Z0)
    (r : ∀ p, j.app p ≫ (d.presentation p).cut 0 0 0 0 rfl = inRight _ _) :
    functor.map j ≫ (realizedFamily d).cut 0 0 0 0 rfl = inRight _ _ :=
  ((CompatibleMap.map j).seq (RealizeFamily.cut_compatible d (constantModel M)
        (realizationModel Y) 0 0 0 0 rfl)).unique
    (CompatibleMap.rightInclusion (Realization.constantComparison M.vertex) (identityComparison Y0))
      r

lemma isComposite [HasUniversalBars] (i : M.vertex ⟶ (corner Z).vertex)
    (j : Y0 ⟶ Z0)
    (l : i ≫ (d.presentation O).cut 0 0 0 0 rfl = inLeft _ _)
    (r : ∀ p, j.app p ≫ (d.presentation p).cut 0 0 0 0 rfl = inRight _ _) :
    IsComposite (ofBimodule M) (ofBimodule (realizeBimodule Y)) (ofBimodule (realizeBimodule diag))
      (ho (i ≫ includeZero (row diag 0 0)))
      (ho (functor.map (j ≫ includeColumn Z))) := by
  rw [←includeColumn_zero, ←assoc, functor.map_comp]
  exact IsComposite.via_joint (DiagonalComposition.markedZigzag d) (inLeftCut d _ l)
    (inRightCut d _ r)

end DiagonalComposition

end

end OAI.CategoryTheory.HorizontalBar
