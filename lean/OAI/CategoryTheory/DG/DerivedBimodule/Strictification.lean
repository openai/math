import OAI.CategoryTheory.DG.ProjectiveCofibrations
import OAI.CategoryTheory.DG.RightRoof

/-!
Strict arrow diagrams represent derived squares and composable pairs under a cofibrant model
hypothesis.
-/

/-! Just arrow diagrams `Fin 2 ⥤ C`, their derived arrows, and comparisons of their shapes in
`Ho C`. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category

universe v u

abbrev ArrowDiagram (C : Type u) [Category.{v} C] := Fin 2 ⥤ C

section Cat

variable {C : Type u} [Category.{v} C]

abbrev arrowDiagram {X Y : C} (f : X ⟶ Y) : ArrowDiagram C := ComposableArrows.mk₁ f

abbrev ArrowDiagram.run (s : ArrowDiagram C) : s.obj 0 ⟶ s.obj 1 :=
  s.map (homOfLE (by decide))

abbrev ArrowDiagram.homMk {s t : ArrowDiagram C}
    (u : s.obj 0 ⟶ t.obj 0) (v : s.obj 1 ⟶ t.obj 1)
    (comm : s.run ≫ v = u ≫ t.run) :
    s ⟶ t := ComposableArrows.homMk₁ u v comm

lemma ArrowDiagram.comm {s t : ArrowDiagram C} (h : s ⟶ t) :
    s.run ≫ h.app 1 = h.app 0 ≫ t.run :=
  h.naturality _

variable [Relative C]

lemma ArrowDiagram.commHo {s t : ArrowDiagram C} (d : DerivedHom s t) :
    ho s.run ≫ hoEval 1 d = hoEval 0 d ≫ ho t.run :=
  (hoEval_natural _ d).symm

end Cat

namespace DerivedBimodule

variable {C : Type u} [Category.{v} C] [Relative C]

structure ArrowIso {X Y X' Y' : C} (f : DerivedHom X Y) (f' : DerivedHom X' Y') where
  left : Ho.of X ≅ Ho.of X'
  right : Ho.of Y ≅ Ho.of Y'
  comm : f ≫ right.hom = left.hom ≫ f'

namespace ArrowIso

variable {X Y X' Y' X'' Y'' : C} {f : DerivedHom X Y} {f' : DerivedHom X' Y'}
  {f'' : DerivedHom X'' Y''}

def refl (f : DerivedHom X Y) : ArrowIso f f where
  left := .refl _
  right := .refl _
  comm := by simp

def symm (s : ArrowIso f f') : ArrowIso f' f where
  left := s.left.symm
  right := s.right.symm
  comm := by
    simp only [Iso.symm_hom]
    rw [← cancel_epi s.left.hom, Iso.hom_inv_id_assoc,
      ← assoc, ← s.comm, assoc, Iso.hom_inv_id, comp_id]

def trans (s : ArrowIso f f') (t : ArrowIso f' f'') : ArrowIso f f'' where
  left := s.left.trans t.left
  right := s.right.trans t.right
  comm := by rw [Iso.trans_hom, Iso.trans_hom, ← assoc, s.comm, assoc, t.comm, assoc]

end ArrowIso

abbrev ArrowPresentation {X Y : C} (f : DerivedHom X Y) (s : ArrowDiagram C) :=
  ArrowIso f (ho s.run)

structure SquarePresentation {X Y Z W : C} (f : DerivedHom X Y) (g : DerivedHom X Z)
    (i : DerivedHom Y W) (j : DerivedHom Z W)
    {s t : ArrowDiagram C} (d : DerivedHom s t) where
  top : ArrowPresentation f s
  bot : ArrowPresentation j t
  left : g ≫ bot.left.hom = top.left.hom ≫ hoEval 0 d
  right : i ≫ bot.right.hom = top.right.hom ≫ hoEval 1 d

namespace SquarePresentation

def refl {s t : ArrowDiagram C} (d : DerivedHom s t) :
    SquarePresentation (ho s.run) (hoEval 0 d) (hoEval 1 d) (ho t.run) d where
  top := ArrowIso.refl _
  bot := ArrowIso.refl _
  left := by simp [ArrowIso.refl]
  right := by simp [ArrowIso.refl]

def strict {s t : ArrowDiagram C} (h : s ⟶ t) :
    SquarePresentation (ho s.run) (ho (h.app 0)) (ho (h.app 1)) (ho t.run) (ho h) where
  top := ArrowIso.refl _
  bot := ArrowIso.refl _
  left := by simp [ArrowIso.refl]
  right := by simp [ArrowIso.refl]

lemma comm {X Y Z W : C} {f : DerivedHom X Y} {g : DerivedHom X Z} {i : DerivedHom Y W}
    {j : DerivedHom Z W}
    {s t : ArrowDiagram C} {d : DerivedHom s t} (e : SquarePresentation f g i j d) :
    f ≫ i = g ≫ j := by
  rw [← cancel_mono e.bot.right.hom, assoc, e.right, ← assoc, e.top.comm,
    assoc, ArrowDiagram.commHo, ← assoc, ← e.left, assoc, ← e.bot.comm, ← assoc]

end SquarePresentation
end DerivedBimodule

end

end OAI.CategoryTheory.DG

/-! ## A support hypothesis -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

open Limits
universe v w u z
variable {C : Type u} [Category.{v} C] [Relative C]
  {D : Type z} [Category.{w} D] [Relative D]

variable (C D) in
structure HomotopyRetract where
  inclusion : C ⥤ D
  retraction : D ⥤ C
  inclusion_homotopical : Homotopical inclusion
  retraction_homotopical : Homotopical retraction
  aug : inclusion ⋙ retraction ⟶ 𝟭 C
  weakEq : WeakEq aug

/-- Working assumption for vertical homotopy calculus. -/
class HasCofModel (C : Type u) [Category.{v} C] [Relative C] : Prop where
  cover : ∃ (D : Type u) (_ : Category.{v} D) (_ : Relative D)
      (_ : HasCofFactorization D) (_ : CofCategory D) (_ : HasColimitsOfSize.{0, 0} D)
      (_ : LeftProper D), Nonempty (HomotopyRetract C D)

namespace HomotopyRetract
variable (I : Type) [SmallCategory I]

def hoDiagram (c : HomotopyRetract C D) : HomotopyRetract (I ⥤ C) (I ⥤ D) where
  inclusion := (Functor.whiskeringRight I C D).obj c.inclusion
  retraction := (Functor.whiskeringRight I D C).obj c.retraction
  inclusion_homotopical := fun _ _ _ w i => c.inclusion_homotopical (w i)
  retraction_homotopical := fun _ _ _ w i => c.retraction_homotopical (w i)
  aug := (Functor.whiskeringRight I C C).map c.aug
  weakEq := fun _ _ => c.weakEq _

variable {I} (c : HomotopyRetract C D)

abbrev derivedRetraction (x : C) : Ho.of (c.retraction.obj (c.inclusion.obj x)) ≅ Ho.of x :=
  (c.weakEq x).isoHo

lemma derivedRetraction_nat {x y : C} (f : DerivedHom x y) :
    c.retraction_homotopical.map (c.inclusion_homotopical.map f) ≫ (c.derivedRetraction y).hom =
      (c.derivedRetraction x).hom ≫ f :=
  (c.inclusion_homotopical.hoAction.trans c.retraction_homotopical.hoAction).natural .refl
    (fun x => (c.derivedRetraction x).hom)
    (fun g => by simp [derivedRetraction, ← ho_comp]; exact congrArg ho (c.aug.naturality g)) f

lemma reflect {x y : C} {f : DerivedHom x y} (h : IsIso (c.inclusion_homotopical.map f)) :
    IsIso f := by
  have : IsIso (c.retraction_homotopical.map (c.inclusion_homotopical.map f)) :=
    c.retraction_homotopical.hoAction.isIso _
  rw [← Iso.inv_hom_id_assoc (c.derivedRetraction x) f, ← derivedRetraction_nat]
  infer_instance

end HomotopyRetract

instance HasCofModel.hoDiagram [HasCofModel C] (I : Type) [SmallCategory I] :
    HasCofModel (I ⥤ C) where
  cover := by
    obtain ⟨D, _, _, _, _, _, _, c⟩ := HasCofModel.cover (C := C)
    exact ⟨I ⥤ D, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
        ⟨c.some.hoDiagram I⟩⟩

variable [HasCofModel C]

lemma HasCofModel.sat {x y : C} (f : x ⟶ y) (h : IsIso (ho f)) : WeakEq f := by
  obtain ⟨D, _, _, _, _, _, _, ⟨c⟩⟩ := HasCofModel.cover (C := C)
  have u : WeakEq (c.inclusion.map f) := by
    apply CofCategory.sat
    rw [← c.inclusion_homotopical.map_ho]
    exact c.inclusion_homotopical.hoAction.isIso (ho f)
  exact (c.weakEq x).right.mp <| by
    change WeakEq (c.aug.app x ≫ (𝟭 C).map f)
    rw [← c.aug.naturality]
    exact (c.retraction_homotopical u).comp (c.weakEq y)

lemma HasCofModel.detects (C : Type u) [Category.{v} C] [Relative C] [HasCofModel C] :
    PointwiseConservative C := by
  obtain ⟨D, _, _, _, _, _, _, ⟨c⟩⟩ := HasCofModel.cover (C := C)
  constructor
  intro I iC X Y f hf
  apply (c.hoDiagram I).reflect
  apply PointwiseConservative.pointwise
  intro i
  change IsIso (hoEval i (c.inclusion_homotopical.post f))
  rw [c.inclusion_homotopical.hoEval_post]
  have := hf i
  exact c.inclusion_homotopical.hoAction.isIso _

omit [HasCofModel C] in
lemma weakEq_arrowDiagram {s t : ArrowDiagram C} {f : s ⟶ t}
    (h : WeakEq (f.app 0)) (k : WeakEq (f.app 1)) : WeakEq f := by
  intro i
  fin_cases i
  · exact h
  · exact k

lemma iso_arrowDiagram {s t : ArrowDiagram C} (f : DerivedHom s t)
    (h : IsIso (hoEval 0 f)) (k : IsIso (hoEval 1 f)) : IsIso f := by
  let := HasCofModel.detects C
  apply PointwiseConservative.pointwise
  intro i
  fin_cases i
  · exact h
  · exact k

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

variable {C : Type*} [Category* C] [Relative C]

def Lifts (s t : ArrowDiagram C) (a : DerivedHom (s.obj 0) (t.obj 0))
    (b : DerivedHom (s.obj 1) (t.obj 1)) :
    Prop :=
  ∃ d : DerivedHom s t, hoEval 0 d = a ∧ hoEval 1 d = b

namespace Lifts

variable {s t u : ArrowDiagram C}
  {a : DerivedHom (s.obj 0) (t.obj 0)} {b : DerivedHom (s.obj 1) (t.obj 1)}

lemma comp (h : Lifts s t a b)
    {a' : DerivedHom (t.obj 0) (u.obj 0)} {b' : DerivedHom (t.obj 1) (u.obj 1)}
    (h' : Lifts t u a' b') :
    Lifts s u (a ≫ a') (b ≫ b') := by
  obtain ⟨d, rfl, rfl⟩ := h
  obtain ⟨e, rfl, rfl⟩ := h'
  exact ⟨d ≫ e, HoAction.comp .., HoAction.comp ..⟩

lemma strict (d : s ⟶ t) : Lifts s t (ho (d.app 0)) (ho (d.app 1)) :=
  ⟨ho d, hoEval_ho .., hoEval_ho ..⟩

private lemma cancel_factor {f : t ⟶ u} (wf : WeakEq f) (i : Fin 2)
    (b : DerivedHom (s.obj i) (t.obj i)) {d : DerivedHom s u} (h : hoEval i d = b ≫ ho (f.app i)) :
    hoEval i (d ≫ wf.isoHo.inv) = b := by
  rw [HoAction.comp, h, assoc, ← hoEval_ho, ← wf.isoHo_hom, ← HoAction.comp,
    Iso.hom_inv_id, HoAction.id, comp_id]

lemma post {f : t ⟶ u} (wf : WeakEq f) :
    Lifts s u (a ≫ ho (f.app 0)) (b ≫ ho (f.app 1)) ↔ Lifts s t a b := by
  constructor
  · rintro ⟨d, ha, hb⟩
    exact ⟨_, cancel_factor wf 0 _ ha, cancel_factor wf 1 _ hb⟩
  exact fun h => h.comp (strict f)

private lemma of_sandwich {s' t' : ArrowDiagram C} {x : s' ⟶ s} (wx : WeakEq x) (y : t' ⟶ t)
    {a' : DerivedHom (s'.obj 0) (t'.obj 0)} {b' : DerivedHom (s'.obj 1) (t'.obj 1)}
    (ha : a' ≫ ho (y.app 0) = ho (x.app 0) ≫ a)
    (hb : b' ≫ ho (y.app 1) = ho (x.app 1) ≫ b)
    (h : Lifts s' t' a' b') :
    Lifts s t a b := by
  obtain ⟨d, rfl, rfl⟩ := h
  refine ⟨wx.isoHo.inv ≫ d ≫ ho y, ?_, ?_⟩
  · rw [HoAction.comp, HoAction.comp, hoEval_ho, ha, ← hoEval_ho, ← assoc, ← HoAction.comp,
      ← wx.isoHo_hom, Iso.inv_hom_id, HoAction.id, id_comp]
  · rw [HoAction.comp, HoAction.comp, hoEval_ho, hb, ← hoEval_ho, ← assoc, ← HoAction.comp,
      ← wx.isoHo_hom, Iso.inv_hom_id, HoAction.id, id_comp]

private def AdmitsLift {Z : C} (s : ArrowDiagram C) (b : DerivedHom (s.obj 1) Z)
    (r : RightRoof (s.obj 0) Z) : Prop :=
  Lifts s (arrowDiagram r.left) (𝟙 _) (b ≫ ho r.right)

private lemma respects {Z : C} (s : ArrowDiagram C) (b : DerivedHom (s.obj 1) Z)
    {r r' : RightRoof (s.obj 0) Z} (h : r.Refines r') :
    AdmitsLift s b r ↔ AdmitsLift s b r' := by
  obtain ⟨f, hl, hr⟩ := h
  have wf : WeakEq f := r.weakEq.right.mp (hr.symm ▸ r'.weakEq)
  let g : arrowDiagram r.left ⟶ arrowDiagram r'.left :=
    ArrowDiagram.homMk (𝟙 _) f (hl.trans (id_comp _).symm)
  have wg : WeakEq g := weakEq_arrowDiagram (WeakEq.id _) wf
  unfold AdmitsLift
  rw [← post wg]
  change Lifts s (arrowDiagram r'.left) (𝟙 _ ≫ ho (𝟙 _)) ((b ≫ ho r.right) ≫ ho f) ↔ _
  rw [ho_id, id_comp, assoc, ← ho_comp, hr]

private lemma admitsLift {Z : C} (hZ : RightRoof.AdmitsFractions Z)
    (s : ArrowDiagram C) (b : DerivedHom (s.obj 1) Z)
    (r : RightRoof (s.obj 0) Z)
    (e : ho s.run ≫ b = r.toHomotopy) :
    AdmitsLift s b r := by
  obtain ⟨v, rfl⟩ := hZ.roof b
  apply hZ.respects (AdmitsLift s v.toHomotopy) (respects s v.toHomotopy)
    ((v.toHomotopy_pre s.run).trans e)
  let g : s ⟶ arrowDiagram (s.run ≫ v.left) :=
    ArrowDiagram.homMk (𝟙 _) v.left (id_comp _).symm
  change Lifts s (arrowDiagram (s.run ≫ v.left)) _ (v.toHomotopy ≫ ho v.right)
  rw [RightRoof.triangle, ← ho_id]
  exact strict g

private lemma of_extension (hZ : RightRoof.AdmitsFractions (t.obj 1))
    (e : ho s.run ≫ b = a ≫ ho t.run)
    {f : t ⟶ u} (wf : WeakEq f)
    (j : s.obj 0 ⟶ u.obj 0)
    (hj : a ≫ ho (f.app 0) = ho j) :
    Lifts s t a b := by
  let r : RightRoof (s.obj 0) (t.obj 1) :=
    ⟨u.obj 1, j ≫ u.run, f.app 1, wf 1⟩
  have h : ho s.run ≫ b = r.toHomotopy := by
    have := r.weakEq.isIso
    rw [e, ← cancel_mono (ho r.right), r.triangle, assoc]
    change a ≫ ho t.run ≫ ho (f.app 1) = ho (j ≫ u.run)
    rw [← ho_comp, ArrowDiagram.comm, ho_comp, ← assoc, hj, ho_comp]
  let k : arrowDiagram (j ≫ u.run) ⟶ u :=
    ArrowDiagram.homMk j (𝟙 _) (comp_id _)
  apply (post wf).mp
  rw [hj]
  have h' : Lifts s u (𝟙 _ ≫ ho j) ((b ≫ ho (f.app 1)) ≫ ho (𝟙 _)) :=
    comp (admitsLift hZ s b r h) (strict k)
  rwa [id_comp, ho_id, comp_id] at h'

section
open Limits
variable [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C] [CofCategory C] [LeftProper C]

private lemma free (xs : Cofibrant (s.obj 0)) (yt : Cofibrant (t.obj 1))
    (e : ho s.run ≫ b = a ≫ ho t.run) :
    Lifts s t a b := by
  obtain ⟨Z, j, i, mi, wi, hj⟩ := cofibrationAxioms.roof xs a
  have := CofCategory.push (C := C)
  let f : t ⟶ arrowDiagram (pushout.inr t.run i) :=
    ArrowDiagram.homMk i (pushout.inl _ _) pushout.condition
  have wf : WeakEq f :=
    weakEq_arrowDiagram wi ((cof C ⊓ equivs C).pushout_inl t.run i ⟨mi, wi⟩).2
  exact of_extension (RightRoof.admitsFractions_of_free yt) e wf j hj

end

private lemma post_comm {D : Type*} [Category* D] [Relative D]
    {p : C ⥤ D} (d : Homotopical p) (e : ho s.run ≫ b = a ≫ ho t.run) :
    ho (ArrowDiagram.run (s ⋙ p)) ≫ d.map b = d.map a ≫ ho (ArrowDiagram.run (t ⋙ p)) := by
  have := congrArg d.map e
  simp only [d.map_comp, d.map_ho] at this
  exact this

open Limits in
lemma hasCofFactorization [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C] [CofCategory C]
    [LeftProper C]
    (e : ho s.run ≫ b = a ≫ ho t.run) :
    Lifts s t a b := by
  let d := (homotopical_of_nat (augment (A := C)) weakEq_augment).mpr homotopical_id
  let x : s ⋙ cofibrantReplacement C ⟶ s := Functor.whiskerLeft s augment
  let y : t ⋙ cofibrantReplacement C ⟶ t := Functor.whiskerLeft t augment
  have nat {A B : C} (f : DerivedHom A B) :
      d.map f ≫ ho (augment.app B) = ho (augment.app A) ≫ f :=
    d.hoAction.natural .refl (fun X => ho (augment.app X))
      (fun _ => by simp [← ho_comp]) f
  exact of_sandwich (x := x) (fun i => weakEq_augment _) y
    (nat a) (nat b) (free (cofibrant_replacement _) (cofibrant_replacement _) (post_comm d e))

lemma full [HasCofModel C] (e : ho s.run ≫ b = a ≫ ho t.run) :
    Lifts s t a b := by
  obtain ⟨D, _, _, _, _, _, _, ⟨c⟩⟩ := HasCofModel.cover (C := C)
  obtain ⟨f, f₀, f₁⟩ :=
    hasCofFactorization (s := s ⋙ c.inclusion) (t := t ⋙ c.inclusion)
      (post_comm c.inclusion_homotopical e)
  let d := c.hoDiagram (Fin 2)
  exact of_sandwich (d.weakEq s) (d.aug.app t) (c.derivedRetraction_nat a)
    (c.derivedRetraction_nat b)
    ⟨c.retraction_homotopical.post f, by rw [c.retraction_homotopical.hoEval_post, f₀], by rw [c.retraction_homotopical.hoEval_post, f₁]⟩

end Lifts

variable [HasCofModel C]
variable {s t : ArrowDiagram C}

lemma arrowDiagram_full (s t : ArrowDiagram C) (a : DerivedHom (s.obj 0) (t.obj 0))
    (b : DerivedHom (s.obj 1) (t.obj 1))
    (e : ho s.run ≫ b = a ≫ ho t.run) :
    ∃ d : DerivedHom s t, hoEval 0 d = a ∧ hoEval 1 d = b :=
  Lifts.full e

lemma ArrowIso.liftIso (e : ArrowIso (ho s.run) (ho t.run)) :
    ∃ d : Ho.of s ≅ Ho.of t, hoEval 0 d.hom = e.left.hom ∧ hoEval 1 d.hom = e.right.hom := by
  obtain ⟨d, h, k⟩ := arrowDiagram_full s t _ _ e.comm
  have := iso_arrowDiagram d (by rw [h]; infer_instance) (by rw [k]; infer_instance)
  exact ⟨asIso d, h, k⟩

lemma exists_arrowIso {x y : C} {f : DerivedHom x y} (e : ArrowPresentation f s)
    (g : ArrowPresentation f t) :
    ∃ d : Ho.of s ≅ Ho.of t, e.left.hom ≫ hoEval 0 d.hom = g.left.hom ∧
      e.right.hom ≫ hoEval 1 d.hom = g.right.hom := by
  obtain ⟨d, h, k⟩ := (e.symm.trans g).liftIso
  exact ⟨d, by rw [h]; simp [ArrowIso.trans, ArrowIso.symm], by rw [k]; simp [ArrowIso.trans, ArrowIso.symm]⟩

end

end OAI.CategoryTheory.DG.DerivedBimodule

/-! ## Strictification, transport of isos -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

open Limits
variable {C : Type*} [Category* C] [Relative C]

namespace Strictify

private lemma free_roof [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C] [CofCategory C]
    [LeftProper C]
    {x y : C} (f : DerivedHom x y) :
    ∃ (z : C) (g : x ⟶ z) (j : Ho.of y ≅ Ho.of z), f ≫ j.hom = ho g := by
  let p := (weakEq_augment y).isoHo
  obtain ⟨r, k⟩ := (RightRoof.admitsFractions_of_free (cofibrant_replacement y)).roof (f ≫ p.inv)
  exact ⟨r.tip, r.left, p.symm.trans r.weakEq.isoHo, by
    rw [Iso.trans_hom, Iso.symm_hom, ← assoc, k]
    exact r.triangle⟩

variable {D : Type*} [Category* D] [Relative D]
  (c : HomotopyRetract C D)

/-- Convert a point iso in the cover to one below. -/
private def descend {x : C} {x' : D} (i : Ho.of (c.inclusion.obj x) ≅ Ho.of x') :
    Ho.of x ≅ Ho.of (c.retraction.obj x') :=
  (c.derivedRetraction x).symm.trans (c.retraction_homotopical.lift.mapIso i)

private lemma descend_hom {x y : C} (f : DerivedHom x y)
    {x' y' : D} (g : x' ⟶ y')
    (i : Ho.of (c.inclusion.obj x) ≅ Ho.of x') (j : Ho.of (c.inclusion.obj y) ≅ Ho.of y')
    (e : i.inv ≫ c.inclusion_homotopical.map f ≫ j.hom = ho g) :
    f ≫ (descend c j).hom = (descend c i).hom ≫ ho (c.retraction.map g) := by
  change f ≫ (c.derivedRetraction y).inv ≫ c.retraction_homotopical.map j.hom =
    ((c.derivedRetraction x).inv ≫ c.retraction_homotopical.map i.hom) ≫ _
  rw [← cancel_epi (c.derivedRetraction x).hom, ← assoc, ← c.derivedRetraction_nat, assoc,
      Iso.hom_inv_id_assoc,
    assoc, Iso.hom_inv_id_assoc, ← c.retraction_homotopical.map_ho, ← e, c.retraction_homotopical.map_comp,
    ← assoc (c.retraction_homotopical.map i.hom), ← c.retraction_homotopical.map_comp i.hom, Iso.hom_inv_id, c.retraction_homotopical.map_id,
    id_comp, c.retraction_homotopical.map_comp]

end Strictify

variable [HasCofModel C] {x y z : C}

open Strictify in
lemma strict_pair (f : DerivedHom x y) (g : DerivedHom y z) :
    ∃ (x' y' z' : C) (f' : x' ⟶ y') (g' : y' ⟶ z')
      (i : Ho.of x ≅ Ho.of x') (j : Ho.of y ≅ Ho.of y') (k : Ho.of z ≅ Ho.of z'),
      f ≫ j.hom = i.hom ≫ ho f' ∧ g ≫ k.hom = j.hom ≫ ho g' := by
  obtain ⟨D, _, _, _, _, _, _, ⟨c⟩⟩ := HasCofModel.cover (C := C)
  obtain ⟨_, f', j, hj⟩ := free_roof (c.inclusion_homotopical.map f)
  obtain ⟨_, g', k, hk⟩ := free_roof (j.inv ≫ c.inclusion_homotopical.map g)
  exact ⟨_, _, _, _, _, descend c (.refl _), descend c j, descend c k,
    descend_hom c f f' _ j (by simpa using hj),
    descend_hom c g g' j k (by rwa [← assoc])⟩

lemma strict_arrow (f : DerivedHom x y) :
    ∃ (x' y' : C) (g : x' ⟶ y'), Nonempty (ArrowIso f (ho g)) := by
  obtain ⟨_, _, _, g, _, i, j, _, e, _⟩ := strict_pair f (𝟙 _)
  exact ⟨_, _, g, ⟨⟨i, j, e⟩⟩⟩

lemma representative_arrowDiagram (f : DerivedHom x y) :
    ∃ (s : ArrowDiagram C), Nonempty (ArrowPresentation f s) := by
  obtain ⟨_, _, g, e⟩ := strict_arrow f
  exact ⟨arrowDiagram g, e⟩

lemma hasCofModel_zig (f : DerivedHom x y) :
    ∃ (x' z y' : C) (p : x' ⟶ x) (g : x' ⟶ z)
      (i : y' ⟶ z) (q : y' ⟶ y)
      (wp : WeakEq p) (wi : WeakEq i) (_ : WeakEq q),
      wp.isoHo.inv ≫ ho g ≫ wi.isoHo.inv ≫ ho q = f := by
  obtain ⟨D, _, _, _, _, _, _, ⟨c⟩⟩ := HasCofModel.cover (C := C)
  obtain ⟨_, p, _, g, i, wp, wi, e⟩ := cofibrationAxioms.zig (c.inclusion_homotopical.map f)
  let w := (c.retraction_homotopical wp).comp (c.weakEq x)
  refine ⟨_, _, _, _, c.retraction.map g, c.retraction.map i, _, w, c.retraction_homotopical wi,
      c.weakEq y, ?_⟩
  rw [← cancel_epi w.isoHo.hom, Iso.hom_inv_id_assoc, WeakEq.isoHo_hom, ho_comp,
    ← c.retraction_homotopical.map_ho g, ← e, c.retraction_homotopical.map_comp, c.retraction_homotopical.map_comp, c.retraction_homotopical.map_ho,
    c.retraction_homotopical.map_ho, assoc, assoc, ← (c.retraction_homotopical wi).isoHo_hom, Iso.hom_inv_id_assoc,
    assoc]
  exact congrArg (ho (c.retraction.map p) ≫ ·) (c.derivedRetraction_nat f)

@[elab_as_elim]
lemma iso_induct
    {P : ∀ {x y : C}, (Ho.of x ≅ Ho.of y) → Prop}
    (arr : ∀ {x y : C} {f : x ⟶ y} (wf : WeakEq f), P wf.isoHo)
    (symm : ∀ {x y : C} (f : Ho.of x ≅ Ho.of y), P f → P f.symm)
    (comp : ∀ {x y z : C} (f : Ho.of x ≅ Ho.of y) (g : Ho.of y ≅ Ho.of z),
      P f → P g → P (f.trans g))
    (i : Ho.of x ≅ Ho.of y) : P i := by
  obtain ⟨_, _, _, p, g, f, q, wp, wf, wq, e⟩ := hasCofModel_zig i.hom
  have wg : WeakEq g := by
    apply HasCofModel.sat
    have k : ho g = wp.isoHo.hom ≫ i.hom ≫ wq.isoHo.inv ≫ wf.isoHo.hom := by
      rw [← e, ← wq.isoHo_hom]
      simp [-WeakEq.isoHo_hom]
    rw [k]
    infer_instance
  let j := wp.isoHo.symm.trans (wg.isoHo.trans (wf.isoHo.symm.trans wq.isoHo))
  have h : j = i := Iso.ext e
  rw [← h]
  exact comp _ _ (symm _ (arr wp))
    (comp _ _ (arr wg) (comp _ _ (symm _ (arr wf)) (arr wq)))

lemma invariant (P : C → Prop)
    (h : ∀ {x y : C} (f : x ⟶ y), WeakEq f → (P x ↔ P y))
    (i : Ho.of x ≅ Ho.of y) : P x ↔ P y := by
  induction i using iso_induct with
  | arr w => exact h _ w
  | symm _ k => exact k.symm
  | comp _ _ k j => exact k.trans j

lemma invariant_arrow
    (P : ∀ {x y : C}, (x ⟶ y) → Prop)
    (h : ∀ {s t : ArrowDiagram C} (f : s ⟶ t), WeakEq f → (P s.run ↔ P t.run))
    {x y x' y' : C} {f : x ⟶ y} {g : x' ⟶ y'}
    (e : ArrowIso (ho f) (ho g)) :
    P f ↔ P g := by
  obtain ⟨i, _, _⟩ := ArrowIso.liftIso (s := arrowDiagram f) (t := arrowDiagram g) e
  exact invariant (fun s => P s.run) h i

end

end OAI.CategoryTheory.DG.DerivedBimodule
