import OAI.CategoryTheory.DG.DerivedBimodule.BaseChange

/-!
Derived base change is tested on strict representatives and admits pasting and cancellation.
-/

/-! ## Derived `DerivedBaseChange` calculus for DG algebras -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

section Shapes
variable {C : Type*} [Category* C] [Relative C]
variable {X Y Z W X' Y' Z' W' : C}
variable {f : DerivedHom X Y} {g : DerivedHom X Z} {i : DerivedHom Y W} {j : DerivedHom Z W}
  {f' : DerivedHom X' Y'} {g' : DerivedHom X' Z'} {i' : DerivedHom Y' W'} {j' : DerivedHom Z' W'}

lemma ArrowIso.iso (e : ArrowIso f f') (h : IsIso f) : IsIso f' := by
  rw [← Iso.inv_hom_id_assoc e.left f', ← e.comm]
  infer_instance

variable {s t s' t' : ArrowDiagram C} {d : DerivedHom s t} {d' : DerivedHom s' t'}

def evalIso (i : Fin 2) (e : Ho.of s ≅ Ho.of s') :
    Ho.of (s.obj i) ≅ Ho.of (s'.obj i) :=
  (hoEval i).functor.mapIso e

def toArrowIso (s s' : ArrowDiagram C) (e : Ho.of s ≅ Ho.of s') :
    ArrowIso (ho s.run) (ho s'.run) where
  left := evalIso 0 e
  right := evalIso 1 e
  comm := ArrowDiagram.commHo e.hom

def ArrowIso.evalIso (e : ArrowIso d d') (i : Fin 2) : ArrowIso (hoEval i d) (hoEval i d') where
  left := DerivedBimodule.evalIso i e.left
  right := DerivedBimodule.evalIso i e.right
  comm := by
    change hoEval i d ≫ hoEval i e.right.hom = hoEval i e.left.hom ≫ hoEval i d'
    rw [← HoAction.comp, e.comm, HoAction.comp]

namespace SquarePresentation

def leftSide (q : SquarePresentation f g i j d) : ArrowIso g (hoEval 0 d) :=
  ⟨q.top.left, q.bot.left, q.left⟩

def rightSide (q : SquarePresentation f g i j d) : ArrowIso i (hoEval 1 d) :=
  ⟨q.top.right, q.bot.right, q.right⟩

def trans (q : SquarePresentation f g i j d) (e : ArrowIso d d') :
    SquarePresentation f g i j d' where
  top := q.top.trans (toArrowIso _ _ e.left)
  bot := q.bot.trans (toArrowIso _ _ e.right)
  left := (q.leftSide.trans (e.evalIso 0)).comm
  right := (q.rightSide.trans (e.evalIso 1)).comm

def pre (q : SquarePresentation f' g' i' j' d)
    (top : ArrowIso f f') (bot : ArrowIso j j')
    (l : g ≫ bot.left.hom = top.left.hom ≫ g')
    (r : i ≫ bot.right.hom = top.right.hom ≫ i') :
    SquarePresentation f g i j d where
  top := top.trans q.top
  bot := bot.trans q.bot
  left := ((⟨_, _, l⟩ : ArrowIso g g').trans q.leftSide).comm
  right := ((⟨_, _, r⟩ : ArrowIso i i').trans q.rightSide).comm

variable [HasCofModel C]

lemma exists_representative (e : f ≫ i = g ≫ j) (a : ArrowPresentation f s)
    (b : ArrowPresentation j t) :
    ∃ d : DerivedHom s t,
      g ≫ b.left.hom = a.left.hom ≫ hoEval 0 d ∧
      i ≫ b.right.hom = a.right.hom ≫ hoEval 1 d := by
  have k : ho s.run ≫ a.right.inv ≫ i ≫ b.right.hom =
      (a.left.inv ≫ g ≫ b.left.hom) ≫ ho t.run := by
    rw [← cancel_epi a.left.hom, ← assoc, ← a.comm, assoc, Iso.hom_inv_id_assoc,
      ← assoc f, e]
    simp only [assoc, Iso.hom_inv_id_assoc, b.comm]
  obtain ⟨d, h₀, h₁⟩ := arrowDiagram_full s t _ _ k
  exact ⟨d, by rw [h₀, Iso.hom_inv_id_assoc], by rw [h₁, Iso.hom_inv_id_assoc]⟩

lemma exists_squarePresentation (e : f ≫ i = g ≫ j) :
    ∃ (s t : ArrowDiagram C) (d : DerivedHom s t), Nonempty (SquarePresentation f g i j d) := by
  obtain ⟨_, ⟨a⟩⟩ := representative_arrowDiagram f
  obtain ⟨_, ⟨b⟩⟩ := representative_arrowDiagram j
  obtain ⟨_, l, r⟩ := exists_representative e a b
  exact ⟨_, _, _, ⟨⟨a, b, l, r⟩⟩⟩

end SquarePresentation

end Shapes

lemma cube_of
    {s t : ArrowDiagram (ArrowDiagram Morita.DGAlgebra)} (f : s ⟶ t) :
    CommCube (ArrowDiagram.comm s.run) (ArrowDiagram.comm t.run)
      ((f.app 0).app 0) ((f.app 0).app 1)
      ((f.app 1).app 0) ((f.app 1).app 1) :=
  ⟨ArrowDiagram.comm _, congrArg (fun p => p.app 1) (ArrowDiagram.comm f),
    congrArg (fun p => p.app 0) (ArrowDiagram.comm f), ArrowDiagram.comm _⟩

section StrictWe
variable {A B C D : Morita.DGAlgebra}
variable {s : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {t : C ⟶ D}

lemma TwoSidedBaseChange.vert (wg : WeakEq g) (wi : WeakEq i)
    (e : s ≫ i = g ≫ t) : TwoSidedBaseChange e := by
  have h : s ≫ 𝟙 B = 𝟙 A ≫ s := by simp
  have c : CommCube h e (𝟙 A) (𝟙 B) g i :=
    ⟨h, by simp, by simp, e⟩
  exact (c.baseChange_iff (WeakEq.id _) (WeakEq.id _) wg wi).mp (baseChange_id s)

lemma TwoSidedBaseChange.horiz (ws : WeakEq s) (wt : WeakEq t)
    (e : s ≫ i = g ≫ t) : TwoSidedBaseChange e :=
  (TwoSidedBaseChange.vert ws wt e.symm).flip

end StrictWe

variable [HasCofModel Morita.DGAlgebra]
variable {s t u : ArrowDiagram Morita.DGAlgebra} {d : DerivedHom s t}

lemma arrowBaseChange_ho_iff (k : s ⟶ t) :
    ArrowBaseChange (ho k) ↔ TwoSidedBaseChange (ArrowDiagram.comm k) := by
  refine ⟨ArrowBaseChange.strict k, ?_⟩
  intro h _ _ k' e
  exact (invariant_arrow (C := ArrowDiagram Morita.DGAlgebra) (fun k => TwoSidedBaseChange
        (ArrowDiagram.comm k))
    (fun f w => by
      have we (i j) : WeakEq ((f.app i).app j) :=
        WeakEq.app (WeakEq.app w i) j
      exact (cube_of f).baseChange_iff (we _ _) (we _ _) (we _ _) (we _ _)) e).mp h

lemma arrowBaseChange_comp_iff {f : DerivedHom s t} (hf : ArrowBaseChange f) (g : DerivedHom t u) :
    ArrowBaseChange (f ≫ g) ↔ ArrowBaseChange g := by
  obtain ⟨_, _, _, f', g', i, j, k, a, b⟩ := strict_pair f g
  have e : ArrowIso (f ≫ g) (ho (f' ≫ g')) :=
    ⟨i, k, by rw [assoc, b, ← assoc, a, assoc, ho_comp]⟩
  rw [ArrowBaseChange.congr e, ArrowBaseChange.congr (⟨j, k, b⟩ : ArrowIso g (ho g')),
      arrowBaseChange_ho_iff, arrowBaseChange_ho_iff]
  exact baseChange_comp_iff f' g' (hf f' ⟨i, j, a⟩)

namespace ArrowBaseChange

lemma comp {f : DerivedHom s t} {g : DerivedHom t u} (hf : ArrowBaseChange f)
    (hg : ArrowBaseChange g) :
    ArrowBaseChange (f ≫ g) :=
  (arrowBaseChange_comp_iff hf g).mpr hg

lemma cancel {f : DerivedHom s t} {g : DerivedHom t u} (hf : ArrowBaseChange f)
    (h : ArrowBaseChange (f ≫ g)) :
    ArrowBaseChange g :=
  (arrowBaseChange_comp_iff hf g).mp h

lemma vert (a : IsIso (hoEval 0 d)) (b : IsIso (hoEval 1 d)) : ArrowBaseChange d := by
  intro _ _ k e
  apply TwoSidedBaseChange.vert
  · apply HasCofModel.sat
    rw [← hoEval_ho]
    exact (e.evalIso 0).iso a
  · apply HasCofModel.sat
    rw [← hoEval_ho]
    exact (e.evalIso 1).iso b

lemma iso (d : DerivedHom s t) [IsIso d] : ArrowBaseChange d :=
  vert (by infer_instance) (by infer_instance)

end ArrowBaseChange

variable {A B C D : Morita.DGAlgebra}
variable {f : DerivedHom A B} {g : DerivedHom A C} {i : DerivedHom B D} {j : DerivedHom C D}

namespace DerivedBaseChange

omit [HasCofModel Morita.DGAlgebra] in
lemma comm (h : DerivedBaseChange f g i j) : f ≫ i = g ≫ j := by
  obtain ⟨_, _, _, _, ⟨q⟩⟩ := h
  exact q.comm

omit [HasCofModel Morita.DGAlgebra] in
lemma pre {A' B' C' D' : Morita.DGAlgebra}
    {f' : DerivedHom A' B'} {g' : DerivedHom A' C'} {i' : DerivedHom B' D'} {j' : DerivedHom C' D'}
    (h : DerivedBaseChange f' g' i' j')
    (top : ArrowIso f f') (bot : ArrowIso j j')
    (l : g ≫ bot.left.hom = top.left.hom ≫ g')
    (r : i ≫ bot.right.hom = top.right.hom ≫ i') :
    DerivedBaseChange f g i j := by
  obtain ⟨_, _, _, hd, ⟨q⟩⟩ := h
  exact (q.pre top bot l r).arrowBaseChange hd

lemma strict {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    {e : f ≫ i = g ≫ j} (h : TwoSidedBaseChange e) :
    DerivedBaseChange (ho f) (ho g) (ho i) (ho j) :=
  let k : arrowDiagram f ⟶ arrowDiagram j := ArrowDiagram.homMk _ _ e
  (SquarePresentation.strict k).arrowBaseChange ((arrowBaseChange_ho_iff k).mpr h)

lemma exists_strict (h : DerivedBaseChange f g i j) :
    ∃ (s t : ArrowDiagram Morita.DGAlgebra) (k : s ⟶ t),
      TwoSidedBaseChange (ArrowDiagram.comm k) ∧ Nonempty (SquarePresentation f g i j (ho k)) := by
  obtain ⟨_, _, d, hd, ⟨q⟩⟩ := h
  obtain ⟨_, _, k, ⟨e⟩⟩ := strict_arrow d
  exact ⟨_, _, k, hd k e, ⟨q.trans e⟩⟩

lemma flip (h : DerivedBaseChange f g i j) :
    DerivedBaseChange g f j i := by
  obtain ⟨_, _, k, h, ⟨q⟩⟩ := h.exists_strict
  have h' := strict h.flip
  rw [← hoEval_ho k 0, ← hoEval_ho k 1] at h'
  exact h'.pre q.leftSide q.rightSide q.top.comm q.bot.comm

lemma vert (a : IsIso g) (b : IsIso i) (e : f ≫ i = g ≫ j) :
    DerivedBaseChange f g i j := by
  obtain ⟨_, _, _, ⟨q⟩⟩ := SquarePresentation.exists_squarePresentation e
  exact q.arrowBaseChange (ArrowBaseChange.vert (q.leftSide.iso a) (q.rightSide.iso b))

lemma horiz (a : IsIso f) (b : IsIso j) (e : f ≫ i = g ≫ j) :
    DerivedBaseChange f g i j :=
  (vert a b e.symm).flip

lemma exists_representative (h : DerivedBaseChange f g i j) (a : ArrowPresentation f s)
    (b : ArrowPresentation j t) :
    ∃ d : DerivedHom s t, ArrowBaseChange d ∧
      g ≫ b.left.hom = a.left.hom ≫ hoEval 0 d ∧
      i ≫ b.right.hom = a.right.hom ≫ hoEval 1 d := by
  obtain ⟨_, _, d, hd, ⟨q⟩⟩ := h
  obtain ⟨p, p₀, p₁⟩ := exists_arrowIso a q.top
  obtain ⟨r, r₀, r₁⟩ := exists_arrowIso q.bot b
  refine ⟨p.hom ≫ d ≫ r.hom, ArrowBaseChange.comp (ArrowBaseChange.iso _)
      (hd.comp (ArrowBaseChange.iso _)), ?_, ?_⟩
  · rw [HoAction.comp, HoAction.comp, ← r₀, ← assoc, q.left, assoc, ← p₀, assoc]
  · rw [HoAction.comp, HoAction.comp, ← r₁, ← assoc, q.right, assoc, ← p₁, assoc]

variable {E F : Morita.DGAlgebra}

lemma vertical {k : DerivedHom C E} {l : DerivedHom D F} {w : DerivedHom E F}
    (h : DerivedBaseChange f g i j) (h' : DerivedBaseChange j k l w) :
    DerivedBaseChange f (g ≫ k) (i ≫ l) w := by
  obtain ⟨_, _, d, hd, ⟨q⟩⟩ := h
  obtain ⟨_, ⟨b⟩⟩ := representative_arrowDiagram w
  obtain ⟨d', hd', a₀, a₁⟩ := h'.exists_representative q.bot b
  exact ⟨_, _, _, hd.comp hd',
    ⟨⟨q.top,b, by rw [HoAction.comp,assoc,a₀,← assoc,q.left,assoc],
      by rw [HoAction.comp,assoc,a₁,← assoc,q.right,assoc]⟩⟩⟩

lemma horizontal {k : DerivedHom B E} {l : DerivedHom D F} {w : DerivedHom E F}
    (h : DerivedBaseChange f g i j) (h' : DerivedBaseChange k i w l) :
    DerivedBaseChange (f ≫ k) g w (j ≫ l) :=
  (h.flip.vertical h'.flip).flip

end DerivedBaseChange

end

end OAI.CategoryTheory.DG.DerivedBimodule
