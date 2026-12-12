import OAI.CategoryTheory.DG.UnaryTerm
import OAI.Geometry.Skein.Collar.PlacementClasses

/-!
A collar embedding defines a unary placement and a corresponding class. Commuting squares descend to
these classes.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function OAI.CategoryTheory.DG EnhancedSewing SeamGrammar.Inset
open _root_.CategoryTheory

variable {h : PhaseMode} {a b c : BoundaryColor h}
variable {ι : Type} {u v : ι → BoundaryColor h}

namespace UnaryEmbedding

def placement (p : UnaryEmbedding a b) : Placement (fun _ : Fin 1 => a) b where
  used := univ
  active := p.compatibleEmbeddings.pre (fun _ => ()) ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨⟨0, trivial⟩, rfl⟩⟩

theorem placement_refl : (refl a).placement = Placement.var (fun _ : Fin 1 => a) 0 := by
  refine Placement.ext (Set.ext (fun i => iff_of_true trivial (Subsingleton.elim i 0))) ?_
  intro i _ hi
  obtain rfl : i = 0 := hi
  rfl

def sendPlacement (p : UnaryEmbedding a b) (t : Placement u a) : Placement u b :=
  p.placement.sub (fun _ => t) (by intro _ _ _ _ _; exact Subsingleton.elim ..)

theorem used_sendPlacement (p : UnaryEmbedding a b) (t : Placement u a) :
    (p.sendPlacement t).used = t.used :=
  Set.ext fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, trivial⟩, h⟩⟩

theorem leg_sendPlacement (p : UnaryEmbedding a b) (t : Placement u a)
    {i} (hi : i ∈ t.used) :
    (p.sendPlacement t).leg (i := i) (by rwa [used_sendPlacement]) =
      (t.leg hi).seq p.toEmbedding :=
  p.placement.leg_sub _ _ (i := 0) trivial hi

theorem placement_seq (p : UnaryEmbedding a b) (q : UnaryEmbedding b c) :
    (p.seq q).placement = q.sendPlacement p.placement :=
  by symm; exact Placement.ext (q.used_sendPlacement _) (fun _ _ hi => q.leg_sendPlacement _ hi)

def representative (u : ι → BoundaryColor h) (i) (p : UnaryEmbedding (u i) a) : Placement u a :=
  p.sendPlacement (Placement.var _ i)

theorem used_representative (i) (p : UnaryEmbedding (u i) a) :
    (representative u i p).used = {i} :=
  used_sendPlacement ..

theorem representative_used (i) (p : UnaryEmbedding (u i) a) :
    i ∈ (representative u i p).used := by rw [used_representative];rfl

theorem representative_leg (i) (p : UnaryEmbedding (u i) a) :
    (representative u i p).leg (representative_used i p) = p.toEmbedding := by
  unfold representative
  rw [leg_sendPlacement p _ (i := i) (by exact rfl), Placement.leg_var, Embedding.refl_seq]

theorem representative_disjointUses (p : ∀ i, UnaryEmbedding (u i) (v i)) :
    Placement.disjointUses (fun i => representative u i (p i)) := by
  unfold Placement.disjointUses
  simp_rw [used_representative]
  intro i j k e f
  exact (mem_singleton_iff.mp e).symm.trans f

variable [Finite ι]

def enterPlacement (p : ∀ i, UnaryEmbedding (u i) (v i)) (t : Placement v b) : Placement u b :=
  t.sub (fun i => representative u i (p i)) (representative_disjointUses p)

theorem used_enterPlacement (p : ∀ i, UnaryEmbedding (u i) (v i)) (t : Placement v b) :
    (enterPlacement p t).used = t.used := by
  rw [enterPlacement, Placement.used_sub]
  ext
  simp [used_representative]

theorem leg_enterPlacement (p : ∀ i, UnaryEmbedding (u i) (v i)) (t : Placement v b)
    {i} (hi : i ∈ t.used) :
    (enterPlacement p t).leg (i := i) (by rwa [used_enterPlacement]) =
      (p i).toEmbedding.seq (t.leg hi) := by
  unfold enterPlacement
  rw [t.leg_sub _ _ hi (representative_used i _), representative_leg]

structure Match (p : ∀ i, UnaryEmbedding (u i) (v i)) (q : UnaryEmbedding a b)
    (t : Placement u a) (s : Placement v b) : Prop where
  used : t.used = s.used
  place (i) (hi : i ∈ t.used) (hj : i ∈ s.used) (x) :
    q.ambient.f ((t.leg hi).ambient.f x) = (s.leg hj).ambient.f ((p i).ambient.f x)

theorem Match.placement
    {p : ∀ i, UnaryEmbedding (u i) (v i)} {q : UnaryEmbedding a b}
    {t : Placement u a} {s : Placement v b}
    (m : Match p q t s) :
    q.sendPlacement t = enterPlacement p s := by
  apply Placement.ext
  · rw [used_sendPlacement, used_enterPlacement, m.used]
  intro i hi hj
  rw [used_sendPlacement] at hi
  rw [used_enterPlacement] at hj
  rw [leg_sendPlacement q t hi, leg_enterPlacement p s hj]
  exact Embedding.ext (funext (m.place i hi hj))

end UnaryEmbedding

namespace UnaryEmbedding

variable [Finite ι]

def sendExpression (p : UnaryEmbedding a b) (t : Expression u a) : Expression u b :=
  p.placement.expression.sub (fun _ => t) (by intro _ _ _ _ _; exact Subsingleton.elim ..)

def geometricArrow (p : UnaryEmbedding a b) :
    UnaryTerm (GeometricColor.mk a) (GeometricColor.mk b) where
  term := p.placement.expression
  active := (Set.ext_iff.mp p.placement.used_expression _).mpr trivial

theorem expression_sendPlacement (p : UnaryEmbedding a b) (t : Placement u a) :
    (p.sendPlacement t).expression = p.sendExpression t.expression :=
  Placement.expression_sub ..

theorem expression_representative (i) (p : UnaryEmbedding (u i) a) :
    (representative u i p).expression = p.sendExpression (Expression.var u i) := by
  rw [representative, expression_sendPlacement, Placement.expression_var]

theorem tooth_refl : (refl a).geometricArrow = UnaryTerm.refl _ :=
  UnaryTerm.ext (Eq.trans (congrArg Placement.expression placement_refl)
      (Placement.expression_var ..))

theorem tooth_seq (p : UnaryEmbedding a b) (q : UnaryEmbedding b c) :
    (p.seq q).geometricArrow = p.geometricArrow.comp q.geometricArrow :=
  UnaryTerm.ext (Eq.trans (congrArg Placement.expression (placement_seq ..))
      (expression_sendPlacement ..))

end UnaryEmbedding

namespace UnaryEmbedding

variable [Finite ι]

def sendPlacementClass (p : UnaryEmbedding a b) (t : PlacementClass u a) : PlacementClass u b :=
  p.placement.erase.sub (fun _ => t) (by intro _ _ _ _ _; exact Subsingleton.elim ..)

def classArrow (p : UnaryEmbedding a b) : UnaryTerm a b where
  term := p.placement.erase
  active := (Set.ext_iff.mp p.placement.used_erase _).mpr trivial

theorem erase_sendPlacement (p : UnaryEmbedding a b) (t : Placement u a) :
    (p.sendPlacement t).erase = p.sendPlacementClass t.erase :=
  Placement.erase_sub ..

theorem erase_representative (i) (p : UnaryEmbedding (u i) a) :
    (representative u i p).erase = p.sendPlacementClass (PlacementClass.var u i) := by
  rw [representative, erase_sendPlacement, Placement.erase_var]

theorem pin_refl : (refl a).classArrow = UnaryTerm.refl _ :=
  UnaryTerm.ext (Eq.trans (congrArg Placement.erase placement_refl) (Placement.erase_var ..))

theorem pin_seq (p : UnaryEmbedding a b) (q : UnaryEmbedding b c) :
    (p.seq q).classArrow = p.classArrow.comp q.classArrow :=
  UnaryTerm.ext (Eq.trans (congrArg Placement.erase (placement_seq ..)) (erase_sendPlacement ..))

end UnaryEmbedding

namespace UnaryEmbedding
variable {n : ℕ} {u v : Fin n → BoundaryColor h}

theorem expression_enterPlacement (p : ∀ i, UnaryEmbedding (u i) (v i)) (s : Placement v b) :
    (enterPlacement p s).expression =
      substitute (c := (GeometricColor.mk b)) s.expression (UnaryTerm.componentwise
          (fun i => (p i).geometricArrow)) := by
  let k :
      (TermContext.mk n (fun i => GeometricColor.mk (u i))) ⟶
        (TermContext.mk n (fun i => GeometricColor.mk (v i))) :=
    ⟨fun i => (representative u i (p i)).expression,
     (Placement.disjointUses_expression_iff _).mpr (representative_disjointUses p)⟩
  have e : k = UnaryTerm.componentwise (fun i => (p i).geometricArrow) :=
    TermContext.hom_ext fun _ => expression_representative ..
  rw [← e]
  exact Placement.expression_sub ..

theorem Match.expression
    {p : ∀ i, UnaryEmbedding (u i) (v i)} {q : UnaryEmbedding a b}
    {t : Placement u a} {s : Placement v b} (m : Match p q t s) :
    q.sendExpression t.expression =
      substitute (c := (GeometricColor.mk b)) s.expression (UnaryTerm.componentwise
          (fun i => (p i).geometricArrow)) := by
  rw [← expression_sendPlacement, m.placement, expression_enterPlacement]

end UnaryEmbedding

namespace UnaryEmbedding
variable {n : ℕ} {u v : Fin n → BoundaryColor h}

theorem erase_enterPlacement (p : ∀ i, UnaryEmbedding (u i) (v i)) (s : Placement v b) :
    (enterPlacement p s).erase =
      substitute (c := b) s.erase (UnaryTerm.componentwise (fun i => (p i).classArrow)) := by
  let k : (TermContext.mk n u) ⟶ (TermContext.mk n v) :=
    ⟨fun i => (representative u i (p i)).erase,
     (Placement.disjointUses_erase_iff _).mpr (representative_disjointUses p)⟩
  have e : k = UnaryTerm.componentwise (fun i => (p i).classArrow) :=
    TermContext.hom_ext fun _ => erase_representative ..
  rw [← e]
  exact Placement.erase_sub ..

theorem Match.erase
    {p : ∀ i, UnaryEmbedding (u i) (v i)} {q : UnaryEmbedding a b}
    {t : Placement u a} {s : Placement v b} (m : Match p q t s) :
    q.sendPlacementClass t.erase =
      substitute (c := b) s.erase (UnaryTerm.componentwise (fun i => (p i).classArrow)) := by
  rw [← erase_sendPlacement, m.placement, erase_enterPlacement]

end UnaryEmbedding

namespace UnaryEmbedding

theorem erase_sendExpression (p : UnaryEmbedding a b) (t : Expression u a) :
    (p.sendExpression t).erase = p.sendPlacementClass t.erase :=
  (PlacementClass.sub_erase ..).symm

end UnaryEmbedding

end

end OAI.Geometry.Skein.Collar
