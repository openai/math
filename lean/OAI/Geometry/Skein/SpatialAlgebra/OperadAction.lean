import OAI.CategoryTheory.DG.SectionLabels
import OAI.Geometry.Skein.SpatialAlgebra.Unary

/-!
Each finite spatial operation acts on the values at individual colors. The action is natural in the
diagram and the prism.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

open Index
open PhasedTangle (InputPartition)
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {X Y : SplitDiagram (Index T) C} {F : LaxLabels.{w} C}
variable {x y : Index T} {I K : Type} [Finite I] [Finite K]
variable {u : I → Color T P} {d : K → Color T P}

lemma slotProjections_projectComponent (x : Index T) : SlotProjections (projectComponent x) :=
  ⟨Equiv.refl _, fun i => ⟨projects_projectComponent x i, hasField_projectComponent x i⟩⟩

omit [Finite I] in
lemma slotProjections_reindex (x : Index T) (e : I ≃ x.Pos) :
    SlotProjections (fun i => projectComponent x (e i)) :=
  ⟨e, fun _ => ⟨projects_projectComponent .., hasField_projectComponent ..⟩⟩

lemma intoSingleton_var (x : Index T) (i : x.Pos) :
    intoSingleton x (𝟙 x.cell) (Operation.var x.colors i) = projectComponent x i := rfl

lemma event_spot (r : y.cell ⟶ x.cell)
    (w : ∀ i, Operation (x.pull r).colors (y.colors i)) (h : DisjointUses w) (i : y.Pos) :
    event r w h ≫ projectComponent y i = intoSingleton x r (w i) :=
  Index.ext rfl (fun _ => Operation.var_sub i w h)

section

variable (x : Index T) (e : I ≃ x.Pos) {c' : Color T x.cell}
  (m : OperationFamily (fun i => x.colors (e i)) c')

def operationArrow : x ⟶ singleton c' :=
  intoSingleton x (𝟙 x.cell) (m.operation x.colors e e.injective)

lemma active_operationArrow : Active (operationArrow x e m) :=
  active_intoSingleton _ _ _ (by rw [OperationFamily.used_operation]; simp)

lemma event_operationArrow (r : x.cell ⟶ y.cell)
    (w : ∀ i, Operation (y.pull r).colors (x.colors i)) (h : DisjointUses w) :
    event (x := y) (y := x) r w h ≫ operationArrow x e m =
      intoSingleton y r (m.useOperations _ (h.pre e.injective)) :=
  Index.ext rfl (fun _ => OperationFamily.operation_sub _ _ e.injective m w h)

end

namespace OperadAction

section Listing

variable {Z : Type*}

private structure Listing (u : I → Z) where
  n : ℕ
  e : I ≃ Fin n
  entries : Fin n → Z
  eqn : u = fun i => entries (e i)

private def listing (u : I → Z) : Listing u := by
  letI := Fintype.ofFinite I
  let e := Fintype.equivFin I
  exact ⟨_, e, fun j => u (e.symm j), funext fun _ => by simp⟩

end Listing

@[elab_as_elim]
def enumerate {motive : (I → Color T P) → Sort*}
    (step : ∀ (d : TermContext (Color T P)) (e : I ≃ d.Pos),
      motive (fun i => d.color (e i)))
    (u : I → Color T P) : motive u := by
  obtain ⟨n, e, d, rfl⟩ := listing u
  exact step ⟨n, d⟩ e

private def actionOn (s : X.Strong) (x : Index T) (e : I ≃ x.Pos)
    {c' : Color T x.cell} (m : OperationFamily (fun i => x.colors (e i)) c') :
    Multimap (fun i => X.obj (singleton (x.colors (e i)))) (X.obj (singleton c')) :=
  ((slotProjections_reindex x e).pack s).post (X.map (active_operationArrow x e m))

private def actionList (s : X.Strong) (m : OperationFamily u c) (l : Listing u) :
    Multimap (fun i => X.obj (singleton (u i))) (X.obj (singleton c)) := by
  obtain ⟨n, e, d, rfl⟩ := l
  exact actionOn s (atCell ⟨n, d⟩) e m

def action (s : X.Strong) (m : OperationFamily u c) :
    Multimap (fun i => X.obj (singleton (u i))) (X.obj (singleton c)) :=
  actionList s m (listing _)

private lemma actionOn_eval (s : X.Strong) (x : Index T) (e : I ≃ x.Pos)
    {c' : Color T x.cell} (m : OperationFamily (fun i => x.colors (e i)) c')
    (b : SectionLabels X F y) (r : x.cell ⟶ y.cell)
    (w : ∀ i, Operation (y.pull r).colors (x.colors (e i))) (h : DisjointUses w) :
    (actionOn s x e m).eval F (fun i => b.get (intoSingleton y r (w i))) =
      b.get (intoSingleton y r (m.useOperations w h)) := by
  let D := fun i => Operation (y.pull r).colors (x.colors i)
  obtain ⟨w, rfl⟩ := (Equiv.piCongrLeft' D e.symm).surjective w
  change DisjointUses (fun i => w (e i)) at h
  have g : DisjointUses w := by
    intro i j k
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    exact fun hi hj => congrArg _ (h hi hj)
  let d : SectionLabels X F x := b.push (event r w g)
  have input i : b.get (intoSingleton y r (w i)) = d.get (projectComponent x i) :=
    congrArg b.get (event_spot r w g i).symm
  change (actionOn ..).eval F (fun i => b.get (intoSingleton y r (w (e i)))) = _
  simp only [input]
  rw [actionOn, Multimap.post_eval, SlotProjections.pack_eval, d.active_value]
  exact congrArg b.get (event_operationArrow x e m r w g)

/-- Interpretation on arbitrary disjoint inputs at a common base. -/
lemma eval (s : X.Strong) (m : OperationFamily u c) (b : SectionLabels X F x) (r : P ⟶ x.cell)
    (w : ∀ i, Operation (x.pull r).colors (u i)) (h : DisjointUses w) :
    (action s m).eval F (fun i => b.get (intoSingleton x r (w i))) =
      b.get (intoSingleton x r (m.useOperations w h)) := by
  unfold action
  generalize listing u = l
  obtain ⟨n, e, d, rfl⟩ := l
  exact actionOn_eval s (atCell ⟨n, d⟩) e m b r w h

lemma spot_eval (s : X.Strong) (x : Index T) {c' : Color T x.cell}
    (r : I → x.Pos) (h : Function.Injective r)
    (m : OperationFamily (fun i => x.colors (r i)) c') (b : SectionLabels X F x) :
    (action s m).eval F (fun i => b.get (projectComponent x (r i))) =
      b.get (intoSingleton x (𝟙 x.cell) (m.operation x.colors r h)) :=
  eval s m b (𝟙 _) (fun i => .var _ (r i)) ((disjointUses_var _).pre h)

lemma pack (s : X.Strong) (x : Index T) {c' : Color T x.cell} (e : I ≃ x.Pos)
    (m : OperationFamily (fun i => x.colors (e i)) c') :
    action s m =
      ((slotProjections_reindex x e).pack s).post (X.map (active_operationArrow x e m)) := by
  apply Multimap.ext_eval
  intro F z
  obtain ⟨b, h⟩ := (slotProjections_reindex x e).exists_get s F z
  rw [← funext h, Multimap.post_eval, SlotProjections.pack_eval, b.active_value]
  exact spot_eval s x e e.injective m b

lemma action_unit (s : X.Strong) [Subsingleton I]
    (u : I → Color T P) (i : I) :
    action s (.unit u i) = .var _ i := by
  induction u using enumerate with
  | step d e =>
    let x := atCell d
    apply Multimap.ext_eval
    intro F z
    obtain ⟨b, h⟩ := (slotProjections_reindex x e).exists_get s F z
    rw [← funext h, Multimap.var_eval]
    refine (spot_eval s x e e.injective _ b).trans ?_
    rw [OperationFamily.operation, OperationFamily.unit_useOperations, intoSingleton_var]

lemma action_subst (s : X.Strong) {L : I → Type} [∀ i, Finite (L i)]
    {r : ∀ i, L i → K}
    (m : OperationFamily u c) (d : K → Color T P) (hr : InputPartition r)
    (w : ∀ i, OperationFamily (fun j => d (r i j)) (u i)) :
    action s (m.subst d hr w) =
      (action s m).subst r (fun i => action s (w i)) hr := by
  induction d using enumerate with
  | step d e =>
    let x := atCell d
    apply Multimap.ext_eval
    intro F z
    obtain ⟨b, h⟩ := (slotProjections_reindex x e).exists_get s F z
    rw [← funext h, Multimap.subst_eval]
    have acts := fun i => spot_eval s x (fun j => e (r i j))
      (e.injective.comp (OperationFamily.leg_inj hr i)) (w i) b
    refine (spot_eval s x e e.injective _ b).trans ?_
    rw [OperationFamily.subst_operation]
    refine (eval s m b (𝟙 P) _ (OperationFamily.disjointUses_leg x.colors e e.injective hr
          w)).symm.trans ?_
    exact congrArg ((action s m).eval F) (funext acts).symm

end OperadAction

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

open Index
open PhasedTangle (InputPartition)
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {X Y : SplitDiagram (Index T) C} {F : LaxLabels.{w} C}
variable {x y : Index T} {I K : Type} [Finite I] [Finite K]
variable {u : I → Color T P} {d : K → Color T P}

namespace OperadAction

lemma map (s : X.Strong) (t : Y.Strong) (f : X ⟶ Y) (m : OperationFamily u c) :
    (action s m).CommSquare (action t m) (fun i => f.app (singleton (u i)))
      (f.app (singleton c)) := by
  induction u using enumerate with
  | step d e =>
    let x := atCell d
    apply Multimap.CommSquare.of_eval
    intro F z
    obtain ⟨b, h⟩ := (slotProjections_reindex x e).exists_get s F z
    rw [← funext h, spot_eval s x e e.injective]
    exact (spot_eval t x e e.injective m (b.post f)).symm

abbrev stepMap (X : SplitDiagram (Index T) C) (c : Color T P) (r : Q ⟶ P) :
    X.obj (singleton c) ⟶ X.obj (singleton (c.pull r)) :=
  X.map ((singleton c).active_step r)

lemma step_get (b : SectionLabels X F x) {c' : Color T x.cell}
    (v : Operation x.colors c') (r : P ⟶ x.cell) :
    F.map (stepMap X c' r) (b.get (intoSingleton x (𝟙 _) v)) =
      b.get (intoSingleton x r (v.pull r)) := by
  refine (b.active _ ((singleton c').active_step r)).trans (congrArg b.get ?_)
  exact Index.ext rfl (Index.operations_comp_step (intoSingleton x (𝟙 x.cell) v) r)

lemma step_spot (b : SectionLabels X F x) (r : P ⟶ x.cell) (i : x.Pos) :
    F.map (stepMap X (x.colors i) r) (b.get (projectComponent x i)) =
      b.get (intoSingleton x r (.var (x.pull r).colors i)) :=
  (step_get b (.var _ i) r).trans
    (congrArg (fun v => b.get (intoSingleton x r v)) (Operation.pull_var _ i r))

lemma pull (s : X.Strong) (m : OperationFamily u c) (r : Q ⟶ P) :
    (action s m).CommSquare (action s (m.pull r))
      (fun i => stepMap X (u i) r) (stepMap X c r) := by
  induction u using enumerate with
  | step d e =>
    let x := atCell d
    apply Multimap.CommSquare.of_eval
    intro F z
    obtain ⟨b, h⟩ := (slotProjections_reindex x e).exists_get s F z
    rw [← funext h, spot_eval s x e e.injective]
    refine (step_get b (m.operation x.colors e e.injective) r).trans ?_
    rw [OperationFamily.operation_pull]
    refine (eval s (m.pull r) b r _ ((disjointUses_var _).pre e.injective)).symm.trans ?_
    exact congrArg ((action s (m.pull r)).eval F) (funext fun i => (step_spot b r (e i)).symm)

lemma projectComponent_singleton (a : Color T P) (i : Fin 1) :
    projectComponent (singleton a) i = 𝟙 (singleton a) :=
  Index.ext rfl (fun j => by cases (Subsingleton.elim j i); rfl)

lemma unary (s : X.Strong) (f : Unary a b) :
    (action s f).unary = X.map f.active_toArrow := by
  apply Multimap.atom_ext
  intro F z
  obtain ⟨d, h⟩ := (slotProjections_projectComponent (singleton a)).exists_get s F (fun _ => z)
  let r : Unit → Fin 1 := fun _ => 0
  have hf : intoSingleton (singleton a) (𝟙 _)
      (f.operation (singleton a).colors r (Function.injective_of_subsingleton r)) = f.toArrow := by
    refine Index.ext rfl ?_
    intro i
    cases (Subsingleton.elim i (r ()))
    rfl
  rw [← h (r ()), Multimap.unary_eval]
  refine (spot_eval s (singleton a) r (Function.injective_of_subsingleton r) f d).trans ?_
  rw [hf, projectComponent_singleton]
  exact (d.active_value f.active_toArrow).symm

end OperadAction

end

end OAI.Geometry.Skein.SpatialAlgebra
