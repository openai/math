module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.ScopeSite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Exists

/-!
# Engine for one model of the sensor atlas, all distinguished axes

Work over one Probe, quiet field, etc. Auxiliary contexts can vary;
the field map at an axis set depends only on the placement of those axes.
The context for running the loom will be chosen per finite set of axes.

See also ScopeSite (one context), Result (runs carpet), and
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Window` (placement and model).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

open _root_.CategoryTheory CategoryTheory
open BSDSpec Laurent SAC
open P2 (SensorAtlas)
open P2.SensorAtlas

variable {A : SensorAtlas}

abbrev mark (A : SensorAtlas) (σ : Equiv.Perm ℝ) : Marked := ⟨A, σ⟩

/-- Auxiliary choices for working in some axes. -/
structure Angle (N : A.Model) where
  labels : Equiv.Perm ℝ
  [world : ((mark A labels).realization N).World]
  model : P4.Model ((mark A labels).realization N)
  [full : model.Full]

namespace Angle

variable {N : A.Model}

abbrev ctx (p : Angle N) : P4.Context := @P4.Context.mk _ p.world p.model p.full

/-- The labels in the atlas of our axes (whether live or not). -/
def label (p : Angle N) : ℝ ↪ ℝ := P4.realAxis.trans p.labels.toEmbedding

/-- What we'll use about the model beyond the field-calibration data. -/
def AllWorld (N : A.Model) : Prop :=
  ∀ σ : Equiv.Perm ℝ, ((mark A σ).realization N).World

/-- Prescribe the label and ensure liveness at any countable list. -/
theorem facing (w : AllWorld N) {T : Type} [Countable T] (i j : T ↪ ℝ) :
    ∃ p : Angle N, ∀ t, p.label (i t) = j t ∧ i t ∈ p.ctx.model.axes := by
  let g := i.trans P4.realAxis
  let e := Equiv.ofInjective g g.injective
  obtain ⟨σ, hσ⟩ := Cardinal.extend_function_of_lt
    (e.symm.toEmbedding.trans j)
    ((Set.countable_range g).le_aleph0.trans_lt Cardinal.aleph0_lt_mk) ⟨.refl _⟩
  have := w σ
  obtain ⟨m, hf, live⟩ := P4.Model.exists_full_on
    ((mark A σ).realization N) (Set.countable_range i)
  refine ⟨⟨σ, m⟩, fun t => ⟨?_, live ⟨t, rfl⟩⟩⟩
  exact (hσ (e t)).trans
    (congrArg j (e.symm_apply_apply t))

attribute [local instance 2000] Preorder.smallCategory
set_option smartUnfolding false

variable (p : Angle N) {j : Jets (wire A.J.W)} (hj : Subordinate A.J.W A.J.j j)

/-- The one-angle scope (its axes labeled by `label`). -/
def scope : Scope (stock A.J.W A.J.standard j) (gPlaza N.P.up) A.b :=
  scopeOn (C := p.ctx) ((mark A p.labels).link N) hj

theorem safe (I : Finset ℝ) (live : ↑I ⊆ p.ctx.model.axes) :
    (p.scope hj).Certifies (rig p.ctx live) :=
  scopeOn_certifies _ _ I live

/-- Same field, codomain syntactically independent of the angle. -/
def readout (I : Finset ℝ) (d : I → Pole)
    (x : Subobject (rectangle (stock A.J.W A.J.standard j).W d)) :
    (gAlphabet N.q.up).S.Signal :=
  (p.scope hj).field I d x

theorem field_at (I : Finset ℝ) (m : A.Plan I)
    (hm : ∀ i : I, m.pos i = ⟨(none, p.label i), (0 : Fin 1)⟩)
    (d : I → Pole) (x) :
    p.readout hj I d x =
      signal ((m.frame (poles ∘ d)).alg N x).up := by
  obtain rfl : m = (mark A p.labels).win (phys I) := Plan.ext hm
  rfl

variable (w : AllWorld N)

abbrev ix (I : Finset ℝ) : I ↪ ℝ := Function.Embedding.subtype _

/-- Working choice at `I` to realize the axes literally labeled by `I`. -/
def patch (I : Finset ℝ) : Angle N := (facing w (ix I) (ix I)).choose

theorem patch_label {I : Finset ℝ} {i} (h : i ∈ I) : (patch w I).label i = i :=
  ((facing w (ix I) (ix I)).choose_spec ⟨i, h⟩).1

theorem patch_live (I : Finset ℝ) : ↑I ⊆ (patch w I).ctx.model.axes :=
  fun i h => ((facing w (ix I) (ix I)).choose_spec ⟨i, h⟩).2

theorem patch_field_eq {I J : Finset ℝ} (h : I ⊆ J) (d) (x) :
    (patch w I).readout hj I d x = (patch w J).readout hj I d x :=
  (field_at (patch w J) hj I ((mark A (patch w I).labels).win (phys I)) (by
    intro i
    change (⟨(none, (patch w I).label i), _⟩ : A.Axis) = _
    rw [patch_label w i.property, patch_label w (h i.property)]) d x).symm

/-- Global scope. -/
def panorama : Scope (stock A.J.W A.J.standard j) (gPlaza N.P.up) A.b where
  toAlphabet := gAlphabet N.q.up
  dimensioned := ((patch w ∅).scope hj).dimensioned
  field I := (patch w I).readout hj I
  quiet I := ((patch w I).scope hj).quiet I
  mono I := ((patch w I).scope hj).mono I
  bot I := ((patch w I).scope hj).bot I
  inf I := ((patch w I).scope hj).inf I
  calibration I := ((patch w I).scope hj).calibration I
  push I := ((patch w I).scope hj).push I
  enlarge {_ J} h e he :=
    (patch_field_eq hj w h _ _).trans (((patch w J).scope hj).enlarge h e he)
  enlarge_jet {_ J} h e he i s x t :=
    (patch_field_eq hj w h _ _).trans (((patch w J).scope hj).enlarge_jet h e he i s x t)

/-- Engine on all the distinguished axes of the atlas. -/
def engine : Laurent.Engine (stock A.J.W A.J.standard j) A.b where
  plaza := gPlaza N.P.up
  scope := panorama hj w
  axes := Set.univ
  many := Set.infinite_univ
  loom I _ := loom _ (patch_live w I)
  certify I _ :=
    let c := (patch w I).safe hj I (patch_live w I)
    ⟨c.wiring, c.mono, c.entropy⟩

theorem engine_field (I : Finset ℝ) (m : A.Plan I)
    (hm : ∀ i : I, m.pos i = ⟨(none, i.val), (0 : Fin 1)⟩)
    (d : I → Pole) (x) :
    (engine hj w).scope.field I d x =
      signal ((m.frame (poles ∘ d)).alg N x).up :=
  field_at (patch w I) hj I m (fun i => by rw [patch_label w i.property, hm]) d x

def carpet (S) (two : ⟨2,Nat.prime_two⟩ ∈ S) : Carpet (engine hj w) S where
  world := Spec.world S
  merlin I _ := merlin S two _ (patch_live w I)

theorem proper (S) (two) : (carpet hj w S two).Proper :=
  carpet_proper (engine hj w) S two (fun I _ => merlin S two _ (patch_live w I))
    (fun I _ => .here _ (patch_live w I))

theorem delivers : (engine hj w).Delivers := fun S two => ⟨_, proper hj w S two⟩

end Angle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
