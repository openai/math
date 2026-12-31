module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.After
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Using and removing the auxiliary variables

Context: ADS dann, F D4; axial oscillator. To deduce the
output grammar of the solve, we use an inflated grammar: additional
passive coordinates. Here we give the mechanism for passing
between ordinary membership and membership with these additional
coordinates.

* There are no calibrations or pricing conditions needed for
  this. In fact stability is the key point.
* In the optical case we can pass the change through the colored
  tint, including its final port-wise closure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

variable [Zoom]

namespace Space
variable {X Y XR YR : Type} [Prices X] [Reps X XR] [Prices Y] [Reps Y YR]
variable {P : Space X} {Q : Space Y}

private theorem good' (s : P.Stable) {f} (h : P f) : Lifts f :=
  s.good (f := fun _ => f) h ()

/-- A simple tensor of members of stable spaces belongs
to the tensor space. -/
theorem tensor_of_stable (s : P.Stable) (t : Q.Stable) {f g} (hf : P f) (hg : Q g) :
    P.tensor Q (fun z => f z.1 * g z.2) :=
  Hull.mem ⟨_, _, hf, hg, rfl⟩ (fun _ =>
    (LiftsOn.id.fst.post (good' s hf)).mul (LiftsOn.id.snd.post (good' t hg)))

theorem tensor_with_one (one : P 1) (t : Q.Stable) {g} (hg : Q g) :
    P.tensor Q (fun z => g z.2) :=
  Hull.mem ⟨1, _, one, hg, funext fun _ => (one_mul _).symm⟩
    (fun _ => LiftsOn.id.snd.post (good' t hg))

theorem tensor_fix [HullTheory]
    [AddCommGroup X] [AddCommGroup XR] [Module K X] [Module ℝ XR]
    [Arcs X] [Cart X] [RepsCart X XR]
    [AddCommGroup Y] [AddCommGroup YR] [Module K Y] [Module ℝ YR]
    [Arcs Y] [Cart Y] [RepsCart Y YR]
    (t : Q.Stable) {f} (h : P.tensor Q f) (x) :
    Q (fun y => f (x, y)) := by
  refine Hull.mapElim h t (Hull.normal_pull id (u := fun _ y => (x, y))
    (fun _ => .pair (.const _) .id)) ?_
  rintro k ⟨g, i, _, hi, e⟩ _
  change Q (fun y => k () (x, y))
  rw [e]
  exact t.smul (f := fun _ => i) (g x) hi

end Space

namespace tint

theorem pull [HullTheory] {X Y YR X' Y' YR' : Type}
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y] [Reps Y YR]
    [AddCommGroup YR] [Module ℝ YR] [RepsCart Y YR]
    [AddCommGroup Y'] [Module K Y'] [Prices Y'] [Arcs Y'] [Cart Y'] [Reps Y' YR']
    [AddCommGroup YR'] [Module ℝ YR'] [RepsCart Y' YR']
    {site : Y → X} {angle : Y → Air × K4 × K4}
    {site' : Y' → X'} {angle' : Y' → Air × K4 × K4}
    {Ω A} {P : Space X} {Q : Space X'}
    {f} (h : tint site angle Ω A P f)
    (π : Y' → Y) (σ : X' → X) (l : Lifts π)
    (s : ∀ y, site (π y) = σ (site' y))
    (a : ∀ y, angle (π y) = angle' y)
    (m : ∀ g, P g → Q (g ∘ σ)) :
    tint site' angle' Ω A Q (f ∘ π) := by
  have maps {y} (hy : (angle' y).2 ∈ Ω) : (angle (π y)).2 ∈ Ω := by rwa [a]
  refine ⟨h.bound.imp (fun _ e b _ hy => e b _ (maps hy)), fun p => ?_⟩
  obtain ⟨g, hg, e⟩ := h.approx p
  refine ⟨(fun b => g b ∘ π), ?_, fun b _ hy => e b _ (maps hy)⟩
  refine hg.map (Hull.normal_pull id (fun _ => l)) ?_
  rintro k ⟨c, i, hc, hi, he⟩ good
  refine Hull.mem ⟨_, _, hc, m i hi, ?_⟩ (fun b => l.post (good b))
  funext y
  simp only [id_eq, he, a, s, Function.comp_apply]

end tint

namespace Hearth

variable {i ρ : Type} {h : Hearth i} {f : Furnace i} {R : Space (Aux ρ)}

section
variable (s : h.space.Stable) (one : R 1)
include s one

theorem Has.constant {y} (hy : h.Has y) : h.HasAux R (fun _ => y) :=
  fun a b => Space.tensor_with_one one s (hy a b)

theorem Met.constant {y} (hy : h.Met y) : h.MetAux R (fun _ => y) :=
  Has.constant s one hy

theorem Nice.constant [HullTheory] [Finite i] [Finite ρ]
    {j} (hj : h.Nice f j) : h.NiceAux f R (fun _ => j) :=
  tint.pull hj Prod.snd Prod.snd LiftsOn.id.snd (fun _ => rfl) (fun _ => rfl)
    (fun _ => Space.tensor_with_one one s)

end

variable [HullTheory] [Finite i] [Finite ρ] (s : h.space.Stable)
include s

theorem HasAux.specialize {y} (hy : h.HasAux R y) (t) : h.Has (y t) :=
  fun a b => Space.tensor_fix s (hy a b) t

theorem MetAux.specialize {y} (hy : h.MetAux R y) (t) : h.Met (y t) :=
  HasAux.specialize s hy t

theorem NiceAux.specialize {j} (hj : h.NiceAux f R j) (t) : h.Nice f (j t) :=
  tint.pull hj (t, ·) (t, ·) (.pair (.const _) .id) (fun _ => rfl) (fun _ => rfl)
    (fun _ e => Space.tensor_fix s e t)

end Hearth

namespace Boiler
/-! ## Deflating grammar-preservation hypotheses -/

/-- An auxiliary space for use with constant extensions. -/
theorem exists_full [HullTheory] (w : ℝ) : ∃ R : Space (Aux Unit), R.Full w :=
  ⟨UniformZ w,
    { stable := (Hull.stable_uniform w).congr (fun _ => ⟨fun u => u (), fun u _ => u⟩)
      one := UniformZ.const _
      mul := UniformZ.mul'
      width := fun hf => hf }⟩

variable {i : Type} [Finite i] {h : Hearth i} {f : Furnace i} {l : Load} {y : Air → MP i}
variable [HullTheory]

theorem has_mean (hw : h.Warm f l) (hy : h.Has y) :
    h.Met (fun a => Clock.mean (y a)) := by
  obtain ⟨_, hr⟩ := exists_full f.oracle.w
  have s := hw.full.stable
  exact ((hw.steam hr).mean (hy.constant s hr.one)).specialize s 0

theorem has_C (hl : h.Lit f l) (hy : h.Has y) :
    h.Has (fun a => (f.ops a).C (Clock.osc (y a))) := by
  obtain ⟨_, hr⟩ := exists_full f.oracle.w
  have s := hl.full.stable
  exact ((hl.amp hr).C (hy.constant s hr.one)).specialize s 0

theorem has_T (hl : h.Lit f l) (hy : h.Has y) :
    h.Has (fun a => (f.ops a).T (Clock.osc (y a))) := by
  obtain ⟨_, hr⟩ := exists_full f.oracle.w
  have s := hl.full.stable
  exact ((hl.amp hr).T (hy.constant s hr.one)).specialize s 0

end Boiler

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
