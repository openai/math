module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Generating an angular factor algebra

Tool for playing the compact-stage WKB solver (ADS `breact`).
See `O.Tensor.Core`.

* Given a collection of seeds, generate the smallest pool of angular
  factors closed under multiplication and coordinate differentiation,
  with one and momentum components.
* For uses in sharp estimates, `Pool.arc` helps inherit analyticity of
  the seed factors along specific curves.
* Everything's done for families over an arbitrary index; this makes it
  easy to change parametrizations.
* `Pool.fluid` and `Pool.broad` are for the actual solver spectator form,
  with joint regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Counter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Lucid
open OpticK (Phase)

variable [Zoom] {β : Type}

namespace Pool

def dir : Bool × Fin 4 → Phase 4
  | (false, i) => (Pi.single i 1, 0)
  | (true, i) => (0, Pi.single i 1)

def diff (f : OH) (d : Bool × Fin 4) : OH :=
  fun z => difZ f z (dir d)

end Pool

inductive Pool (S : Set (β → OH)) : (β → OH) → Prop
  | seed {s} : s ∈ S → Pool S s
  | one : Pool S 1
  | momentum (i : Fin 4) : Pool S (fun _ z => (z.2 i : KC))
  | mul {f g} : Pool S f → Pool S g → Pool S (f * g)
  | deriv {f} : Pool S f → ∀ d, Pool S (fun b => Pool.diff (f b) d)

namespace Pool

variable {γ : Type} {S : Set (β → OH)} {f : β → OH}

theorem comp (hf : Pool S f) (i : γ → β) {T : Set (γ → OH)}
    (hi : ∀ s ∈ S, Pool T (s ∘ i)) : Pool T (f ∘ i) := by
  induction hf with
  | seed h => exact hi _ h
  | one => exact .one
  | momentum => exact .momentum _
  | mul _ _ a b => exact a.mul b
  | deriv _ d h => exact h.deriv d

theorem reindex (i : γ → β) {g : γ → OH} :
    Pool ((· ∘ i) '' S) g ↔ ∃ f, Pool S f ∧ f ∘ i = g := by
  constructor
  · intro h
    induction h with
    | seed hs =>
      obtain ⟨s, h, rfl⟩ := hs
      exact ⟨_, .seed h, rfl⟩
    | one => exact ⟨_, .one, rfl⟩
    | momentum j => exact ⟨_, .momentum j, rfl⟩
    | mul _ _ a b =>
      obtain ⟨_, ha, rfl⟩ := a
      obtain ⟨_, hb, rfl⟩ := b
      exact ⟨_, ha.mul hb, rfl⟩
    | deriv _ d a =>
      obtain ⟨_, ha, rfl⟩ := a
      exact ⟨_, ha.deriv d, rfl⟩
  · rintro ⟨_, h, rfl⟩
    exact h.comp i (fun s hs => .seed ⟨s, hs, rfl⟩)

open Filter

theorem agree (hf : Pool S f) {a b : β} {z : Phase 4}
    (h : ∀ s ∈ S, s a =ᶠ[nhdsZ z] s b) : f a =ᶠ[nhdsZ z] f b := by
  induction hf with
  | seed hs => exact h _ hs
  | one | momentum => exact .rfl
  | mul _ _ h k => exact h.mul k
  | deriv _ d ih =>
    exact (eventually_eventually_nhdsZ ih).mono (fun _ h => difZ_congr h (dir d))

variable [ArcTheory]

theorem holAt (hf : Pool S f) {b : β} {z : Phase 4}
    (h : ∀ s ∈ S, HolAt (s b) z) : HolAt (f b) z := by
  induction hf with
  | seed hs => exact h _ hs
  | one => exact .const _
  | momentum i => exact ⟨0, fun _ ha _ => (ha.snd.apply i).ofK⟩
  | mul _ _ hf hg => exact hf.mul hg
  | deriv _ d hf => exact hf.holAt_difZ_const _

/-- Propagate analyticity along a curve. The scenario index
may depend arbitrarily on the curve parameter, provided we can
pass through all seeds, including on slightly translated curves.
-/
theorem arc (hf : Pool S f) {b : K → β} {z : K → Phase 4}
    (hp : Arc (fun t => (z t).2))
    (hol : ∀ s ∈ S, ∀ a x, HolAt (s a) x)
    (seeds : ∀ s ∈ S, ∀ᶠ h in nhdsZ 0, Arc (fun t => s (b t) (z t + h))) :
    Arc (fun t => f (b t) (z t)) := by
  suffices ∀ᶠ h in nhdsZ 0, Arc (fun t => f (b t) (z t + h)) by
    simpa only [add_zero] using of_eventually_nhdsZ this
  induction hf with
  | seed hs => exact seeds _ hs
  | one => exact Eventually.of_forall (fun _ => .const _)
  | momentum i =>
    exact Eventually.of_forall (fun h => ((hp.add (Arc.const h.2)).apply i).ofK)
  | mul _ _ a c => exact (a.and c).mono (fun _ h => h.1.mul h.2)
  | deriv hf d ih =>
    filter_upwards [eventually_eventually_nhdsZ ih] with h h'
    refine arc_of_hasDifZ
      (fun t _ => (hf.holAt (fun s hs => hol s hs (b t) (z t + h))).hasDifZ (dir d)) ?_
    simpa only [add_assoc] using (limZ_line h (dir d)).tendsto.eventually h'

/-! ## Joint analyticity -/

variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]

omit [ArcTheory] [Prices V] [Arcs V] [Cart V] in
private theorem diff_eq (g : β → OH) (i : V → β) (d : Bool × Fin 4) :
    (fun z : V × Phase 4 => diff (g (i z.1)) d z.2) =
      fun z => difZ (fun y => g (i y.1) y.2) z (0, dir d) := by
  funext z
  refine difZ_congr_line (Eventually.of_forall (fun _ => ?_))
  rw [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  rfl

/-- Joint width on a disc. -/
theorem broad (hf : Pool S f) {i : V → β} {w : ℝ} {x : V × Phase 4}
    (h : ∀ s ∈ S, Hol (fun z => s (i z.1) z.2) (disc w x)) :
    Hol (fun z => f (i z.1) z.2) (disc w x) := by
  induction hf with
  | seed hs => exact h _ hs
  | one => exact .const _
  | momentum j => exact fun _ ha _ => (ha.snd.snd.apply j).ofK
  | mul _ _ a b => exact a.mul b
  | deriv _ d ih =>
    rw [diff_eq]
    exact ih.hol_difZ_const (.disc ..) _

variable [TransferTheory] [FilterTheory]

theorem uniform {R : Type} [AddCommGroup R] [Module ℝ R] [Reps V R] [RepsCart V R]
    (hf : Pool S f) {i : V → β} {w : ℝ}
    (h : ∀ s ∈ S, UniformZ w (fun z : V × Phase 4 => s (i z.1) z.2)) :
    UniformZ w (fun z : V × Phase 4 => f (i z.1) z.2) := by
  refine ⟨?_, fun z => hf.broad (fun s hs => (h s hs).hol z)⟩
  induction hf with
  | seed hs => exact (h _ hs).lifts
  | one => exact .const _
  | momentum j => exact (LiftsOn.id.snd.snd.apply j).ofK
  | mul _ _ a b => exact a.mul b
  | deriv hf d ih =>
    rw [diff_eq]
    have k := ih.difZ_local (fun z _ => ⟨Set.subset_univ _, hf.broad
      (fun s hs => (h s hs).hol z)⟩)
    exact k.comp (f := fun z => (z, (0, dir d)))
      (.pair .id (.const _)) (by intro _ _; exact ⟨trivial, trivial⟩)

variable {ρ : Type}

/-- Angular factors generated by a pool of seeds. -/
def ether (S : Set (Panel β ρ → OH)) : Ether β ρ :=
  fun c => Pool S c.slice

theorem fluid [Finite ρ] {S : Set (Panel β ρ → OH)} {w : ℝ}
    (h : ∀ s ∈ S, ∀ b, UniformZ w (fun z : Screen ρ => s (b, z.1) z.2)) :
    (ether S).Fluid where
  one := Pool.one
  momentum i := Pool.momentum i
  mul := Pool.mul
  dx c j := Pool.deriv c (false, j)
  dp c j := Pool.deriv c (true, j)
  width := ⟨w, fun _ hf b => Pool.uniform hf (h · · b)⟩

end Pool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Counter
