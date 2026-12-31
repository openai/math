module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Oculus

/-!
# Splicing on the overlap

Used for evaluation. Two related splices:

* **Metric** at the actual frequency (`mock`).
* **Scroll** (`wide`): fill in exterior wave amplitudes and phase,
  for the regular expansion where possible.

Both glue directly across the boundary, no cutoff. Use exact
matches through gates, and silence cancellations (e.g., if the
amplitude is zero, phase needn't be matched everywhere). See
`WideAPI`, `Atlas.display`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open Veil ER
open Corner hiding Pt
open Rows Set Filter Topology

variable {c : Source.Config} {j : Job c} (v : j.Venue)

namespace Job.Venue

open Classical in
/-- Outside the boxes use f; inside g. `boxes` quantifies an
echo translating *to* the reference box; we feed the opposite
index to `g`. -/
def patchwork {E : Type} (f : Pt → E) (g : j.Id → ℤ → Pt → E) (x : Pt) : E :=
  if h : x ∈ j.boxes v.half then g h.choose (-h.choose_spec.choose) x
  else f x

/-- Room to work solely in the corner representation: actual
box for the splice, enlarged by factor two. -/
def wideRoom (i : j.Id) (n : ℤ) : Set Pt :=
  {x | j.echo (-n) x ∈ j.spot i (2*v.half)}

/-- Phase regularity workspace: `Optic`, plus a tightened exterior.
(Not the phase-solving stage `Lit`.) -/
def Lit (x : ℋ Pt) : Prop :=
  j.Optic x ∨ Ev (x ∈ j.arena ∧ x ∉ j.boxes (1.5*v.half))

end Job.Venue

/-- Away from vertex segments of limiting width `b`.
This will be our workspace for wide amplitudes. -/
def Job.House (j : Job c) (b : ℝ) (x : ℋ Pt) : Prop :=
  Ev (x ∈ j.arena) ∧ Away (j.vertices b) x

namespace World

/-- Fill in wave amplitudes and phase using node *outer*
fields. Same regular metric in the scroll as before — not
trying to capture the singular mean in this expansion. -/
def wide (w : World j) : Scroll c := { w.scroll with
  amp := fun l => ⟨fun t =>
    v.patchwork (coef t (w.scroll.amp l))
      (fun i n => coef t ((w.coil i n).labA (v.hub i 0) (j.echo n 0) l))⟩
  phase := fun z =>
    v.patchwork (w.scroll.phase z)
      (fun i n x => (cell z.n 0 z.δ
        ((w.coil i n).labΦ (v.hub i 0) (j.echo n 0) none) x).re) }

/-- Actual evaluation in aligned coordinates, prior to tail
upgrade. Retains the original scroll; in the focus boxes the
metric comes from the *full* node formula. -/
def mock (k : ℝ) (w : World j) : Mock c where
  scroll := w.scroll
  metric y := v.patchwork (w.scroll.evaluated k y)
    (fun i n x => (w.coil i n).metric (v.hub i 0) k y (v.into i n x))

/-! ### Properties -/

/-- Assembled equations and regularity on a thick piece containing x.
Choice of `S` may depend on tick. Phase and amplitude regularity
at every tick/tone; equations through the specified tick. -/
structure LocalPanel (j : Job c) (x : Pt) (s : Scroll c) (d : Codes)
    (z : Tick) (wantEik : Prop) (S : Set Pt) : Prop where
  mem : x ∈ S
  thick : S ⊆ closure (interior S)
  arena : S ⊆ j.arena
  phase (z : Tick) : COn ⊤ (s.phase z) S
  amp (t : Tone) : COn ⊤ (s.A t) S
  wave (t : Tone) (_ : t.tick ≤ z) (l) : EqOn (coef t ((s.pen d).wave l)) 0 S
  eik (t : Tone) (_ : t.tick ≤ z) : wantEik → EqOn (coef t (s.pen d).eik) 0 S

variable (K : Scale) (pin : Bool) (b : ℝ) (e : Tick) (u : ℋ (Harp j))
local notation "k" => K.val

/-- Exact properties of `mock`. Carries the smoothness,
exterior, and metric time identities for `Mock.Basic` (but no size
estimates on the evaluation yet). Also:

* `room`: in a wide room, even on the overlap, can work with
  the node formula;
* `house`: away from vertex segments can use `wide` — even
  in a neighborhood, with exact metric equality;
* compatibility with taking primal, crucial for the pinning.
-/
structure Emits (w : ℋ (World j)) : Prop where
  smooth : Ev (COn ⊤ (Function.uncurry (mock v k w).metric) (univ ×ˢ j.arena))
  exterior : Ev (∀ y, EqOn ((mock v k w).metric y) (w.scroll.evaluated k y) v.exterior)
  room : Ev (∀ i n y, EqOn ((mock v k w).metric y)
    ((w.coil i n).metric (v.hub i b) k y ∘ v.into i n) (v.wideRoom i n))
  periodic : Ev (∀ y, (pin = false ∨ y = 0) →
    ∀ x ∈ j.arena, ∀ n, (mock v k w).metric y (j.echo n x) = (mock v k w).metric y x)
  past : pin = true → Ev (∀ y, ∀ x ∈ j.arena, x 0 ≤ 0 →
    (mock v k w).metric y x = (mock v k w).metric 0 x)
  house (x : ℋ Pt) (_ : j.House b x) :
    Ev (∀ᶠ p in 𝓝 x, ∀ y, (mock v k w).metric y p = (wide v w).evaluated k y p)
  primal : Ev (mock v k w.primal = (mock v k w).primal)

/-- Interface for both splices. Extends `Emits` with estimates,
regularity, support, equations (`panel`), leading behavior
(`mute`, `quiet`, `lead`) etc., on the wide fields.
`phase_ext`, `amp_ext`: they're actual extensions. -/
structure Display (w : ℋ (World j)) : Prop
    extends Emits v K pin b w where
  ok : Ev ((wide v w).OK)
  depth (z : ℋ Tick) (_ : Ev ((wide v w).Touched z)) :
    K.Bd 0 (fun [Cur] => (z.n : ℝ))
  amp (x : ℋ Pt) (_ : j.House b x) (t : ℋ Tone) :
    K.g.Sym ⊤ ((wide v w).A t) x (j.cost x) (j.ρ x ^ j.m)
  amp_smooth (x : ℋ Pt) (_ : j.House b x) :
    Ev (∀ t, CAt ⊤ ((wide v w).A t) x)
  aim (x : ℋ Pt) (_ : j.House b x) (d : ℝ) (_ : b < d) (_ : Ev (x ∉ j.tubes d)) :
    Ev (∀ t, (wide v w).A t =ᶠ[𝓝 x] 0)
  phase (x : ℋ Pt) (_ : v.Lit x) (z : ℋ Tick) :
    K.g.Sym ⊤ ((wide v w).phase z) x (j.cost x) 1
  /-- Wide equations through `z`. Include eikonal if the **hyperpoint**
  is Optic (thus `j.Optic @x` is a constant proposition in `Ev`). -/
  panel (x : ℋ Pt) (_ : v.Lit x) (z : Tick) :
    Ev (∃ S, LocalPanel j x (wide v w) w.ink z (j.Optic @x) S)
  mute : Ev (∀ t : Tone, t.tick < e → (wide v w).A t = 0)
  quiet : Ev (∀ z ≤ e, z ≠ 0 → (wide v w).phase z = 0)
  lead (x : ℋ Pt) (_ : j.Optic x) (i : j.Id) (n : ℋ ℤ)
      (_ : Ev (j.echo (-n) x ∈ (j.beam i).tube j.G j.w)) :
    Ev (JEq x ⊤ ((wide v w).phase 0) ((j.beam i).phase ∘ j.echo (-n)) ∧
      ∀ t : Tone, t.tick = e →
        JEq x ⊤ ((wide v w).A t) (v.strum u i t.k ∘ j.echo (-n)))
  phase_ext : Ev (∀ z, EqOn ((wide v w).phase z) (w.scroll.phase z) v.exterior)
  amp_ext : Ev (∀ t, EqOn ((wide v w).A t) (w.scroll.A t) v.exterior)
  solo : Ev (Solo v w) → Ev (
    (∀ z, z ≠ 0 → (wide v w).phase z = 0) ∧
    ∀ t, ¬ Allowed t → (wide v w).A t = 0)

end World

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
