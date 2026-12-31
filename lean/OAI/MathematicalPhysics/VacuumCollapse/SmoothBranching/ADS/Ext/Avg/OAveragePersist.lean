module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageCore

/-!
# Persistence through optical averaging

Companion to Average.Core.

When replaying a WKB computation with different inputs, we want to
reason that a certain relation between the inputs persists to the outputs.
For example, this helps implement cancellation arguments in ADS bchirp and
breact. Sometimes the relation is local in degree and we can fold it into
the grammar. Here is an interface that needs no such locality.

* Work in the context of the optical stack procedure, with its usual
  legality hypotheses.
* Consider any property of whole families of series.
* Require it be **persistent**: closed under the basic algebra, derivatives,
  and limits through the relevant degrees; and closed under some axis
  operations like primitives, within the relevant axes.
* Then it propagates through averaging.

All profiles in the persistence criterion are grammatical through the
relevant degrees. In particular, we can reason using width bounds. And
the primitive need only preserve the property on admitted profiles.

See Frame.Persistent.cuts for the interval corollary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter ZoomCalc
open Raw (Above)

variable [Zoom] {β σ α : Type} [LinearOrder α] {ι : α → Type}

section

variable [Finite α] [Finite σ] [∀ a, Finite (ι a)]

namespace Rig

/-- Generator at axis `a`, assembled with all shifts. -/
def chainGen (L : Rig ι) (H : Series σ (GO ι)) (a : α) (ℓ : ℕ) : Series σ (GO ι) :=
  ⟨fun n (θ, z) => (L.dev a θ).gen (focusS a (L.cut H (Iio a)) θ) ℓ n (θ a, z)⟩

/-- Flux at axis `a`, assembled with all shifts. -/
def chainFlux (L : Rig ι) (H : Series σ (GO ι)) (a : α) (ℓ : ℕ) : Series σ (GO ι) :=
  ⟨fun n (θ, z) =>
    let h := focusS a (L.cut H (Iio a)) θ
    flux h ((L.dev a θ).gen h) ℓ n z⟩

end Rig
end

namespace Frame

variable (A : Frame β σ (Clocks ι))

def Script (F : β → Series σ (GO ι)) : Prop :=
  ∀ n ∈ A.degrees, A.G n (fun b => F b n)

def Free (s : Set α) (F : β → Series σ (GO ι)) : Prop :=
  ∀ n ∈ A.degrees, ∀ b, Clocks.Free s (F b n)

variable [Finite σ] [∀ a, Finite (ι a)]

def Admitted (B : β → Guards ι) (a : α) (F : β → Series σ (GO ι)) : Prop :=
  ∀ n ∈ A.degrees, ∀ b θ, (B b a θ).Admit (A.Ω b) (Clocks.focus a (F b n) θ)

/-- Criterion on whole series. `s` specifies which axes to traverse. -/
structure Persistent (L : β → Rig ι) (B : β → Guards ι)
    (s : Set α) (P : (β → Series σ (GO ι)) → Prop) : Prop where
  zero : P 0
  one : P 1
  add {F G} : A.Script F → A.Script G → P F → P G → P (F + G)
  mul {F G} : A.Script F → A.Script G → P F → P G → P (F * G)
  smul {F} (q : ℚ) : A.Script F → P F → P ((q : KC) • F)
  deriv_x {F} : A.Script F → P F → ∀ j, P (fun b => (F b).map (dx j))
  deriv_p {F} : A.Script F → P F → ∀ j, P (fun b => (F b).map (dp j))
  limit {G} {F : ℕ → _} :
    (∀ k, A.Script (F k)) → (∀ k, P (F k)) →
    (∀ n ∈ A.degrees, ∀ p, ∀ᶠ k in atTop, ∀ b, Above (A.Ω b) p (F k b n - G b n)) →
    P G

  χ {a} : a ∈ s →
    P (fun b => Series.C (fun (θ, z) => ((L b).dev a θ).χ z))
  M {a} : a ∈ s → ∀ j k,
    P (fun b => Series.C (fun (θ, z) => ((L b).dev a θ).M j k z))
  mean {F a} : a ∈ s → A.Script F → A.Free (Iio a) F → P F →
    P (fun b => (F b).map (Clocks.mean a))
  J {F a} : a ∈ s → A.Script F → A.Free (Iio a) F → A.Admitted B a F → P F →
    P (fun b => (F b).map (primitive a ((L b).dev a)))

end Frame

section

variable [Finite α] [Finite σ] [∀ a, Finite (ι a)]

/-- Conclusion for a single step. -/
structure PersistsAt (L : β → Rig ι) (H : β → Series σ (GO ι))
    (P : (β → Series σ (GO ι)) → Prop) (a : α) : Prop where
  after : P (fun b => (L b).cut (H b) (Iic a))
  gen (ℓ) : P (fun b => (L b).chainGen (H b) a ℓ)
  flux (ℓ) : P (fun b => (L b).chainFlux (H b) a ℓ)

end

class PersistTheory : Prop where
  step [Zoom] {β σ α : Type} [LinearOrder α] {ι : α → Type}
    [Finite α] [Finite σ] [∀ a, Finite (ι a)]
    {A : Frame β σ (Clocks ι)} {L B Q H s P}
    (h : A.Persistent L B s P) (hL : A.Armed L B Q) (hH : A.Start Q H)
    {a} (ha : a ∈ s) (hp : P (fun b => (L b).cut (H b) (Iio a))) :
    PersistsAt L H P a

namespace Frame.Persistent

export PersistTheory (step)

variable [Finite α] [Finite σ] [∀ a, Finite (ι a)]
  {A : Frame β σ (Clocks ι)} {L : β → Rig ι} {B : β → Guards ι}
  {Q : β → OH} {H : β → Series σ (GO ι)} {s : Set α}
  {P : (β → Series σ (GO ι)) → Prop}

theorem cuts [PersistTheory] (h : A.Persistent L B s P)
    (hL : A.Armed L B Q) (hH : A.Start Q H)
    {u v} (hu : IsLowerSet u) (hv : IsLowerSet v)
    (sub : u ⊆ v) (ax : v \ u ⊆ s) (hp : P (fun b => (L b).cut (H b) u)) :
    P (fun b => (L b).cut (H b) v) := by
  induction v, hv using Clocks.cutInduction with
  | empty =>
    rwa [sub.antisymm (empty_subset _)] at hp
  | step a ih =>
    by_cases ha : a ∈ u
    · rwa [sub.antisymm (fun _ h => hu h ha)] at hp
    have before : u ⊆ Iio a := fun _ hx => lt_of_not_ge fun h => ha (hu h hx)
    have pg := ih before fun _ hb => ax ⟨Iio_subset_Iic_self hb.1, hb.2⟩
    exact (h.step hL hH (ax ⟨le_rfl, ha⟩) pg).after

end Frame.Persistent

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg
