module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette

/-!
# Central time rings

These bookkeeping spaces are used in ADS screening and matching.
They live on the single lab time coordinate at the center, without
any phase variable, so repeat with period π rather than 2π. They are
used both in making gauge changes to normalize a regular solution
there and in computing the responses to insertion of a screen pilot,
particularly the torque.

As in the echo palettes we test both fees (price of the value) and
regularity on an entire disc. `Bell` is for a single function;
`Rings` adds tests for families, including selected motions with
moving widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Echo Wave

section
variable [Request] [Design] [Block] [Loom]
variable {A T : Type} [Prices A] [Arcs A] [Reps A T]
variable {X R : Type} [Reps X R]

structure Bell (P : Plan) (v : ℝ) (u : K → A) : Prop where
  price (t) : Price v (u t)
  lifts : Lifts u
  hol (t) : Hol u {t' | High P.p ((t' - t) / P.s.L t)}
  period (t j : K) : IntK j → u (t + K.pi * j) = u t

structure Rings (F : Family X) (v : ℝ) (u : X → K → A) : Prop where
  bell (x) : x ∈ F.dom → Bell (F.plan x) v (u x)
  lifts : LiftsOn (Function.uncurry u) (F.dom ×ˢ Set.univ)
  arc {x f} : F.paths x f → ∀ t, Arc (fun z => u (x z) (f z t))

variable {P : Plan} {F : Family X} {k v v' : ℝ}

section Bell

theorem Bell.const {a : A} (ha : Price v a) : Bell P v (fun _ => a) where
  price _ := ha
  lifts := .const _
  hol _ _ _ _ := .const _
  period _ _ _ := rfl

variable {u : K → A}

theorem Bell.reprice (h : Bell P v u)
    (hp : ∀ t, Price v' (u t)) : Bell P v' u :=
  { h with price := hp }

theorem Bell.mono (h : Bell P v u) (hle : v' ≤ v) : Bell P v' u :=
  h.reprice (fun t => (h.price t).mono hle)

/-- `Bell` is also the single-plan case of `Rings`. -/
theorem rings_singleton :
    Rings (Family.singleton P k) v (fun _ => u) ↔ Bell P v u :=
  ⟨fun h => h.bell () (Set.mem_univ ()), fun h =>
    { bell := fun _ _ => h
      lifts := h.lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _)
      arc := fun hp => hp.elim }⟩

end Bell

namespace Rings

theorem item {a : X → A} (ha : F.Item v a) :
    Rings F v (fun x _ => a x) where
  bell x hx := .const (ha.price x hx)
  lifts := ha.lifts.comp LiftsOn.id.fst (fun _ hx => hx.1)
  arc hp _ := ha.arc hp

theorem const {a : A} (ha : Price v a) :
    Rings F v (fun _ _ => a) :=
  item ⟨fun _ _ => ha, .const _, fun _ => .const _⟩

variable {u : X → K → A}

theorem price (h : Rings F v u) (x) (hx : x ∈ F.dom) (t) : Price v (u x t) :=
  (h.bell x hx).price t

theorem reprice (h : Rings F v u)
    (hp : ∀ x ∈ F.dom, ∀ t, Price v' (u x t)) : Rings F v' u :=
  { h with bell := fun x hx => (h.bell x hx).reprice (hp x hx) }

theorem mono (h : Rings F v u) (hle : v' ≤ v) : Rings F v' u :=
  { h with bell := fun x hx => (h.bell x hx).mono hle }

end Rings
end

namespace Bell

variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Average over one time period. -/
def mean (u : K → A) : A := K.pi⁻¹ • ∫ᶻ t in 0..K.pi, u t

/-- Mean-zero primitive of the mean-zero part. -/
def part (u : K → A) : K → A :=
  let h : K → A := fun t => ∫ᶻ s in 0..t, u s - mean u
  fun t => h t - mean h

/-- Iteration for a transverse primitive. -/
def pluck (ω : K) (w a : K → KV 2) : K → KV 2 :=
  let j := fun b : KV 2 => ![-b 1, b 0]
  fun t => - (ω⁻¹ • j (mean w)) + part (fun s => w s - ω • j (a s)) t

/-- Periodic solution for a transverse primitive: invert
derivative plus small nonzero rotation rate times quarter turn. -/
def lute (ω : K) (w : K → KV 2) : K → KV 2 :=
  fun t => Classical.epsilon (fun a => Convs (fun n => (pluck ω w)^[n] 0 t) a)

end Bell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
