module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellUI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.Defs

/-!
# The cubic interaction: source data

For the Laurent analysis of the cubic interaction we group samples across
the dilations, holding the other labels fixed. Here we specify these
indices and the input data (from the splitting of the response).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

/-- A slot (its dilation field will be varied), and a clock harmonic on each leaf. -/
abbrev Index := WSlot K × K × K × K

def clocks (J : K × K × K) : Fin 3 → K := ![J.1, J.2.1, J.2.2]

def replaceDil (m : WSlot K) (j : K) : WSlot K :=
  (m.1, m.bandlet, m.mirror, j, m.copyNum)

def label (u : Index) (j : K) (i : Fin 3) : Label K :=
  (replaceDil u.1 j, i.val, clocks u.2 i)

structure Eligible (d : Day) (u : Index) : Prop where
  slot : u.1 ∈ (d.now.slots d.booth.beats).set
  blank : u.1.dil = 0
  even : color u.1.chord = false
  mirror : u.1.mirror = 0
  clock (i) : clocks u.2 i ∈ d.now.harmonics.set
  sum : ∑ i, clocks u.2 i = 0

/-- Indices which differ at most in the wave-number (the first component
of the bandlet indexing the Fourier synthesis). -/
structure Like (u v : Index) : Prop where
  head : u.1.1 = v.1.1
  launch : u.1.bandlet.2 = v.1.bandlet.2
  tail : u.1.2.2 = v.1.2.2
  clocks : u.2 = v.2

def Book (d : Day) (χ : KV 4 → K) (u : Index) (r : K → Probe.Triad) : Prop :=
  ∀ j ∈ d.now.dilations.set,
    Probe.Triad.Book d χ u.1.chord (-2 * d.tickCost)
      (fun i => d.currentPhase (label u j i))
      (fun i => d.chordRaw (label u j i) 0) (r j)

structure Coat (d : Day) (χ : KV 4 → K) : Prop where
  fringe : Fringe (Mesh.wall σG (d.booth.Ice d.ret)).pad 0 χ
  one : ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam 1 → χ x = 1
  zero : ∀ x ∈ d.booth.Ice d.ret, x ∉ Yard → χ x = 0

structure Source (d : Day) (χ : KV 4 → K) (r : Index → K → Probe.Triad) : Prop where
  coat : Coat d χ
  book : ∀ u, Eligible d u → Book d χ u (r u)
  lift : Probe.Triad.Lift d ({u | Eligible d u} ×ˢ d.now.dilations.set)
    (Function.uncurry r)

/-! Some label facts. -/

variable {d : Day} {u : Index} {j : K}

theorem Eligible.replace_mem [Catalyst.Theory] (hu : Eligible d u) (hj : j ∈ d.now.dilations.set) :
    replaceDil u.1 j ∈ (d.now.slots d.booth.beats).set :=
  let b := Catalyst.Theory.boxes d.now d.booth.beats
  let h := b.slot.mp hu.slot
  b.slot.mpr ⟨h.group,h.chord,h.taste,h.bandlet,h.mirror,hj,h.copy⟩

theorem Eligible.label_mem [Catalyst.Theory] (hu : Eligible d u) (hj : j ∈ d.now.dilations.set)
    (i) : label u j i ∈ (d.now.labels d.booth.beats).set :=
  (Catalyst.Theory.boxes ..).label.mpr ⟨hu.replace_mem hj, ⟨i,rfl⟩, hu.clock i⟩

theorem label_leaf (u : Index) (j : K) (i : Fin 3) : (label u j i).leaf = i := by
  unfold Label.leaf
  rw [← Fin.val_inj]
  rw [← Nat.cast_inj (R := K)]
  exact (Classical.epsilon_spec (p := fun i' : Fin 3 => (i.val:K) = i'.val) ⟨i,rfl⟩).symm

theorem lifts_replaceDil {A R : Type} [Reps A R] {S : Set A}
    {f : A → WSlot K} {g : A → K} (h : LiftsOn f S) (k : LiftsOn g S) :
    LiftsOn (fun x => replaceDil (f x) (g x)) S :=
  h.fst.pair (h.snd.fst.pair (h.snd.snd.fst.pair (k.pair h.snd.snd.snd.snd)))

theorem lifts_clocks {A R : Type} [Reps A R] {S : Set A}
    {f : A → K × K × K} (h : LiftsOn f S) :
    LiftsOn (fun x => clocks (f x)) S := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact h.fst
  · exact h.snd.fst
  · exact h.snd.snd

theorem lifts_label {A R : Type} [Reps A R] {S : Set A}
    {f : A → Index} {g : A → K} (h : LiftsOn f S) (k : LiftsOn g S) (i) :
    LiftsOn (fun x => label (f x) (g x) i) S :=
  (lifts_replaceDil h.fst k).pair (.pair (.const _) ((lifts_clocks h.snd).apply _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
