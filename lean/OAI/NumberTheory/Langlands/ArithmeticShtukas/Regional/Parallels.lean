module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Probe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Road
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Hot.TwinHue

/-!
# Year alignment across a palette increase or sample restriction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

section
variable {J : Type}
variable (p : Pass g K I) (f : J → I)

def Pass.reindex : Pass g K J where
  v := ⟨p.v.d,p.v.k ∘ f⟩
  d := p.d
  D := p.D
  card := p.card
  hi := p.hi

lemma Pass.reindex_base {δ} (l : g.setup.Scope δ) (x : Ramp g.clock I) :
    ((p.reindex f).v.hover (x.reindex f) l).base = (p.v.hover x l).base ∘ f := rfl

end

variable {U : UFrame I} {x y : Ramp g.clock I} (e : Ramp.LE U.f x y)
variable {δ : Nat.Primes} (l : g.setup.Scope δ)

include e

lemma base_growth (v : LongVisit g K I) :
    ∀ᶠ i in U.f,
      ((v.hover x l).base i).venue = ((v.hover y l).base i).venue ∧
      ((v.hover x l).base i).side = ((v.hover y l).base i).side ∧
      ∀ z ∈ x.shape, ((v.hover x l).base i).colors z = ((v.hover y l).base i).colors z := by
  filter_upwards [e.eq] with i h
  refine ⟨rfl,rfl,fun z hz => ?_⟩
  rw [(alley_near v x l).colors, (alley_near v y l).colors]
  simp only [id_eq, h z hz]

lemma probe_growth {r : Stage g.d.N} {J : Type} {V : UFrame J}
    (b : U.Branch V) (k : J → r.Packet → ℤ) :
    ∀ᶠ j in V.f,
      (probeTerrain l x b k j).venue = (probeTerrain l y b k j).venue ∧
      (probeTerrain l x b k j).side = (probeTerrain l y b k j).side ∧
      ∀ z ∈ x.shape, (probeTerrain l x b k j).colors z = (probeTerrain l y b k j).colors z := by
  filter_upwards [b.reindex.tendsto.eventually e.eq, (probe_yard l x b k).colors,
    (probe_yard l y b k).colors] with j h hx hy
  refine ⟨rfl,rfl,?_⟩
  rw [hx,hy]
  exact h

variable {Pr : Price g K} {s s' : Sign} {fc fc' : Col → g.clock.Color}

lemma Pass.Hot.growth {p : Pass g K I} {c c' : County g K I}
    (h : p.Hot Pr U c x s fc) (k : p.Hot Pr U c' y s' fc') :
    ∀ z ∈ x.shape, fc z = fc' z := by
  intro z hz
  have q : g.clock.shift p.d (fc z) = g.clock.shift p.d (fc' z) :=
    h.hue_agree k rfl hz (e.sub hz) (e.eq.mono fun _ h => h z hz)
  simpa only [ClockData.shift_neg_shift] using congrArg (g.clock.shift (-p.d)) q

lemma Glade.Hot.growth {a : Glade g K} {S : Finset Nat.Primes} {r : Stage g.d.N}
    (h : a.Hot Pr S r U x s fc) (k : a.Hot Pr S r U y s' fc') :
    ∀ z ∈ x.shape, fc z = fc' z := by
  intro z hz
  have q : x.col z =ᶠ[U.f] y.col z := e.eq.mono fun _ h => h z hz
  exact tendsto_nhds_unique ((h.paints z hz).congr' q) (k.paints z (e.sub hz))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
