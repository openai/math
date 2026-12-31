module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cases

/-!
# Regular visits through an era
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace County

/-- A visit assignment through an era. -/
inductive Port : County g K I → Type
  | absolute {p : AbsPlan g K} (v : Visit g K) (mem : v ∈ p.visits) : Port (.absolute p)
  | long {p : LongPlan g K I} (v : LongVisit g K I) (mem : v ∈ p.visits) : Port (.long p)

variable {c : County g K I}

namespace Port

/-- Assigned donor. -/
def d : Port c → Donor K
  | .absolute v _ => v.d
  | .long v _ => v.d

/-- Visit of the year. -/
def stop : Port c → I → Visit g K
  | .absolute v _ => fun _ => v
  | .long v _ => v.stop

/-- Repeated-slot profile shape, constant through the era. -/
def profile (w : Port c) (l : g.setup.Scope p) : g.setup.QuakeShape :=
  match w with
  | .absolute v _ => g.shape l v.l v.r
  | .long .. => g.slot l

/-- Realization at a port through the era. To be used at `p = w.d.p`. -/
def terrain (w : Port c) (l : g.setup.Scope p) (i : I) (X : Col → g.clock.Color) :
    Terrain l (fun _ => w.profile l) :=
  match w with
  | .absolute v _ => g.bankVisit l v X
  | .long v _ => g.plainLag l (v.k i) (g.clock.fold v.d.p (v.fold i) ∘ X)

/-- Port terrain family. -/
abbrev terrains (w : Port c) (l : g.setup.Scope p) (x : Ramp g.clock I) :=
  fun i => w.terrain l i (x.colors i)

lemma d_stop (w : Port c) (i : I) : (w.stop i).d = w.d := by cases w <;> rfl

lemma mem_stop (w : Port c) (i : I) : w.stop i ∈ (c.acre i).visits := by
  cases w with
  | absolute _ hv => exact hv
  | long v hv => exact List.mem_map.mpr ⟨v, hv, rfl⟩

lemma exists_stop {i} {v} (hv : v ∈ (c.acre i).visits) :
    ∃ w : c.Port, w.stop i = v := by
  cases c with
  | absolute => exact ⟨.absolute v hv, rfl⟩
  | long =>
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact ⟨.long w hw, rfl⟩

instance : Finite c.Port := by
  classical
  cases c with
  | absolute p =>
    refine Finite.of_surjective
      (fun v : {v // v ∈ p.visits} => Port.absolute v.1 v.2) ?_
    intro w; cases w with | absolute v h => exact ⟨⟨v,h⟩, rfl⟩
  | long p =>
    refine Finite.of_surjective
      (fun v : {v // v ∈ p.visits} => Port.long v.1 v.2) ?_
    intro w; cases w with | long v h => exact ⟨⟨v,h⟩, rfl⟩

end Port
end County
end OAI.NumberTheory.Langlands.ArithmeticShtukas
