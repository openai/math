module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

/-!
# Relaxed limits of vector-valued degrees

Parallel to `OAI.NumberTheory.BSD.RADCOM.C09.Relax.Basic`, for values in a general ordered topological
space; no boundedness requirement here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg

open Filter Set Topology

variable {ι : Type*} {L : ι → Type*} {X V : Type*} [TopologicalSpace V]
variable (l : Filter ι) (rep : (∀ i, L i) → X → Prop)
  (d : ∀ i, Deg (L i) V) (D : Deg X V)

structure VRecover (xs : ∀ i, L i) (x : X) : Prop where
  rep : rep xs x
  reg : D.Reg x
  ev : ∀ᶠ i in l, (d i).Reg (xs i)
  lim : Tendsto (fun i => (d i).deg (xs i)) l (𝓝 (D.deg x))

/-- Values attainable at representatives of x. -/
def attainable (x : X) : Set V :=
  {s | ∃ xs, rep xs x ∧ (∀ᶠ i in l, (d i).Reg (xs i)) ∧
      Tendsto (fun i => (d i).deg (xs i)) l (𝓝 s)}

variable [PartialOrder V]

structure VRelax : Prop where
  lower {xs x s} (h : rep xs x) (ev : ∀ᶠ i in l, (d i).Reg (xs i))
    (lim : Tendsto (fun i => (d i).deg (xs i)) l (𝓝 s)) :
    D.Reg x ∧ s ≤ D.deg x
  upper {x} (hx : D.Reg x) : ∃ xs, VRecover l rep d D xs x

def vrelax [Nonempty V] : Deg X V where
  Reg x := (attainable l rep d x).Nonempty
  deg x := Classical.epsilon (IsGreatest (attainable l rep d x))

variable {l rep d D} {xs : ∀ i, L i} {x : X}

lemma VRelax.lower' (h : VRelax l rep d D) {s} (hs : s ∈ attainable l rep d x) :
    D.Reg x ∧ s ≤ D.deg x := by
  obtain ⟨_, hrep, hev, hlim⟩ := hs
  exact h.lower hrep hev hlim

omit [PartialOrder V] in
lemma VRecover.mem (h : VRecover l rep d D xs x) : D.deg x ∈ attainable l rep d x :=
  ⟨xs, h.rep, h.ev, h.lim⟩

lemma VRelax.greatest (h : VRelax l rep d D) (hx : D.Reg x) :
    IsGreatest (attainable l rep d x) (D.deg x) := by
  obtain ⟨_, hxs⟩ := h.upper hx
  exact ⟨hxs.mem, fun _ hs => (h.lower' hs).2⟩

lemma vRelax_iff : VRelax l rep d D ↔
    ∀ x, (D.Reg x ↔ (attainable l rep d x).Nonempty) ∧
      (D.Reg x → IsGreatest (attainable l rep d x) (D.deg x)) := by
  constructor
  · intro h x
    refine ⟨⟨?_, ?_⟩, fun hx => h.greatest hx⟩
    · exact fun hx => ⟨_, (h.greatest hx).1⟩
    · rintro ⟨_, hs⟩
      exact (h.lower' hs).1
  · intro h
    constructor
    · intro xs x s hxs hev hl
      have hs : s ∈ attainable l rep d x := ⟨_, hxs, hev, hl⟩
      have hx := (h x).1.mpr ⟨_, hs⟩
      exact ⟨hx, ((h x).2 hx).2 hs⟩
    · intro x hx
      obtain ⟨xs, hxs, hev, hl⟩ := ((h x).2 hx).1
      exact ⟨_, hxs, hx, hev, hl⟩

lemma VRelax.same (h : VRelax l rep d D) {E} (h' : VRelax l rep d E) : D.Same E := by
  have hr x := (vRelax_iff.mp h x).1.trans (vRelax_iff.mp h' x).1.symm
  exact ⟨hr, fun hx => (h.greatest hx).unique (h'.greatest ((hr _).mp hx))⟩

lemma VRelax.vrelax [Nonempty V] (h : VRelax l rep d D) :
    VRelax l rep d (vrelax l rep d) := by
  refine vRelax_iff.mpr fun x => ⟨.rfl, fun hx => ?_⟩
  exact Classical.epsilon_spec (p := IsGreatest (attainable l rep d x))
    ⟨_, h.greatest ((vRelax_iff.mp h x).1.mpr hx)⟩

lemma VRelax.of_attainable {M : ι → Type*}
    {rep' : (∀ i, M i) → X → Prop} {e : ∀ i, Deg (M i) V}
    (h : VRelax l rep d D) (ha : ∀ x, attainable l rep' e x = attainable l rep d x) :
    VRelax l rep' e D := by
  refine vRelax_iff.mpr fun x => ?_
  rw [ha]
  exact vRelax_iff.mp h x

end OAI.NumberTheory.BSD.RADCOM.Deg
