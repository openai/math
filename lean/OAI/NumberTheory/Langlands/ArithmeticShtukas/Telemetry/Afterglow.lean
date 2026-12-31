module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Wave.WaveOps

/-!
# Itinerary geometry of a booking at the fixed donor

An afterglow is a regular chamber (absolute or long) with an exact
`q` appointment, together with a full palette at a wave-propagated
twin spark. This is used in transfer of sensor warrants at `q` and
in the KH (aperture kernel) authority.

In the generic chamber we don't use this structure. There all we need
is the horizontal twin spark with its `q`-lag mission (straight
exposure with the very same twin palette in folded colors).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

structure Afterglow (g : Config F) (s : Stage g.d.N) (q : Donor K) (I : Type) where
  land : County g K I
  k : I → s.Packet → ℤ

namespace Afterglow

variable (x : Afterglow g s q I)

def l : Lander g K s I := ⟨q, x.k⟩
abbrev visit := x.l.visit
def pal (b : Spark g) := b.bothSpin x.l.lag

structure Booking {A : Type} (k : A → ℤ) (N : ℕ) : Prop where
  high (a) : N ≤ k a
  sep {a a'} : a ≠ a' → N ≤ |k a - k a'|

/-- Year cutoff on the appointment (asking it for a long chamber
is free if `k` escapes). -/
def Late (U : UFrame I) (N : ℕ) : Prop :=
  ∀ᶠ i in U.f, Booking (x.k i) N

structure Good (U : UFrame I) (b : Spark g) : Prop where
  eligible : x.land.Eligible U (x.pal b)
  ref : x.land.r = x.l.lag
  long {c} : x.land = .long c → x.visit ∈ c.visits ∧ Lags.Escapes U x.k
  absolute {c} : x.land = .absolute c →
    (∃ k₀, ∀ i, x.k i = k₀) ∧ ∀ i, x.l.stop i ∈ c.visits
  nonneg : ∀ᶠ i in U.f, 0 ≤ x.k i
  mono : ∀ᶠ i in U.f, Monotone (x.l.turns i)
  restores : ∀ᶠ i in U.f, g.Stabilizes s (x.l.motion i)

/-- Flat chamber `x` versus one row `y`; the row may have more appointments. -/
structure Reads (y : Afterglow g s q J) (f : J → I) : Prop where
  k (j) : y.k j = x.k (f j)
  drops (j) : (y.land.acre j).DropsTo (x.land.acre (f j))

lemma Reads.palette {y : Afterglow g s q J} {f : J → I}
    (h : x.Reads y f) (b j) : (y.pal b).colors j = (x.pal b).colors (f j) := by
  have e : y.l.turns j = x.l.turns (f j) := congrArg (· ∘ s.pack) (h.k j)
  have e' : y.l.lag j = x.l.lag (f j) := congrArg (g.d.highLag q.p) e
  exact congrArg (fun r => (b.atTurn r).colors) e'

lemma fold (b) : x.visit.foldRamp (x.pal b) = b.both I :=
  Sked.foldRamp (⟨x.k, 1⟩ : Sked g s q I) b

lemma booking_of_escapes {A : Type} [Finite A] {k : I → A → ℤ} (h : Lags.Escapes U k)
    (N : ℕ) : ∀ᶠ i in U.f, Booking (k i) N := by
  have h₁ : ∀ᶠ i in U.f, ∀ a, (N : ℤ) ≤ k i a :=
    eventually_all.mpr fun a => (h.high a).eventually (eventually_ge_atTop _)
  have h₂ : ∀ᶠ i in U.f, ∀ a a', a ≠ a' → (N : ℤ) ≤ |k i a - k i a'| :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun e => (h.sep e).eventually (eventually_ge_atTop _)
  exact (h₁.and h₂).mono fun _ ⟨h₁, h₂⟩ => ⟨h₁, h₂ _ _⟩

lemma Good.late {x : Afterglow g s q I} {b} (h : x.Good U b)
    {c} (e : x.land = .long c) (N : ℕ) : x.Late U N :=
  booking_of_escapes (h.long e).2 N

end Afterglow
namespace Sked

def glow (x : Sked g s q I) : Afterglow g s q I := ⟨.long x.solo, x.k⟩

lemma OK.glow {x : Sked g s q I} {b} (h : x.OK U) (hb : b.Short) :
    x.glow.Good U b where
  eligible := h.solo_eligible hb
  ref := rfl
  long e := by cases e; exact ⟨List.mem_cons_self, h.land.escapes⟩
  absolute e := by cases e
  nonneg := h.land.escapes.eventually_nonneg
  mono := h.land.visit.mono
  restores := h.land.visit.restores

end Sked

namespace Wave

def glow (w : Wave g s q p I) : Afterglow g s q I := ⟨.long w.pair, w.x.k⟩

def flash (w : Wave g s q p I) (i : I) (J : Type) : Afterglow g s q J :=
  ⟨.absolute (w.r i), fun _ => w.x.k i⟩

variable {w : Wave g s q p I} {b : Spark g}

lemma OK.glow (h : w.OK U) (hb : b.Short) :
    w.glow.Good U b where
  eligible := h.pair_eligible hb
  ref := rfl
  long e := by cases e; exact ⟨w.x_mem, h.left.primary.escapes⟩
  absolute e := by cases e
  nonneg := h.left.primary.escapes.eventually_nonneg
  mono := h.left.primary.visit.mono
  restores := h.left.primary.visit.restores

lemma OK.flash (h : w.OK U) (hf : w.Fits b) (V : UFrame J) (N : ℕ) :
    ∀ᶠ i in U.f, (w.flash i J).Good V b ∧ (w.flash i J).Late V N := by
  filter_upwards [Afterglow.booking_of_escapes h.left.primary.escapes N,
    h.left.primary.escapes.eventually_nonneg, h.left.primary.visit.mono,
    h.left.primary.visit.restores] with i h₁ h₂ h₃ h₄
  refine ⟨?_, .of_forall fun _ => h₁⟩
  exact {
    eligible := h.abs_eligible hf i V
    ref := rfl
    long e := by cases e
    absolute e := by cases e; exact ⟨⟨_, fun _ => rfl⟩, fun _ => w.stop_x i⟩
    nonneg := .of_forall fun _ => h₂
    mono := .of_forall fun _ => h₃
    restores := .of_forall fun _ => h₄
  }

end Wave
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
