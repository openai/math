module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Evaluation
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Dose

/-!
# F interface: laws of a cascade
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point}

section
variable (C : Concerto E Amp.w) (T : Zoom E) (I : ℕ → Type) [∀ n, Finite (I n)]

/-- Batched prefix objects in which the pulse radii are measured. -/
abbrev choir (x : ℕ) (k : ℕ → ℕ) :=
  fun n => ACloud.pi (fun _ : I n => C.voice x (k n))

variable {T I} {x : ℕ} {k : ℕ → ℕ}

/-- Notation-in-words for a pulse bound. -/
abbrev Low (r : HR) (u : C.Pulse T I x k) : Prop :=
  u ∈ T.ice (C.choir I x k) r

abbrev shade (a : HR) (u : C.Pulse T I x k) :=
  T.dose (C.choir I x k) a u
end

namespace Cascade

variable {C : Concerto E Amp.w} {T : Zoom E} {I : ℕ → Type} [∀ n, Finite (I n)]

/-- Laws supplied by Gait for a zoom and batch.
-/
structure Flowing (F : Cascade C T I) (P : Tactus C) : Prop extends F.Alive P where
  digit_sub {x k} (k' : Fine k) {u v : C.Pulse T I x k}
      (hu : C.Low room u) (hv : C.Low room v) :
    F.digit x k (u-v) = F.digit x k u - F.digit x k v
  digit_smul {x k} (k' : Fine k) {u : C.Pulse T I x k} (hu : C.Low room u)
      (r : T.target.R) :
    F.digit x k (r • u) = r • F.digit x k u
  digit_onto {x k} (k' : Fine k) (a : F.Mark x k) :
    ∃ u, C.Low room u ∧ F.digit x k u = a
  digit_zero_iff {x k} (k' : Fine k) {u : C.Pulse T I x k} (hu : C.Low room u) :
    F.digit x k u = 0 ↔ C.Low pitch⁻¹ u
  low_down {x j k} (k' : Fine k) (j' : Fine j) (le : j ≤ᶠ[uf.f] k)
      {u : C.Pulse T I x k} {r} (hr : 0 < r) (hu : C.Low r u) :
    C.Low r (C.stepDown x j k u)
  digit_down {x j k} (k' : Fine k) (j' : Fine j) (le : j ≤ᶠ[uf.f] k)
      {u : C.Pulse T I x k} (hu : C.Low room u) :
    F.digit x j (C.stepDown x j k u) = F.lower x j k (F.digit x k u)
  tint {x y} {e : ℕ → C.Edge x y} {k} (g : P.Drive e k)
      {u : C.Pulse T I x k} {v : C.Pulse T I y (C.later e k)}
      (hu : C.Low room u) (hv : C.Low room v)
      (h : F.Resonates e k u v) {r : HR} (r' : 0 < r) (small : r ≤ 1) :
    F.Resonates e k (C.shade r u) (C.shade r v)
  high {x y} {e : ℕ → C.Edge x y} {k} (g : P.Drive e k) (k' : High k)
      {u : C.Pulse T I x k} {v : C.Pulse T I y (C.later e k)}
      (hu : C.Low hush u) (hv : C.Low hush v) (h : C.AtGear e k u v) :
    F.Resonates e k u v
  probe {x y} {e : ℕ → C.Edge x y} {k} (g : P.Drive e k) (k' : Probe k)
      {u : C.Pulse T I x k} {v : C.Pulse T I y (C.later e k)}
      (hu : C.Low hush u) (hv : C.Low hush v) (h : F.Resonates e k u v) :
    C.AtGear e k u v
