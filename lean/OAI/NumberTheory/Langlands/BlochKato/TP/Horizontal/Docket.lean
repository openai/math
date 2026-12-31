module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Trial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Target

/-!
# The finite horizontal docket

Setup for a paid horizontal interpolation claim,
at one level and on one member of the batch. Algebra on arbitrary Y boards
(our application will use Y.dais).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Y Pad

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {V : Type} {E : Point} {T X : Type}
    [AddCommGroup T] [Module E.R T] [AddCommGroup X] [Module E.R X] {s : Board K V E T X}

/-- The finite horizontal docket. -/
structure Docket (s : Board K V E T X) (ι : Type) where
  Z : s.Moves
  x : ℕ
  y : ℕ
  p : V
  leaf : ι → V
  /-- Amplitude (`Q^4`). -/
  a : ℕ
  P : Pole K
  Q : Pole K
  /-- Stitching fee. -/
  fee : Costs K
  S : Finset (Place ℚ)
  /-- x-pin depth -/
  α : ℝ
  /-- y-pin depth -/
  β : ℝ
  /-- widened comparison rectangle -/
  d : Place ℚ → Costs K
  /-- Tiny radius -/
  cap : ℝ
  /-- Tooth index for the comb here -/
  Tooth : Type
  e : Tooth → Profile K
  trial : Tooth → Trial ι

namespace Docket

variable {ι : Type} [Fintype ι] (B : Docket s ι)

def D : Costs K := poi B.x B.P + poi B.y B.Q

def pin (v : Place ℚ) : Costs K := B.α • tack K B.x v

abbrev ker (i : B.Tooth) : Costs K → Submodule E.R X := s.ker (B.e i) B.x B.y

def root (v : Place ℚ) : T →ₗ[E.R] X := B.Z B.x B.p B.a v B.α

def bud (v : Place ℚ) (j : ι) : T →ₗ[E.R] X := B.Z B.y (B.leaf j) B.a v B.β

/-- Desired horizontal difference, at the integer trial of tooth i.
This is in the widened comparison rectangle at v. -/
def signal (v : Place ℚ) (i : B.Tooth) : T →ₗ[E.R] X :=
  (B.trial i).root • B.root v -
    ∑ j, (B.trial i).leaf j • B.bud v j

lemma signal_apply (v : Place ℚ) (i : B.Tooth) (t : T) :
    B.signal v i t =
    (B.trial i).root • B.root v t - ∑ j, (B.trial i).leaf j • B.bud v j t := by
  simp only [signal, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]

/-- With raw correction g and raw remainder w, has the desired toothwise bound at v. -/
def Paid (v : Place ℚ) (t : T) (g w : X) : Prop :=
  w ∈ s.W (B.d v + B.fee - B.pin v) ∧
  ∀ i, ∃ z, s.low (B.d v) B.cap z ∧
    B.signal v i t - (g + w) - z ∈ B.ker i (B.d v + B.fee)

def Covered (t : T) (g : X) : Prop :=
  g ∈ s.W (B.D + B.fee) ∧ ∀ v ∈ B.S, ∃ w, B.Paid v t g w

/-- Desired horizontal defect statement, stitched. -/
def Solvent (t : T) : Prop := ∃ g, B.Covered t g

structure Honest : Prop where
  zero (v) (hv : v ∈ B.S) : s.low (B.d v) B.cap 0
  stable (v) (hv : v ∈ B.S) : E.Stable {z | s.low (B.d v) B.cap z}

variable {B}

lemma Paid.smul {v} {t : T} {g w : X} (h : B.Paid v t g w)
    (honest : B.Honest) (hv : v ∈ B.S) (m : E.M) :
    B.Paid v (m • t) (m • g) (m • w) := by
  refine ⟨Submodule.smul_mem _ (E.of m) h.1, fun i => ?_⟩
  obtain ⟨z,hz,hker⟩ := h.2 i
  refine ⟨m • z, honest.stable v hv m hz, ?_⟩
  change B.signal v i (E.of m • t) - (E.of m • g + E.of m • w) - E.of m • z ∈ _
  rw [map_smul, ← smul_add, ← smul_sub, ← smul_sub]
  exact Submodule.smul_mem _ (E.of m) hker

lemma Covered.smul {t : T} {g : X} (h : B.Covered t g) (honest : B.Honest) (m : E.M) :
    B.Covered (m • t) (m • g) := by
  refine ⟨Submodule.smul_mem _ (E.of m) h.1, fun v hv => ?_⟩
  obtain ⟨w,hw⟩ := h.2 v hv
  exact ⟨m • w, hw.smul honest hv m⟩

lemma Honest.solvent_stable (h : B.Honest) : E.Stable {t | B.Solvent t} := by
  rintro m t ⟨g,hg⟩
  exact ⟨m • g, hg.smul h m⟩

lemma Honest.solvent_zero (h : B.Honest) : B.Solvent 0 :=
  ⟨0, Submodule.zero_mem _, fun v hv =>
    ⟨0, Submodule.zero_mem _, fun _ => ⟨0, h.zero v hv, by simp⟩⟩⟩

end Docket

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
