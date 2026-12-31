module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Common
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Toolkit

@[expose] public section
noncomputable section

open Set Metric Filter

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
namespace Job

variable {d : ℕ}

local notation "Chart" => PC d ≃ PC d

/-- The two layouts (indexed by `Bool`) and parameters for stating bounds.
`R` bounds frame jets through order `k+1`; packet shape also estimated through
this order, with precision `δ`. -/
structure Config (d : ℕ) where
  k : ℕ
  N : ℝ
  bits : ℕ
  R : ℝ
  δ : ℝ
  L : Bool → Layout d

def Config.size (c : Config d) (p : Bool) : ℕ := (c.L p).n

/-- Data of one role as a function of the argument of the job.
`draw` describes where data are, in data units without the offset of the bin.
`frame` is the reference argument (e.g., before or after the requested transfer). -/
structure Stone (l : Lanes d) where
  bin : l.Bin
  draw : Chart
  frame : Chart

/-- A single exposure. -/
structure Event (l : Lanes d) where
  bins : Set l.Bin
  word : Word d

variable {l : Lanes d}

/-- Placement in chamber units. -/
def Stone.place (s : Stone l) (N : ℝ) : Chart :=
  s.draw.trans (l.enter N s.bin)

structure Event.Legal (e : Event l) (c : Config d) : Prop where
  virtual : ∀ a ∈ e.word, Virtual c.bits a
  length : (e.word.length : ℝ) ≤ c.N ^ 40

/-- Effect on one role. This includes participant recognition at both ends. -/
structure Event.Acts (e : Event l) (c : Config d) (K : Set (PC d))
    (s t : Stone l) : Prop where
  bins : s.bin ∈ e.bins ↔ t.bin ∈ e.bins
  wait : s.bin ∉ e.bins → s = t
  endpoint : s.bin ∈ e.bins → (s.place c.N).trans e.word.equiv = t.place c.N
  small : s.bin ∈ e.bins → ∀ x ∈ K, ∀ v : Word d, v <+: e.word →
    CBound (c.k + 1) ((s.place c.N).trans v.equiv) x c.N⁻¹

structure Stone.Valid (s : Stone l) (c : Config d) (K : Set (PC d)) : Prop where
  exact_draw : Exact s.draw
  draw : ∀ x ∈ K, CBound (c.k + 1) s.draw x (c.N ^ 5)
  exact_frame : Exact s.frame
  frame : ∀ x ∈ K, CBound (c.k + 1) s.frame x c.R

variable {ρ : Type}

/-- Every occupied bin is one complete packet. -/
def Balanced (c : Config d) (K : Set (PC d)) (s : ρ → Stone l) : Prop :=
  ∀ b : l.Bin, (∃ i, (s i).bin = b) →
  ∃ (p : Bool) (f : Chart) (a : {i // (s i).bin = b} ≃ Fin (c.size p)), ∀ i,
    (s i.val).frame = f ∧
    ∀ x ∈ K, (c.L p).Close c.k c.N c.δ f (a i) (s i.val).draw x

structure Good (c : Config d) (K : Set (PC d)) (balance : Prop)
    (s : ρ → Stone l) : Prop where
  valid : ∀ i, (s i).Valid c K
  balanced : balance → Balanced c K s

/-- Legal execution for one version, with specified endpoints. Legality
of the event scripts themselves (`Event.Legal`) is required separately. -/
inductive Played (c : Config d) (K : Set (PC d)) (balance : Prop) :
    List (Event l) → (ρ → Stone l) → (ρ → Stone l) → Prop
  | nil {s} (good : Good c K balance s) : Played c K balance [] s s
  | cons {s t u} {e : Event l} {es}
      (good : Good c K balance s) (acts : ∀ i, e.Acts c K (s i) (t i))
      (tail : Played c K balance es t u) :
      Played c K balance (e :: es) s u

structure Short (c : Config d) (W : ℕ) (s : List (Event l)) : Prop where
  legal : ∀ e ∈ s, e.Legal c
  length : s.length ≤ W

/-- Basic packet placements, indexed by natural numbers to simplify endpoint equations.
Used at positions less than `size`. -/
structure Basics (d : ℕ) where
  chart : Bool → ℕ → PC d ≃ PC d

/-- Roles in consecutive basic packets, binned accordingly.
Packets in use always fit in the lanes, so the bin number doesn't wrap. -/
def Basics.stack (b : Basics d) (c : Config d) (p : Bool)
    (f : Chart) {count : ℕ} (i : Fin count) : Stone l where
  bin := Fin.ofNat _ (i.val / c.size p)
  draw := f.trans (b.chart p (i.val % c.size p))
  frame := f

/-- At this resolution: good basics; and job scripts for all slots fitting
the templates (and satisfying uniform bounds). `W` bounds *event count*, not
individual word lengths, which have their own bounds in `Event.Legal`.
`r` is the data disk radius, used for independent waiting/data-preserving
operations. -/
structure Ready (c : Config d) (l : Lanes d) (W n B : ℕ) (r : ℝ)
    {ι : Type} (ts : ι → Template d) (b : Basics d) : Prop where
  basic (p : Bool) (i : Fin (c.size p)) :
    Exact (b.chart p i) ∧
    ∀ (f : Chart) (x), CBound (c.k + 1) f x c.R → ‖f x‖ ≤ r →
      CBound (c.k + 1) (f.trans (b.chart p i)) x (c.N ^ 5) ∧
      (c.L p).Close c.k c.N c.δ f i (f.trans (b.chart p i)) x

  /-- Regroup contiguous packets. -/
  regroup (p q : Bool) :
    ∃ s : List (Event l), Short c W s ∧
      Played (ρ := Fin (c.size p * c.size q)) c (closedBall 0 r) True s
        (b.stack c p (.refl _)) (b.stack c q (.refl _))

  /-- Transfer and reverse transfer of a whole square of roles. -/
  transfer (p : Bool) (S : Slot d) :
    (∃ i, (ts i).Fits n B S) → Covers c.k c.R r S →
    ∃ fwd rev : List (Event l), Short c W fwd ∧ Short c W rev ∧ ∀ v ∈ S,
      Played (ρ := Fin (c.size p * c.size p)) c v.K True fwd
        (b.stack c p (.refl _)) (b.stack c p v.G) ∧
      Played (ρ := Fin (c.size p * c.size p)) c v.K True rev
        (b.stack c p v.G) (b.stack c p (.refl _))

  /-- Move a single packet, releasing only the final role at each marked version.
  Each is released to its own bin (there with its data exposed exactly).
  Also supply the reverse, for reception. Here we ignore the maps
  and use only the input patches. -/
  split (p : Bool) (S : Slot d) {α : Type} (v₀ : α ↪ Version d) :
    (∃ i, (ts i).Fits n B S) → Covers c.k c.R r S → (∀ j, v₀ j ∈ S) →
    ∃ bins : α ↪ l.Bin,
    ∃ depart arrive : List (Event l), Short c W depart ∧ Short c W arrive ∧ ∀ v ∈ S,
      ∃ mid : Fin (c.size p) → Stone l,
        Played c v.K (v ∉ range v₀) depart (b.stack c p (.refl _)) mid ∧
        Played c v.K (v ∉ range v₀) arrive mid (b.stack c p (.refl _)) ∧
        (∀ i j, (mid i).bin = bins j ↔ v = v₀ j ∧ i.val + 1 = c.size p) ∧
        (∀ i j, (mid i).bin = bins j → (mid i).draw = Equiv.refl _) ∧
        (∀ i, (mid i).frame = Equiv.refl _)

/-- Packet jobs for any two layouts and fixed templates.
Once the layouts and maximum number of versions are given we get a fixed width
requirement; for any fixed parameters, templates, and tag vectors, jobs exist
at all sufficiently large resolutions. -/
def Jobs : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (L : Bool → Layout d), (∀ p, 0 < (L p).n) →
  ∀ vmax : ℕ, ∃ W, (∀ p, (L p).n ≤ W) ∧
    ∀ (k C D B : ℕ) (R r : ℝ), 1 ≤ R → 0 < r → r ≤ R →
    ∀ {ι : Type} [Finite ι] (ts : ι → Template d),
      (∀ i, (ts i).Valid) → (∀ i, Nat.card (ts i).Index ≤ vmax) →
    ∀ (l : Lanes d), l.Valid → W ≤ l.w → ∀ᶠ n : ℕ in atTop,
      let c : Config d := ⟨k, resolution n, n ^ 2, R, (radix C n ^ D)⁻¹, L⟩
      ∃ b, Ready c l W n B r ts b

end Job
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
