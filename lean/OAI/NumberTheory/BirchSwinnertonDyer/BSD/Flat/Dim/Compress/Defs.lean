module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Batch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Providers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Energy-control script

For integration into the compression theorem, we package geometric
rewrites with a uniform guarantee on energy and its tail and with all
parameters in the required order. A script (for one round) composes
these rules and brings the energy down by a factor 4.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

open Filter

/-- Control target on the current grid: degree, energy budget,
tail budget and tail radius, in normalized units. -/
structure Checkpoint where
  d : ℕ
  y : ℝ
  t : ℝ
  r : ℝ
  yp : 0 < y
  tp : 0 < t
  r1 : 1 ≤ r

variable {q : ℕ} {S : Shape q} {m : Motif} {P Z : Type}
variable {f : Frame m S} {a : ISA S.Slot Z} {k : Book m}

namespace Checkpoint
variable (u : Checkpoint)

structure Holds (X : ℕ) (S : Shape q) (w : S.Arc → ℕ) : Prop where
  energy : Energy S w ≤ u.y * X^2
  tail : Tail S w (u.r * X / S.a) ≤ u.t * X^2

def base (d : ℕ) : Checkpoint := ⟨d, 1, 1, 1, one_pos, one_pos, le_rfl⟩

/-- At end of a round: back to degree d and at most quarter energy. -/
def Goal (d : ℕ) : Prop := u.d = d ∧ u.y ≤ 1 / 4

theorem tail_mono (S : Shape q) (w : S.Arc → ℕ) : Antitone (Tail S w) := by
  intro s t h
  unfold Tail
  gcongr

theorem base_holds {X : ℕ} {w : S.Arc → ℕ} (d : ℕ) (h : Energy S w ≤ (X:ℝ)^2) :
    (base d).Holds X S w := by
  constructor
  · simpa [base]
  · apply (tail_mono S w (show 0 ≤ _ by simp only [base]; positivity)).trans
    simpa [base,Tail,Energy] using h

theorem Goal.reset {u : Checkpoint} {d X : ℕ} {w : S.Arc → ℕ}
    (hg : u.Goal d) (h : u.Holds (2*X) S w) : (base d).Holds X S w := by
  apply base_holds
  calc
    _ ≤ _ := h.energy
    _ ≤ 1/4 * ((2*X : ℕ):ℝ)^2 := by gcongr; exact hg.2
    _ = _ := by push_cast; ring

end Checkpoint

def Book.Ok (k : Book m) (D R M : ℕ) : Prop :=
  ∀ w, (k.page w).Efficient m.p m.J' D R M

theorem Book.Ok.valid {D R M : ℕ} (h : k.Ok D R M) : k.Valid R :=
  fun w => (h w).valid

def request (p : Probe S) (n : Device S P a) :=
  (gridCode n.g, probeCode p n.w)

/-- One rewrite rule. Besides control targets, it carries structural
parameters fixed before precisions or number of rounds. It can accept
any family of devices in budget and furnish a frame, probe and layouts.
Their codes are readable from requests, and output budgets hold for
*every* kept choice.

An additional layout-existence assertion is included for convenience,
in case of empty family.
-/
structure Rule (u v : Checkpoint) where
  m : Motif
  C : ℕ  -- provider cap and tier
  D : ℕ  -- motif complexity cap
  B : ℕ  -- charge parameter
  Bp : 1 ≤ B
  books : ∀ᶠ R in atTop, ∀ᶠ M in atTop, ∃ k : Book m, k.Ok D R M
  apply {q : ℕ} {S : Shape q} (b : Board)
      {Ω P Z : Type} {a : ISA S.Slot Z} (n : Ω → Device S P a)
      {X R M : ℕ} (k : Book m) :
    C ≤ b.H → S.d = u.d → C ≤ S.h → Small b S → Nonempty (Grid S) →
    0 < X → X < 2^b.H → M * S.a * B ≤ X → k.Ok D R M →
    (∀ ω, u.Holds X S (n ω).w) → (∀ ω e, (n ω).w e ≤ b.H) →
    ∃ (f : Frame m S) (p : Probe S), FitsFrame C v.d f ∧ FitsProbe C p ∧
      (∃ g, Nonempty (Layout f g)) ∧
      ∃ (l : ∀ ω, Layout f (n ω).g),
        Reads (b.tier C) (fun ω => request p (n ω)) (fun ω => layoutCode (l ω)) ∧
        ∀ ω, let j : Job f P a := ⟨n ω,l ω⟩
             ∀ t : j.Answers k, (j.bid t).Kept B X →
               v.Holds X f.dst (j.bid t).outWidth

/-- A finite chain of rules. -/
inductive Script : Checkpoint → Checkpoint → Type 1 where
  | nil (u) : Script u u
  | cons {u v w} (r : Rule u v) (s : Script v w) : Script u w

variable {u v w : Checkpoint}

structure Rule.Bounds (r : Rule u v) (τ : ℕ) : Prop where
  cap : r.C ≤ τ
  cost : r.D ≤ τ
  charge : r.B ≤ τ
  pd : u.d ≤ τ
  nd : v.d ≤ τ
  energy : u.y ≤ τ
  points : Nat.card r.m.P ≤ τ
  demands : Nat.card r.m.D ≤ τ
  supplies : Nat.card r.m.E ≤ τ

theorem Rule.eventually_bounds (r : Rule u v) : ∀ᶠ τ in atTop, r.Bounds τ := by
  filter_upwards [eventually_ge_atTop r.C, eventually_ge_atTop r.D, eventually_ge_atTop r.B,
    eventually_ge_atTop u.d, eventually_ge_atTop v.d,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u.y),
    eventually_ge_atTop (Nat.card r.m.P), eventually_ge_atTop (Nat.card r.m.D),
    eventually_ge_atTop (Nat.card r.m.E)]
    with τ a b c d e f g h i using ⟨a,b,c,d,e,f,g,h,i⟩

namespace Script

def length : {u v : Checkpoint} → Script u v → ℕ
  | _,_,.nil _ => 0
  | _,_,.cons _ s => s.length + 1

def Ready (τ R M : ℕ) : {u v : Checkpoint} → Script u v → Prop
  | _,_,.nil _ => True
  | _,_,.cons r s => r.Bounds τ ∧ (∃ k : Book r.m, k.Ok r.D R M) ∧ Ready τ R M s

@[simp] theorem length_nil : (nil u).length = 0 := by rw [length]
@[simp] theorem length_cons (r : Rule u v) (s : Script v w) :
    (cons r s).length = s.length + 1 := by rw [length]

theorem ready_cons {τ R M} (r : Rule u v) (s : Script v w) :
    Ready τ R M (cons r s) ↔
      r.Bounds τ ∧ (∃ k : Book r.m, k.Ok r.D R M) ∧ Ready τ R M s := by rw [Ready]

theorem eventually_ready (s : Script u v) :
    ∀ᶠ τ in atTop, ∀ᶠ R in atTop, ∀ᶠ M in atTop, Ready τ R M s := by
  induction s with
  | nil => simp [Ready]
  | cons r s ih =>
    filter_upwards [r.eventually_bounds,ih] with τ hr hs
    filter_upwards [r.books,hs] with R hk hs'
    filter_upwards [hk,hs'] with M hk' hs''
    exact (ready_cons r s).mpr ⟨hr,hk',hs''⟩
end Script

/-- One round of the geometric argument, packaged. -/
def RoundExists : Prop :=
  ∃ d : ℕ, 8 ≤ d ∧ ∃ u, u.Goal d ∧ Nonempty (Script (Checkpoint.base d) u)

/-- Needed price inequality for a motif. -/
def Supported (m : Motif) : Prop :=
  ∀ d, Allowed d → m.GoodFor d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
