module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Radial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt.Issue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call.Loom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call.Load.Slope

/-!
# Marked exit bridge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call.Load

open Probe SharedCat Local Landing Basin Strict Strict.Exit
open Tilt Parity Log P3.Raw Rec Quorum.Call Reflex
open _root_.CategoryTheory CategoryTheory Limits

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι] {Q : Quorum B Y ι}
variable {s : Soundings} {S : Finset Nat.Primes} {h : Q.Call s S} (k : h.Load)
  {Ω : Finset Nat.Primes} {p : Nat.Primes} {r : Filling.Radius p} {d : ℤ → ℝ}
  {H : B.Harbor Y s S Ω r d} {g : B.Gravel}
  (M : Maritime H g)

local notation "T" => Torch B.toContext p
local notation:max "𝒬" => Frac.obj (some p.val)
local notation:max "♭" => CategoryTheory.Functor.map (Frac.functor (some p.val))
local notation "π" => Soundings.Drift.press (H.drift g)
local notation "D" => M.bench.mooring
local notation "E" => Exit.K π D

-- Auxiliary structure; unused size and injectivity formulas.
set_option genSizeOf false in
set_option genInjectivity false in
/-- Bridge from the actual exit complex of the seal to reduced marks and
folded augmentation. The coverage conditions and bottom exactness
are included for downstream use. -/
structure Knitted where
  coverage : (π).Coverage
  covers : (D).Covers (loc π)
  low : ∀ i ≤ (0 : ℤ), IsZero ((E).homology i)
  tf : Adic.TF p ((E).homology 1)
  luck : k.Luck ↔ IsZero (𝒬 ((E).homology 2))
  α : Marking Y → (𝒬 T ⟶ 𝒬 ((E).homology 1))
  ρ : ℤ_[p] →+* End T
  b : 𝒬 (block ι T) ⟶ 𝒬 ((E).homology 1)
  tied (m e) : Tied π D (B.archLift H.sup_guard H.hp H.sup_entry m e) (α m)
  rel {κ : Type} [Fintype κ] (ms : κ → Marking Y) (a : κ → ℤ_[p]) :
    k.NoteRel p ms (fun i => a i) ↔ (∑ i, ♭ (ρ (a i)) ≫ α (ms i)) = 0
  col (i) : ♭ (inBlock T i) ≫ b = α (Q.ms i)
  hears : (k.whistle p).Heard ↔ Solo p E b
  promote :
    (∀ i, Moored p ((E).homology i)) →
    (∀ᶠ i in Filter.cofinite, IsZero (𝒬 ((E).homology i))) →
    Grade p ((E).homology ·)
  charged : Based ((E).homology ·) b →
    nu ((E).homology ·) b - (k.whistle p).shift = fare M Q

set_option maxHeartbeats 30000 in
theorem knits : Nonempty (k.Knitted M) := by
  obtain ⟨cov, covers, α, tied, ⟨a⟩⟩ := looms M k
  exact ⟨{
    coverage := cov
    covers := covers
    low := a.t.low
    tf := a.t.tf
    luck := a.t.luck
    α := a.t.α
    ρ := wireAction B p
    b := a.b
    tied m e := a.marks.symm ▸ tied m e
    rel := a.t.rel
    col := a.col
    hears := a.t.hears a.b a.col
    promote := a.promote
    charged := a.charged
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call.Load
