module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Keys
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Check
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Ports

/-! Dictionary validator for metadata tests.

See `File` for issuing these jobs in bulk.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable {c : Scale} {A S I K : Type}
  [Fintype S] [Fintype I]

/-- Family of metadata verification jobs sharing a local test. -/
structure Validator (c : Scale) (A S K : Type) [Fintype S] where
  ports : Ports c S
  full : ports.live = univ
  key : A × Report c K → c.TaskKey

namespace Validator

variable (v : Validator c A S K)

/-- Job determined by local parameters (`a`), report and scratch addresses (`src`); key does
not need to encode addresses. -/
def job (a : A) (r : Report c K) (src : S → c.Inner) :=
  v.ports.job (v.key (a, r)) (inner ∘ src)

lemma uses (a r src p) :
    (v.job a r src).uses p = ∑ s, if (src s).1 = p then 1 else 0 := by
  rw [job, Ports.uses, v.full]; rfl

variable (test : A → I → (S → Bits c.q) → Mark K)

/-- Dictionary requirement: job verifies exactly the local tests and report. -/
def Need (d : c.Dictionary) : Prop :=
  ∀ a r src x u, (v.job a r src).eval d x u =
    bitSign (Claims (fun i => test a i (u ∘ src)) r)

/-- When each test lap fits a small query budget we can build a validator using one
dictionary slot (under size bounds). -/
lemma build [Finite A] [Nonempty S] [Finite K]
    (hf : ∀ a i (label : S → c.Size),
      Read (fun z => test a i (z ∘ label)) (fun _ => probe c))
    (hi : Nat.card I ≤ c.q / c.p ^ ⌜300⌝)
    (hk : Nat.card K ≤ c.p ^ ⌜32⌝)
    (ha : Nat.clog 2 (Nat.card A) ≤ c.p ^ ⌜400⌝)
    (hs : Nat.card S ≤ c.maxInputs)
    {n} (hn : n < c.p) :
    ∃ v : Validator c A S K, Reserved n (n + 1) (v.Need test) := by
  obtain ⟨p, full⟩ := Ports.full hs
  let P (t : A × Report c K) (r : c.Processor) := ∀ ar z, 1 ≤ ar →
    r.eval ar z = bitSign (Claims (fun i => test t.1 i (z ∘ p.number)) t.2)
  obtain ⟨key, le, d, hd⟩ := dedicate P (fun t =>
    scan_check t.2 _ (fun i => hf t.1 i p.number) hi hk) (by oom) hn
  let w : Validator c A S K := ⟨p, full, key⟩
  refine ⟨w, le, d, fun e he a r src x u => ?_⟩
  let j := w.job a r src
  have inp : j.input x u ∘ p.number = u ∘ src := by
    funext s
    exact (p.input _ _ _ _ (show s ∈ p.live by simp [full])).trans (inner_get ..)
  have h := hd e he (a, r) j.size (j.size.val + 1) (j.input x u) (by omega)
  rw [inp] at h
  exact h

end OAI.NumberTheory.HeckeWeil.Flats.Press.Validator
