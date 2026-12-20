module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tree

/-! Assign named input ports in a job. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable {c : Scale} {S : Type}

/-- Chunk reference. -/
@[oom_inline] abbrev Ref (c : Scale) := c.Page × c.Addr

/-- Reference exterior. -/
def outer (a : c.Outer) : Ref c := (a.1, a.2.castAdd _)

/-- Reference scratch. -/
def inner (a : c.Inner) : Ref c := (a.1, a.2.natAdd _)

/-- Chunk by reference. -/
def fetch (x : c.Exterior) (u : c.Scratch) (r : Ref c) := Scale.fetch x u r.1 r.2

lemma outer_get (x : c.Exterior) (u : c.Scratch) (a : c.Outer) :
    fetch x u (outer a) = x a := by simp [fetch, Scale.fetch, outer]

lemma inner_get (x : c.Exterior) (u : c.Scratch) (a : c.Inner) :
    fetch x u (inner a) = u a := by simp [fetch, Scale.fetch, inner]

/-- Port assignment: bijection of live names with active slots. -/
structure Ports (c : Scale) (S : Type) where
  size : c.Size
  live : Finset S
  name : c.Size → S
  number : S → c.Size
  iso : ∀ i s, (i ≤ size ∧ name i = s) ↔ s ∈ live ∧ number s = i

namespace Ports

variable (p : Ports c S)

lemma sum {M : Type} [AddCommMonoid M] (f : S → M) :
    ∑ i ∈ Iic p.size, f (p.name i) = ∑ s ∈ p.live, f s := by
  refine sum_nbij' p.name p.number
    (fun i hi => ((p.iso _ _).mp ⟨mem_Iic.mp hi, rfl⟩).1)
    (fun s hs => mem_Iic.mpr ((p.iso _ _).mpr ⟨hs, rfl⟩).1)
    (fun i hi => ((p.iso _ _).mp ⟨mem_Iic.mp hi, rfl⟩).2)
    (fun s hs => ((p.iso _ _).mpr ⟨hs, rfl⟩).2)
    (fun _ _ => rfl)

lemma arity : p.size.val + 1 = #p.live := by simpa using p.sum fun _ => (1 : ℕ)

variable (k : c.TaskKey) (src : S → Ref c)

/-- Job accessing inputs by name. -/
def job : c.Job := ⟨p.size, k, src ∘ p.name⟩

lemma uses (a) :
    (p.job k src).uses a = ∑ s ∈ p.live, if (src s).1 = a then 1 else 0 := by
  rw [← p.sum]
  have e : Iic p.size = univ.filter (· ≤ p.size) := by ext; simp
  simp only [Scale.Job.uses, job, Function.comp_apply, e, sum_filter, ← ite_and]
  congr 1

lemma input (x u) {s} (h : s ∈ p.live) :
    (p.job k src).input x u (p.number s) = fetch x u (src s) := by
  obtain ⟨le, n⟩ := (p.iso _ _).mpr ⟨h, rfl⟩
  simp [Scale.Job.input, job, le, n, fetch]

/-- Allocate ports to live names given size hypotheses. -/
def make (live : Finset S) (hne : live.Nonempty) (small : #live ≤ c.maxInputs) : Ports c S := by
  have pos := card_pos.mpr hne
  let n : c.Size := ⟨#live - 1, by omega⟩
  let e : (Iic n) ≃ live := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe]
    simp [n]; omega)
  let name (i : c.Size) := if h : i ∈ Iic n then (e ⟨i, h⟩).val else hne.choose
  let number (s : S) := if h : s ∈ live then (e.symm ⟨s, h⟩).val else n
  refine ⟨n, live, name, number, fun i s => ?_⟩
  rw [← mem_Iic]
  constructor
  · rintro ⟨hi, rfl⟩; simp [name, number, hi, -mem_Iic, Subtype.property]
  · rintro ⟨hs, rfl⟩; simp [name, number, hs, -mem_Iic, Subtype.property]

lemma full [Fintype S] [Nonempty S] (small : Nat.card S ≤ c.maxInputs) :
    ∃ p : Ports c S, p.live = univ :=
  ⟨make univ univ_nonempty (by simpa [Nat.card_eq_fintype_card] using small), rfl⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press.Ports
