module
public import OAI.NumberTheory.EllipticRank.Particle.Trail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Run
open ShelfModel Oracle

abbrev Vector := Read ⟶ᵢ ℝˢ
abbrev Event := IPred Vector
abbrev Anchor := Hy (Finset Reader)
abbrev Calls := Hy (Finset (Reader → Prop))

@[internal] def ded (A : Book) (P : Event) : Prop := ★[D := desk](D.Ded A 1 P)

@[internal] def pin (s : Anchor) (v : Vector) : Event :=
  ★(fun x => ∀ f ∈ s, x f = v f)

namespace Trail
variable {r : ℕˢ} (t : Trail r)

def Knows (P : Event) := ∃ i, ded (t.stage i) P

theorem query {s : Anchor} {q : Calls} (hs : Fits s) (hq : Fits q) :
    ∃ i, response (t.stage i) r (★((s,q))) := by
  apply t.hit
  have a := size_bound hs
  have b := size_bound hq
  standardize with a b; exact ⟨a,b⟩

theorem pinned {s : Anchor} (hs : Fits s) : ∃ v, t.Knows (pin s v) := by
  obtain ⟨i,h⟩ := t.query hs fits_empty
  obtain ⟨v,p⟩ : ∃ v, ded (t.stage i) (pin s v) := by
    standardize with h; exact let ⟨_,e,_⟩ := h; ⟨_,e⟩
  exact ⟨v,i,p⟩

variable {t} {P Q R : Event}

theorem learns {A i} (h : incl A (t.stage i)) (p : ded A P) : t.Knows P := by
  refine ⟨i,?_⟩
  standardize with h p; exact p.mono h

theorem consistent3 (p : t.Knows P) (q : t.Knows Q) (b : t.Knows R) :
    ∃ x, x ∈ P ∧ x ∈ Q ∧ x ∈ R := by
  obtain ⟨i,p⟩ := p
  obtain ⟨j,q⟩ := q
  obtain ⟨k,b⟩ := b
  let l := i.joint (j.joint k)
  have vi := t.live l
  have il := t.mono (show i ≤ l from i.le_joint_left _)
  have jl := t.mono (show j ≤ l from (j.le_joint_left _).trans (i.le_joint_right _))
  have kl := t.mono (show k ≤ l from (j.le_joint_right _).trans (i.le_joint_right _))
  standardize with vi il jl kl p q b
  exact vi.witness ((p.mono il).pair ((q.mono jl).pair (b.mono kl))) le_rfl

theorem consistent (p : t.Knows P) (q : t.Knows Q) :
    ∃ x, x ∈ P ∧ x ∈ Q :=
  let ⟨_,a,b,_⟩ := consistent3 p q q; ⟨_,a,b⟩

@[internal] def atCost (f : Read) (a : ℝˢ) : Event := ★(fun x => x f = a)

variable (t)

theorem atExists (f : Read) : ∃ a, t.Knows (atCost f a) := by
  obtain ⟨v,i,h⟩ := t.pinned (fits_singleton (★(f) : Hy Reader))
  refine ⟨v f,i,?_⟩
  standardize with h; exact h.implies fun _ e => e _ (mem_singleton_self _)

def residual (f : Read) := (t.atExists f).choose

theorem exactCost (f) : t.Knows (atCost f (t.residual f)) := (t.atExists f).choose_spec

theorem at_pin {s v} (p : t.Knows (pin s v)) (f : Read) (hf : ★(f ∈ s)) :
    t.residual f = v f := by
  obtain ⟨x,a,b⟩ := consistent p (t.exactCost f)
  standardize with a b hf
  exact b.symm.trans (a _ hf)

def observer : Observer True where
  eval f := precision - t.residual f
  realize s w hs hw := by
    obtain ⟨v,p⟩ := t.pinned hs
    let T : Event :=
      ★[a := precision,b := width](fun x =>
        ∃ σ : Form, Supports σ (fun u => (u.card : ℝ) ≤ b ∧ w ⊆ u) ∧
          ∀ f, σ f = a - x f)
    have k : t.Knows T := by
      apply learns (t.low .first)
      have nw := size_bound hw
      unfold T ded desk origin
      standardize with nw
      exact Tickets.honored _ _ _ (by rfl) w nw
    obtain ⟨x,hx,g⟩ := consistent p k
    unfold T at g
    obtain ⟨σ,h,e⟩ :
        ∃ σ : Hy Form,
          ★[b := width](Supports σ (fun u => (u.card : ℝ) ≤ b ∧ w ⊆ u)) ∧
          ∀ f : Read, ★(σ f) = precision - x f := by standardize with g; exact g
    refine ⟨σ,?_,fun _ => h,?_⟩
    · standardize with h; exact h.mono (by simp)
    · intro f hf
      rw [e,t.at_pin p f hf]
      standardize with hx hf
      rw [hx f hf]
