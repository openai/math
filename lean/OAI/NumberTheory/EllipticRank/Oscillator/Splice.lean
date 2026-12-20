module
public import OAI.NumberTheory.RankCircuits.Crystal.Wire

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Rack
open Crystal.Deck
set_option synthInstance.maxSize 4096

open Equiv (Perm)
variable {r : Rack} {E : EC.Env} {u : EC.Job E} {B : Type}
  (g : Perm (r.Cell u)) (X y Y : r.Packet u → B)

/-- On each output-registry row there is a recoding from y to X.
Records the input row for that output row. -/
def Leash : Prop :=
  ∀ ρ, ∃ σ, ∃ p : Perm (r.Packet u), (∀ x, X (p x) = y x) ∧
    ∀ c, (g c).1 = ρ → c.1 = σ ∧ observe (g c) = hearPod p (observe c)

variable {g X y Y} (leash : Leash g X y)
  {d : Perm (r.Packet u)} {R : r.Registry u → Prop}
  (reading : ∀ η, R η → ∀ x, Y (d (advance η x)) = y x)

include leash reading in
theorem leash_code (occupied : ∃ η, R η) :
    ∃ q : Perm (r.Packet u), ∀ x, Y (q x) = X x := by
  obtain ⟨η,m⟩ := occupied
  obtain ⟨_,p,k,_⟩ := leash η
  exact ⟨(p.symm.trans (advance η)).trans d,
    fun x => (reading η m _).trans (by rw [← k]; simp)⟩

omit leash reading

/-- Alignment relation used with gauge q and rowwise stabilizers of X. -/
def Aligned
    (g : Perm (r.Cell u)) (d : Perm (r.Packet u)) (R : r.Registry u → Prop)
    (q : Perm (r.Packet u)) (L M : r.Registry u → Perm (r.Packet u)) : Prop :=
  ∀ η, R η → ∀ c : r.Cell u,
    let a := Wire.relay 1 d (cellShift η c)
    let b := g c
    (hearPod (q * M a.1))⁻¹ (observe a) = (hearPod (L b.1))⁻¹ (observe b)

private theorem canonical (X : r.Packet u → B) :
    ∃ C : (r.Packet u → B) → Perm (r.Packet u),
      ∀ p : Perm (r.Packet u), ∀ z, X (p (C (X ∘ p) z)) = X z := by
  classical
  have h (F : r.Packet u → B) :
      ∃ c : Perm (r.Packet u), ∀ p : Perm (r.Packet u), F = X ∘ p → ∀ z, F (c z) = X z := by
    by_cases h : ∃ p : Perm (r.Packet u), F = X ∘ p
    · obtain ⟨p,rfl⟩ := h
      exact ⟨p.symm,fun _ _ => by simp⟩
    exact ⟨1,fun p e => (h ⟨p,e⟩).elim⟩
  choose C k using h
  exact ⟨C,fun p => k _ p rfl⟩

include leash reading
theorem leash_align (q : Perm (r.Packet u)) (e : ∀ x, Y (q x) = X x) :
    ∃ L M : r.Registry u → Perm (r.Packet u),
      (∀ s x, X (L s x) = X x) ∧ (∀ s x, X (M s x) = X x) ∧
      Aligned g d R q L M := by
  choose t p key faces using leash
  obtain ⟨C,k⟩ := canonical X
  let P s := p s * advance (t s)
  let Q s := q⁻¹ * d * advance s

  refine ⟨fun s => P s * C (X ∘ P s), fun s => Q s * C (X ∘ Q s),
    fun s => k (P s),fun s => k (Q s),?_⟩
  intro η rη c
  obtain ⟨reg,obs⟩ := faces _ c rfl
  have edge : X ∘ Q (η+c.1) = X ∘ P (g c).1 := by
    funext z
    simp only [Function.comp_apply,P,Q,Equiv.Perm.mul_apply,
      advance_add,key,← reg]
    rw [← e]; simp [reading η rη]
  dsimp only
  rw [Wire.relay_obs,obs,observe_cellShift,Wire.relay_fst]
  change (hearPod (q * (Q (η+c.1) * C (X ∘ Q (η+c.1)))))⁻¹ _ = _
  rw [edge]
  simp [P,Q,← reg,advance_add,observe]

end OAI.NumberTheory.RankCircuits.Igneous.Rack
