module

public import Mathlib.Data.Finset.BooleanAlgebra
public import OAI.NumberTheory.EllipticRank.Geo.Walk
public import OAI.NumberTheory.EllipticRank.Geo.Stake
public import OAI.NumberTheory.EllipticRank.Geo.Switch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

set_option synthInstance.maxSize 4096
variable {p : Stage}

abbrev Basket (p : Stage) := Finset (Share p)

namespace Basket

/-- Hub mask for a set of shares. -/
def roof (s : Basket p) : Scope p
  | .inl (_,v) => v ∈ s
  | .inr _ => False

def load (M : Mask p) : Basket p := Finset.univ.filter (fun v => M v.1)

def density (s : Basket p) : ℝ := s.card / (2 * (Fintype.card (Share p) : ℝ))

theorem density_load (M : Mask p) : density (load M) = stake M := by
  rw [density,stake,shareCount,Fintype.card_subtype]
  congr 2

theorem density_bound (s : Basket p) : 0 ≤ density s ∧ density s ≤ 1 := by
  unfold density
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (Finset.card_le_univ s).trans (show _ ≤ 2*Fintype.card (Share p) by omega)

theorem density_all (p : Stage) : density (Finset.univ : Basket p) = 1/2 := by
  rw [density,Finset.card_univ]
  field_simp

theorem roof_load (M : Mask p) (x : Slot p) :
    roof (load M) x ↔ x.house = true ∧ M x.node := by
  cases x <;> simp [load,roof,Slot.node,Slot.house]

theorem roof_all (x : Slot p) : roof Finset.univ x ↔ x.house = true := by
  cases x <;> simp [roof,Slot.house]

variable {s t : Basket p}

/-- Additive relation. -/
def Adds (s t u : Basket p) := Disjoint s t ∧ s ∪ t = u

theorem Adds.disj {u} (h : Adds s t u) (x) : roof s x → ¬ roof t x := by
  cases x
  · exact fun a b => Finset.disjoint_left.mp h.1 a b
  · exact False.elim

theorem Adds.cover {u} (h : Adds s t u) (x) : roof u x ↔ roof s x ∨ roof t x := by
  rw [←h.2]; cases x <;> simp [roof]

theorem Adds.sum {u} (h : Adds s t u) : density u = density s + density t := by
  rw [←h.2,density,Finset.card_union_of_disjoint h.1,Nat.cast_add,add_div]
  rfl

theorem adds_compl (s : Basket p) : Adds s sᶜ Finset.univ := ⟨disjoint_compl_right, by simp⟩

/-- Basket operation adding the cardinal of s to t,
wrapping at total cardinality. -/
def Advance (s t u : Basket p) :=
  (∃ v : Basket p, s.card = v.card ∧ Adds t v u) ∨
    ∃ v : Basket p, (tᶜ).card = v.card ∧ Adds u v s

theorem exists_advance (s t : Basket p) : ∃ u, Advance s t u := by
  rcases le_total s.card (tᶜ).card with e | e
  · obtain ⟨v,hv,eq⟩ := Finset.exists_subset_card_eq e
    exact ⟨_,Or.inl ⟨v,eq.symm, disjoint_compl_right.mono_right hv, rfl⟩⟩
  · obtain ⟨v,hv,eq⟩ := Finset.exists_subset_card_eq e
    exact ⟨s \ v,Or.inr ⟨v,eq.symm, Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hv⟩⟩

private def send (e : s ≃ t) : Slot p → Slot p
  | .inl (f,v) => hub f (if h : v ∈ s then e ⟨v,h⟩ else v : Share p)
  | .inr u => .inr u

private theorem maps (e : s ≃ t) {x : Slot p} (h : roof s x) : roof t (send e x) := by
  rcases x with ⟨f,v⟩|_
  · rw [send,dite_eq_left (show v ∈ s from h)]
    exact (e ⟨v,h⟩).property
  · exact h

private theorem back (e : s ≃ t) {x : Slot p} (h : roof s x) :
    send e.symm (send e x) = x := by
  rcases x with ⟨f,v⟩|_
  · rw [send,dite_eq_left (show v ∈ s from h),hub,send,dite_eq_left (e ⟨v,h⟩).property]
    simp [hub]
  · rfl

/-- Exchangeability by color. -/
theorem exchange (h : s.card = t.card) :
    ∃ S : Switch p, S.src = roof s ∧ S.dst = roof t := by
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa)
  exact ⟨{
    toFun := send e
    invFun := send e.symm
    source := {x | roof s x}
    target := {x | roof t x}
    map_source' _ hx := maps e hx
    map_target' _ hx := maps e.symm hx
    left_inv' _ hx := back e hx
    right_inv' _ hx := back e.symm hx
    booth := by rintro (_|_) <;> exact fun _ => rfl
  },rfl,rfl⟩

end Basket
end OAI.NumberTheory.EllipticRank.Geo
