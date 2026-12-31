module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutCore
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Tensor rectangles

When coordinates don't collide, membership can be tested by slices.
This gives associativity as well as the meet rule; no rank needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
open scoped Pointwise

variable {S : PP Mat} {X Y Z : Cut S}
    {s t u : Set Key} {D E : Table S}

/-- Keys add uniquely. -/
def DirectKeys (s t : Set Key) : Prop :=
  Set.InjOn (fun p : Key × Key => p.1 + p.2) (s ×ˢ t)

namespace DirectKeys

theorem mono {s' t' : Set Key} (h : DirectKeys s t)
    (hs : s' ⊆ s) (ht : t' ⊆ t) :
    DirectKeys s' t' := Set.InjOn.mono (Set.prod_mono hs ht) h

theorem symm (h : DirectKeys s t) : DirectKeys t s := by
  rintro ⟨k, l⟩ hk ⟨k', l'⟩ hk' (he : k+l = k'+l')
  rw [add_comm k, add_comm k'] at he
  exact congrArg Prod.swap (h (x₁ := (l, k)) (x₂ := (l', k')) ⟨hk.2, hk.1⟩ ⟨hk'.2, hk'.1⟩ he)

theorem singleton_right (s : Set Key) (k : Key) : DirectKeys s {k} := by
  rintro ⟨a, b⟩ ⟨-, hb⟩ ⟨c, d⟩ ⟨-, hd⟩
  simp only [Set.mem_singleton_iff] at hb hd
  subst b; subst d
  simp

end DirectKeys

namespace Table

theorem In.contract (h : D.In s t) : D.contract.In (s+t) := by
  intro r hr
  rw [contract_apply]
  apply finsum_eq_zero_of_forall_eq_zero
  intro p
  split
  · rename_i he
    exact h p fun hp => hr (he ▸ Set.add_mem_add hp.1 hp.2)
  · rfl

theorem In.contract_add (h : D.In s t) (hd : DirectKeys s t)
    {k l} (hk : k ∈ s) (hl : l ∈ t) :
    D.contract (k+l) = D (k, l) := by
  rw [contract_apply, finsum_eq_single _ (k, l), ite_eq_left rfl]
  intro p hp
  split
  · rename_i he
    exact h _ fun hm => hp (hd hm ⟨hk, hl⟩ he)
  · rfl

theorem In.eq_of_contract_eq (h : D.In s t) (h' : E.In s t)
    (hd : DirectKeys s t) (he : D.contract = E.contract) :
    D = E := by
  funext p
  rcases p with ⟨k, l⟩
  by_cases hp : (k, l) ∈ s ×ˢ t
  · rw [← h.contract_add hd hp.1 hp.2, he, h'.contract_add hd hp.1 hp.2]
  rw [h _ hp, h' _ hp]

def flip (D : Table S) : Table S := fun p => D p.swap

@[simp] theorem row_flip (D : Table S) (l) : D.flip.row l = D.col l := rfl
@[simp] theorem col_flip (D : Table S) (k) : D.flip.col k = D.row k := rfl

@[simp] theorem each_flip : D.flip.Each Y X ↔ D.Each X Y := and_comm

@[simp] theorem contract_flip (D : Table S) : D.flip.contract = D.contract := by
  apply Pt.ext
  intro r
  rw [contract_apply, contract_apply]
  apply finsum_eq_of_bijective _ (Equiv.prodComm Key Key).bijective
  rintro ⟨k, l⟩
  dsimp only
  rw [add_comm k]
  rfl

end Table
namespace Pt
open scoped Classical

/-- Coordinate slice `k ↦ x (k+l)`, restricted to s. -/
def slice (x : Pt S) (s : Set Key) (l : Key) : Pt S :=
  fun k => if k ∈ s then x (k+l) else 0

theorem slice_apply (x : Pt S) (s : Set Key) (l k : Key) :
    x.slice s l k = if k ∈ s then x (k+l) else 0 := rfl

theorem slice_in (x : Pt S) (s : Set Key) (l : Key) :
    (x.slice s l).In s := fun _ hk => ite_eq_right hk

theorem slice_slice (x : Pt S) (s : Set Key) (m) {l} (hl : l ∈ t) :
    (x.slice (s+t) m).slice s l = x.slice s (l+m) := by
  apply ext
  intro k
  by_cases hk : k ∈ s
  · simp [slice_apply, hk, Set.add_mem_add hk hl, add_assoc]
  · simp [slice_apply, hk]

theorem slice_slice' (x : Pt S) (s : Set Key) (m) {l} (hl : l ∈ t) :
    (x.slice (t+s) m).slice s l = x.slice s (l+m) := by
  rw [add_comm t]
  exact slice_slice x s m hl

end Pt
namespace Cut

theorem In.tensor (hx : X.In s) (hy : Y.In t) :
    (X ⊗ᵤ Y).In (s+t) := by
  rintro _ ⟨D, hD, rfl⟩
  exact (hD.in_of hx hy).contract

theorem Bare.tensor (hx : X.Bare) (hy : Y.Bare) :
    (X ⊗ᵤ Y).Bare := by
  refine (In.tensor hx hy).mono ?_
  rintro _ ⟨k, hk, l, hl, rfl⟩
  change k.2 + l.2 = 0
  rw [show k.2 = 0 from hk, show l.2 = 0 from hl, add_zero]

private theorem tensor_le_flip (X Y : Cut S) : X ⊗ᵤ Y ≤ Y ⊗ᵤ X := by
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨D.flip, Table.each_flip.mpr hD, D.contract_flip⟩

theorem tensor_comm (X Y : Cut S) : X ⊗ᵤ Y = Y ⊗ᵤ X :=
  le_antisymm (tensor_le_flip X Y) (tensor_le_flip Y X)

theorem slice_mem {x : Pt S} (hx : X.In s) (hy : Y.In t)
    (hd : DirectKeys s t) (h : x ∈ X ⊗ᵤ Y) {l} (hl : l ∈ t) :
    x.slice s l ∈ X := by
  obtain ⟨D, hD, rfl⟩ := h
  have hi := hD.in_of hx hy
  suffices D.contract.slice s l = D.col l from this.symm ▸ hD.1 l
  apply Pt.ext
  intro k
  rw [Pt.slice_apply]
  split
  · exact hi.contract_add hd (by assumption) hl
  · exact (hi.col l k (by assumption)).symm

theorem mem_tensor_iff {x : Pt S} (hx : X.In s) (hy : Y.In t)
    (hd : DirectKeys s t) :
    x ∈ X ⊗ᵤ Y ↔ x.In (s+t) ∧
      (∀ l ∈ t, x.slice s l ∈ X) ∧ (∀ k ∈ s, x.slice t k ∈ Y) := by
  classical
  constructor
  · exact fun h => ⟨hx.tensor hy h, fun _ => slice_mem hx hy hd h,
      fun _ => slice_mem hy hx hd.symm (tensor_comm X Y ▸ h)⟩
  rintro ⟨hi, hc, hr⟩
  let D : Table S := fun p => if p ∈ s ×ˢ t then x (p.1+p.2) else 0
  have hD : D.In s t := fun _ hp => ite_eq_right hp
  refine ⟨D, ⟨fun l => ?_, fun k => ?_⟩, ?_⟩
  · by_cases hl : l ∈ t
    · suffices D.col l = x.slice s l from this.symm ▸ hc l hl
      funext k; simp [Table.col, D, Pt.slice_apply, hl]
    rw [hD.col_zero hl]; exact X.zero_mem
  · by_cases hk : k ∈ s
    · suffices D.row k = x.slice t k from this.symm ▸ hr k hk
      funext l; simp [Table.row, D, Pt.slice_apply, hk, add_comm]
    rw [hD.row_zero hk]; exact Y.zero_mem
  · apply Pt.ext
    intro r
    by_cases h : r ∈ s+t
    · obtain ⟨k, hk, l, hl, rfl⟩ := h
      rw [hD.contract_add hd hk hl]
      exact ite_eq_left (show (k, l) ∈ s ×ˢ t from ⟨hk, hl⟩)
    rw [hD.contract r h, hi r h]

@[simp] theorem bot_tensor (Y : Cut S) : ⊥ ⊗ᵤ Y = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨D, hD, rfl⟩
  have hz (k l) : D (k, l) = 0 :=
    congrArg (fun x : Pt S => x k) (mem_bot.mp (hD.1 l))
  rw [mem_bot]
  apply Pt.ext
  intro r
  rw [Table.contract_apply, Pt.zero_apply]
  exact finsum_eq_zero_of_forall_eq_zero (by rintro ⟨k, l⟩; simp [hz])

@[simp] theorem tensor_bot (X : Cut S) : X ⊗ᵤ ⊥ = ⊥ := by rw [tensor_comm, bot_tensor]

@[simp] theorem tensor_unit (X : Cut S) : X ⊗ᵤ unit = X := by
  have hu (x : Pt S) : x ∈ unit ↔ x.In {0} := by simp [unit]
  have hi : (unit : Cut S).In {0} := fun _ => (hu _).mp
  have hx : X.In Set.univ := fun _ _ k hk => (hk (Set.mem_univ k)).elim
  apply ext
  intro x
  have he : x.slice Set.univ 0 = x := Pt.ext fun _ => by simp [Pt.slice_apply]
  rw [mem_tensor_iff hx hi (.singleton_right ..)]
  constructor
  · rintro ⟨-, h, -⟩
    simpa [he] using h 0 (Set.mem_singleton _)
  · intro h
    refine ⟨fun k hk => ?_, by simpa [he], fun k _ => (hu _).mpr (x.slice_in _ _)⟩
    exact False.elim (hk ⟨k, Set.mem_univ _, 0, Set.mem_singleton _, add_zero _⟩)

@[simp] theorem unit_tensor (Y : Cut S) : unit ⊗ᵤ Y = Y := by rw [tensor_comm, tensor_unit]

theorem inf_tensor_inf_of {X' Y' : Cut S}
    (hx : X.In s) (hy : Y.In t) (hx' : X'.In s) (hy' : Y'.In t)
    (hd : DirectKeys s t) :
    (X ⊓ X') ⊗ᵤ (Y ⊓ Y') = (X ⊗ᵤ Y) ⊓ (X' ⊗ᵤ Y') := by
  refine le_antisymm (le_inf (tensor_mono inf_le_left inf_le_left)
    (tensor_mono inf_le_right inf_le_right)) ?_
  rintro _ ⟨⟨D, hD, rfl⟩, E, hE, e⟩
  cases (hE.in_of hx' hy').eq_of_contract_eq (hD.in_of hx hy) hd e
  exact ⟨_, ⟨fun l => ⟨hD.1 l, hE.1 l⟩, fun k => ⟨hD.2 k, hE.2 k⟩⟩, rfl⟩

theorem mem_tensor_three_iff {x : Pt S}
    (hx : X.In s) (hy : Y.In t) (hz : Z.In u)
    (hd : DirectKeys s t) (hd' : DirectKeys (s+t) u) :
    x ∈ X ⊗ᵤ Y ⊗ᵤ Z ↔ x.In (s+t+u) ∧
      (∀ p ∈ t+u, x.slice s p ∈ X) ∧
      (∀ p ∈ u+s, x.slice t p ∈ Y) ∧
      (∀ p ∈ s+t, x.slice u p ∈ Z) := by
  rw [mem_tensor_iff (hx.tensor hy) hz hd']
  simp only [mem_tensor_iff hx hy hd, Pt.slice_in, true_and]
  rw [add_comm u s]
  constructor
  · rintro ⟨hi, h, hz⟩
    refine ⟨hi, ?_, ?_, hz⟩
    · rintro _ ⟨l, hl, m, hm, rfl⟩
      rw [← Pt.slice_slice _ _ _ hl]
      exact (h m hm).1 l hl
    · rintro _ ⟨k, hk, m, hm, rfl⟩
      rw [← Pt.slice_slice' _ _ _ hk]
      exact (h m hm).2 k hk
  · rintro ⟨hi, hx, hy, hz⟩
    refine ⟨hi, fun m hm => ⟨fun l hl => ?_, fun k hk => ?_⟩, hz⟩
    · rw [Pt.slice_slice _ _ _ hl]
      exact hx _ (Set.add_mem_add hl hm)
    · rw [Pt.slice_slice' _ _ _ hk]
      exact hy _ (Set.add_mem_add hk hm)

theorem tensor_assoc_of
    (hx : X.In s) (hy : Y.In t) (hz : Z.In u)
    (hd : DirectKeys s t) (hd' : DirectKeys (s+t) u)
    (he : DirectKeys t u) (he' : DirectKeys s (t+u)) :
    X ⊗ᵤ Y ⊗ᵤ Z = X ⊗ᵤ (Y ⊗ᵤ Z) := by
  rw [tensor_comm X (Y ⊗ᵤ Z)]
  apply ext
  intro x
  rw [mem_tensor_three_iff hx hy hz hd hd',
    mem_tensor_three_iff hy hz hx he he'.symm, add_assoc, add_comm s (t+u)]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, c, d, b⟩, fun ⟨a, b, c, d⟩ => ⟨a, d, b, c⟩⟩

end Cut
namespace Ivl

theorem tensor_comm (I J : Ivl S) : I ⊗ᵥ J = J ⊗ᵥ I := by
  apply Ivl.ext
  · rw [tensor_lo, tensor_lo, Cut.tensor_comm I.lo, Cut.tensor_comm I.hi, sup_comm]
  · exact Cut.tensor_comm ..

@[simp] theorem tensor_unit (I : Ivl S) : I ⊗ᵥ Cut.unit.ivl = I := by
  apply Ivl.ext <;> simp [tensor_lo, tensor_hi]

@[simp] theorem unit_tensor (I : Ivl S) : Cut.unit.ivl ⊗ᵥ I = I := by
  rw [tensor_comm, tensor_unit]

theorem ivl_tensor (X Y : Cut S) : X.ivl ⊗ᵥ Y.ivl = (X ⊗ᵤ Y).ivl := by
  apply Ivl.ext <;> simp [tensor_lo, tensor_hi]

theorem rect_comm (I J : Ivl S) (X Y : Cut S) :
    I.rect J X Y = J.rect I Y X := by rw [rect, rect, tensor_comm, Cut.tensor_comm]

theorem corect_comm (I J : Ivl S) (X Y : Cut S) :
    I.corect J X Y = J.corect I Y X := by
  rw [corect, corect, Cut.tensor_comm X, Cut.tensor_comm I.hi, sup_comm]

theorem In.tensor {I J : Ivl S} (hx : I.In s) (hy : J.In t) :
    (I ⊗ᵥ J).In (s+t) := Cut.In.tensor hx hy

theorem Bare.tensor {I J : Ivl S} (hx : I.Bare) (hy : J.Bare) :
    (I ⊗ᵥ J).Bare := Cut.Bare.tensor hx hy

end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
