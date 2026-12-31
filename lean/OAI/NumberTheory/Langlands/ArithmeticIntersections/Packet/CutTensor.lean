module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutGrid
public import OAI.NumberTheory.Langlands.PacketArray

/-!
# Tensor operations

`X.tensor Y` is the contraction (by key addition) of the rectangle
of tables whose columns are in X and rows in Y. In any frames for X
and Y one can just use typed rectangles and push forward
(`Cut.tensor_place`).

Will first get elementary properties in all cases, and later precise
ones under independence and multiplicativity of rectangle ranks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {S : PP Mat} {a b : Mat}

namespace Table

/-- Section-wise membership. -/
def Each (D : Table S) (X Y : Cut S) : Prop :=
  (∀ l, D.col l ∈ X) ∧ (∀ k, D.row k ∈ Y)

theorem Each.in_of {D : Table S} {X Y : Cut S} {s t : Set Key}
    (h : D.Each X Y) (hx : X.In s) (hy : Y.In t) : D.In s t := by
  rintro ⟨k,l⟩ hkl
  by_cases hk : k ∈ s
  · exact hy (h.2 k) l fun hl => hkl ⟨hk, hl⟩
  · exact hx (h.1 l) k hk

private theorem mem_inf {ι : Type} (s : Finset ι) (f : ι → S.pred a) (x) :
    S.model.mem (s.inf f) x ↔ ∀ i ∈ s, S.model.mem (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => simp [ih]

open Cut

theorem pack_each {e : Frame a} {f : Frame b} {x} {p : S.pred a} {q : S.pred b} :
    (pack e f x).Each (place e p) (place f q) ↔ S.model.mem (S.rect p q) x := by
  simp only [RawPP.rect, RawPP.cols, RawPP.rows, S.model.mem_inf, mem_inf,
    Finset.mem_univ, forall_true_left, S.model.mem_pre]
  constructor
  · intro h
    exact ⟨fun j => by simpa using h.1 (f j), fun i => by simpa using h.2 (e i)⟩
  · rintro ⟨hc, hr⟩
    constructor
    · intro l
      by_cases h : l ∈ f.range
      · obtain ⟨j, rfl⟩ := h; simpa using hc j
      · rw [(pack_in e f x).col_zero h]; exact zero_mem _
    · intro k
      by_cases h : k ∈ e.range
      · obtain ⟨i, rfl⟩ := h; simpa using hr i
      · rw [(pack_in e f x).row_zero h]; exact zero_mem _

end Table

namespace Cut

theorem mem_cross_rect (e : Frame a) (f : Frame b) (p : S.pred a) (q : S.pred b) (x) :
    x ∈ push (e.cross f) (S.rect p q) ↔
      ∃ D : Table S, D.Each (place e p) (place f q) ∧ D.contract = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, Table.pack_each.mpr hy, Table.contract_pack ..⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨y, rfl⟩ := (hD.in_of (place_in _ _) (place_in _ _)).exists_pack
    exact ⟨y, Table.pack_each.mp hD, (Table.contract_pack ..).symm⟩

/-- Tensor product of cuts. -/
def tensor (X Y : Cut S) : Cut S :=
  of (fun x => ∃ D : Table S, D.Each X Y ∧ D.contract = x) (by
    obtain ⟨a, e, p, rfl⟩ := X.exists_place
    obtain ⟨b, f, q, rfl⟩ := Y.exists_place
    obtain ⟨c, g, r, h⟩ := (push (e.cross f) (S.rect p q)).exists_place
    exact valid_of_place g r fun x => by rw [← h, mem_cross_rect])

end Cut

scoped infixl:70 " ⊗ᵤ " => Cut.tensor

namespace Cut

theorem mem_tensor {X Y : Cut S} {x} :
    x ∈ X ⊗ᵤ Y ↔ ∃ D : Table S, D.Each X Y ∧ D.contract = x := Iff.rfl

theorem tensor_place (e : Frame a) (f : Frame b) (p : S.pred a) (q : S.pred b) :
    place e p ⊗ᵤ place f q = push (e.cross f) (S.rect p q) :=
  (ext (mem_cross_rect e f p q)).symm

theorem tensor_mono {X Y X' Y' : Cut S} (hx : X ≤ X') (hy : Y ≤ Y') :
    X ⊗ᵤ Y ≤ X' ⊗ᵤ Y' := by
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨D, ⟨fun l => hx (hD.1 l), fun k => hy (hD.2 k)⟩, rfl⟩

end Cut

namespace Ivl

/-- Tensor product of intervals. -/
def tensor (I J : Ivl S) : Ivl S where
  hi := I.hi ⊗ᵤ J.hi
  lo := I.lo ⊗ᵤ J.hi ⊔ I.hi ⊗ᵤ J.lo
  le := sup_le (Cut.tensor_mono I.le le_rfl) (Cut.tensor_mono le_rfl J.le)

end Ivl

scoped infixl:70 " ⊗ᵥ " => Ivl.tensor

namespace Ivl

theorem tensor_lo (I J : Ivl S) :
    (I ⊗ᵥ J).lo = I.lo ⊗ᵤ J.hi ⊔ I.hi ⊗ᵤ J.lo := rfl

theorem tensor_hi (I J : Ivl S) :
    (I ⊗ᵥ J).hi = I.hi ⊗ᵤ J.hi := rfl

/-- Rectangle of subobjects. -/
def rect (I J : Ivl S) (X Y : Cut S) : Cut S :=
  X ⊗ᵤ Y ⊔ (I ⊗ᵥ J).lo

/-- Dual rectangle of subobjects. -/
def corect (I J : Ivl S) (X Y : Cut S) : Cut S :=
  X ⊗ᵤ J.hi ⊔ I.hi ⊗ᵤ Y

/-- Whisker a relation I → J by a passive factor K. -/
def wk (I J : Ivl S) (R : Cut S) (K : Ivl S) : Cut S :=
  R ⊗ᵤ K.hi ⊔ (I ⊗ᵥ K).lo.prod (J ⊗ᵥ K).lo

end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
