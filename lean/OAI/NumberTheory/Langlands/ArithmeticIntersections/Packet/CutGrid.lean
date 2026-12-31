module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutIvl
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Grids and contraction

Coordinates indexed by pairs of keys, added together in contraction.
This will let us compare a frame-free definition of tensor product with
the rectangle construction on any two frames.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Classical

variable {S : PP Mat} {a b : Mat}

/-! ## Placement with possible collisions -/

/-- Push from a finite array to array coordinates. -/
def Pt.push (u : Idx a → Key) (x : S.model.El a) : Pt S :=
  fun k => ∑ i, if u i = k then S.model.matVec x i else 0

theorem Pt.push_apply (u : Idx a → Key) (x : S.model.El a) (k : Key) :
    Pt.push u x k = ∑ i, if u i = k then S.model.matVec x i else 0 := rfl

theorem Pt.push_eq_pack (e : Frame a) (x : S.model.El a) :
    Pt.push e x = e.pack x := rfl

theorem Pt.push_in (u : Idx a → Key) (x : S.model.El a) :
    (Pt.push u x).In (Set.range u) := by
  intro k hk; rw [Pt.push_apply]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hk ⟨i, h⟩

theorem Frame.pack_push (f : Frame b) (v : Idx a → Idx b) (x : S.model.El a) :
    f.pack (S.model.act (Mat.push v) x) = Pt.push (f ∘ v) x := by
  apply Pt.ext; intro k
  by_cases hk : k ∈ f.range
  · obtain ⟨i, rfl⟩ := hk
    rw [pack_coord, S.model.matVec_push, Pt.push_apply]
    simp only [Function.comp_apply, f.injective.eq_iff]
    simp only [eq_comm]
  · rw [f.pack_in _ k hk]
    exact (Pt.push_in _ x k (fun ⟨j, h⟩ => hk ⟨v j, h⟩)).symm

theorem Frame.exists_factor (u : Idx a → Key) :
    ∃ (b : Mat) (f : Frame b) (v : Idx a → Idx b), u = f ∘ v :=
  ⟨_, keys (Finset.univ.image u), fun i => ⟨u i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, rfl⟩

namespace Cut

theorem mem_place_push (f : Frame b) (v : Idx a → Idx b) (p : S.pred a) (x) :
    x ∈ place f (S.map (Mat.push v) p) ↔
      ∃ y, S.model.mem p y ∧ Pt.push (f ∘ v) y = x := by
  simp [mem_place, S.model.mem_map, Frame.pack_push]

/-- Placement using a noninjective frame. -/
def push (u : Idx a → Key) (p : S.pred a) : Cut S :=
  of (fun x => ∃ y, S.model.mem p y ∧ Pt.push u y = x) (by
    obtain ⟨b, f, v, rfl⟩ := Frame.exists_factor u
    exact valid_of_place _ _ (mem_place_push f v p))

theorem mem_push {u : Idx a → Key} {p : S.pred a} {x} :
    x ∈ push u p ↔ ∃ y, S.model.mem p y ∧ Pt.push u y = x := Iff.rfl

theorem push_eq_place (e : Frame a) (p : S.pred a) : push e p = place e p := rfl

theorem place_push (f : Frame b) (v : Idx a → Idx b) (p : S.pred a) :
    place f (S.map (Mat.push v) p) = push (f ∘ v) p :=
  ext (mem_place_push f v p)

theorem push_in (u : Idx a → Key) (p : S.pred a) :
    (push u p).In (Set.range u) := by
  rintro _ ⟨x, _, rfl⟩; exact Pt.push_in u x

end Cut

/-! ## Grids -/

namespace Frame

/-- Coordinate indices of the product array embed in pairs. -/
def across (e : Frame a) (f : Frame b) : Idx (Mat.prod a b) ↪ Key × Key :=
  ⟨Mat.prodCases (motive := fun _ => Key × Key) (fun i j => (e i, f j)), by
    intro u v
    cases u using Mat.prodCases; cases v using Mat.prodCases
    intro h
    exact Mat.pair_inj.mpr ⟨e.injective (congrArg Prod.fst h), f.injective (congrArg Prod.snd h)⟩⟩

theorem range_across (e : Frame a) (f : Frame b) :
    Set.range (e.across f) = e.range ×ˢ f.range := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    cases u using Mat.prodCases
    exact ⟨e.mem_range _, f.mem_range _⟩
  · rintro ⟨k,l⟩ h
    change k ∈ e.range ∧ l ∈ f.range at h
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h
    exact ⟨Mat.pair i j, rfl⟩

/-- Add keys on the product array. -/
def cross (e : Frame a) (f : Frame b) (u : Idx (Mat.prod a b)) : Key :=
  (e.across f u).1 + (e.across f u).2

@[simp] theorem cross_pair (e : Frame a) (f : Frame b) (i j) :
    e.cross f (Mat.pair i j) = e i + f j := rfl

end Frame

/-- A table of entries. -/
def Table (S : PP Mat) := Key × Key → S.model.El Mat.one

namespace Table

instance : CoeFun (Table S) (fun _ => Key × Key → S.model.El Mat.one) := ⟨fun D => D⟩

def row (D : Table S) (k : Key) : Pt S := fun l => D (k,l)

def col (D : Table S) (l : Key) : Pt S := fun k => D (k,l)

def contract (D : Table S) : Pt S :=
  fun r => ∑ᶠ p : Key × Key, if p.1 + p.2 = r then D p else 0

theorem contract_apply (D : Table S) (r : Key) :
    D.contract r = ∑ᶠ p : Key × Key, if p.1 + p.2 = r then D p else 0 := rfl

/-- Coordinates carried by a rectangle. -/
def In (D : Table S) (s t : Set Key) : Prop := ∀ p ∉ s ×ˢ t, D p = 0

theorem In.col {D : Table S} {s t : Set Key} (h : D.In s t) (l : Key) :
    (D.col l).In s :=
  fun _ hk => h _ fun hp => hk hp.1

theorem In.row {D : Table S} {s t : Set Key} (h : D.In s t) (k : Key) :
    (D.row k).In t :=
  fun _ hl => h _ fun hp => hl hp.2

theorem In.col_zero {D : Table S} {s t : Set Key} (h : D.In s t) {l : Key} (hl : l ∉ t) :
    D.col l = 0 :=
  Pt.ext fun k => h (k,l) fun hp => hl hp.2

theorem In.row_zero {D : Table S} {s t : Set Key} (h : D.In s t) {k : Key} (hk : k ∉ s) :
    D.row k = 0 :=
  Pt.ext fun l => h (k,l) fun hp => hk hp.1

def pack (e : Frame a) (f : Frame b) (x : S.model.El (Mat.prod a b)) : Table S :=
  Function.extend (e.across f) (S.model.matVec x) 0

variable (e : Frame a) (f : Frame b) (x : S.model.El (Mat.prod a b))

@[simp] theorem pack_across (u) :
    pack e f x (e.across f u) = S.model.matVec x u :=
  (e.across f).injective.extend_apply _ _ _

theorem pack_in : (pack e f x).In e.range f.range := by
  intro p hp
  rw [← e.range_across f] at hp
  exact Function.extend_apply' _ _ _ hp

theorem In.exists_pack {e : Frame a} {f : Frame b} {D : Table S} (h : D.In e.range f.range) :
    ∃ x, D = pack e f x := by
  refine ⟨S.model.matVec.symm (fun u => D (e.across f u)), funext fun p => ?_⟩
  by_cases hp : p ∈ e.range ×ˢ f.range
  · rw [← e.range_across f] at hp
    obtain ⟨u, rfl⟩ := hp
    rw [pack_across, AddEquiv.apply_symm_apply]
  rw [h _ hp, pack_in _ _ _ _ hp]

@[simp] theorem row_pack (i) :
    (pack e f x).row (e i) = f.pack (S.model.act (Mat.row i) x) := by
  apply Pt.ext
  intro l
  by_cases h : l ∈ f.range
  · obtain ⟨j, rfl⟩ := h
    rw [Frame.pack_coord, S.model.matVec_row]
    exact pack_across e f x (Mat.pair i j)
  rw [(pack_in e f x).row _ l h, f.pack_in _ l h]

@[simp] theorem col_pack (j) :
    (pack e f x).col (f j) = e.pack (S.model.act (Mat.col j) x) := by
  apply Pt.ext
  intro k
  by_cases h : k ∈ e.range
  · obtain ⟨i, rfl⟩ := h
    rw [Frame.pack_coord, S.model.matVec_col]
    exact pack_across e f x (Mat.pair i j)
  rw [(pack_in e f x).col _ k h, e.pack_in _ k h]

@[simp] theorem contract_pack :
    (pack e f x).contract = Pt.push (e.cross f) x := by
  apply Pt.ext; intro r
  rw [Pt.push_apply, contract_apply,
    finsum_eq_sum_of_support_subset (s := Finset.univ.map (e.across f))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun i _ => by rw [pack_across]; rfl)
  intro p hp
  suffices h : p ∈ Set.range (e.across f) by
    obtain ⟨u, rfl⟩ := h
    exact Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩
  rw [Frame.range_across]
  by_contra h
  exact hp (by dsimp; rw [pack_in _ _ _ _ h, ite_self])

end Table
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
