module

public import OAI.NumberTheory.EllipticRank.Inv.Contract
public import OAI.NumberTheory.EllipticRank.Inv.API.Attr

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace SlotList

variable {V : Type*} [AddCommMonoid V] (l l' : SlotList W)

@[slot_simp] theorem size_ofFamily [Fintype ι] (f : ι → W) :
    (ofFamily f).size = Fintype.card ι := rfl

@[slot_simp] theorem size_nil : (nil W).size = 0 := Fintype.card_empty
@[slot_simp] theorem size_single (w : W) : (single w).size = 1 := Fintype.card_unit

@[slot_simp] theorem size_prod : (l.prod l').size = l.size + l'.size := Fintype.card_sum
@[slot_simp] theorem size_pi [Fintype ι] (d : ι → SlotList W) :
    (pi d).size = ∑ i, (d i).size := Fintype.card_sigma
@[slot_simp] theorem size_map (f : W → W') : (l.map f).size = l.size := rfl

@[slot_simp] theorem total_ofFamily [Fintype ι] (f : ι → W) (g : W → V) :
    (ofFamily f).total g = ∑ i, g (f i) := rfl

@[slot_simp] theorem total_nil (g : W → V) : (nil W).total g = 0 :=
  Fintype.sum_empty (fun i : Empty => g (Empty.elim i))

@[slot_simp] theorem total_single (w : W) (g : W → V) : (single w).total g = g w :=
  Fintype.sum_unique (fun _ : Unit => g w)

@[slot_simp] theorem total_prod (g : W → V) : (l.prod l').total g = l.total g + l'.total g :=
  Fintype.sum_sum_type _

@[slot_simp] theorem total_pi [Fintype ι] (d : ι → SlotList W) (g : W → V) :
    (pi d).total g = ∑ i, (d i).total g :=
  Fintype.sum_sigma _

@[slot_simp] theorem total_map (f : W → W') (g : W' → V) :
    (l.map f).total g = l.total (fun w => g (f w)) := rfl

theorem total_const (v : V) : l.total (fun _ => v) = l.size • v := by
  simp [total,size]

theorem total_add (f g : W → V) :
    l.total (fun w => f w + g w) = l.total f + l.total g :=
  Finset.sum_add_distrib

@[slot_simp] theorem all_ofFamily [Fintype ι] (f : ι → W) (p : W → Prop) :
    (ofFamily f).All p ↔ ∀ i, p (f i) := .rfl

@[slot_simp] theorem all_nil {p : W → Prop} : (nil W).All p :=
  fun i => Empty.elim i

@[slot_simp] theorem all_single (w : W) (p : W → Prop) :
    (single w).All p ↔ p w :=
  ⟨fun h => h (), fun h _ => h⟩

@[slot_simp] theorem all_prod (p : W → Prop) :
    (l.prod l').All p ↔ l.All p ∧ l'.All p :=
  Sum.forall

@[slot_simp] theorem all_pi [Fintype ι] (d : ι → SlotList W) (p : W → Prop) :
    (pi d).All p ↔ ∀ i, (d i).All p :=
  Sigma.forall

@[slot_simp] theorem all_map (f : W → W') (p : W' → Prop) :
    (l.map f).All p ↔ l.All (fun w => p (f w)) := .rfl

/-- The multiset of slots. -/
def bag : Multiset W := l.total fun w => {w}

@[slot_simp] theorem bag_nil : (nil W).bag = 0 := total_nil _
@[slot_simp] theorem bag_single (w : W) : (single w).bag = {w} := total_single _ _
@[slot_simp] theorem bag_prod : (l.prod l').bag = l.bag + l'.bag := total_prod _ _ _
@[slot_simp] theorem bag_pi [Fintype ι] (d : ι → SlotList W) :
    (pi d).bag = ∑ i, (d i).bag := total_pi _ _

theorem bag_eq_map : l.bag = Finset.univ.val.map l.slot := by
  symm
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map l.slot), Multiset.map_map]
  rfl

@[slot_simp] theorem bag_map (f : W → W') :
    (l.map f).bag = l.bag.map f := by rw [bag_eq_map,bag_eq_map,Multiset.map_map]; rfl

@[slot_simp] theorem card_bag : l.bag.card = l.size := by
  simp [bag_eq_map,size]

theorem total_bag (f : W → V) : l.total f = (l.bag.map f).sum := by
  rw [bag_eq_map,Multiset.map_map]; rfl

theorem mem_bag {w : W} : w ∈ l.bag ↔ ∃ i, l.slot i = w := by simp [bag_eq_map]

theorem slot_mem (i : l.I) : l.slot i ∈ l.bag := l.mem_bag.mpr ⟨i,rfl⟩

theorem all_bag (p : W → Prop) : l.All p ↔ ∀ w ∈ l.bag, p w := by simp [mem_bag,All]

theorem fiber_card [DecidableEq W] (w : W) [Fintype {i // l.slot i = w}] :
    Fintype.card {i // l.slot i = w} = l.bag.count w := by
  rw [Fintype.card_subtype, bag_eq_map, Multiset.count_map]
  simp_rw [@eq_comm _ _ w]
  rfl

/-- Same bag iff reindexing. -/
theorem bag_eq_iff : l.bag = l'.bag ↔ ∃ e : l.I ≃ l'.I, ∀ i, l.slot i = l'.slot (e i) := by
  constructor
  · classical
    intro he
    let f (w : W) : {i // l.slot i = w} ≃ {i // l'.slot i = w} :=
      Fintype.equivOfCardEq (by rw [fiber_card, fiber_card, he])
    exact ⟨Equiv.ofFiberEquiv f, fun i => (Equiv.ofFiberEquiv_map f i).symm⟩
  · rintro ⟨e,h⟩
    unfold bag total
    exact Fintype.sum_equiv e _ _ (fun i => by rw [h])

theorem bag_onto : Function.Surjective (@bag W) := by
  intro b
  induction b using Multiset.induction_on with
  | empty => exact ⟨_,bag_nil⟩
  | @cons w b ih =>
    obtain ⟨d,rfl⟩ := ih
    exact ⟨(single w).prod d, by simp [slot_simp]⟩

/-- Present multiset as slot list. -/
def ofBag (b : Multiset W) : SlotList W := (bag_onto b).choose

@[slot_simp] theorem bag_ofBag (b : Multiset W) : (ofBag b).bag = b := (bag_onto b).choose_spec

variable {l l'}

theorem total_congr {f g : W → V} (h : l.All fun w => f w = g w) :
    l.total f = l.total g :=
  Finset.sum_congr rfl (fun i _ => h i)

theorem total_le [PartialOrder V] [IsOrderedAddMonoid V]
    {f g : W → V} (h : l.All fun w => f w ≤ g w) :
    l.total f ≤ l.total g :=
  Finset.sum_le_sum (fun i _ => h i)

theorem total_nn [PartialOrder V] [IsOrderedAddMonoid V]
    {f : W → V} (h : l.All fun w => 0 ≤ f w) : 0 ≤ l.total f :=
  Finset.sum_nonneg (fun i _ => h i)

theorem total_bound {f : W → ℝ} {r : ℝ} (h : l.All fun w => f w ≤ r) :
    l.total f ≤ l.size * r :=
  (total_le h).trans_eq (by rw [total_const,nsmul_eq_mul])

theorem All.imp {p q : W → Prop} (hp : l.All p) (h : ∀ w, p w → q w) :
    l.All q :=
  fun i => h _ (hp i)

theorem All.sub {p : W → Prop} (hp : l.All p) (h : l'.bag ≤ l.bag) :
    l'.All p :=
  fun i => l.all_bag p |>.mp hp _ (Multiset.mem_of_le h (l'.slot_mem i))

theorem size_mono (h : l'.bag ≤ l.bag) : l'.size ≤ l.size := by
  simpa only [card_bag] using Multiset.card_le_card h

end SlotList
end OAI.NumberTheory.EllipticRank.Gems
