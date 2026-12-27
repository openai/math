module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Charts and operations

A chart identifies predicate operations with ordinary ones on subobjects,
e.g. `Pred.Chart.split_iff`. The predicates are naturally ranked if there's
a length.

Also `Pred.subobject`, `Pred.subobjectChart`: tautological predicate data and
chart on labels realized in an abelian category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

universe v u w v' u'

namespace BSD.H2.Pred

variable {L : Type u} [Category.{v} L] [Preadditive L]
  {X : L → Type w} [∀ A, PartialOrder (X A)]
  {P : Pred X}
  {C : Type u'} [Category.{v'} C] [Abelian C]

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

namespace Chart

variable {F : L ⥤ C} (c : P.Chart F) {A B T : L} {x : X A} {f : A ⟶ B} {y : X B}

lemma mapsTo_iff : MapsTo (F.map f) (c.sub x) (c.sub y) ↔ P.carry x f y :=
  c.carry_iff.symm

lemma carry_iff_le_pull :
    P.carry x f y ↔ c.sub x ≤ (c.sub y).pull (F.map f) :=
  c.carry_iff.trans Subobject.push_le_iff_le_pull

lemma push_iff : P.Push x f y ↔ c.sub y = (c.sub x).push (F.map f) := by
  constructor
  · intro h
    refine eq_of_forall_ge_iff (fun M => ?_)
    obtain ⟨z, rfl⟩ := c.sub.surjective M
    rw [← c.carry_iff, c.sub.le_iff_le, h.le_iff]
  · intro h D g t
    rw [c.carry_iff, c.carry_iff, F.map_comp, Subobject.push_comp, h]

lemma pull_iff : P.Pull y f x ↔ c.sub x = (c.sub y).pull (F.map f) := by
  constructor
  · intro h
    refine eq_of_forall_le_iff (fun M => ?_)
    obtain ⟨z, rfl⟩ := c.sub.surjective M
    rw [← c.carry_iff_le_pull, c.sub.le_iff_le, h.le_iff]
  · intro h D g t
    rw [c.carry_iff_le_pull, c.carry_iff_le_pull, F.map_comp, Subobject.pull_comp, h]

lemma trans_iff {e : A ≅ B} :
    P.Trans x e y ↔ c.sub y = (c.sub x).push (F.map e.hom) := by
  rw [← c.push_iff]
  constructor
  · intro h D g t
    exact h.carry_from
  · intro h
    exact ⟨h.carry, h.mpr (by simp)⟩

lemma grade_iff {s : SumFrame A B T} {z : X T} :
    P.Grade s z x y ↔
      c.sub x = (c.sub z).push (F.map s.fst) ∧
      c.sub y = (c.sub z).pull (F.map s.inr) := by
  rw [← c.push_iff, ← c.pull_iff]
  exact ⟨fun h => ⟨h.push, h.pull⟩, fun h => ⟨h.1, h.2⟩⟩

lemma split_iff [F.Additive] {s : SumFrame A B T} {z : X T} :
    P.Split s x y z ↔ c.sub z = (s.image F).bin.subobj (c.sub x) (c.sub y) := by
  constructor
  · intro h
    apply le_antisymm
    · rw [BinSum.subobj_eq_pull]
      exact le_inf (c.carry_iff_le_pull.mp h.fst) (c.carry_iff_le_pull.mp h.snd)
    · exact sup_le (c.carry_iff.mp h.inl) (c.carry_iff.mp h.inr)
  · intro h
    constructor <;> rw [← c.mapsTo_iff, h]
    · exact (s.image F).bin.mapsTo_fst ..
    · exact (s.image F).bin.mapsTo_snd ..
    · exact (s.image F).bin.mapsTo_inl ..
    · exact (s.image F).bin.mapsTo_inr ..

lemma sorts_iff {k i} :
    P.Sorts x f y k i ↔
      c.sub k = c.sub x ⊓ (c.sub y).pull (F.map f) ∧
      c.sub i = (c.sub x).push (F.map f) ⊔ c.sub y := by
  constructor
  · intro h
    constructor
    · refine eq_of_forall_le_iff (fun M => ?_)
      obtain ⟨z, rfl⟩ := c.sub.surjective M
      rw [le_inf_iff, ← c.carry_iff_le_pull, c.sub.le_iff_le, c.sub.le_iff_le, h.le_ker]
    · refine eq_of_forall_ge_iff (fun M => ?_)
      obtain ⟨z, rfl⟩ := c.sub.surjective M
      rw [sup_le_iff, ← c.carry_iff, c.sub.le_iff_le, c.sub.le_iff_le, h.im_le, and_comm]
  · rintro ⟨hk, hi⟩
    constructor
    · intro D g t
      rw [c.carry_iff, c.carry_iff, c.carry_iff, hk, le_inf_iff,
        ← Subobject.push_le_iff_le_pull, F.map_comp, Subobject.push_comp]
    · intro D g t
      rw [c.carry_iff, c.carry_iff, c.carry_iff, hi, Subobject.push_sup, sup_le_iff,
        F.map_comp, Subobject.push_comp, and_comm]

lemma size_sorts [Length C] {k i} (h : P.Sorts x f y k i) :
    size (c.sub k) + size (c.sub i) = size (c.sub x) + size (c.sub y) := by
  obtain ⟨hk, hi⟩ := c.sorts_iff.mp h
  have := dirDist_push (F.map f) (c.sub x) (c.sub y)
  rw [dirDist_eq_size_sup_sub, dirDist, ← hk, ← hi] at this
  rw [← sub_eq_iff_eq_add, add_sub_assoc, this, add_sub_cancel]

include c

lemma exists_split [F.Additive] (s : SumFrame A B T) (x : X A) (y : X B) :
    ∃ z, P.Split s x y z := by
  obtain ⟨z, hz⟩ := c.sub.surjective ((s.image F).bin.subobj (c.sub x) (c.sub y))
  exact ⟨z, c.split_iff.mpr hz⟩

lemma exists_sorts (x : X A) (f : A ⟶ B) (y : X B) :
    ∃ k i, P.Sorts x f y k i :=
  ⟨_, _, c.sorts_iff.mpr ⟨c.sub.apply_symm_apply _, c.sub.apply_symm_apply _⟩⟩

variable [∀ A, BoundedOrder (X A)]

lemma bounded : P.Bounded where
  bot := by intros; rw [c.carry_iff_le_pull, map_bot]; exact bot_le
  top := by intros; rw [c.carry_iff, map_top]; exact le_top

lemma ranked [Length C] : P.Ranked (fun z => size (c.sub z)) where
  toBounded := c.bounded
  strictMono {_} := size_strictMono.comp c.sub.strictMono
  len_bot := by intro; rw [map_bot, size_bot]
  sorts x f y := by
    obtain ⟨_, _, h⟩ := c.exists_sorts x f y
    exact ⟨_, _, h, c.size_sorts h⟩

end Chart

variable (F : L ⥤ C) [F.Additive]

@[simps]
def subobject : Pred (fun A => Subobject (F.obj A)) where
  carry S f T := MapsTo (F.map f) S T
  carry_id := by intros; rw [F.map_id, MapsTo.id_iff]
  comp h k := by rw [F.map_comp]; exact h.comp k
  zero := by intro _ _ S T; rw [F.map_zero]; exact MapsTo.zero ..
  add h k := by rw [F.map_add]; exact h.add k
  neg h := by rw [F.map_neg]; exact h.neg

def subobjectChart : (subobject F).Chart F where
  sub := .refl _
  carry_iff := .rfl

end BSD.H2.Pred

end OAI.NumberTheory.BirchSwinnertonDyer
