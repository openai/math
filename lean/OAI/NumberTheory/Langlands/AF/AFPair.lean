module

public import OAI.NumberTheory.Langlands.AbelSb
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Elements for biproducts through an additive functor

Pairing `F.pair`, subobjects `F.prodSb` and `F.graphSb` on `F (bip X Y)`.
This is convenient when working relative to *wires* in a fixed indexing
additive category. The pair operations use the canonical comparison, and
don't require a strictification.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open bip

variable {C D : Ac} [Abel D] (F : AF C D) {X Y Z : C}

/-- Pair two elements in the image of an additive functor. -/
def pair (x : El (F X)) (y : El (F Y)) : El (F (bip X Y)) :=
  (F.map inl).act x + (F.map inr).act y

@[simp] theorem fst_pair (x : El (F X)) (y : El (F Y)) :
    (F.map fst).act (F.pair x y) = x := by
  rw [pair, Mor.map_add, ← Mor.seq_apply, ← Mor.seq_apply _ _ y,
    ← map_seq, ← map_seq]
  simp

@[simp] theorem snd_pair (x : El (F X)) (y : El (F Y)) :
    (F.map snd).act (F.pair x y) = y := by
  rw [pair, Mor.map_add, ← Mor.seq_apply, ← Mor.seq_apply _ _ y,
    ← map_seq, ← map_seq]
  simp

@[simp] theorem pair_eta (v : El (F (bip X Y))) :
    F.pair ((F.map fst).act v) ((F.map snd).act v) = v := by
  rw [pair, ← Mor.seq_apply, ← Mor.seq_apply (F.map snd),
    ← Mor.add_apply, map_bip_total, Mor.aid_apply]

@[simp] theorem pair_zero_zero (X Y : C) :
    F.pair (0 : El (F X)) (0 : El (F Y)) = 0 := by simp [pair]

theorem pair_ext {v w : El (F (bip X Y))}
    (h : (F.map fst).act v = (F.map fst).act w)
    (k : (F.map snd).act v = (F.map snd).act w) : v = w := by
  rw [← F.pair_eta v, h, k, F.pair_eta]

theorem pair_add_pair (x x' : El (F X)) (y y' : El (F Y)) :
    F.pair x y + F.pair x' y' = F.pair (x + x') (y + y') := by
  apply F.pair_ext <;> simp

@[simp] theorem pair_inj (x x' : El (F X)) (y y' : El (F Y)) :
    F.pair x y = F.pair x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    rw [← F.fst_pair x y, h, F.fst_pair, ← F.snd_pair x y, h, F.snd_pair]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem forall_pair (p : El (F (bip X Y)) → Prop) :
    (∀ v, p v) ↔ ∀ x y, p (F.pair x y) := by
  refine ⟨fun h _ _ => h _, fun h v => ?_⟩
  rw [← F.pair_eta v]
  apply h

theorem exists_pair (p : El (F (bip X Y)) → Prop) :
    (∃ v, p v) ↔ ∃ x y, p (F.pair x y) := by
  constructor
  · rintro ⟨v, h⟩
    exact ⟨(F.map fst).act v, (F.map snd).act v, by rwa [pair_eta]⟩
  · rintro ⟨_, _, h⟩
    exact ⟨_, h⟩

-- Not simp, like distribution.
theorem map_lift_apply (f : Mor X Y) (g : Mor X Z) (x : El (F X)) :
    F.map (lift f g) x = F.pair (F.map f x) (F.map g x) := by
  rw [pair, lift, F.map_add, F.map_seq, F.map_seq]
  simp only [Mor.add_apply, Mor.seq_apply]

theorem map_desc_apply (f : Mor X Z) (g : Mor Y Z) (v : El (F (bip X Y))) :
    F.map (desc f g) v =
      F.map f ((F.map fst).act v) + F.map g ((F.map snd).act v) := by
  rw [desc, F.map_add, F.map_seq, F.map_seq]
  simp only [Mor.add_apply, Mor.seq_apply]

/-- Product subobject on a sum-wire. -/
def prodSb (S : Sb (F X)) (T : Sb (F Y)) : Sb (F (bip X Y)) :=
  (F.map fst).pull S ⊓ (F.map snd).pull T

@[simp] theorem mem_prodSb {S : Sb (F X)} {T : Sb (F Y)} {v} :
    v ∈ F.prodSb S T ↔ (F.map fst).act v ∈ S ∧ (F.map snd).act v ∈ T := .rfl

theorem isSb_graph (f : Mor (F X) (F Y)) :
    IsSb (fun v : El (F (bip X Y)) => f ((F.map fst).act v) = (F.map snd).act v) := by
  let k : Mor (F (bip X Y)) (F Y) := F.map fst ≫ₐ f - F.map snd
  exact k.isSb_ker.congr fun v => by simp [k, sub_eq_zero]

/-- Graph subobject on a sum-wire. -/
def graphSb (f : Mor (F X) (F Y)) : Sb (F (bip X Y)) :=
  ⟨_, F.isSb_graph f⟩

@[simp] theorem mem_graphSb {f : Mor (F X) (F Y)} {v} :
    v ∈ F.graphSb f ↔ f ((F.map fst).act v) = (F.map snd).act v := .rfl

theorem pair_mem_graphSb {f : Mor (F X) (F Y)} {x y} :
    F.pair x y ∈ F.graphSb f ↔ f x = y := by simp

theorem graphSb_le_graphSb {f g : Mor (F X) (F Y)} :
    F.graphSb f ≤ F.graphSb g ↔ f = g := by
  constructor
  · intro h
    exact Mor.ext fun x => ((F.pair_mem_graphSb (x := x)).mp (h (F.pair_mem_graphSb.mpr rfl))).symm
  · rintro rfl
    exact le_rfl

end OAI.NumberTheory.Langlands.AF
