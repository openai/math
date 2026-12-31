module

public import OAI.NumberTheory.Langlands.Fn
import Mathlib.Tactic.Abel

/-!
Thickening and algebra.
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.IsFn

variable {C : Ac} {S : PP C} {X Y Z : C}
variable {R : S.pred (bip X Y)} (h : S.IsFn R)

include h

theorem plus_fat {T : S.pred (bip X Y)} (k : S.IsFn T) (v) :
    S.plus (S.fat R v) (S.fat T v) = S.fat (S.plus R T) v := by
  rw [S.eq_iff, S.model.forall_bip]
  intro x y
  let a := h.act S.model x
  let b := k.act S.model x
  simp only [S.model.pair_mem_plus, h.mem_fat, k.mem_fat, (h.plus k).mem_fat,
    h.act_plus k]
  constructor
  · rintro ⟨u, w, hu, hw, rfl⟩
    rw [show u + w - (a + b) = (u - a) + (w - b) by abel]
    exact S.model.add_mem hu hw
  · intro e
    refine ⟨y - b, b, ?_, by simp [b], by simp⟩
    rw [show y - b - a = y - (a + b) by abel]
    exact e

theorem mapsTo_iff (M : S.Model) (u v) :
    S.image R u ≤ v ↔ ∀ x, M.mem u x → M.mem v (h.act M x) := by
  simp [M.le_iff, h.mem_image]

theorem preimage_le_iff (M : S.Model) (u v) :
    S.image (S.rev R) v ≤ u ↔ ∀ x, M.mem v (h.act M x) → M.mem u x := by
  simp [M.le_iff, M.mem_image, h.mem]

theorem seq_fat {T : S.pred (bip Y Z)} (k : S.IsFn T)
    {u v} (hu : S.image T u ≤ v) :
    S.seq (S.fat R u) (S.fat T v) = S.fat (S.seq R T) v := by
  rw [S.eq_iff, S.model.forall_bip]
  intro x z
  simp only [S.model.pair_mem_seq, h.mem_fat, k.mem_fat, (h.seq k).mem_fat,
    h.act_seq k]
  constructor
  · rintro ⟨y, hy, hz⟩
    have t := (k.mapsTo_iff S.model u v).mp hu _ hy
    simpa using S.model.add_mem hz t
  · intro e
    exact ⟨_, by simp, e⟩

theorem act_inverse {T : S.pred (bip Y X)} (k : S.IsFn T)
    (hk : S.seq R T = S.graph (aid X)) (M : S.Model) (x) :
    k.act M (h.act M x) = x := by
  rw [← h.act_seq k, ← (h.seq k).mem, hk]
  simp

theorem rev_fat {T : S.pred (bip Y X)} (k : S.IsFn T)
    (hk : S.seq R T = S.graph (aid X)) (kh : S.seq T R = S.graph (aid Y))
    {u v} (hu : S.image R u ≤ v) (hv : S.image T v ≤ u) :
    S.rev (S.fat R v) = S.fat T u := by
  rw [S.eq_iff, S.model.forall_bip]
  intro y x
  rw [S.model.pair_mem_rev, h.mem_fat, k.mem_fat]
  constructor
  · intro hm
    have g := (k.mapsTo_iff S.model _ _).mp hv _ (S.model.neg_mem hm)
    simpa only [neg_sub, map_sub, h.act_inverse k hk] using g
  · intro hm
    have g := (h.mapsTo_iff S.model _ _).mp hu _ (S.model.neg_mem hm)
    simpa only [neg_sub, map_sub, k.act_inverse h kh] using g

omit h in
theorem _root_.OAI.NumberTheory.Langlands.PP.image_eq_of_cov {T : S.pred (bip Y X)}
    (kh : S.seq T R = S.graph (aid Y))
    {u v} (hu : S.image R u ≤ v) (hv : S.image T v ≤ u) :
    S.image R u = v := by
  apply le_antisymm hu
  have := S.image_mono R hv
  rwa [← S.image_seq, kh, S.image_graph, S.map_aid] at this

theorem div_fat {T : S.pred (bip Y Z)} (k : S.IsFn T)
    {v u} (hv : S.image (S.rev T) v ≤ u) :
    S.fat (S.seq (S.fat (S.seq R T) v) (S.rev T)) u = S.fat R u := by
  rw [S.eq_iff, S.model.forall_bip]
  intro x y
  rw [S.model.pair_mem_fat, h.mem_fat]
  simp only [S.model.pair_mem_seq, S.model.pair_mem_rev, k.mem,
    (h.seq k).mem_fat, h.act_seq k]
  constructor
  · rintro ⟨a, b, ⟨z, hm, rfl⟩, hb, rfl⟩
    rw [← map_sub] at hm
    rw [add_sub_right_comm]
    exact S.model.add_mem ((k.preimage_le_iff _ _ _).mp hv _ hm) hb
  · intro hy
    exact ⟨h.act S.model x, _, ⟨_, by simp, rfl⟩, hy, by simp⟩

end OAI.NumberTheory.Langlands.RawPP.IsFn

namespace OAI.NumberTheory.Langlands.PP

variable {C : Ac} (S : PP C) {X Y Z : C}

theorem ran_fat_seq_le (R : S.pred (bip X Y)) (T : S.pred (bip Y Z))
    {v} (hv : v ≤ S.ran T) :
    S.ran (S.fat (S.seq R T) v) ≤ S.ran T := by
  rw [S.ran_fat]
  refine sup_le ?_ hv
  rw [← S.image_top, S.image_seq, ← S.image_top T]
  exact S.image_mono T le_top

end OAI.NumberTheory.Langlands.PP
