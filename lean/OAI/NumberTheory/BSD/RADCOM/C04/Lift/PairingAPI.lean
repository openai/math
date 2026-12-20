module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Data
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.StrictCutAPI

/-!
# A pairing induces correspondence of cuts
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift.Pairing
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

universe u
variable [FlagTheory.{u}]
variable {L : Type u} [RankLat L] {M : Type u} [RankLat M]
variable {p : Pairing L M}
variable {x y : F L} {x' y' : F M} {a b : L} {a' b' : M}

theorem Rel.len_eq (hx : p.Rel x x') : len x = len x' :=
  len_eq_of_strictCut (x := x) (y := x') (p.law hx)

theorem Rel.gap_eq (hx : p.Rel x x') (hy : p.Rel y y') :
    gap x y = gap x' y' := by
  rw [gap_eq_sup, gap_eq_sup, (p.rel_sup hx hy).len_eq, hy.len_eq]

theorem Rel.cuts (hx : p.Rel x x') (t : ℝ) :
    p.Cuts (strictCut x t) (strictCut x' t) := by
  refine ⟨_, _, p.rel_shift hx (-t), ?_, ?_⟩ <;> rw [strictCut_shift, sub_neg_eq_add, zero_add]

theorem Cuts.len_eq (ha : p.Cuts a a') : len a = len a' := by
  obtain ⟨x, x', hx, rfl, rfl⟩ := ha
  exact p.law hx 0

theorem Cuts.sup (ha : p.Cuts a a') (hb : p.Cuts b b') :
    p.Cuts (a ⊔ b) (a' ⊔ b') := by
  obtain ⟨x, x', hx, rfl, rfl⟩ := ha
  obtain ⟨y, y', hy, rfl, rfl⟩ := hb
  exact ⟨_, _, p.rel_sup hx hy, strictCut_sup x y 0, strictCut_sup x' y' 0⟩

theorem Cuts.gap_eq (ha : p.Cuts a a') (hb : p.Cuts b b') : gap a b = gap a' b' := by
  rw [gap_eq_sup, gap_eq_sup, (ha.sup hb).len_eq, hb.len_eq]

theorem Cuts.dist_eq (ha : p.Cuts a a') (hb : p.Cuts b b') : dist a b = dist a' b' := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, ha.gap_eq hb, hb.gap_eq ha]

theorem Cuts.le_iff (ha : p.Cuts a a') (hb : p.Cuts b b') : a ≤ b ↔ a' ≤ b' := by
  rw [← gap_eq_zero, ← gap_eq_zero, ha.gap_eq hb]

theorem Cuts.eq_iff (ha : p.Cuts a a') (hb : p.Cuts b b') : a = b ↔ a' = b' := by
  rw [← dist_eq_zero, ha.dist_eq hb, dist_eq_zero]

theorem Cuts.unique (ha : p.Cuts a a') (hb : p.Cuts a b') : a' = b' :=
  (ha.eq_iff hb).mp rfl

theorem Rel.le_iff (hx : p.Rel x x') (hy : p.Rel y y') : x ≤ y ↔ x' ≤ y' := by
  rw [le_iff_strictCut, le_iff_strictCut]
  exact forall_congr' fun t => (hx.cuts t).le_iff (hy.cuts t)

theorem Rel.eq_iff (hx : p.Rel x x') (hy : p.Rel y y') : x = y ↔ x' = y' := by
  rw [le_antisymm_iff, hx.le_iff hy, hy.le_iff hx, ← le_antisymm_iff]

theorem Rel.unique (hx : p.Rel x x') (hy : p.Rel x y') : x' = y' :=
  (hx.eq_iff hy).mp rfl

theorem zero_rel (p : Pairing L M) : p.Rel 0 0 := by
  simpa only [anchor_zero] using p.const 0

theorem Cuts.bot (p : Pairing L M) : p.Cuts ⊥ ⊥ := by
  simpa [strictCut_zero] using p.zero_rel.cuts 0

theorem Cuts.top (p : Pairing L M) : p.Cuts ⊤ ⊤ := by
  simpa [strictCut_anchor] using (p.const 1).cuts 0

theorem total_eq (p : Pairing L M) : total L = total M :=
  (Cuts.top p).len_eq

theorem Cuts.finset_sup {ι : Type*} (s : Finset ι) {f : ι → L} {g : ι → M}
    (h : ∀ i ∈ s, p.Cuts (f i) (g i)) : p.Cuts (s.sup f) (s.sup g) := by
  classical
  induction s using Finset.induction with
  | empty => exact .bot _
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (h i (Finset.mem_insert_self ..)).sup (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Cuts.exists_nonneg (ha : p.Cuts a a') :
    ∃ x x', p.Rel x x' ∧ 0 ≤ x ∧ 0 ≤ x' ∧ strictCut x 0 = a ∧ strictCut x' 0 = a' := by
  obtain ⟨x, x', hx, rfl, rfl⟩ := ha
  exact ⟨_, _, p.rel_sup hx p.zero_rel, le_sup_right, le_sup_right,
    by simp [strictCut_sup, strictCut_zero], by simp [strictCut_sup, strictCut_zero]⟩

theorem Rel.call_eq (hx : p.Rel x x') (hy : p.Rel y y') (t : ℝ) :
    call x y t = call x' y' t :=
  hy.gap_eq (p.rel_shift hx t)

theorem Rel.dist_eq (hx : p.Rel x x') (hy : p.Rel y y') :
    dist x y = dist x' y' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← area_eq (bt_tight _) (bt_tight _), ← area_eq (bt_tight _) (bt_tight _)]
  simp_rw [area, hx.call_eq hy, hy.call_eq hx]

end OAI.NumberTheory.BSD.RADCOM.C04.Lift.Pairing
