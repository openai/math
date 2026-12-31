module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

/-!
# Subdivision coupon

A pair of effective cuts splitting a cut (with overlap). Even after
other cuts: detect on children with a fee, and patch after
paying the fee. This is the slot-level sibling calculation
for Synthetic Arithmetic Cohomology II subdivision arguments.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
variable {F : Fabric R D}
variable {K T L R' B : Set D}
variable {g : D}

/-- Ambient subgroup version. T: parent, L,R': children, B: middle. -/
structure Coupon (F : Fabric R D) (T L R' B : Set D) (g : D) : Prop where
  nonneg : 0 ≤ g
  detect (d : D) : F.den L d ⊓ F.den R' d ≤ F.den T (d+g)
  patch (d : D) : F.den B d ≤ F.den L (d+g) ⊔ F.den R' (d+g)

namespace Coupon

/-- Within each contribution to the denominator, use the guard to tell
the two components apart, paying only once. -/
private lemma cleave {x y : D} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (fee : F.Guard {x,y} g) (d : D) :
    F.den K d ≤ F.den K (d+g-x) ⊔ F.den K (d+g-y) := by
  apply F.den_le
  intro c hc cn
  refine (fee.le _).trans ?_
  rw [F.den_insert hx, F.den_singleton hy, sub_add_eq_add_sub]
  refine sup_le_sup ?_ ?_
  · rw [sub_right_comm _ c]
    exact F.le_den hc cn _
  · rw [sub_right_comm _ c]
    exact F.le_den hc cn _

variable [IsOrderedAddMonoid D]

private lemma glued {m x y : D} (hm : F.Monic K m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (mono : F.Monic {x} y)
    (fee : F.Guard {x,y} g) (d : D) :
    F.den (insert (m+x) K) d ⊓ F.den (insert (m+y) K) d ≤
      F.den (insert (m+(x+y)) K) (d+g) := by
  have hn := hm.nonneg
  rw [F.den_insert (add_nonneg hn hx), F.den_insert (add_nonneg hn hy),
    F.den_insert (add_nonneg hn (add_nonneg hx hy))]
  simp only [← sub_sub, ← sub_add_eq_add_sub d m]
  rintro z ⟨hL, hR⟩
  simp only [DC.Sub.sup_space, SetLike.mem_coe, Submodule.mem_sup] at hL hR ⊢
  obtain ⟨l, hl, k, hk, rfl⟩ := hL
  obtain ⟨r, hr, k', hk', eq⟩ := hR
  have common : l - r ∈ (F.den K (d-m)).space := by
    apply (F.monic_iff hn K).mp hm d
    refine ⟨Submodule.sub_mem _ (F.mono (sub_le_self _ hx) hl)
      (F.mono (sub_le_self _ hy) hr), ?_⟩
    rw [show l-r = k'-k by rw [sub_eq_sub_iff_add_eq_add]; exact eq.symm.trans (add_comm ..)]
    exact Submodule.sub_mem _ hk' hk
  have split := cleave hx hy fee _ common
  rw [DC.Sub.sup_space, Submodule.mem_sup] at split
  obtain ⟨a, ha, b, hb, e⟩ := split

  have lg : l - a ∈ (F.w (d-m+g-x)).space :=
    Submodule.sub_mem _ (F.mono (sub_le_sub_right (le_add_of_nonneg_right fee.nonneg) _) hl)
      (F.den_le_w K _ ha)
  have rg : l - a ∈ (F.w (d-m+g-y)).space := by
    rw [show l-a=r+b by rw [← sub_add_cancel l r, ← e, sub_eq_iff_eq_add]; ac_rfl]
    exact Submodule.add_mem _ (F.mono (sub_le_sub_right (le_add_of_nonneg_right fee.nonneg) _) hr)
      (F.den_le_w K _ hb)
  have overlap := (F.monic_iff hy {x}).mp mono (d-m+g)
  rw [F.den_singleton hx, F.den_singleton hx, sub_right_comm _ y] at overlap
  refine ⟨l-a, overlap ⟨rg, lg⟩, a+k, ?_, by rw [← add_assoc, sub_add_cancel]⟩
  have le : d-m+g-x ≤ d+g :=
    (sub_le_self _ hx).trans (by simpa using sub_le_self d hn)
  exact Submodule.add_mem _ (F.den_mono K le ha)
    (F.den_mono K (le_add_of_nonneg_right fee.nonneg) hk)

private lemma patched {m x y : D} (hm : 0 ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (fee : F.Guard {x,y} g) (d : D) :
    F.den (insert m K) d ≤
      F.den (insert (m+x) K) (d+g) ⊔ F.den (insert (m+y) K) (d+g) := by
  rw [F.den_insert hm, F.den_insert (add_nonneg hm hx), F.den_insert (add_nonneg hm hy)]
  refine sup_le ((fee.le _).trans ?_) (le_sup_of_le_left (le_sup_of_le_right
    (F.den_mono K (le_add_of_nonneg_right fee.nonneg))))
  rw [F.den_insert hx, F.den_singleton hy, sub_add_eq_add_sub]
  rw [sub_sub, sub_sub]
  exact sup_le_sup le_sup_left le_sup_left

/-- Two increments with a monicity and a guard, and an optional overlap. -/
lemma blend {a b m c : D} (hm : F.Monic K m) (ha : m ≤ a) (hb : m ≤ b)
    (hc : c = a+b-m)
    (mono : F.Monic {a-m} (b-m)) (guard : F.Guard {a-m,b-m} g) :
    Coupon F (insert c K) (insert a K) (insert b K) (insert m K) g := by
  obtain ⟨x,rfl⟩ := exists_add_of_le ha
  obtain ⟨y,rfl⟩ := exists_add_of_le hb
  simp only [le_add_iff_nonneg_right, add_sub_cancel_left] at ha hb mono guard
  rw [show c = m+(x+y) by rw [hc, sub_eq_iff_eq_add]; ac_rfl]
  exact ⟨guard.nonneg, glued hm ha hb mono guard, patched hm.nonneg ha hb guard⟩

lemma depth_le (c : Coupon F T L R' B g) (d : D) : d ≤ d+g :=
  le_add_of_nonneg_right c.nonneg

lemma detect_two {d a b c : D}
    (h : Coupon F (insert c K) (insert a K) (insert b K) B g)
    (x : F.slot K d)
    (ha : (F.cut K a _).f x = 0) (hb : (F.cut K b _).f x = 0) :
    (F.cut K c _).f ((F.up K (h.depth_le d)).f x) = 0 := by
  obtain ⟨x,rfl⟩ := F.rf_surj K d x
  rw [F.cut_rf, F.rf_zero] at ha hb
  rw [F.up_rf, F.cut_rf, F.rf_zero]
  exact h.detect d ⟨ha,hb⟩

lemma detects {d : D} (c : Coupon F T L R' B g)
    (p : F.To T d L d) (q : F.To T d R' d) (z : F.slot T d)
    (l : p.map.f z = 0) (r : q.map.f z = 0) :
    (F.up T (c.depth_le d)).f z = 0 := by
  obtain ⟨x,rfl⟩ := F.rf_surj T d z
  rw [p.map_rf, F.rf_zero] at l
  rw [q.map_rf, F.rf_zero] at r
  rw [F.up_rf, F.rf_zero]
  exact c.detect d ⟨l,r⟩

lemma patches {d : D} (c : Coupon F T L R' B g)
    (p : F.To T (d+g) L (d+g)) (q : F.To T (d+g) R' (d+g))
    (s : F.To L d B d) (t : F.To R' d B d)
    (x : F.slot L d) (y : F.slot R' d)
    (e : s.map.f x = t.map.f y) :
    ∃ z, p.map.f z = (F.up L (c.depth_le d)).f x ∧
      q.map.f z = (F.up R' (c.depth_le d)).f y := by
  obtain ⟨a,rfl⟩ := F.rf_surj L d x
  obtain ⟨b,rfl⟩ := F.rf_surj R' d y
  rw [s.map_rf, t.map_rf, ← sub_eq_zero, ← map_sub, F.rf_zero] at e
  have m := c.patch d e
  rw [DC.Sub.sup_space, Submodule.mem_sup] at m
  obtain ⟨l, hl, r, hr, eq⟩ := m
  change l+r=(a:F.A)-b at eq
  refine ⟨(F.rf T _).f ⟨(a:F.A)-l, Submodule.sub_mem _
    (F.mono (c.depth_le d) a.2) (F.den_le_w L _ hl)⟩, ?_, ?_⟩
  · rw [p.map_rf, F.up_rf, eq_comm, ← sub_eq_zero, ← map_sub, F.rf_zero]
    change (a:F.A) - (a-l) ∈ _
    rwa [sub_sub_cancel]
  · rw [q.map_rf, F.up_rf, ← sub_eq_zero, ← map_sub, F.rf_zero]
    change (a:F.A)-l-b ∈ _
    rwa [sub_right_comm, ←eq, add_sub_cancel_left]

end Coupon

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
