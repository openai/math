module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TestWindow

/-!
# Projection of a window to live slots

On total spaces at a test, a live slot is still the slot quotient of the
window (completion), not just of the original space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T}
variable {a : Cut T} {ps : List (Cut T)} {n : ℕ}

theorem IsSlot.compAt_of_nil {f : Map X Y} (h : IsSlot ps f)
    (hn : Y.shift (n • a) = 0) : IsSlot ps (f.compAt a) where
  degree := h.degree.compAt _
  surjective := Map.surjective_compAt h.surjective _
  ker x := by
    classical
    constructor
    · intro hx
      let L := {p // p ∈ ps}
      let g : Map (X.arr L) X := piDesc (fun p => X.shift p.val)
      have lift z (hz : f z = 0) : ∃ u, g u = z := by
        refine rel_induction (p := fun z => ∃ u, g u = z) ((h.ker z).mp hz) ⟨0,map_zero _⟩ ?_ ?_
        · intro p hp y
          exact ⟨single _ (⟨p,hp⟩ : L) y, piDesc_single ..⟩
        · rintro _ _ ⟨y,rfl⟩ ⟨z,rfl⟩
          exact ⟨y+z,map_add ..⟩
      obtain ⟨w,rfl⟩ : ∃ w, g.compAt a w = x := by
        refine g.exists_compAt x n ?_ ?_
        · intro v
          obtain ⟨u,hu⟩ := lift (X.shift (n • a) v) (by rw [f.map_shift, hn]; rfl)
          exact ⟨u,0,by rw [map_zero,add_zero,hu]⟩
        · obtain ⟨z,hz⟩ := X.surjective_π _ (X.ev a n x)
          have eq : Y.π [n • a] (f z) = 0 := by
            rw [← Map.slot_π, hz, ← Map.ev_compAt, hx, map_zero]
          obtain ⟨y,hy⟩ := (π_singleton_eq_zero _).mp eq
          rw [hn] at hy
          obtain ⟨u,rfl⟩ := lift z hy.symm
          exact ⟨u,hz⟩
      rw [← compAdd_apply]
      unfold g piDesc
      rw [map_sum, Map.sum_apply]
      apply ((X.compAt a).rel ps).group.sum_mem
      intro p _
      rw [compAdd_apply, Map.compAt_comp, Map.compAt_shift, Map.comp_apply]
      exact shift_mem_rel p.prop _
    · intro hx
      refine rel_induction (p := fun x => f.compAt a x = 0) hx (map_zero _) ?_
        (fun hy hz => by rw [map_add, hy, hz, add_zero])
      intro p hp y
      rw [Map.map_shift, ← Map.compAt_shift, h.shift hp, Map.compAt_zero]
      rfl

theorem IsSlot.desc_of_nil {f : Map X Y} (h : IsSlot ps f)
    (hn : Y.shift (n • a) = 0) : IsSlot ps ((complete_of_killed hn).desc f) :=
  IsSlot.comp (IsSlot.nil ((Y.degree_toComp a).inverse_zero _) (Map.bijective_inverse ..))
    (h.compAt_of_nil hn)

end Space

variable {D : Type*} [Category* D] [Abelian D]
variable (F G : T ⥤ C ⥤ D)
variable (r : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r] [PreservesFiniteColimits r]
variable {a : Cut T} {ps qs : List (Cut T)} {d : T}

/-- Window projection to the test of a live slot. -/
def winπ (h : QSlot.Live F [a] ps) :
    Map ((test F r).compAt a) (test (QSlot F ps) r) :=
  (testSlot_complete F r h).desc (testNat (QSlot.π F ps) r)

theorem isSlot_winπ (h : QSlot.Live F [a] ps) : IsSlot ps (winπ F r h) := by
  obtain ⟨n,hn⟩ := h a (by simp)
  exact (test_isSlot F r ps).desc_of_nil (test_shift_zero _ r _ hn)


section
omit [PreservesFiniteColimits r]

@[simp] theorem winπ_toComp (h : QSlot.Live F [a] ps) (x) :
    winπ F r h ((test F r).toComp a x) = testNat (QSlot.π F ps) r x :=
  Complete.desc_toComp ..

theorem res_winπ (h : QSlot.Live F [a] ps) (k : QSlot.Live F [a] qs) (e) (x) :
    testNat (QSlot.res F ps qs e) r (winπ F r h x) = winπ F r k x := by
  rw [← Map.comp_apply]
  apply Map.congr_fun
  refine (testSlot_complete F r k).separated.hom_ext fun y => ?_
  rw [Map.comp_apply, winπ_toComp, winπ_toComp, ← Map.comp_apply, ← testNat_comp, QSlot.π_res]

variable {F G} in
theorem winπ_map (h : QSlot.Live F [a] ps) (k : QSlot.Live G [a] ps)
    (f : Sat F G d) (x) :
    winπ G r k ((testMap f r).compAt a x) = testMap (f.qslot ps) r (winπ F r h x) := by
  rw [← Map.comp_apply, ← Map.comp_apply]
  apply Map.congr_fun
  refine (testSlot_complete G r k).separated.hom_ext fun y => ?_
  simp [testMap_qslot]

variable {F G} in
theorem winπ_nat (h : QSlot.Live F [a] ps) (k : QSlot.Live G [a] ps)
    (f : F ⟶ G) (x) :
    winπ G r k ((testNat f r).compAt a x) = testNat (QSlot.map ps f) r (winπ F r h x) := by
  simpa using winπ_map r h k (Sat.ofNat f) x


variable {r} in
theorem winπ_LE {s : D ⥤ AddCommGrpCat.{u}} [PreservesFiniteLimits s]
    (h : QSlot.Live F [a] ps) (e : r ⟶ s) (x) :
    winπ F s h ((testLE F e).compAt a x) = testLE (QSlot F ps) e (winπ F r h x) := by
  rw [← Map.comp_apply, ← Map.comp_apply]
  apply Map.congr_fun
  refine (testSlot_complete F s h).separated.hom_ext fun y => ?_
  simp [testNat_le]

end

theorem winπ_testTower [r.Additive] (h : QSlot.Live F [a] ps) (f x) :
    winπ F r h (testTower F r a f x) = testNat (TowerEnd.slot ps h f) r (winπ F r h x) := by
  rw [← eval_testTower]
  exact (IsSlot.eval_desc ..).symm

theorem live_at (a) (n : ℕ) : QSlot.Live F [a] [n • a] := QSlot.Live.level F [a] n

omit [PreservesFiniteColimits r] in
abbrev levπ (a) (n : ℕ) :
    Map ((test F r).compAt a) (test (QSlot F [n • a]) r) :=
  winπ F r (live_at F a n)

theorem levπ_ev (n : ℕ) (x) :
    levπ F r a n x = testSlot F r _ ((test F r).ev a n x) := by
  rw [← Map.comp_apply]
  apply Map.congr_fun
  refine (testSlot_complete F r (live_at F a n)).separated.hom_ext fun y => ?_
  rw [levπ, winπ_toComp, Map.comp_apply, ev_toComp, testSlot_π]


variable {F r} in
theorem lev_ext {x y : (test F r).compAt a}
    (h : ∀ n, levπ F r a n x = levπ F r a n y) : x = y := by
  simp only [levπ_ev] at h
  exact comp_ext fun n => (bijective_testSlot F r _).1 (h n)


theorem restr_at (a) {m n : ℕ} (h : m ≤ n) : QSlot.Restr F [n • a] [m • a] :=
  QSlot.Restr.level F [a] h

abbrev levRes (a) {m n : ℕ} (h : m ≤ n) : QSlot F [n • a] ⟶ QSlot F [m • a] :=
  QSlot.res F _ _ (restr_at F a h)

variable {F r}
variable {X : Space.{v} C T}
variable (f : ∀ n : ℕ, Map X (test (QSlot F [n • a]) r))
variable (hf : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) x, testNat (levRes F a h) r (f n x) = f m x)
include hf

def levLift : Map X ((test F r).compAt a) :=
  compLift (fun n => (untestSlot F r _).comp (f n)) (by
    intro m n h x
    apply (bijective_testSlot F r _).1
    rw [Map.comp_apply, Map.comp_apply, testSlot_res _ _ _ (restr_at F a h),
      test_untestSlot, test_untestSlot]
    exact hf h x)

theorem levπ_lift (n x) : levπ F r a n (levLift f hf x) = f n x := by
  rw [levπ_ev, levLift, ev_compLift, Map.comp_apply, test_untestSlot]

theorem degree_levLift (hd : ∀ n, (f n).Degree d) : (levLift f hf).Degree d :=
  degree_compLift (fun n => (degree_untestSlot F r _).zero_comp (hd n)) _

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
