module

public import OAI.Logic.Langlands.Mix.Tray
public import OAI.NumberTheory.Langlands.PiCat
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.CategoryTheory.Langlands.FBWin
public import OAI.NumberTheory.Langlands.ConcreteBasic

@[expose] public section

noncomputable section

namespace OAI.Logic.Langlands.Mix

open NumberTheory.Langlands

open scoped Ac
open Depths _root_.MeasureTheory

variable {J : Type*} {C : J → Ac}

namespace tray

open CategoryTheory.Langlands

instance [∀ j, SemTensor (C j)] : SemTensor (tray C) :=
  (inferInstance : SemTensor (Ac.pi C))

instance [∀ j, StarTensor (C j)] : StarTensor (tray C) where
  alt :=
    letI : ∀ j, SemTensor (C j) := fun _ => StarTensor.alt
    (inferInstance : SemTensor (tray C))

variable [∀ j, Abel (C j)] [∀ j, TauDepth (C j)]

def bundle (x : ∀ j, FB (C j)) : FB (tray C) := FB.Tower.toFB {
  obj d := family (fun j => win d (x j))
  down h := mor (fun j => down (x j) h)
  trans h k := ext (fun j => down_trans (x j) h k)
  epic h := (epi _).mpr (fun j => epic_down (x j) h)
  exact h := (mid ..).mpr (fun j => exact_tau_down (x j) h)
  prefix_exists h := ⟨mor (fun j => up (x j) h),
    ext (fun j => down_up (x j) h), (mono _).mpr (fun j => monic_up (x j) h)⟩
}

theorem up_bundle (x : ∀ j, FB (C j)) {d d'} (h : d ≤ d') (j : J) :
    (get j).map (up (bundle x) h) = up (x j) h := by
  apply (epic_down (x j) h).cancel.mp
  refine Eq.trans ?_ (down_up (x j) h).symm
  exact congrArg (get j).map (down_up (bundle x) h)

theorem kills {X : tray C} {d} (h : Killed d X) (j : J) : Killed d (get j X) :=
  (killed ..).mp h j

variable [Fintype J] [Nonempty J] [∀ j, Measured (C j)] [∀ j, LocalCore (C j)]
variable [∀ j, SemTensor (C j)] [∀ j, TailTensor (C j)]

instance : TailTensor (tray C) where
  rightExact X := by
    intro _ _ _ _ _ h hg
    have h' (j) := TailTensor.rightExact (get j X) ((mid ..).mp h j) ((epi _).mp hg j)
    exact ⟨(mid ..).mpr (fun j => (h' j).1), (epi _).mpr (fun j => (h' j).2)⟩
  tau_tensor t X Y := ext (fun j => tau_tensor t (get j X) (get j Y))
  profile_tensor e X Y t := by
    obtain ⟨j,z,rfl⟩ := exists_pick e
    rw [profile, profile, profile]
    exact profile_tensor z (get j X) (get j Y) t
  unit := bundle (fun j => winUnit (C j))
  evlen_unit e := by
    obtain ⟨j,z,rfl⟩ := exists_pick e
    exact TailTensor.evlen_unit z
  winTail d X := mor (fun j => winTail d (get j X))
  winTail_epi d X := (epi _).mpr (fun j => winTail_epi d (get j X))
  winTail_exact d X := (mid ..).mpr (fun j => winTail_exact d (get j X))
  winTail_nat d {_ _} f := ext (fun j => winTail_nat d ((get j).map f))
  winTail_triangle d X Y := ext (fun j => winTail_triangle d (get j X) (get j Y))
  winTail_down h X := ext (fun j => winTail_down h (get j X))

variable [∀ j, StarTensor (C j)] [∀ j, WindowTensor (C j)]

instance : WindowTensor (tray C) where
  leftExact X := by
    intro _ _ _ _ _ h hf
    have h' (j) := WindowTensor.leftExact (get j X) ((mid ..).mp h j) ((mono _).mp hf j)
    exact ⟨(mid ..).mpr (fun j => (h' j).1), (mono _).mpr (fun j => (h' j).2)⟩
  tau_star t X Y := ext (fun j => tau_star t (get j X) (get j Y))
  profile_star e X Y t := by
    obtain ⟨j,z,rfl⟩ := exists_pick e
    rw [profile, profile, profile]
    exact profile_star z (get j X) (get j Y) t
  winPref d X := mor (fun j => winPref d (get j X))
  winPref_mono d X := (mono _).mpr (fun j => winPref_mono d (get j X))
  winPref_exact d X := (mid ..).mpr (fun j => winPref_exact d (get j X))
  winPref_nat d {_ _} f := ext (fun j => winPref_nat d ((get j).map f))
  winPref_triangle d X Y := ext (fun j => winPref_triangle d (get j X) (get j Y))
  up_winPref {d d'} h X := by
    refine ext (fun j => ?_)
    let follow := fun f : Mor (win d (winUnit (C j))) (win d' (winUnit (C j))) =>
      get j X ◁ₛ f ≫ₐ winPref d' (get j X)
    exact (congrArg follow (up_bundle (fun k => winUnit (C k)) h j)).trans
      (up_winPref h (get j X))
  winComp d X Y := mor (fun j => winComp d (get j X) (get j Y))
  winComp_nat hx hy hx' hy' f g := ext (fun j => winComp_nat (kills hx j) (kills hy j)
    (kills hx' j) (kills hy' j) ((get j).map f) ((get j).map g))
  winComp_braid hx hy := ext (fun j => winComp_braid (kills hx j) (kills hy j))
  winComp_assoc hx hy hz := ext (fun j => winComp_assoc (kills hx j) (kills hy j) (kills hz j))
  winComp_unit hx := ext (fun j => winComp_unit (kills hx j))
  winComp_subdivide {_ _ _ _ _} h hx hy hy' {_ _} hp hi hpi := ext (fun j =>
    winComp_subdivide h (kills hx j) (kills hy j) (kills hy' j)
      ((epi _).mp hp j) ((mono _).mp hi j) (congrArg (get j).map hpi))
  winComp_image e {_ _ _} hd hx hy := by
    obtain ⟨j,z,rfl⟩ := exists_pick e
    rw [rk]
    simp only [profile]
    exact winComp_image z hd (kills hx j) (kills hy j)

end tray

end OAI.Logic.Langlands.Mix
