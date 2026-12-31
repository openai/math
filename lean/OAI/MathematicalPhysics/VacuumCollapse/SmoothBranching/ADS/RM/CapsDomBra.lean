module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra

/-!
# Test domains and bilinear pairing

Sometimes spatial projections need not respect conormal regularity.
If they have all temporal shifts, one can manipulate their algebra
(including transpose) by using a larger domain. See `Shift.readyLoose`.

Also compatibilities `braDom_full`, `braDom_conorm`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll
open Micro Ultra

variable {I J : Type}

/-- The loose test domain has all temporal (for lane T) or full (for
lane F) weights, without bounds. In lane F this is just `Full`.
In lane T we allow non-conormal fields. -/
def Lane.loose [HPeriod] (i : Lane) (x : Hy (CField I)) : Prop :=
  ∀ s, Ev (Fits (i.wt s) x)

section

variable [Period]

private theorem weightBar [Swap I] {x : CField I} {i : Lane} {s : ℝ}
    (hx : Fits (i.wt s) x) : Fits (i.wt s) (cbar x) := by
  obtain ⟨_, hx⟩ := hx
  rw [cbar]
  refine ⟨_, Signed.bar_ball _ ?_ hx⟩
  intro p
  let q := ((-p.1.1, sbarIdx p.1.2), p.2)
  have h : cShell q = cShell p := by simp only [cShell, q, abs_neg, deg_sbarIdx]
  cases i
  · exact (radial_full s h : full s q = _)
  · exact (radial_temp s h : temp s q = _)

end

variable [HPeriod]

theorem Lane.loose_F : Lane.F.loose (I := I) = Full := rfl

private theorem inverseFits {x : Hy (CField I)} {i : Lane} (hx : i.loose x) (s : ℝ) :
    Ev (Fits (i.wt s)⁻¹ x) := by
  simp only [← Lane.wt_neg]
  exact hx _

theorem testDom_loose (i : Lane) : TestDom (i.loose (I := I)) :=
  .iInter fun _ => .wtDom _

theorem braDom_loose [Swap I] (i : Lane) : BraDom (i.loose (I := I)) where
  toTestDom := testDom_loose i
  fits := by
    intro x hx
    simpa only [Lane.wt_zero] using hx 0
  bar hx s := filter_all _ => weightBar ¡(hx s)

theorem braDom_full [Swap I] : BraDom (Full (I := I)) :=
  braDom_loose .F

variable {i j : Lane} {X : Hy (COp I J)}

private theorem ofMaps (m : ℝ) (h : ∀ s, Ev (MMaps (i.wt (s + m)) (j.wt s) X)) :
    Ready i.loose j.loose X where
  left := testDom_loose _
  right := testDom_loose _
  ap hx s := filter_all _ => (¡(h s)).ap ¡(hx (s + m))
  adj hy s := by
    filter_upwards [h (-s - m), inverseFits hy (-s - m)] with _ hm hy
    simpa only [sub_add_cancel, Lane.wt_neg, inv_inv] using hm.dag.ap hy
  law hx hy := filter_all _ => (¡(h 0)).law ¡(hx (0 + m)) ¡(inverseFits hy 0)

theorem Ready.loose (h : ∀ s, Ev (MMaps (i.wt s) (j.wt s) X)) :
    Ready i.loose j.loose X :=
  ofMaps 0 fun s => by simpa only [add_zero] using h s

theorem Shift.readyLoose {b : Budget} {A : Hy ℝ} {m : ℝ}
    (h : Shift b A m i j X) : Ready i.loose j.loose X :=
  ofMaps m fun s => (h.bound s).maps

theorem Conorm.loose [RoughAPI] [Fintype I] {x : Hy (CField I)} (hx : Conorm x) :
    Lane.T.loose x :=
  fun s => hx.fits s

variable [RoughAPI] [SeamAPI] [Fintype I] [Swap I]

theorem braDom_conorm : BraDom (Conorm (I := I)) where
  toTestDom := Conorm.testDom
  fits := by intro _ hx; exact hx.l2
  bar hx := hx.cbar

theorem Lane.dom.braDom (i : Lane) : BraDom (i.dom (I := I)) := by
  cases i
  · exact braDom_full
  · exact braDom_conorm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
