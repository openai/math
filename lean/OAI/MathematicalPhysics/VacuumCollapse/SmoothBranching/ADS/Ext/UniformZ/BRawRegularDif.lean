module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Derivatives at uniform width

One more tool for uniform regularity. Besides holomorphy we require
liftability, and for derivatives at arbitrary points at once this
can be obtained using rendering (`LiftsOn.difZ_local`); no global
price bound is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Set

variable [ArcTheory] [TransferTheory] [FilterTheory] [Zoom]
variable {A R B S : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {f : A → B} {w : ℝ}

theorem difZ_joint (hf : UniformZ w f) :
    UniformZ w (fun z : A × A => difZ f z.1 z.2) := by
  constructor
  · have h := hf.lifts.difZ_local (fun a _ => ⟨subset_univ _, hf.hol a⟩)
    rwa [univ_prod_univ] at h
  · rintro ⟨x,v⟩
    rw [disc_prod]
    exact ((hf.hol x).hol_difZ (.disc ..)).mono (prod_mono_right (subset_univ _))

theorem difZ_dir (hf : UniformZ w f) (v : A) :
    UniformZ w (fun x => difZ f x v) :=
  hf.difZ_joint.fix_snd v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ
