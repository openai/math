module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Coordinates
public import OAI.NumberTheory.BSD.C06.LexCut.Grid

/-! Tail of fitted coordinates gives a grid; detection of cut inequalities. -/

public section
set_option autoImplicit false
open OAI.NumberTheory.RankCircuits.EC (Geo)
open OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

theorem IsGrid.diagW_image_of_upper {J : Scope} (hd : AllDiv J)
    {D : Set (J → ℚ)} (hn : D.Nonempty) (hu : IsUpperSet D) :
    IsGrid J (diagW '' D) where
  nonempty := hn.image _
  valid := by rintro _ ⟨d,_,rfl⟩; exact .diagW hd
  step := by
    rintro _ i ⟨d,h,rfl⟩ hi
    refine ⟨d + Pi.single (⟨i,hi⟩ : J) 2, hu (le_add_of_nonneg_right ?_) h, ?_⟩
    · exact Pi.single_nonneg.mpr (by norm_num)
    rw [diagW_add, diagW_single]
    simp [Axis.w, two_smul]

namespace C07.Coupled

variable [RFClosed] {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable {C : Coupled S E G cv ch κ η Y Z J}
variable {p : (κ → ℚ) → (η → ℚ) → Prop}

theorem IsTail.grid (hp : C.IsTail p) (h : C.Valid) :
    IsGrid J {W | ∃ a c, p a c ∧ C.wt a c = W} := by
  have he : {W | ∃ a c, p a c ∧ C.wt a c = W} = diagW '' h.region p := by
    ext W
    constructor
    · rintro ⟨a,c,ha,rfl⟩
      exact ⟨_, hp.join_mem h ha, h.wt_eq_diagW.symm⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_, _, hd, h.wt_diag d⟩
  rw [he]
  exact .diagW_image_of_upper h.allDiv (hp.region_nonempty h) (hp.region_upper h)

open AG
variable [stage.GradeAPI] [stage.SetupAPI]

theorem Valid.cut_le (h : C.Valid) (hp : C.IsTail p)
    {T : Stage} {F : LexMod (widthChart E J) T} {X U : F.Cut}
    (hle : ∀ a c, p a c → X.eval (C.wt a c) ≤ U.eval (C.wt a c)) : X ≤ U := by
  apply LexMod.Cut.le_of_grid (hp.grid h)
  rintro _ ⟨a,c,hac,rfl⟩
  exact hle a c hac

end C07.Coupled
end OAI.NumberTheory.BSD
