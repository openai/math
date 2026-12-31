module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.StripRealize
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Pier

/-!
# Cubes at a far pole
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}
variable {i : Bool} {p : B.Bad}
local notation "R" => F.farScope i p

/-- A rigid pure-axis window of extent T through a bad prime, in
its integral position. -/
abbrev Cube (i : Bool) (p : B.Bad) (T : ℝ) (M : F.Model) :=
  Glass i (T • B.far i p) M

namespace Cube

variable {T : ℝ} {M N : F.Model}

theorem pure_far (S : ℝ) : B.D.deg (S • B.far i p) (!i) = 0 := by simp

theorem extend (h : Cube i p T M) {S} (ge : T ≤ S) : Cube i p S M :=
  h.mono (smul_le_smul_of_nonneg_right ge (B.far_nonneg _ _)) (pure_far S)


theorem width_nonneg (h : Cube i p T M) : 0 ≤ T := by
  have k : 0 ≤ B.D.deg (T • B.far i p) i := B.D.deg_nonneg h.nonneg i
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at k
  exact nonneg_of_mul_nonneg_left k (B.deg_far_pos i p)

variable [F.Sound] [BasicAPI]

theorem near (h : Cube i p T M) : Near (B.far i p) F.free M := by
  refine ⟨⟨T,width_nonneg h,?_⟩,LeOff.of_le h.upper⟩
  rw [le_twist_iff]
  unfold free
  rw [F.basic.twist_line, add_zero]
  exact h.lower

theorem sees (h : Cube i p T M) : (R).Sees M := near h

variable [AxisAPI]

omit [BasicAPI] in
theorem chi_slide (h : Cube i p T M) (a : ℝ) : (twist (a • B.far i p) M).chi = 0 := by
  let d : B.D.pr := ⟨_, B.D.pr.smul_mem a (B.far_mem_pr i p)⟩
  change (twist (d:B.D) M).chi = 0
  rw [F.ax.chi_twist_pr, h.eq, zero_add]
  have k : B.D.deg d (!i) = 0 := pure_far a
  have j := h.toWall.transverse
  cases i <;> simp only [Bool.not_false, Bool.not_true] at * <;> simp [quad, polar, k, j]

theorem far_slide (h : Cube i p T M) (A : F.Affine) (a : ℝ) :
    (twist (a • B.far i p) M).Far i p := by
  have n := (near h).trans (Near.step (B.far_nonneg i p) a M)
  refine ⟨n, ?_, chi_slide h a⟩
  rw [B.far_eq] at n
  apply A.axis A.free _ _ n
  · rw [Model.FiniteChi]
    simpa only [← B.far_eq, chi_slide h] using (by simp : (0:EReal) ≠ ⊥)
  · exact (B.prime _).nonneg (Mask.const.nonneg zero_le_one)

variable [OrdinaryAPI] [Scope.RoomAPI]

theorem rank (h : Cube i p T M) :
    rk ((R).pt M) = M.charges i / B.D.deg (B.far i p) i := by
  have k := (F.valid_axisScope (B.far_nonneg i p) F.free
    (B.deg_far_pos _ _)).fm.rk_pt (sees h)
  simpa [axisScope, axisHeight, F.ax.charges_free] using k

end Cube
end Descent
end OAI.NumberTheory.Langlands.BlochKato
