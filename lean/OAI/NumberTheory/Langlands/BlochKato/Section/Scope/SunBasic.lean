module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI

/-!
# Elementary bounds for observed interaction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W] {R : Scope L W}

namespace SunFacts

variable (s : R.SunFacts)
include s

theorem abs_J_lip (x y p q) :
    |(R.J x p - R.J y p) - (R.J x q - R.J y q)| ≤ dist x y * dist p q := by
  rw [abs_le, neg_le, neg_sub]
  exact ⟨by rw [dist_comm p]; exact s.J_lip .., s.J_lip ..⟩

theorem abs_J_left (x y p) :
    |R.J x p - R.J y p| ≤ dist x y * dist p 0 := by
  simpa [s.J_zero_right] using s.abs_J_lip x y p 0

theorem abs_J_right (x p q) :
    |R.J x p - R.J x q| ≤ dist x 0 * dist p q := by
  simpa [s.J_zero_left] using s.abs_J_lip x 0 p q

theorem abs_J (x p) : |R.J x p| ≤ dist x 0 * dist p 0 := by
  simpa [s.J_zero_right] using s.abs_J_right x p 0

theorem lip_J_left (p) : LipschitzWith (nndist p 0) (fun x => R.J x p) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, mul_comm]; exact s.abs_J_left ..

theorem lip_J_right (x) : LipschitzWith (nndist x 0) (R.J x) :=
  LipschitzWith.of_dist_le_mul fun p q => by rw [Real.dist_eq]; exact s.abs_J_right ..

theorem lip_sun : LipschitzWith 1 R.sun :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using s.sun_dist x y

open _root_.Filter Topology

theorem tendsto_J {α : Type*} {l : Filter α} {x p}
    {f : α → Score2 L} {g : α → R.Room}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 p)) :
    Tendsto (fun i => R.J (f i) (g i)) l (𝓝 (R.J x p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun i => dist (f i) x * dist (g i) 0 + dist x 0 * dist (g i) p)
      l (𝓝 (dist x x * dist p 0 + dist x 0 * dist p p)) :=
    ((hf.dist tendsto_const_nhds).mul (hg.dist tendsto_const_nhds)).add
      (tendsto_const_nhds.mul (hg.dist tendsto_const_nhds))
  rw [dist_self, zero_mul, zero_add, dist_self, mul_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  refine (dist_triangle _ (R.J x (g i)) _).trans ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact add_le_add (s.abs_J_left ..) (s.abs_J_right ..)

theorem continuous_J : Continuous (fun z : Score2 L × R.Room => R.J z.1 z.2) :=
  continuous_iff_continuousAt.mpr fun _ =>
    s.tendsto_J continuousAt_fst continuousAt_snd

end SunFacts

namespace ViewFacts

variable {w : PosReal} (v : R.ViewFacts w)
include v

theorem lipschitz : LipschitzWith 1 (R.view w) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using v.lip x y

theorem color_bot : R.color w ⊥ = ⊥ := by
  simpa [v.zero, Score.zero_def, not_le.mpr (zero_lt_one' ℝ)] using (v.ge 0 1).symm

theorem color_top : R.color w ⊤ = ⊤ := by
  simpa [v.zero, Score.zero_def] using (v.ge 0 0).symm

theorem ind (x) : R.view w (.ind x) = .ind (R.color w x) := by
  ext t : 2
  rw [v.ge]
  simp only [Score2.toScore_ind, Score.ge_ind]
  split_ifs
  · exact v.color_top
  · rfl
  · exact v.color_bot

end ViewFacts

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
