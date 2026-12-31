module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.WinModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.WinStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Horn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.LaunchModelScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideEmbed

/-! Input and output of the model-AF upgrade. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model

set_option autoImplicit false

/-! ## Input: scaled data estimates -/

section

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

lemma zoom_plane (m) (B) {R} (h : 0 < R) :
    (Plane.data m B).zoom R = baseline m B R := by
  funext x
  have eq : tx 0 (R • x) = R • tx 0 x := by
    ext i; cases i using Fin.cases <;> simp
  unfold Data.zoom Data.h Data.k baseline Plane.data
  dsimp [Data.euclidean]
  rw [eq, rad_smul, abs_of_pos h, Plane.L_smul B h]
  erw [Plane.pd_L_smul B h]
  rw [show 2 * m / (R * rad x) = R⁻¹ * (2 * m / rad x) by ring]
  apply Prod.ext
  · dsimp; module
  · dsimp
    rw [zero_add, sub_zero, smul_smul (2⁻¹ : ℝ), smul_smul, smul_smul]
    congr 1
    field_simp

lemma estimate {x : V 3} (hx : x ≠ 0) {w : ℕ} {v : ℝ → ℝ}
    {k j : ℕ} (hk : k + 4 ≤ j)
    {d b e : Data} (M : ℝ) (tail : ∀ x, M ≤ rad x → d x = b x + e x)
    (ch : ContDiff ℝ j e.h) (ck : ContDiff ℝ (↑(j - 1 : ℕ) : ℕ∞ω) e.k)
    (wh : WideNorm.wtSq j w e.h < ⊤)
    (wk : WideNorm.wtSq (j - 1) (w + 2) e.k < ⊤)
    (hv : ∀ R, 0 < R → √R ^ w = v R)
    {a : ℝ → Data} (ha : ∀ R, 0 < R → b.zoom R = a R) :
    Tracks k atTop v a d.zoom x := by
  have th := WideNorm.tends_zoom_single (k := k) (by omega) ch wh hx
  have tk := WideNorm.tends_zoom_single (k := k) (by omega) ck wk hx
  have ht : Tendsto (fun z : ℝ × V 3 => z.1 * rad z.2) (atTop ×ˢ 𝓝 x) atTop :=
    tendsto_fst.atTop_mul_pos (rad_pos_iff.mpr hx) ((continuous_rad.tendsto x).comp tendsto_snd)
  refine (th.prodMk tk).congr ?_ .rfl
  filter_upwards [ht.eventually (eventually_ge_atTop M),
    tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with ⟨R, y⟩ h hy
  change M ≤ R * rad y at h
  change 0 < R at hy
  rw [pow_add, Real.sq_sqrt hy.le, mul_smul, hv _ hy, ← ha _ hy]
  unfold Data.zoom Data.h Data.k
  rw [tail _ (by rw [rad_smul, abs_of_pos hy]; exact h)]
  simp

public theorem makeTune : Tune where
  ready := by
    rintro d j hj hw ⟨m, B, tt, e, M, ch, ck, wh, wk, tail⟩
    refine ⟨⟨j, d, m, B, hj, tt, hw.toSmoothVac, ?_, ?_⟩, rfl, rfl⟩
    · intro x hx
      have hd : ContDiff ℝ (↑(j + 500 : ℕ) : ℕ∞ω) (d - Data.euclidean) :=
        (hw.contDiff _).sub contDiff_const
      have h := hw.finite
      rw [show (j : ℕ∞ω) + 200 = ↑(j + 200 : ℕ) by norm_cast]
      refine estimate hx (w := 1) (by omega) 0 (b := Data.euclidean)
        (fun _ _ => (add_sub_cancel ..).symm) hd.fst
        (hd.snd.of_le (Nat.cast_le.mpr (by omega)))
        (le_self_add.trans_lt h) (le_add_self.trans_lt h)
        (fun _ _ => pow_one _) ?_
      intro R _
      funext; simp [Data.zoom, Data.h, Data.k, Data.euclidean]
    · intro x hx
      exact estimate (k := 980) hx (by omega) M tail ch ck wh wk
        (fun R h => by rw [pow_succ, Real.sq_sqrt h.le]; rfl) (fun _ => zoom_plane _ _)

end

/-! ## Output: stronger regularity on model AF members -/

section

open World Filter Glue

attribute [local instance] makeWorlds
variable [Run] [Chambers] [Rear] [Deck] [Mids] [Labels] [Fars] [Trims] [Layouts] [LayoutsOK]
  [TrimsOK] [LaunchMode] [Far.FrameAPI]

public theorem makeWinModel [Chord] [WinStrong] : WinModel where
  success := by
    cases mode : LaunchMode.strong
    · filter_upwards [TrimsOK.cuts, LayoutsOK.ok, Chord.success mode] with n cut hw he model
      exact hw.canopy.ready.strong hw.completed ((he model).mono cut.low.le)
    · exact (WinStrong.success mode).mono fun _ h _ => h

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Middle.Model.makeTune SmoothBranching.Middle.Model.makeWinModel

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model
