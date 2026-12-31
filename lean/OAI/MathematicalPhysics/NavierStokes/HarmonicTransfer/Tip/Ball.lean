module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Zoom
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Basic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BoxCoordinateEstimates


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Metric
open scoped Topology FastCol

namespace Weak

variable [Scale] {Y : Type} {F : ℕ → Type} [Model Y F]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y F]

abbrev I := closedBall (0 : 𝓡) 1

theorem op : IsOpen I := IsUltrametricDist.isOpen_closedBall _ one_ne_zero

theorem test_mass : ∃ ψ, Test 2 ψ 1 ∧ intervalIntegral 0 1 ψ = 1 := by
  let d : 𝓡 := 1 / 4
  have hd : 0 < d := by unfold d; norm_num
  have hl : ∀ᶠ t in 𝓝 0, cramp d d t = 0 :=
    (ge_mem_nhds hd).mono fun _ => cramp.left hd
  have hr : ∀ᶠ t in 𝓝 1, cramp d d t = 1 :=
    (le_mem_nhds (show d + d < 1 by unfold d; norm_num)).mono fun _ => cramp.right hd
  have hf : Short 3 I (cramp d d) 1 :=
    Short.of_cjet op ((cramp.reg d d).mono (subset_univ _)) zero_le_one fun _ _ =>
      (cramp.jetNorm (show 1 ≤ ‖d‖ by simp [d])).mono_set fun _ => mem_closedBall_zero_iff.mp
  refine ⟨_, test_deriv hf hl hr, ?_⟩
  rw [intervalIntegral_dirDerivWithin (cramp.reg d d),
    hr.self_of_nhds, hl.self_of_nhds, sub_zero, one_smul]

variable {x n v y : AsymptoticVector3} {r A B : ℝ}

theorem near (hv : ‖v‖ ≤ r) {t} (ht : t ∈ I) :
    ‖y + t • v - x‖ ≤ r ↔ ‖y - x‖ ≤ r := by
  have h : ‖y + t • v - y‖ ≤ r := by
    rw [add_sub_cancel_left]
    exact um_smul_left (mem_closedBall_zero_iff.mp ht) hv
  exact ⟨um_trans (um_symm h), um_trans h⟩

/-- Pay a line-test bound times support volume, by translation averaging. -/
theorem line_avg {f : AsymptoticVector3 → Y} (hf : Spaceable f) (hr : 0 < r)
    (hs : ∀ z, f z ≠ 0 → ‖z - x‖ ≤ r)
    (hv : ‖v‖ ≤ r)
    (h : ∀ ψ, Test 2 ψ 1 → ∀ y, ‖y - x‖ ≤ r →
      ‖intervalIntegral 0 1 (fun t => ψ t • f (y + t • v))‖ ≤ B) :
    ‖spaceIntegral f‖ ≤ B * r ^ 3 := by
  obtain ⟨ψ, hp, hm⟩ := test_mass
  let g y t := ψ t • f (y + t • v)
  have hn : NearlyInternalOn (fun p : AsymptoticVector3 × 𝓡 => g p.1 p.2) (univ ×ˢ uIcc 0 1) :=
    (hp.reg.ni.comp NearlyInternalOn.id.snd (fun _ h => interval_sub h.2)).smul
      (hf.ni.after (NearlyInternalOn.id.fst.add
        (NearlyInternalOn.id.snd.smul (NearlyInternalOn.const v))))
  have zero {y} (hy : ¬ ‖y - x‖ ≤ r) (t) (ht : t ∈ uIcc 0 1) : g y t = 0 := by
    by_contra hg
    exact hy ((near hv (interval_sub ht)).mp (hs _ (right_ne_zero_of_smul hg)))
  have zero' y hy : intervalIntegral 0 1 (g y) = 0 :=
    (intervalIntegral_congr (zero hy)).trans (by simp)
  have u : UniformSupportOn (fun p : 𝓡 × AsymptoticVector3 => g p.2 p.1) (uIcc 0 1) := by
    refine ⟨max r ‖x‖, fun t ht y hy => zero (fun h => hy.not_ge ?_) t ht⟩
    rw [← sub_add_cancel y x]
    exact um_add' h le_rfl
  have e t : spaceIntegral (fun y => g y t) = ψ t • spaceIntegral f := by
    simp only [g, add_comm _ (t • v)]
    rw [spaceIntegral_smul (hf.translate _), spaceIntegral_translate hf]
  have e' : spaceIntegral (fun y => intervalIntegral 0 1 (g y)) = spaceIntegral f := by
    rw [spaceIntegral_intervalIntegral hn u]
    simp only [e]
    rw [intervalIntegral_smul_const (hp.reg.ni.mono interval_sub), hm, one_smul]
  rw [← e']
  refine norm_spaceIntegral_le_ball hn.intervalIntegral_const x hr.le
    (fun y hy => by_contradiction fun h => hy (zero' y h)) (fun y => ?_)
  by_cases hy : ‖y - x‖ ≤ r
  · exact h ψ hp y hy
  rw [zero' y hy, norm_zero]
  exact (norm_nonneg _).trans (h ψ hp x (by simpa using hr.le))

theorem segment_short {g : AsymptoticVector3 → 𝓡} (hg : Regular g)
    (hj : ∀ z, ‖z - x‖ ≤ r → JetBound {w | ‖w‖ ≤ r} g z B)
    (hy : ‖y - x‖ ≤ r) (hv : ‖v‖ ≤ r) :
    Short 2 I (fun t => g (y + t • v)) B := by
  refine Short.of_cjet op (hg.after ((RegularOn.const _).add (RegularOn.id.smul (RegularOn.const v))))
    (hj y hy).nonneg ?_
  intro t ht
  exact (hj _ ((near hv ht).mpr hy)).comp_affine y (.toSpanSingleton 𝓡 v)
    (fun _ hw => um_smul_left (mem_closedBall_zero_iff.mp hw) hv)

theorem segment (hx : Spot x) {i : Fin 3} (hi : ‖len x i‖ = shortLen x)
    (hn : n i = 1) (hr : 0 < r) (hs : r < shortLen x) :
    ∃ v : AsymptoticVector3, ‖v‖ ≤ r ∧ ∀ y, ‖y - x‖ ≤ r →
      Curve n (fun t => coord x (y + t • v)) (r / shortLen x) := by
  have h₀ := div_pos hr hx.short_pos
  obtain ⟨c, hc⟩ := exists_norm_col_eq h₀
  let w := c • asymptoticUnitVec i
  have hv : ‖S x w‖ ≤ r := by
    rw [show w = c • asymptoticUnitVec i from rfl, map_smul,
      S_asymptoticUnitVec, norm_smul, norm_smul, hi,
      norm_asymptoticUnitVec, mul_one, hc, div_mul_cancel₀ _ hx.short_pos.ne']
  refine ⟨_, hv, fun y hy => ?_⟩
  have maps : MapsTo (fun t => coord x (y + t • S x w)) I (ball 0 1) := by
    intro t ht
    exact mem_ball_zero_iff.mpr
      (hx.mem_cell_of_dist_lt (((near hv ht).mpr hy).trans_lt hs))
  have e : (fun t : 𝓡 => coord x (y + t • S x w)) = fun t => coord x y + t • w := by
    funext t
    simp [coord, add_sub_right_comm, hx.Sinv_S]
  rw [e] at maps ⊢
  have d : dirDerivWithin univ (1 : 𝓡) (fun t => coord x y + t • w) = fun _ => w := by
    funext t
    rw [dirDerivWithin_one, derivWithin_univ, (dc_affine _ _ t).deriv]
  refine ⟨h₀, (div_lt_one hx.short_pos).mpr hs, maps,
    (RegularOn.const _).add (RegularOn.id.smul (RegularOn.const _)), ?_, ?_⟩
  · rw [d]
    exact (Short.const op w).mono (by rw [show w = c • asymptoticUnitVec i from rfl,
      norm_smul, norm_asymptoticUnitVec, mul_one, hc])
  · intro t _
    rw [d]
    simp [w, dotProduct_smul, dotProduct_asymptoticUnitVec, hn, hc]

/-- From Weak in an anisotropic cell, with one short axis transverse. -/
public theorem ballTestBound_smul [Params] {s : Shape} {f : AsymptoticVector3 → Y}
    (hw : Weak ((s.patch x).n 0) (fun v => f (pos x v)) A)
    (hs : s.Good) (hx : s.mark x) (hc : ¬ s.cap x)
    (hf : NearlyInternal f) {g : AsymptoticVector3 → 𝓡} (hg : Regular g)
    (hr : 0 < r) (hl : r < shortLen x)
    (hj : ∀ y, ‖y - x‖ ≤ r → JetBound {v | ‖v‖ ≤ r} g y B) :
    BallTestBound x r (fun y => g y • f y) (B * A * (shortLen x / r) ^ 2) := by
  intro φ hp
  obtain ⟨v, hv, seg⟩ := segment (n := (s.patch x).n 0) (hs.box hx) (hs.pivot hx hc)
    ((hs.slope hx hc).normed (by simp)) hr hl
  refine line_avg ((BallTest.spaceable hp).smul_right (hg.ni.smul hf)) hr
    (fun y hy => hp.small (left_ne_zero_of_smul hy)) hv ?_
  intro ψ hψ y hy
  have h₁ := segment_short hp.reg (fun z _ => hp.jetNorm z) hy hv
  have h₂ := segment_short hg hj hy hv
  have h := hw.test (seg y hy) ((hψ.mul h₁).mul h₂)
  simpa only [mul_smul, (hs.box hx).pos_coord, one_mul, div_eq_mul_inv, ← inv_pow,
    mul_inv_rev, inv_inv] using h

end Weak

variable [Scale] [Params] [FarApart]

variable {s : Shape} {d : Data} {φ : AsymptoticVector3 → AsymptoticVector3}
  {y : AsymptoticVector3} {t r : ℝ}

/-- Centered at a marked point y. The RT cutoff has good jets at scale
a bit below r. Test down at t, near the minimum of this scale and the
short length. Expense versus original weak bound is the larger of
one and (short length/r)², times a small power (absorbed). -/
theorem centered (hs : s.Good) (hy : s.mark y)
    (hd : Data.Total s d)
    (hφ : Regular φ) (hj : ∀ z, JetBound (closedBall 0 (r * de (-1e-5))) φ z 1)
    (hr : 0 < r) (ht : min (shortLen y) (r * de (-1e-5)) / de 0.001 < t)
    (ht' : t < min (shortLen y) (r * de (-1e-5))) :
    BallTestBound y t (fun z => (φ z ⬝ᵥ O2.spin z) * d.b z)
      (max 1 (shortLen y / r) ^ 2 * de (-1.79)) := by
  have hb := hs.box hy
  have ht₀ : 0 < t := by trop [ht, hb.short_pos, hr]
  obtain ⟨hts, htr⟩ := lt_min_iff.mp ht'
  have reg : Regular (fun z => φ z ⬝ᵥ O2.spin z) := hφ.dot (RegularOn.id.clm _)
  have jet z (hz : ‖z - y‖ ≤ t) :
      JetBound {v | ‖v‖ ≤ t} (fun z => φ z ⬝ᵥ O2.spin z) z ‖L y‖ := by
    have hz' := hb.mem_cell_of_dist_lt (hz.trans_lt hts)
    have sp : JetBound {v | ‖v‖ ≤ t} (fun z => 0 + O2.spin z) z ‖L y‖ := by
      refine jet_affine _ _ ?_ (fun v hv => ?_)
      · rw [zero_add, O2.norm_spin, ← norm_L, hb.norm_L_eq hz']
      · rw [O2.norm_spin]
        exact (norm_hor_le v).trans (le_trans hv (hts.le.trans (min_le_left ..)))
    simp only [zero_add] at sp
    exact (((hj z).mono_set (fun _ hv =>
      mem_closedBall_zero_iff.mpr (le_trans hv htr.le))).dot sp).mono (one_mul _).le
  by_cases hc : s.cap y
  · apply BallTestBound.of_le ((reg.mul hd.reg.fst).ni) ht₀
    intro z hz
    rw [norm_mul]
    have hz' := hb.mem_cell_of_dist_lt (hz.trans_lt hts)
    have ha : ‖d.b z‖ ≤ _ := (norm_fst_le _).trans (hd.co z (hs.mark_cell hy hz')).le
    apply (mul_le_mul (jet z hz).norm ha (norm_nonneg _) (norm_nonneg _)).trans
    trop [(hs.cap_len hy hc).2]
  apply ((hd.weak y hy hc).ballTestBound_smul hs hy hc hd.reg.fst.ni reg ht₀ hts jet).mono ht₀
  trop [hr, hb.short_pos, ht, hb.horiz_le]

/-- Handoff at tip exit to the weak norm for the return tube. -/
public theorem tipWeakToRT (hs : s.Good) (hd : Data.Total s d)
    {T : BufferedCylinder.Tube}
    (hl : ∀ x, s.mark x → x ∈ T.space → ‖L x‖ = T.radius x) :
    BufferedCylinder.Weak T (BufferedCylinder.dn (-1.79)) (fun x => d.b x • O2.spin x) := by
  intro x hx r hr _ φ hφ hp hj
  let f := fun z => (φ z ⬝ᵥ O2.spin z) * d.b z
  have e z : φ z ⬝ᵥ d.b z • O2.spin z = f z := by
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
  simp only [e]
  rw [BufferedCylinder.weakCost, mul_assoc, mul_comm (r ^ 3),
    show r ^ 3 = ∏ _ : Fin 3, r by simp]
  have bound y (hy : f y ≠ 0) : ‖y - x‖ ≤ r := by
    rw [← dist_eq_norm]
    apply hp
    intro hz
    exact hy (by simp [f, hz])
  refine norm_spaceIntegral_le_zoom ((hφ.dot (RegularOn.id.clm O2.spin)).mul hd.reg.fst).ni x _
    (fun _ => hr) (fun y hy i => (norm_le_pi_norm _ i).trans (bound y hy))
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (lt_min (Real.exp_pos (Ex.fold * -120)) (mul_pos hr (Real.exp_pos (Ex.fold * -1e-5))))
    (show 1 < de 0.001 by trop []) (fun y hy => ?_)
  have my := hd.support y (fun e => (right_ne_zero_of_mul hy) (congrArg Prod.fst e))
  have byr := bound y hy
  have hb := hs.box my
  refine ⟨min (shortLen y) (r * de (-1e-5)), min_le_min (hs.short_ge my) le_rfl,
    (fun _ => min_le_of_right_le (by trop [hr])), fun t ht ht' => ?_⟩
  apply (centered hs my hd hφ hj hr ht ht').mono (by trop [ht, hb.short_pos, hr])
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_of_le_left zero_le_one)
    (max_le (le_max_left ..) ?_) _) (Real.exp_pos _).le
  rcases le_or_gt (shortLen y) r with h | h
  · exact le_max_of_le_left ((div_le_one hr).mpr h)
  rw [norm_sub_rev] at byr
  have mem := hb.mem_cell_of_dist_lt (byr.trans_lt h)
  refine le_max_of_le_right (div_le_div_of_nonneg_right (le_max_of_le_left ?_) hr.le)
  rw [← hl x (hs.mark_cell my mem) hx, hb.norm_L_eq mem]
  exact min_le_left ..

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
