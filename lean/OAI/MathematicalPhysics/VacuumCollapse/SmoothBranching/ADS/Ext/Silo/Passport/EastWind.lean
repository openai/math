module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Skein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Wind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Concert

/-!
# The earlier-wave test for short chords

Against a transition packet, ordinary short chords of the following
year at the transition pitch. We pass from the short-chord geometry
to the test by choosing the scaled meridian frame. The only velocity
factor to correct (besides orientation) is the warp stretch; the
needed functions of its renormalization are available by the coupon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc D.G D.G.Head D.Geo DSL
open scoped Matrix

variable [Zoom]

private theorem diagonal_apply (p : K) (v : K4) :
    Matrix.diagonal ![1,p^2,p,p] *ᵥ v = ![v 0, p^2 * v 1, p * v 2, p * v 3] := by
  funext j
  rw [Matrix.mulVec_diagonal]
  fin_cases j
  · exact one_mul _
  all_goals rfl

private theorem scale_entry {s P h : K} (hp : P ≠ 0) (hh : h ≠ 0) (v : K4) :
    (s * P * (h / P))⁻¹ • h • v = s⁻¹ • v := by
  rw [mul_assoc, mul_div_cancel₀ _ hp, mul_inv, mul_smul, inv_smul_smul₀ hh]

theorem wool {ρ : Type} [Finite ρ] [ChartTheory]
    {c : Skein} {w P W σ b}
    (h : c.Funded (ρ := ρ) w P W σ b) (v a) :
    ExactPrice c.fee ((w v).warp.stretch ((w v).warp.bend a)) := by
  have d := ((h.standard.warp.warpVision h.standard.nonneg h.standard.nonneg).rich v).slope_dif a
  have e : (w v).warp = c.wing.warp := by
    obtain ⟨_, _, e⟩ := h.holds v
    rw [e]
    rfl
  have p : ExactPrice (-c.fee) (difZ (w v).warp.slope a (0,1)) := by
    rw [e]
    exact h.spun.fine.slope a
  rw [d] at p
  simpa only [neg_neg, inv_inv] using p.inv

variable [Request] [Design] [Forecast]

private theorem clarity_lt (i : Issue) :
    Roll.clarity i.menu i.y.f ≤ 0.5 * D.Depth.pitch i.y.x := by
  eprice [i.y.pos]

variable [Pen.Press] [Camera] [Flute] [Heads]

theorem incoming_of_windage {i : Issue} (hi : i.Credible)
    {c : Coil} (h : c.b = i.ann) (hd : c.d = i.d)
    (hp : c.pitch = D.Depth.pitch i.y.x)
    {u v} (hu : u ∈ c.b.pocketBand) (hw : Windage c u (c.b.pocketUnit⁻¹ • v)) :
    i.roll.Incoming i.y.f (c.b.pocketChart u) c.k ((Meridian.sign c.rev : K)⁻¹ • v) := by
  obtain ⟨η, pr, wind⟩ := hw.pitch
  dsimp only at wind
  rw [h] at wind hu ⊢
  refine ⟨_, η, hi.receipt.well.frame u hu, pr.mono (hp.symm ▸ clarity_lt i), ?_⟩
  change _ = (i.roll.meridian i.ann u) *ᵥ η
  rw [Roll.meridian, show i.roll.pitch = c.d.pi from hd.symm ▸ hi.receipt.pitch,
      ← Matrix.mulVec_mulVec, diagonal_apply]
  apply smul_right_injective _ (inv_ne_zero hi.regular.pocketUnit_pos.ne')
  dsimp only
  rw [smul_comm, wind, inv_smul_smul₀, mer, Matrix.smul_mul, Matrix.smul_mulVec]
  · dsimp only [Meridian.sign]; split <;> simp

/-- Criteria for an earlier ordinary chord to pass through a transition.
No overlap or depth analysis needed at a common pitch. -/
theorem portrait [D.Geo.Pair] [Wind] [ChartTheory]
    {i : Issue} (hi : i.Credible) {ρ : Type} [Finite ρ]
    {c : Skein} {w P W σ b} (funded : c.Funded (ρ := ρ) w P W σ b)
    (h : c.b = i.ann) (hd : c.d = i.d) (hp : c.pitch = D.Depth.pitch i.y.x)
    {cost : ℝ} (hf : |c.fee| ≤ cost) (hk : |c.k| ≤ 4) (area) :
    Portrait cost area (i.roll.Incoming i.y.f) W (fun v => Tabs.ruling (w v))
      (fun p => Tabs.Cue P (Function.uncurry p)) := by
  have mon_fee := ExactPrice.mon c.fee
  refine .inr ⟨c.k, c.fee, Meridian.sign c.rev * mon c.fee,
    fun v a => (w v).warp.stretch ((w v).warp.bend a) / mon c.fee, hk, hf, ?_, ?_, ?_⟩
  · unfold Meridian.sign
    split
    · rw [neg_one_mul]; exact mon_fee.neg
    · rw [one_mul]; exact mon_fee
  · intro n v a ha _
    have hw := wool funded v a
    refine ⟨by simpa only [sub_self] using hw.div mon_fee, ?_⟩
    have wind : Weathercock c.toCoil (w v) := by
      obtain ⟨t,z,e⟩ := funded.holds v
      rw [e]
      exact Wind.breeze funded.spun.toTuned t z
    have lit : 0 < (w v).chart.light a := DSL.Visible.pos ⟨n,ha⟩
    obtain ⟨u,hu,e⟩ := wind.band lit
    dsimp only [Ruling.speed, Tabs.ruling]
    rw [scale_entry mon_fee.ne_zero hw.ne_zero, ← e]
    exact incoming_of_windage hi h hd hp hu (wind.windage lit hu e)
  · intro ζ hz n
    obtain ⟨p,mem,eq⟩ := funded.coupon _ mon_fee.inv.1 ζ hz 0 n
    exact ⟨Function.curry (p ()), mem, fun v a lit _ => (eq () v a lit).symm⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
