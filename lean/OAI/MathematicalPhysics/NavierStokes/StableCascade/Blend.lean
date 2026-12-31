module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.Analysis.AsymptoticField.DescendJet
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmTrace
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Euclid


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Analysis.AsymptoticField CapsuleExposure RegularStages Set Filter Metric
open scoped Topology FastCol FastVector

/-! ## Blending and Gevrey comparison -/

namespace AmbientField

section

variable [Scale] [p : Params]

/-- A representative works with one price all through a scale of spatial norms. -/
def Blend (f : Fax.X) : Prop :=
  ∃ F, Represents F f ∧ ∃ a : ℝ, ∀ k : ℕ,
    (fun i => (F i).order k) ≼ scalePower (a + p.B 500 * k)

namespace Blend

variable {f g : Fax.X}

theorem zero : Blend 0 :=
  ⟨_, Represents.zero, 0, fun _ => Growth.zero⟩

theorem add (hf : Blend f) (hg : Blend g) : Blend (f + g) := by
  obtain ⟨F, hF, a, ha⟩ := hf
  obtain ⟨G, hG, b, hb⟩ := hg
  refine ⟨_, hF.add hG, max a b, fun k => ?_⟩
  change ((fun i => (F i).order k) + (fun i => (G i).order k)) ≼ _
  refine Growth.add ((ha k).trans ?_) ((hb k).trans ?_)
  all_goals apply growth_scalePower; simp

omit [Scale] p in
private theorem order_smul {m : ℕ} {L : ℝ} (c : ℝ) (f : SmTime m L) (k : ℕ) :
    (c • f).order k = c • f.order k := rfl

theorem smul (a : 𝓡) (hf : Blend f) : Blend (a • f) := by
  obtain ⟨F, hF, b, hb⟩ := hf
  obtain ⟨A, hA⟩ := exists_represents a
  obtain ⟨c, hc⟩ := hA.poly
  refine ⟨_, hA.smul hF, c + b, fun k => ?_⟩
  rw [add_assoc]
  simp only [order_smul]
  exact hc.smul_scalePower (hb k)

theorem neg (hf : Blend f) : Blend (-f) := by simpa using hf.smul (-1)

theorem sub (hf : Blend f) (hg : Blend g) : Blend (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Blend

theorem high_fee (k : ℕ) : (fun i => SolX.fee k (radiusHigh i)) ≼ scalePower (p.B 500 * k) :=
  Basin.high.growth_fee k

namespace High

/-- Cast from Gevrey grade to Fax grade on tapes. -/
def rawEmbed (i : ℕ) : High.raw i →L[ℝ] Fax.raw i :=
  Basin.high.rawSound _ i

theorem grows : rawEmbed ≼ scalePower (p.B 500 * 1000200) :=
  Basin.high.growth_sound _

theorem blend {F} (h : PolyGrowth F) {f} (hf : Represents (fun i => rawEmbed i (F i)) f) :
    Blend f := by
  obtain ⟨a, ha⟩ := h
  refine ⟨_, hf, a, fun k => ?_⟩
  rw [add_comm]
  exact (Basin.high.growth_sound k).mul_bound_scalePower ha
    (holds_of_all fun i => (Basin.high.rawSound k i).le_opNorm (F i))

end High

end

/-!
## The all-order price condition is closed

By interpolation the cost of a `Blend` representative can in fact be bounded
in terms of its image alone. We deduce closedness, so composition with a
regular stage only needs checking `Blend` for the **value**, not the derivative.
-/

private theorem smooth_down {m : ℕ} {L : ℝ} (f : SmTime m L) (k : ℕ) :
    ‖f.order k‖ ≤ interpCost 1 ^ (2 * k) * √(‖f‖ * ‖f.order (2 * k)‖) := by
  refine SmTime.norm_le_iff.mpr fun t => SolX.norm_le_iff.mpr fun x _ => ?_
  have j := SolX.norm_le_iff.mp ((f.order (2 * k)).norm_apply_le t)
  exact (j.subset (subset_univ _)).interp_half one_pos
    (fun _ _ => ((f t).norm_apply_le _).trans (f.norm_apply_le t))

variable [Scale] [p : Params]

/-- We can automatically sharpen the all-order price. -/
theorem Blend.sharp {f : Fax.X} (h : Blend f) {a : ℝ} (hf : ‖f‖ ≤ Real.exp a) :
    ∃ F, Represents F f ∧ ∀ k : ℕ, (fun i => (F i).order k) ≼ scalePower (a + p.B 500 * k) := by
  obtain ⟨F, hF, _, hb⟩ := h
  exact ⟨F, hF, sharpen_growth (fun k _ => smooth_down _ k) (hF.norm_le_exp_iff.mp hf) hb⟩

theorem isClosed_blend : IsClosed {f | Blend f} := by
  apply isClosed_price (fun k _ f => f.order k) (fun k => p.B 500 * k)
  · exact fun _ h _ => Blend.sharp h
  · exact fun _ F h a hg => ⟨F, h, a, hg⟩

omit p in
/-- Lift linear constraints on values to variations. -/
theorem push_closure {A B : VS} {f : A ⇝ B} {L : ℝ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (hf : f.Reg L) (π : B.X →L[𝓡] Y) (P : Y → Prop)
    (hs : ∀ (a : 𝓡) {x y}, P x → P y → P (a • (x - y)))
    (h : ∀ x, f.Ok x → P (π (f.out x))) {x} (hx : f.Ok x) (v : A.X) :
    π (f.push x v) ∈ closure {y | P y} := by
  rw [hf.push hx]
  have hd := π.hasFDerivAt.comp _ (hf.hasFDerivAt hx)
  have ha : Tendsto (fun c : 𝓡 => x + c⁻¹ • v) (Bornology.cobounded _) (𝓝 x) := by
    simpa using ((tendsto_inv₀_cobounded (α := 𝓡)).smul_const v).const_add x
  exact mem_closure_of_tendsto (hd.lim v tendsto_norm_cobounded_atTop)
    ((ha.eventually (hf.isOpen.mem_nhds hx)).mono fun _ hy => hs _ (h _ hy) (h _ hx))

theorem blend_proj_push {A B : VS} {f : A ⇝ B} {L : ℝ} (hf : f.Reg L)
    (π : B.X →L[𝓡] Fax.X)
    (h : ∀ x, f.Ok x → Blend (π (f.out x))) {x} (hx : f.Ok x) (v : A.X) :
    Blend (π (f.push x v)) :=
  isClosed_blend.closure_subset (push_closure hf π Blend
    (fun _ _ _ p q => (p.sub q).smul _) h hx v)

theorem blend_push {A : VS} {f : A ⇝ Fax} {L : ℝ} (hf : f.Reg L)
    (h : ∀ x, f.Ok x → Blend (f.out x)) {x} (hx : f.Ok x) (v : A.X) :
    Blend (f.push x v) :=
  blend_proj_push hf (.id ..) h hx v

end AmbientField

/-!
## Spatial regularity and cost for blended fields

The quotient's payload grade is finite, but provenance through all orders
gives regularity of actual spatial readings and prices on their jets.
-/

variable [Scale] {a r : ℝ}

/-- Euclidean vector version of descent of jet bounds. -/
theorem lift_vjet_on {s : Set AsymptoticVector3} (hs : IsOpen s)
    {F : RepresentativeSequence (R3 → R3)} {f : AsymptoticVector3 → AsymptoticVector3}
    (rep : ∀ ⦃x X⦄, VRep X x → VRep (fun i => F i (X i)) (f x))
    (cost : ∀ ⦃x X⦄, x ∈ s → VRep X x → FundedJet F X r a) :
    RegularOn f s ∧ ∀ x ∈ s, JetBound (closedBall 0 (Real.exp r)) f x (Real.exp a) := by
  let g (x : CEu 3) : CEu 3 := CEu.ofVc (f x.toVc)
  let S : Set (CEu 3) := CEu.toVc ⁻¹' s
  have hg : SMRepOn F g S :=
    ⟨fun _ _ hx h => (cost hx h).tame, fun _ _ _ h => rep h⟩
  have h : RegularOn f s := (CEu.toVc_smooth.comp_univ
    (hg.comp (CEu.ofVc_smooth.mono (subset_univ s)) (fun _ h => h))).regOn
  refine ⟨h, fun x hx => ⟨⟨_, hs, hx, h⟩, ?_⟩⟩
  obtain ⟨X, hX⟩ := exists_represents (CEu.ofVc x)
  simp only [mem_closedBall, dist_zero_right]
  exact ((cost hx hX).jetNorm hg (show IsOpen S from hs) hx hX).bound

namespace AmbientField.Blend

variable [p : Params] {x : Fax.X}

private theorem priced (h : Blend x) (hx : ‖x‖ ≤ Real.exp a) (t) :
    let f := SolX.evalLift (SmTime.trace x t)
    Regular f ∧ ∀ y ∈ univ, JetBound (closedBall 0 (Real.exp (-p.B 500))) f y (Real.exp a) := by
  obtain ⟨X, hX, hj⟩ := h.sharp hx
  obtain ⟨T, hT⟩ := exists_represents t
  refine lift_vjet_on isOpen_univ (F := fun i => X i (T i))
    (fun _ _ => SolX.evalLift_represents (by decide) (SmTime.trace_at hX hT)) ?_
  intro _ Y _ _ k
  -- At each order, charge the radius loss into amplitude.
  simpa using FundedJet.at_order (r := 0) (σ := 1)
    (R := 1) (by simpa using Growth.refl (1 : RepresentativeSequence ℝ)) (hj k).mag (k := k) (z := Y)
    (holds_of_all fun i => ⟨one_pos,
      (((X i).order k (T i)).jetAt _).weaken (((X i).order k).norm_apply_le _)⟩)

theorem reg (h : Blend x) (t) : Regular (SolX.evalLift (SmTime.trace x t)) :=
  (priced (a := ‖x‖) h ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) t).1

theorem jet (h : Blend x) (t y) :
    JetBound (closedBall 0 (Real.exp (-p.B 500))) (SolX.evalLift (SmTime.trace x t)) y ‖x‖ :=
  ⟨(h.reg t).regAt Filter.univ_mem, fun vs hv => dc_le_by_exp (norm_nonneg _) fun _ hx =>
    ((priced h hx t).2 y trivial).bound vs hv⟩

end AmbientField.Blend

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
