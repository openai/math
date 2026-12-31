module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ClearedAndSmoothPressureDayData
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.MixedJetCalculus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Comparing spatial and spacetime rates

* Inclusions between `hor` and `ball`
* `Venue.OK`: common drums OK
* `Drum.Gives`: instances of no-loss inclusions; use
  `h.restrict (....box)` or `.spatial`
* Thickening into the plain and body estimates
* Bids for horizontal derivatives
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-!
## Comparisons for temporal design directions

`pace`s are nested valuation balls (possibly empty), getting slower
(smaller) as time increases toward the last delivery.
-/

section

variable [p : Params]

lemma one_le_cost (q : ℚ) : 1 ≤ cost q := Real.one_le_exp (p.B_pos q).le

variable [Scale] {t lo lo' x : 𝓡} {med hi med' hi' : ℝ}

lemma pace_subset (a : lo ≤ lo') (b : med⁻¹ ≤ med'⁻¹) (c : hi⁻¹ ≤ hi'⁻¹) :
    pace lo med hi t ⊆ pace lo' med' hi' t := by
  rintro x (h | h | h)
  · exact .inl ⟨h.1.trans a, h.2⟩
  · exact .inr (.inl ⟨h.1, h.2.trans b⟩)
  · exact .inr (.inr ⟨h.1, h.2.trans c⟩)

lemma pace_cost_small {i j : ℚ} (h : x ∈ pace lo (cost i) (cost j) t) : ‖x‖ ≤ 1 := by
  rcases h with l | l | l
  · exact l.2.trans margin_norm_lt.le
  · exact l.2.trans (inv_le_one_of_one_le₀ (one_le_cost _))
  · exact l.2.trans (inv_le_one_of_one_le₀ (one_le_cost _))

variable [HarmonicTransfer.FarApart]

lemma graphPace_subset : graphPace t ⊆ geometryPace t :=
  pace_subset (hand_mono (by norm_num)) (by tfast) (by tfast)

lemma finalPace_subset : finalPace t ⊆ graphPace t :=
  pace_subset le_rfl (by tfast) (by tfast)

end

variable [Scale]

/-! ## Spatial rates -/

section

variable {r s z w : ℝ} {d : Drum} {v : Venue} {b : Board}

theorem hor_ball : hor r ⊆ ball r := fun _ h => h.2

theorem ball_subset (h : r⁻¹ ≤ s⁻¹) : ball r ⊆ ball s :=
  fun _ hr => le_trans hr h

theorem hor_subset (h : r⁻¹ ≤ s⁻¹) : hor r ⊆ hor s :=
  fun _ hr => ⟨hr.1, hr.2.trans h⟩

theorem ball_small {x} (hr : 1 ≤ r) (hx : x ∈ ball r) : ‖x‖ ≤ 1 :=
  le_trans hx (inv_le_one_of_one_le₀ hr)

theorem hor_small {x} (hr : 1 ≤ r) (hx : x ∈ hor r) : ‖x‖ ≤ 1 :=
  ball_small hr (hor_ball hx)

theorem Horizontal.smul {x} (h : Horizontal x) (c : 𝓡) : Horizontal (c • x) :=
  show c * x 2 = 0 from mul_eq_zero_of_right c h

/-- Buy a unit horizontal derivative for price r. -/
theorem hor_scale {x} (hx : Horizontal x) (hx' : ‖x‖ ≤ 1) (hr : 0 < r) :
    ∃ c : 𝓡, ‖c‖ = r⁻¹ ∧ c • x ∈ hor r := by
  obtain ⟨c : 𝓡, hc⟩ := exists_norm_col_eq (inv_pos.mpr hr)
  refine ⟨c, hc, hx.smul _, ?_⟩
  rw [norm_smul, ← hc]
  exact mul_le_of_le_one_right (norm_nonneg _) hx'

variable [p : Params]

omit [Scale] in
theorem one_le_bandwidth : 1 ≤ bandwidth :=
  Real.one_le_exp (mul_nonneg (p.B_pos _).le (by norm_num))

theorem width_small {x} (h : x ∈ width) : ‖x‖ ≤ 1 :=
  hor_small (one_le_cost _) h

theorem thin_width [HarmonicTransfer.FarApart] : thin ⊆ width :=
  hor_subset (by tfast)

/-! ## Comparing drums -/

variable {k m : ℕ}

namespace Venue.OK

theorem span (h : v.OK) : span ⊆ v.b.U := span_wide.trans h.wide

theorem span_space (h : v.OK) {P Q} :
    (Drum.space PressureLaw.span P Q k).OK v.b :=
  ⟨ordConnected_Icc, h.span, fun _ => span_small, fun _ _ _ he => he.elim⟩

theorem plain (h : v.OK) (k : ℕ) : (plain k).OK v.b :=
  h.span_space

theorem design (h : v.OK) {lo i j} :
    (design r (pace lo (cost i) (cost j))).OK v.b :=
  ⟨ordConnected_Icc, h.wide, fun _ => wide_small, fun _ _ _ => pace_cost_small⟩

theorem pose (h : v.OK) {lo i j} :
    (v.pose r z (pace lo (cost i) (cost j))).OK v.b :=
  ⟨ordConnected_Icc, h.wide, fun _ => wide_small, fun _ _ _ => pace_cost_small⟩

end Venue.OK

variable {t u : 𝓡 → Set 𝓡}

theorem hor_pose {x} : hor r ⊆ (v.pose r z t).thin x :=
  fun _ h => Or.inl h

namespace Drum.Gives

theorem body_plain (h : m ≤ k) : (body k).Gives (plain m) :=
  ⟨Subset.rfl, fun _ => Subset.rfl, fun _ => empty_subset _, Or.inl ⟨Subset.rfl, h⟩⟩

theorem to_body [HarmonicTransfer.FarApart]
    (hs : PressureLaw.span ⊆ d.span) (hw : ∀ x, width ⊆ d.thin x) :
    d.Gives (body k) :=
  ⟨hs, fun _ => empty_subset _, fun x => thin_width.trans (hw x), Or.inr (Or.inr hw)⟩

theorem design_body [HarmonicTransfer.FarApart] (hr : (cost 549)⁻¹ ≤ r⁻¹) :
    (design r t).Gives (body k) :=
  to_body span_wide fun _ => (hor_subset hr).trans hor_ball

theorem design_plain {r t} (hr : (cost 549)⁻¹ ≤ r⁻¹) :
    (PressureLaw.design r t).Gives (plain k) :=
  ⟨span_wide, fun _ => empty_subset _, fun _ => empty_subset _,
    .inr (.inr (fun _ => hor_ball.trans (ball_subset hr)))⟩

theorem sunny_plain [HarmonicTransfer.FarApart] : sunny.Gives (plain k) :=
  design_plain (by tfast)

theorem design_pose (hs : s⁻¹ ≤ r⁻¹) (hw : w⁻¹ ≤ r⁻¹) (htu : ∀ i, u i ⊆ t i) :
    (design r t).Gives (v.pose s w u) := by
  refine ⟨Subset.rfl, htu, fun _ => ?_, Or.inr (Or.inl rfl)⟩
  rintro d (h | h)
  · exact ball_subset hs (hor_ball h)
  · exact ball_subset hw h.2

theorem pose (hs : s⁻¹ ≤ r⁻¹) (hw : w⁻¹ ≤ z⁻¹) (htu : ∀ i, u i ⊆ t i) :
    (v.pose r z t).Gives (v.pose s w u) := by
  refine ⟨Subset.rfl, htu, fun _ => ?_, Or.inr (Or.inl rfl)⟩
  rintro d (h | h)
  · exact Or.inl (hor_subset hs h)
  · exact Or.inr ⟨h.1, ball_subset hw h.2⟩

theorem design (hs : s⁻¹ ≤ r⁻¹) (htu : ∀ i, u i ⊆ t i) :
    (design r t).Gives (design s u) :=
  ⟨Subset.rfl, htu, fun _ => ball_subset hs, Or.inr (Or.inl rfl)⟩

end Drum.Gives

theorem Venue.OK.jetThick (h : v.OK) {P} (hp : P ⊆ width) :
    JetThick v.b.Ω P := by
  intro x hx d hd t ht
  refine h.thick _ hx _ ⟨(hp hd).1.smul _, ?_⟩
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.le).trans (hp hd).2

/-! ## Upgrade at a cost per thick derivative -/

namespace Tab

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [ModelVectorSpace E E₀]
variable {A : ℝ}

/-- Spatial version; can also be used with `Box.jet` by specifying d. -/
theorem spatial_body {Ω} {g : AsymptoticVector3 → E}
    (h : Tab (d.spatial Ω) g A) (k : ℕ) (hr : 1 ≤ r)
    (hr' : bandwidth⁻¹ ≤ r⁻¹) (hw : ∀ x, hor r ⊆ d.thin x) :
    Tab ((body k).spatial Ω) g (r ^ k * A) := by
  refine h.thicken hr Subset.rfl Subset.rfl
    (fun x => (hor_subset hr').trans (hw x)) ?_
  intro w hw' x
  obtain ⟨c, hc, m⟩ := hor_scale hw'.1 (width_small hw') (zero_lt_one.trans_le hr)
  exact ⟨c, hc, hw x m⟩

variable {f : FieldOn E}

/-- E.g. from a pose Tab out to bandwidth (use span_wide and hor_pose). -/
theorem to_body (h : Tab (d.box b) f A) (hb : b.OK) (hs : span ⊆ d.span)
    (k : ℕ) (hr : 1 ≤ r) (hr' : bandwidth⁻¹ ≤ r⁻¹) (hw : ∀ x, hor r ⊆ d.thin x) :
    Tab ((body k).box b) f (r ^ k * A) :=
  of_slice hb h.reg (mul_nonneg (pow_nonneg (zero_le_one.trans hr) _) h.nonneg)
    (fun _ _ => rfl) fun _ ht hu => (h.slice hu (hs ht)).spatial_body k hr hr' hw

variable [HarmonicTransfer.FarApart] {B : ℝ}

/-- Plain to body at no cost if already carrying some bound on
the thin-direction jets. Spatial version. -/
theorem interp_spatial {g : AsymptoticVector3 → E}
    (h : Tab ((plain k).spatial v.b.Ω) g A) (hv : v.OK)
    (h' : Tab ((body m).spatial v.b.Ω) g B) :
    Tab ((body k).spatial v.b.Ω) g A := by
  have rough := h'.spatial_body k one_le_bandwidth le_rfl (fun _ => Subset.rfl)
  have ho := hv.board.openΩ.isOpen
  refine ⟨h.reg, h.nonneg, fun x hx _ => ⟨fun ds l hd => ?_⟩⟩
  exact (h.reg.cds_univ ho ds).interp ho Subset.rfl (hv.jetThick thin_width).step
    (fun _ hy => (rough.pass _ hy trivial).jets _ l hd)
    (fun _ hy => ((h.pass _ hy trivial).jets _ l hd).norm) x hx

theorem interp_body (h : Tab ((plain k).box v.b) f A) (hv : v.OK)
    (h' : Tab ((body m).box v.b) f B) : Tab ((body k).box v.b) f A :=
  of_slice hv.board h.reg h.nonneg (fun _ _ => rfl) fun _ ht hu =>
    (h.slice hu ht).interp_spatial hv (h'.slice hu ht)

end Tab

end

/-! ## Pricing derivatives -/

theorem Fee.ball {b : Box AsymptoticVector3} {i : Fin 3} {R : ℝ} (hr : 0 < R)
    (h : ∀ x ∈ b.U, x ∈ b.test → ball R ⊆ b.thin x) :
    Fee b b.grade (asymptoticUnitVec i) R := by
  obtain ⟨c : 𝓡, hc⟩ := exists_norm_col_eq (inv_pos.mpr hr)
  refine ⟨hr, le_rfl, fun x hx ht => ⟨c, hc, Or.inl (h _ hx ht ?_)⟩⟩
  show ‖c • asymptoticUnitVec i‖ ≤ _
  rw [norm_smul, norm_asymptoticUnitVec, mul_one, hc]

namespace Drum

/-- Price to spend one horizontal derivative. -/
structure Bid (d : Drum) (k : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  level : k ≤ d.grade
  cover : ∀ x, hor R ⊆ d.thin x ∨ (k < d.grade ∧ hor R ⊆ d.thick)

namespace Bid

variable {d : Drum} {i : Fin 3}
variable {k : ℕ} {R : ℝ}

theorem box (e : d.Bid k R) {b} (hi : i ≠ 2) :
    Fee (d.box b) k (0, asymptoticUnitVec i) R := by
  have h : Horizontal (asymptoticUnitVec i) := by simp [Horizontal, asymptoticUnitVec, hi.symm]
  obtain ⟨c, hc, m⟩ := hor_scale h (norm_asymptoticUnitVec _).le e.pos
  refine ⟨e.pos, e.level, fun p _ _ => ⟨c, hc, ?_⟩⟩
  rcases e.cover p.2 with h | ⟨l, h⟩
  · exact Or.inl (Or.inl ⟨smul_zero _, h m⟩)
  · exact Or.inr ⟨l, smul_zero _, h m⟩

theorem thin (hR : 0 < R) (h : ∀ x, hor R ⊆ d.thin x) : d.Bid d.grade R :=
  ⟨hR, le_rfl, fun x => Or.inl (h x)⟩

theorem thick (hk : k < d.grade) (hR : 0 < R) (h : hor R ⊆ d.thick) : d.Bid k R :=
  ⟨hR, hk.le, fun _ => Or.inr ⟨hk, h⟩⟩

variable [Params]

theorem plain : (plain (k + 1)).Bid k (cost 549) :=
  thick (Nat.lt_succ_self k) (Real.exp_pos _) Subset.rfl

end Bid
end Drum

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
