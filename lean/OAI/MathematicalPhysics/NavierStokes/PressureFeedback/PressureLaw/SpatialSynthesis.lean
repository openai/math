module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Recipes
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ExactReproductionAndSeparation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scatter.Console.Extract
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scatter.CubicBroadcasts
import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.Offset


open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open AsymptoticField.SpatialIntegral PotentialTheory.BiotSavart
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PressureLaw
open AsymptoticField Set Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

set_option autoImplicit false

section
variable [Scale]

namespace Scatter.Mass

open MovingDomain.Plummer

/-! ## A smoothly capped Newton kernel

Lift the quadratic form off zero by adding the square of a tiny bump.
We will use both the capped formula and its reciprocal. -/

structure Cap (r : ℝ) where
  radius : 0 < r
  q : AsymptoticVector3 → 𝓡
  reg : Regular q
  pos x : 0 < q x
  norm x : ‖q x‖ = max ‖x‖ r ^ 2
  remote {x} : r < ‖x‖ → q x = x ⬝ᵥ x
  jet x : JetBound {v | ‖v‖ ≤ r} q x (max ‖x‖ r ^ 2)

lemma makeCap {r : ℝ} (hr : 0 < r) : Nonempty (Cap r) := by
  obtain ⟨a, ha⟩ := exists_norm_col_eq hr
  obtain ⟨b, hb, bj, supp, one⟩ := exists_ballCut (0 : AsymptoticVector3) hr
  have jet (x) : JetBound {v | ‖v‖ ≤ r} (fun y => a * b y) x r := by
    simpa only [ha, mul_one] using (JetBound.const a).mul (bj x)
  refine ⟨hr, fun x => x ⬝ᵥ x + (a * b x) ^ 2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (RegularOn.id.dot .id).add (((RegularOn.const a).mul hb).pow 2)
  · intro x
    apply quad_pos
    rcases eq_or_ne x 0 with rfl | h
    · rw [one 0 (Metric.mem_ball_self hr), mul_one]
      exact .inr (norm_pos_iff.mp (ha.symm ▸ hr))
    · exact .inl h
  · intro x
    rw [quad_norm]
    rcases le_or_gt r ‖x‖ with h | h
    · rw [max_eq_left ((jet x).norm.trans h), max_eq_left h]
    · rw [one x (mem_ball_zero_iff.mpr h), mul_one, ha]
  · intro x hx
    have : b x = 0 := by
      by_contra hn
      exact hx.not_ge (mem_closedBall_zero_iff.mp (supp hn))
    simp [this]
  · intro x
    have j : JetBound {v | ‖v‖ ≤ r} id x (max ‖x‖ r) :=
      JetBound.id (le_max_left ..) (fun _ h => le_max_of_le_right h)
    simpa only [sq, max_self] using! (j.dot j).add (((jet x).mono (le_max_right ‖x‖ _)).pow 2)

namespace Cap

variable {r : ℝ} (c : Cap r)

/-- Price cancelling the kernel. -/
def toll (x : AsymptoticVector3) := coeff⁻¹ * csqrt (c.q x)

lemma norm_toll x : ‖c.toll x‖ = max ‖x‖ r := by
  rw [toll, norm_mul, norm_inv, norm_coeff, inv_one, one_mul,
    norm_csqrt (c.pos x).le, c.norm, Real.sqrt_sq (by positivity)]

lemma regular_toll : Regular c.toll :=
  (RegularOn.const _).mul (RegularOn.csqrt c.reg (fun x _ => c.pos x))

lemma toll_ne x : c.toll x ≠ 0 :=
  norm_pos_iff.mp ((c.norm_toll x).symm ▸ lt_max_of_lt_right c.radius)

lemma toll_swap {x y} (h : r < ‖x - y‖) : c.toll (y - x) = c.toll (x - y) := by
  unfold toll
  rw [c.remote h, ← neg_sub x y, c.remote (by rwa [norm_neg]), neg_dotProduct,
    dotProduct_neg, neg_neg]

lemma jet_toll x : JetBound {v | ‖v‖ ≤ r} c.toll x (max ‖x‖ r) := by
  rw [← c.norm_toll, toll, norm_mul]
  exact (JetBound.const _).mul ((c.jet x).csqrt (c.pos x) (c.norm x).ge)

def K (x : AsymptoticVector3) := (c.toll x)⁻¹

lemma regular_K : Regular c.K :=
  RegularOn.inv c.regular_toll (fun x _ => c.toll_ne x)

lemma jet_K x : JetBound {v | ‖v‖ ≤ r} c.K x r⁻¹ :=
  ((c.jet_toll x).inv (c.toll_ne x) (c.norm_toll x).ge).mono
    (inv_anti₀ c.radius (le_max_right ..))

lemma kernel [NearlyInternal.ColKernelTheory] {f : AsymptoticVector3 → 𝓡} (hf : Regular f)
    (hs : BoundedSupport f)
    (x) (h : ∀ y, f y ≠ 0 → r < ‖x - y‖) :
    NearlyInternal.cNewton f x = spaceIntegral (fun y => c.K (x - y) * f y) := by
  have hx : x ∉ tsupport f := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [Metric.ball_mem_nhds x c.radius] with y hy
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
    exact not_ne_iff.mp fun n => hy.not_ge (h y n).le
  rw [NearlyInternal.cNewton, NearlyInternal.newtonianPotential_isCKernel.conv_off
    (by norm_num) (RegularOn.ni hf) hs hx]
  refine congrArg _ (funext fun y => ?_)
  by_cases hn : f y = 0
  · rw [hn, smul_zero, mul_zero]
  have d := h y hn
  rw [cKernel_value (norm_pos_iff.mp (c.radius.trans d)), K, toll, c.remote d,
    mul_inv coeff⁻¹, inv_inv]
  rfl

end Cap

/-- The incoming leg is harmonic around the spare center; it tests
the reproducing bump with uniform radius (no amplitude bound needed). -/
lemma newt_jet [NearlyInternal.ColKernelTheory]
    {r : ℝ} (hr : 0 < r) {a : AsymptoticVector3} {f : AsymptoticVector3 → 𝓡} (hf : Regular f)
    (hb : BoundedSupport f) (hz : ∀ x ∈ Metric.ball a r, f x = 0) :
    ∃ A, ∀ x ∈ Metric.ball a r, JetBound {v | ‖v‖ ≤ r} (NearlyInternal.cNewton f) x A := by
  have reg := NearlyInternal.cNewton_op.reg hf hb
  obtain ⟨S, hS, hs⟩ := exists_kSet_superset (B := Metric.ball a r) Metric.isBounded_ball
  obtain ⟨p, -, hp⟩ := hS.exists_max_norm ⟨a, hs (Metric.mem_ball_self hr)⟩
    ((RegularOn.ni reg).mono (subset_univ _))
  refine ⟨‖NearlyInternal.cNewton f p‖, fun x hx => ?_⟩
  rw [um_box_eq]
  refine NearlyInternal.cjet_harmonic hr (RegularOn.mono reg (subset_univ _)) ?_ ?_
  · rw [← IsUltrametricDist.ball_eq_of_mem hx, NearlyInternal.clap_cNewton hf hb]
    intro y hy
    rw [Pi.neg_apply, hz y hy, neg_zero]
  · rw [← IsUltrametricDist.ball_eq_of_mem hx]
    exact fun y hy => hp y (hs hy)

variable {s : Shot} {Ω : Set AsymptoticVector3}

/-- Transfer a separated-support property to physical space. -/
lemma on_push (hs : s.OK Ω) (ho : OpenRep Ω)
    {f : AsymptoticVector3 → 𝓡} {r : ℝ} {a : AsymptoticVector3}
    (h : ∀ y ∈ Ω, f y ≠ 0 → r < ‖a - s.Y y‖)
    (z) (hz : s.push Ω f z ≠ 0) : r < ‖a - z‖ := by
  by_cases h' : z ∈ s.Y '' Ω
  · obtain ⟨y, hy, rfl⟩ := h'
    rw [hs.push_apply ho f hy] at hz
    exact h y hy hz
  exact (hz (Shot.OK.push_off _ h')).elim

lemma Cap.off [NearlyInternal.ColKernelTheory] {r : ℝ} (c : Cap r)
    (hs : s.OK Ω) (ho : OpenRep Ω) {f : AsymptoticVector3 → 𝓡} (hf : Source Ω f)
    (x) (h : ∀ y ∈ Ω, f y ≠ 0 → r < ‖s.Y x - s.Y y‖) :
    s.pot Ω f x = s.vol Ω (fun y => c.K (s.Y x - s.Y y) * f y) := by
  have src : Source Ω (fun y => c.K (s.Y x - s.Y y) * f y) :=
    hf.smul_left (RegularOn.after c.regular_K ((RegularOn.const _).sub hs.regY))
  rw [Shot.pot, c.kernel (hs.regular_push ho hf) (hs.bounded_push ho hf) _ (on_push hs ho h),
    ← hs.spaceIntegral_push ho src]
  refine congrArg _ (funext fun z => ?_)
  by_cases hz : z ∈ s.Y '' Ω
  · obtain ⟨y, hy, rfl⟩ := hz
    rw [hs.push_apply ho _ hy, hs.push_apply ho _ hy]
  rw [Shot.OK.push_off _ hz, Shot.OK.push_off _ hz, mul_zero]

/-! ## Radii

Physical separation at `548` leaves room for the cap at `549`,
a label test ball at `550` and a reproducing bump at `551`.
-/

variable [Params]

abbrev G := cost 545
abbrev R := (cost 549)⁻¹
abbrev W := (cost 550)⁻¹
abbrev B := (cost 551)⁻¹

def payment (c : Cap R) (s : Shot) (y x : AsymptoticVector3) :=
  c.toll (s.Y x - s.Y y)

def weight (b : AsymptoticVector3 → 𝓡) (s : Shot) (z : AsymptoticVector3) :=
  b z * (s.density z)⁻¹

variable [HarmonicTransfer.FarApart]

lemma at_cap {f : AsymptoticVector3 → AsymptoticVector3} {x} (hf : JetBound (ball G) f x G) :
    PositiveOrderJetBound {v | ‖v‖ ≤ W} f x {v | ‖v‖ ≤ R} :=
  hf.map.narrow (by tfast) (by tfast) (by tfast)

lemma near (hs : s.OK Ω) (ho : OpenRep Ω)
    (hj : ∀ x ∈ Ω, JetBound (ball G) s.Y x G)
    {y z} (room : ∀ z, ‖z - y‖ < W → z ∈ Ω)
    (hz : ‖z - y‖ < W) : s.Y z ∈ Metric.ball (s.Y y) R := by
  have seg (t : 𝓡) (ht : t ∈ Icc 0 1) : y + t • (z - y) ∈ Ω :=
    room _ (mem_ball_iff_norm.mp (step_ball hz (col_unit_le ht)))
  have pos : 0 < G⁻¹ := inv_pos.mpr (Real.exp_pos _)
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt (hs.regY.lip_of_cjet ho.isOpen seg pos (A := G)
    (fun x hx => (hj x hx).mono_set (fun _ => mem_closedBall_zero_iff.mp)))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz.le
    (div_nonneg (Real.exp_pos _).le pos.le)) (by tfast)

section Single

variable [NearlyInternal.ColKernelTheory]
variable (hs : s.OK Ω) (ho : OpenRep Ω)
variable (hj : ∀ x ∈ Ω, JetBound (ball G) s.Y x G)
variable {y : AsymptoticVector3} (room : ∀ z, ‖z - y‖ < W → z ∈ Ω)
variable (c : Cap R)
include hs ho hj room

/-- Return from the spare center, testing an arbitrary incoming signal. -/
lemma outward {b : AsymptoticVector3 → 𝓡} (hb : Repro y B b)
    (hw : Source Ω (weight b s)) {g : AsymptoticVector3 → 𝓡}
    (hg : RegularOn g Ω) {A : ℝ}
    (gj : ∀ z, ‖z - y‖ < W → JetBound {v | ‖v‖ ≤ W} g z A)
    {x} (far : R < ‖s.Y x - s.Y y‖) :
    payment c s y x * s.pot Ω (weight b s * g) x = g y := by
  have src : Source Ω (weight b s * g) := hw.smul_right hg
  have bw : B < W := by tfast
  have carrier z (hz : b z ≠ 0) := (hb.support z hz).trans_lt bw
  have sep z (_ : z ∈ Ω) (hz : (weight b s * g) z ≠ 0) :
      R < ‖s.Y x - s.Y z‖ := by
    rw [Pi.mul_apply, weight, mul_assoc] at hz
    have close := near hs ho hj room (carrier z (left_ne_zero_of_mul hz))
    rwa [← not_le, ← mem_closedBall_iff_norm, ← IsUltrametricDist.closedBall_eq_of_mem
      (Metric.ball_subset_closedBall close), mem_closedBall_iff_norm, not_le]
  let test z := c.K (s.Y x - s.Y z) * g z
  have reg : RegularOn test Ω :=
    (RegularOn.after c.regular_K ((RegularOn.const _).sub hs.regY)).mul hg
  have jet z (hz : ‖z - y‖ < W) : JetBound {v | ‖v‖ ≤ W} test z (R⁻¹ * A) := by
    have endpoint := (at_cap (hj z (room z hz))).toOffset c.radius.le
    exact ((c.jet_K _).comp_offset (endpoint.const_sub _)).mul (gj z hz)
  have eq : s.pot Ω (weight b s * g) x = test y := by
    rw [c.off hs ho src x sep, Shot.vol, ← hb.reproduce test bw
      (reg.mono (fun z => room z)) jet]
    refine congrArg spaceIntegral (funext fun z => ?_)
    by_cases hz : z ∈ Ω
    · have ne : s.density z ≠ 0 := (hs.spot z hz).det.ne'
      rw [indicator_of_mem hz, smul_eq_mul, Pi.mul_apply, weight]
      rw [mul_comm (b z), mul_assoc, mul_left_comm (c.K _),
        mul_inv_cancel_left₀ ne, mul_left_comm (c.K _)]
    have : b z = 0 := not_ne_iff.mp (fun h => hz (room z (carrier z h)))
    rw [indicator_of_notMem hz, this, zero_mul]
  rw [eq, payment]
  exact mul_inv_cancel_left₀ (c.toll_ne _) _

lemma identity {b : AsymptoticVector3 → 𝓡} (hb : Repro y B b) (hw : Source Ω (weight b s))
    {f : AsymptoticVector3 → 𝓡} (hf : Source Ω f)
    (sep : ∀ z ∈ Ω, f z ≠ 0 → R < ‖s.Y z - s.Y y‖)
    {x} (far : R < ‖s.Y x - s.Y y‖) :
    payment c s y x * s.pot Ω (weight b s * s.pot Ω (payment c s y * f)) x =
      s.vol Ω f := by
  have src : Source Ω (payment c s y * f) :=
    hf.smul_left (RegularOn.after (g := c.toll) c.regular_toll (hs.regY.sub (.const _)))
  have h z (hz : z ∈ Ω) (hn : (payment c s y * f) z ≠ 0) :
      R < ‖s.Y y - s.Y z‖ := by
    rw [norm_sub_rev]
    exact sep z hz (right_ne_zero_of_mul hn)
  have hr := hs.regular_push ho src
  have hbnd := hs.bounded_push ho src
  have reg : RegularOn (s.pot Ω (payment c s y * f)) Ω :=
    RegularOn.after (f := s.Y) (NearlyInternal.cNewton_op.reg hr hbnd) hs.regY
  have zero z (hz : z ∈ Metric.ball (s.Y y) R) :
      s.push Ω (payment c s y * f) z = 0 := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz
    exact not_ne_iff.mp fun n => hz.not_ge (on_push hs ho h z n).le
  obtain ⟨A, jet⟩ := newt_jet c.radius hr hbnd zero
  refine (outward hs ho hj room c hb hw reg (A := A) (fun z hz =>
    (jet _ (near hs ho hj room hz)).comp (at_cap (hj z (room z hz)))) far).trans ?_
  rw [c.off hs ho src y h]
  apply Shot.vol_congr
  intro z hz
  simp only [Pi.mul_apply]
  by_cases hn : f z = 0
  · rw [hn, mul_zero, mul_zero]
  rw [payment, Cap.K, c.toll_swap (sep z hz hn),
    inv_mul_cancel_left₀ (c.toll_ne _)]

end Single

end Scatter.Mass
end

/-! ## To the spare and back -/

namespace Scatter.Console
variable [Scale]
variable [Params] [Console]

/-- Input and output zone strictly smaller than the pad, keeping
a spare center away from it. -/
structure Zone (D : Set AsymptoticVector3) : Prop where
  sub : D ⊆ pad
  spare : ∃ y, (∀ z, ‖z - y‖ ≤ (cost 548)⁻¹ → z ∈ pad) ∧
    ∀ i, ∀ x ∈ D, (cost 548)⁻¹ ≤ ‖Y i x - Y i y‖

section
open Mass
variable [HarmonicTransfer.FarApart]

lemma weight_buy {y : AsymptoticVector3} {b} (hb : Repro y B b) :
    Buy 1 (fun i => weight b (frame i)) := by
  have tab : Tab box b (B⁻¹ ^ 3) :=
    Tab.of_jet (RegularOn.mono hb.reg (subset_univ _)) (hb.jet y).nonneg
      (fun x _ => (hb.jet x).mono_set (ball_subset (by tfast)))
  exact ((Bill.const tab).mul (restrict (freeze day.rate.inverse))).mono (by tfast)

lemma payment_buy (c : Cap R) {y} (h : y ∈ Ω) :
    Buy 1 (fun i => payment c (frame i) y) := by
  have hy := freeze day.rate.Y
  have diff := (hy.sub (.varies (hy.store.varies h) (fun i =>
    (hy.tab i).jet_norm h))).mono (max_self _).le
  refine ⟨(Store.const c.regular_toll).comp diff.store (fun _ _ _ => trivial), ?_⟩
  intro i
  refine Tab.of_jet (RegularOn.after (g := c.toll) c.regular_toll (diff.tab i).reg)
    (by tfast) (fun x hx => ?_)
  have j := (diff.tab i).jet_cjet hx
  have jet := (c.jet_toll _).comp (at_cap j)
  exact (jet.mono (max_le (j.norm.trans (by tfast)) (by tfast))).mono_set
    (ball_subset (by tfast))

/-- Total physical mass, by a composition of two Newton legs via a
spare center. Same formula at every slot. -/
theorem mass [NearlyInternal.ColKernelTheory] {D : Set AsymptoticVector3} (z : Zone D) :
    ∃ u p : Panel 𝓡, Buy 1 u ∧ Buy 1 p ∧ (∀ i, Inside Ω pad (u i)) ∧
      ∀ i f, RegularOn f Ω → Inside Ω D f → ∀ x ∈ D,
        p i x * (frame i).pot Ω (u i * (frame i).pot Ω (p i * f)) x =
          (frame i).vol Ω f := by
  obtain ⟨y, hr, he⟩ := z.spare
  obtain ⟨c⟩ := makeCap (r := R) (by tfast)
  obtain ⟨_, h⟩ := Reproduction.exists_centered (r := B) (by tfast)
  obtain ⟨b, hb⟩ : ∃ b, Repro y B b := ⟨_, h y⟩
  have room x (hx : ‖x - y‖ < W) := hr x (hx.le.trans (by tfast))
  have sub := small.trans housed
  have sy := room y (by rw [sub_self, norm_zero]; tfast)
  have supp i : Inside Ω pad (weight b (frame i)) := fun x _ hn =>
    room x ((hb.support x (left_ne_zero_of_mul hn)).trans_lt (by tfast))
  refine ⟨_, _, weight_buy hb, payment_buy c (sub sy), supp, ?_⟩
  intro i f hf hi x hx
  have sep x (hx : x ∈ D) := lt_of_lt_of_le (by tfast : R < _) (he i x hx)
  exact Mass.identity (frame_ok i) op (fun _ => ((freeze day.rate.Y).tab i).jet_cjet)
    (fun x hx => sub (room x hx)) c hb
    (source ((weight_buy hb).reg i) ((supp i).mono small))
    (source hf (hi.mono (z.sub.trans small)))
    (fun _ hy hn => sep _ (hi _ hy hn)) (sep x hx)

end

theorem pot_congr (i) {f g} (h : EqOn f g Ω) :
    (frame i).pot Ω f = (frame i).pot Ω g := by
  unfold Shot.pot
  rw [(frame_ok i).push_congr op h]

section
variable [Projection] [NearlyInternal.ColKernelTheory]
  [HarmonicTransfer.FarApart] [Broadcasts] {D : Set AsymptoticVector3}

/-- Obtain a family of first legs implementing a masked potential.
Combine with Mass to factor volume through a second potential. -/
theorem first (z : Zone D) :
    ∃ n : ℕ, ∃ w : Fin n → Path, ∃ u r : Panel 𝓡,
      (∀ j, Route 65 2 hub (w j)) ∧ Buy 1 u ∧ Buy 1 r ∧ (∀ i, Inside Ω pad (u i)) ∧
      ∀ i f, RegularOn f Ω → Inside Ω D f → ∀ x ∈ D,
        (frame i).vol Ω f =
        r i x * (frame i).pot Ω (u i * ∑ j, run (w j) i f) x := by
  obtain ⟨u, r, hu, b, supp, eq⟩ := mass z
  obtain ⟨n, t, g, pot⟩ := pot_recipe
  choose w h a using fun j => (g j).pre b
  refine ⟨n, w, u, r, h, hu, b, supp, fun i f hf hi x hx => ?_⟩
  refine (eq i f hf hi x hx).symm.trans (congrArg (r i x * ·) (congrFun (pot_congr i ?_) x))
  intro y hy
  simp only [Pi.mul_apply]
  by_cases hm : y ∈ pad
  · have s : Inside Ω pad (r i * f) := (hi.mono z.sub).smul (r i)
    rw [Finset.sum_apply]
    simp only [a]
    exact congrArg (u i y * ·) (pot ⟨i, _, (b.reg i).mul hf, s, y, hm⟩)
  · rw [(supp i).zero_at hy hm, zero_mul, zero_mul]

/-- Use any tagged delivery of the potential as the second leg. The
destinations (and tags) are inherited by the tandem paths. -/
theorem tandem (z : Zone D) {n : ℕ}
    {E : Type} [AddCommMonoid E] [Module 𝓡 E] (e : E) (label : Fin n → E)
    (w : Fin n → Path) (q : Fin n → Terminal)
    (h : ∀ j, Route 64 2 (q j) (w j))
    (deliver : ∀ p : Probe, p.pot p.pt • e = ∑ j, run (w j) p.i p.f p.x • label j) :
    ∃ m : ℕ, ∃ pick : Fin m → Fin n, ∃ s : Fin m → Path,
      (∀ j, Route 66 4 (q (pick j)) (s j)) ∧
      ∀ i f, RegularOn f Ω → Inside Ω D f → ∀ x ∈ D,
        (frame i).vol Ω f • e = ∑ j, run (s j) i f x • label (pick j) := by
  obtain ⟨k, t, u, r, g, hu, hr, supp, eq⟩ := first z
  choose a ha ea using fun j => (h j).pre hu
  choose b hb eb using fun j => (ha j).post hr
  obtain ⟨m, ⟨l⟩⟩ := Finite.exists_equiv_fin (Fin n × Fin k)
  refine ⟨m, fun j => (l.symm j).1, fun j => t (l.symm j).2 ++ b (l.symm j).1,
    fun _ => ((g _).up (by decide)).app (hb _), fun i f hf hi x hx => ?_⟩
  dsimp only
  rw [← Equiv.sum_comp l, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, run_append]
  -- Apply second recipe to (masked) total of first legs.
  let T := ∑ j, run (t j) i f
  have reg j := ((g j).act i).reg hf
  have sum : RegularOn T Ω :=
    (RegularOn.sum fun j _ => reg j).congr fun _ _ => Finset.sum_apply ..
  have valid : Inside Ω pad (u i * T) := fun _ hy hn => supp i _ hy (left_ne_zero_of_mul hn)
  have mid : (frame i).pot Ω (u i * T) x • e =
      ∑ j, run (w j) i (u i * T) x • label j :=
    deliver ⟨i, _, (hu.reg i).mul sum, valid, x, z.sub hx⟩
  rw [eq i f hf hi x hx, mul_smul, mid, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← ea, ← Finset.sum_smul]
  congr 1
  -- Distribute over first legs by linearity.
  have v := ((hb j).act i).sum reg (housed (small (z.sub hx)))
  rw [eb, Pi.mul_apply, Finset.sum_apply] at v
  exact v

end

section
variable [HarmonicTransfer.FarApart] {D : Set AsymptoticVector3}

theorem Route.priced {d m q w} (h : Route d m q w)
    (le : d ≤ 226) (len : m ≤ 4) : Priced v q w := by
  refine ⟨h.1.mono (fun _ t => ⟨?_, t.inside⟩), h.2.1, h.2.2.trans len⟩
  exact (t.bill.restrict (.jet .rfl (ball_subset (by tfast)))).mono
    ((coin_pow le).trans (by tfast))

theorem inward {T : Op Slot} (z : Zone D)
    (h : Reach 226 (fun p => T p.i p.f p.x)) :
    Inward v D frame T := by
  obtain ⟨n, w, g, e⟩ := h
  exact ⟨n, w, fun j => (g j).priced le_rfl (by decide),
    fun i f r m x hx => e ⟨i, f, r, m.mono z.sub, x, z.sub hx⟩⟩

variable [Projection] [NearlyInternal.ColKernelTheory] [Broadcasts]

theorem recipes (z : Zone D) : Recipes v D frame where
  vol_in := by
    obtain ⟨n, w, h, e⟩ := pot_recipe
    have g (p : Probe) : p.pot p.pt • (1 : 𝓡) = ∑ j, run (w j) p.i p.f p.x • (1 : 𝓡) := by
      simp only [smul_eq_mul, mul_one, e]
    obtain ⟨m, _, s, b, a⟩ := tandem z 1 (fun _ => (1 : 𝓡)) w (fun _ => hub) h g
    simp only [smul_eq_mul, mul_one] at a
    exact ⟨m, s, fun j => (b j).priced (by decide) le_rfl, a⟩
  vol_out k := by
    obtain ⟨n, w, d, h, e⟩ := Broadcasts.fan .potential k 5 le_rfl (by decide)
    have r j : Route 64 2 ⟨d j, 5⟩ (w j) :=
      ⟨((h j).up (by decide)).1, (h j).2.1, (h j).2.2.trans (by decide)⟩
    obtain ⟨m, u, s, b, a⟩ := tandem z (asymptoticUnitVec k) (fun j => tag (d j)) w _ r
      (fun p => e p _ (fits p.mem))
    exact ⟨m, s, d ∘ u, fun j => (b j).priced (by decide) le_rfl, a⟩
  newt_in j := inward z ((newt_recipe j).up (by decide))
  newt_out j k := by
    obtain ⟨n, w, d, h, e⟩ := Broadcasts.fan (.gradient j) k 5 le_rfl le_rfl
    exact ⟨n, w, d, fun l => (h l).priced (by decide) (by decide),
      fun i f r m x hx => e ⟨i, f, r, m.mono z.sub, x, z.sub hx⟩ x (fits (z.sub hx))⟩
  newt_d_in j k hk := inward z (diff_recipe j k hk)

end
end Scatter.Console

/-! ## Pricing the broadcasts -/

namespace Scatter.Console
section
variable [Scale] [Params] [Console]

theorem val_mask (p : Probe) (b : Tone) (y) :
    b.value p.s Ω (broad.val * p.f) y = b.value p.s Ω p.f y := by
  have h : EqOn (broad.val * p.f) p.f Ω := by
    intro x hx
    rw [Pi.mul_apply]
    by_cases g : x ∈ pad
    · rw [broad.one x (fits g), one_mul]
    · rw [p.valid.zero_at hx g, mul_zero]
  have g := p.ok.push_congr op h
  cases b <;> simp only [Tone.value, Shot.pot, Shot.newt, g]

def blanket (ig : Ink × Ink) : Family Slot :=
  fun i => mask (frame i) broad.val ig

end

theorem blanket_ready (ig : Ink × Ink) :
    ∀ᶠ _p : Params in separated, ∀ [Scale] [Console] [HarmonicTransfer.FarApart],
      rate 2 (blanket ig) := by
  filter_upwards [ig.1.buy, ig.2.buy] with p ha hb
  intro _ _ _
  refine ⟨(buy_cushion broad).scale ((Bill.prod ha hb).mono (max_self _).le),
    fun i => .of_zero fun x hx hn => ?_⟩
  rw [blanket, mask, broad.inside.zero_at hx hn, zero_smul]

theorem fan_ready [Projection] [NearlyInternal.ColKernelTheory] (b : Tone) (k : Fin 3) :
    ∀ᶠ _p : Params in separated, ∀ [Scale] [Console] [HarmonicTransfer.FarApart],
      Fan b k := by
  obtain ⟨n, a, h⟩ := broadcast b k
  filter_upwards [
    eventually_all.mpr fun i => blanket_ready (a i).pre,
    eventually_all.mpr fun i => blanket_ready (a i).post] with t h₁ h₂
  intro _ _ _ l lo hi
  let e (i) : Edge (Family Slot) := {
    src := hub
    dst := ⟨(a i).dest, l⟩
    degree := b.order
    axis := fun j => AsymptoticField.fixed ((a i).axis j)
    pre := blanket (a i).pre
    post := blanket (a i).post }
  refine ⟨n, fun i => [e i], fun i => (a i).dest, fun i => ?_, fun p y hy => ?_⟩
  · have deg : b.order ≤ 4 := by cases b <;> simp [Tone.order]
    have ok : (e i).OK (rate 2) :=
      ⟨show 4 ∈ Icc 2 6 from ⟨by decide, by decide⟩,
        show l ∈ Icc 2 6 from ⟨by omega, by omega⟩,
        deg, show l + 2 ≤ 4 + b.order by omega,
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => norm_fixed_le _), h₁ i, h₂ i⟩
    exact ⟨⟨rfl, ok, rfl⟩, le_rfl, le_rfl⟩
  · have g := source broad.tab.reg broad.inside
    have z := h p.ok op g g p.reg (housed (inside hy))
    rw [broad.one _ hy, one_mul, val_mask] at z
    exact z

theorem broadcasts [Projection] [NearlyInternal.ColKernelTheory] :
    ∀ᶠ _p : Params in separated, ∀ [Scale] [Console] [HarmonicTransfer.FarApart],
      Broadcasts := by
  filter_upwards [
    eventually_all.mpr (fan_ready .potential),
    eventually_all.mpr fun j => eventually_all.mpr (fan_ready (.gradient j))
  ] with t hp hg
  intro _ _ _
  exact ⟨fun | .potential, k => hp k | .gradient j, k => hg j k⟩

end Scatter.Console

/-! ## Spatial synthesis wiring -/

open Scatter

section
variable [Scale] [Params] [HarmonicTransfer.FarApart]

theorem cushion {v : Venue} {D L} (h : Nib v D L) :
    Nonempty (Cushion v D L) := by
  obtain ⟨u, b, i, e⟩ := h
  exact ⟨u, (b.restrict (.jet .rfl (ball_subset (by tfast)))).mono (by tfast), i, e⟩

end

public theorem scatterTheory [Projection] [NearlyInternal.ColKernelTheory] :
    WStep (HarmonicTransfer.FarApart) (: ScatterTheory) := by
  filter_upwards [Console.broadcasts] with _ ready
  intro _ _
  constructor
  intro v g h I ix t ht hw D hm
  obtain ⟨S, L, d, s, l, ns, nl, spare⟩ := hm
  obtain ⟨u⟩ := cushion ns
  obtain ⟨w⟩ := cushion nl
  have room : closure L ⊆ v.Q := closure_minimal l h.venue.law.isClosed
  have one y (hy : y ∈ closure L) : w.val y = 1 := by
    have mem := (h.venue.cover.trans h.venue.workspace) (room hy)
    have c := (w.tab.reg.regAt (h.venue.board.openΩ.isOpen.mem_nhds mem)).diff.continuousAt
    have maps : MapsTo w.val L {1} := fun _ hx => w.one _ hx
    exact isClosed_singleton.closure_subset (c.continuousWithinAt.mem_closure hy maps)
  let c : Console := {
    v := v
    geo := g
    day := h
    Slot := I
    time := t
    varies := ht
    wide_time := hw
    pad := S
    field := closure L
    closed := isClosed_closure
    fits := s.trans subset_closure
    inside := room
    soft := ⟨u.val, u.tab, u.inside.mono subset_closure, u.one⟩
    broad := ⟨w.val, w.tab, w.inside, one⟩ }
  have : Console.Broadcasts := ready
  exact Console.recipes (D := D) ⟨d, spare⟩

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
