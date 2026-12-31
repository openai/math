module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Staff.Primed.DeterminantPricingAndQuietInverse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Panel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Moves
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Lens
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Propel
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Raw upgrade II: frame prices

We have full-section prices in flat labels. The actual frame
variables on wall labels also need prices. On the *venue* (a
core of the working region) we can reason almost locally, in
flat coordinates via the chart `c.e`. The bright part is where
we have full input prices even for the frame derivative; it
covers both active zones. We also keep an overlapping side
region (passive).

This completes pricing the geometry for the rough engine:

* active axes (`Active`): inverse-frame and vorticity data;
* the full gradient-enhanced prices on shuttered frames;
* probe savings on the frame difference between views.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Staff.Primed

open Set Filter
open scoped FastNormed FastVector FastPacket ContDiff Topology
open Cargo (cabins)

variable {p : CostBounds} {c : Camera p} {f : Staff}

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Paying in the core -/

section

variable {U U' : Set R3} {u u' : ℝ → R3 → E} {v : ℝ → R3 → F}
  {A B : ℝ} {k : ℕ}

def venue (c : Camera p) := interior (c.C 200)

/-- Local price in flat coordinates: restriction from a global field in
the soft ball (in wall coordinates), on a region in the flat chart. -/
structure Price (c : Camera p) (k : ℕ) (U : Set R3) (u : ℝ → R3 → E) (A : ℝ) : Prop where
  ok : c.Ok
  order_ok : k ≤ 400
  patch : ∃ g, Ball c k 0 g A ∧ ∀ t, EqOn (u t) (g t ∘ c.e) U

namespace Price

lemma weaken (h : Price c k U u A) (e : A ≤ B) : Price c k U u B := by
  obtain ⟨g, hg, hx⟩ := h.patch
  exact ⟨h.ok, h.order_ok, g, hg.weaken e, hx⟩

lemma restrict (h : Price c k U u A) (e : U' ⊆ U) : Price c k U' u A := by
  obtain ⟨g, hg, hx⟩ := h.patch
  exact ⟨h.ok, h.order_ok, g, hg, fun t => (hx t).mono e⟩

lemma congr (h : Price c k U u A) (e : ∀ t, EqOn (u' t) (u t) U) : Price c k U u' A := by
  obtain ⟨g, hg, hx⟩ := h.patch
  exact ⟨h.ok, h.order_ok, g, hg, fun t => (e t).trans (hx t)⟩

lemma nonneg (h : Price c k U u A) : 0 ≤ A := by
  obtain ⟨_, hg, _⟩ := h.patch
  exact hg.nonneg

lemma lower (h : Price c 400 U u A) : Price c 399 U u A := by
  obtain ⟨g, hg, hx⟩ := h.patch
  exact ⟨h.ok, by decide, g, hg.order (by decide), hx⟩

lemma zero (hc : c.Ok) (hk : k ≤ 400) : Price c k U (0 : ℝ → R3 → E) 0 :=
  ⟨hc, hk, 0, Ball.zero, fun _ _ _ => rfl⟩

lemma add (h : Price c k U u A) (h' : Price c k U u' B) :
    Price c k U (u + u') (A + B) := by
  obtain ⟨g, hg, hx⟩ := h.patch
  obtain ⟨g', hg', hx'⟩ := h'.patch
  exact ⟨h.ok, h.order_ok, g + g', hg.add' hg', fun t _ hz => congrArg₂ _ (hx t hz) (hx' t hz)⟩

variable [p.Ready] [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

omit [p.Ready] in
lemma neg (h : Price c k U u A) : Price c k U (-u) A := by
  obtain ⟨g, hg, hx⟩ := h.patch
  exact ⟨h.ok, h.order_ok, -g, hg.neg, fun t _ hz => congrArg Neg.neg (hx t hz)⟩

lemma pair (h : Price c k U u A) (R : Recipe E F G) (h' : Price c k U v B) :
    Price c k U (fun t x => R.form (u t x) (v t x)) (p.a 880.15 * 100 * (A * B)) := by
  obtain ⟨g, hg, hx⟩ := h.patch
  obtain ⟨g', hg', hx'⟩ := h'.patch
  refine ⟨h.ok, h.order_ok, _, hg.bilin_le _ hg' h.ok Slot.ok_zero h.order_ok R.small, ?_⟩
  intro t x hz
  exact congrArg₂ (fun a b => R.form a b) (hx t hz) (hx' t hz)

omit [p.Ready] [CompleteSpace E] in
lemma initial (h : Price c k U u A) (g : f.Primed c) :
    Price c k U (fun _ => u f.a) A := by
  obtain ⟨v, hv, hx⟩ := h.patch
  refine ⟨h.ok, h.order_ok, fun _ => v f.a, hv.time_of h.ok
    (continuousOnR_of_continuousOn continuousOn_const) monotone_const ?_, fun _ => hx f.a⟩
  intro t z m
  rw [← g.toll.clamp _ t]
  exact (g.ok.weights.law _).time left_le_clip _ _

lemma inv {r : ℝ → R3 → ℝ} (h : Price c k U r A) (ha : A ≤ (p.a 880.16)⁻¹) :
    Price c k U ((1 + r)⁻¹) (p.a 880.15) := by
  obtain ⟨g, hg, hx⟩ := h.patch
  exact ⟨h.ok, h.order_ok, _, hg.inv h.ok Slot.ok_zero h.order_ok ha,
    fun t _ hz => congrArg (fun a => (1 + a)⁻¹) (hx t hz)⟩

/-- Through the lit region, replace a representative by actual
wall geometry; outside pay just the sharp (unweighted) cost. -/
lemma global {w : ℝ → R3 → E} (h : Price c k (venue c) (fun t => w t ∘ c.e) A)
    (hw : Strong p k w B) : Ball c k 0 w (B + p.a 880.12 * A) := by
  obtain ⟨g, hg, hx⟩ := h.patch
  refine hg.patch hw h.ok Slot.ok_zero h.order_ok ?_
  intro x hz
  have hx' := mem_interior_iff_mem_nhds.mpr (Slot.ok_zero.buffer h.ok.toFlatOk hz)
  filter_upwards [isOpen_interior.mem_nhds hx'] with y hy t using hx t hy

lemma from_packet {w : ℝ → World → E} {N : ℕ} (hc : c.Ok) (hk : k ≤ 400)
    (hn : N ≤ 1000 * p.M) (hz : ∀ t, Zoned (w t) (c.A 0))
    (h : Packet c k (c.w 0) N w A B)
    (hb : B ≤ p.infl 0 * A) :
    Price c k (venue c) (fun t => slice (w t) 0) (p.a 880.14 * A) := by
  refine ⟨hc, hk, _, Packet.enter_push (a := 0) (u := w) ?_ hc Slot.ok_zero hk hn le_rfl ?_, ?_⟩
  · exact h.weaken (hc.weights.law _) (by simp) hb
  · intro t
    exact (hz t).mono (hc.A_into_W (by norm_num) (by simp))
  · intro t x hx
    exact (hc.push_e _ (hc.C.mono (by norm_num) (interior_subset hx))).symm

end Price

lemma Cheap.price [p.Ready] [CompleteSpace E]
    {w : ℝ → World → E} {d} (h : Cheap c d w A) (hd : d ≤ 100 := by decide) :
    Price c 400 (venue c) (fun t => slice (w t) 0) (p.a 880.14 * A) :=
  Price.from_packet h.ok le_rfl (sleeve hd) h.zone h.pack
    (le_mul_of_one_le_left h.nonneg (p.one_le_infl le_rfl))

/-! ## Upgrade local prices through differentiation and inversion -/

/-- On the region, local prices on value and gradient. -/
structure Plus (c : Camera p) (U : Set R3) (u : ℝ → R3 → E) (A : ℝ) : Prop where
  region : IsOpen U
  val : Price c 399 U u A
  grad : Price c 399 U (fun t => fderiv ℝ (u t)) A

lemma Price.diff [CompleteSpace E] (h : Price c k U u A) (ho : IsOpen U) (t)
    {x} (hx : x ∈ U) : DifferentiableAt ℝ (u t) x := by
  obtain ⟨g, hg, e⟩ := h.patch
  exact (((hg.diff h.ok t) _).comp _ (h.ok.e.differentiable (by decide) _)).congr_of_eventuallyEq
    ((ho.eventually_mem hx).mono (fun _ hy => e t hy))

namespace Plus

lemma weaken (h : Plus c U u A) (e : A ≤ B) : Plus c U u B :=
  ⟨h.region, h.val.weaken e, h.grad.weaken e⟩

lemma congr (h : Plus c U u A) (e : ∀ t, EqOn (u' t) (u t) U) : Plus c U u' A :=
  ⟨h.region, h.val.congr e,
    h.grad.congr (fun t _ hx => EventuallyEq.fderiv_eq
      ((h.region.eventually_mem hx).mono (fun _ hy => e t hy)))⟩

lemma initial (h : Plus c U u A) (g : f.Primed c) : Plus c U (fun _ => u f.a) A :=
  ⟨h.region, h.val.initial g, h.grad.initial g⟩

variable [p.Ready]

lemma pair [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (h : Plus c U u A) (R : Recipe E F G) (h' : Plus c U v B) :
    Plus c U (fun t x => R.form (u t x) (v t x)) (p.a 880.16 * (A * B)) := by
  have a := h.val.nonneg
  have b := h'.val.nonneg
  refine ⟨h.region, (h.val.pair R h'.val).weaken (by spend [a, b]), ?_⟩
  refine (((h.val.pair R.right h'.grad).add (h.grad.pair R.left h'.val)).weaken
    (by spend [a, b])).congr (fun t x hx => ?_)
  exact (R.has_jet (h.val.diff h.region t hx) (h'.val.diff h.region t hx)).fderiv

/-- For `Plus` on the inverse, need only price its value given `Plus`
on the direct matrix. -/
lemma inverse {M : ℝ → R3 → M₃} (h : Plus c U M A)
    (hi : Price c 399 U (fun t x => (M t x).inverse) B)
    (hd : ∀ t, ∀ x ∈ U, (M t x).det ≠ 0) :
    Plus c U (fun t x => (M t x).inverse) (p.a 880.16 * (B + A * B ^ 2)) := by
  have a := h.val.nonneg
  have b := hi.nonneg
  refine ⟨h.region, hi.weaken (by spend [a, b]), ?_⟩
  let R : Recipe M₃ M₃ M₃ := .comp
  refine ((((hi.pair R.right h.grad).pair R.left hi).neg).weaken
    (by spend [a, b])).congr (fun t x hx => ?_)
  let u : M₃ˣ := ⟨M t x, (M t x).inverse, mat_mul_inverse (hd t x hx), mat_inverse_mul (hd t x hx)⟩
  have j := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at j
  exact (j.comp x (h.val.diff h.region t hx).hasFDerivAt).fderiv

end Plus

end

/-! ## Quoting on the active and passive parts -/

section

def bright (c : Camera p) := venue c ∩ interior (cabins c 900)
def side (c : Camera p) := venue c \ cabins c 100

lemma venue_open : IsOpen (venue c) := isOpen_interior
lemma bright_open : IsOpen (bright c) := isOpen_interior.inter isOpen_interior

variable (h : f.Primed c)
include h

lemma side_open : IsOpen (side c) :=
  venue_open.sdiff (h.ok.cabins_closed _)

lemma room950 : venue c ⊆ c.C 950 :=
  interior_subset.trans (h.ok.C.mono (by norm_num))

lemma whole : venue c ⊆ c.C 1000 := h.room950.trans (h.ok.C.mono (by norm_num))

variable [p.Ready]

lemma active_bright {x} (hx : x ∈ venue c) (hv : active c x ≠ 0) : x ∈ bright c :=
  ⟨hx, h.breath (r := 500) (by constructor <;> norm_num) (by norm_num)
    (h.active_seal.support (subset_closure hv))⟩

lemma active_side {x} (hx : x ∈ venue c) (hv : 1 - active c x ≠ 0) : x ∈ side c :=
  ⟨hx, fun hy => hv (by rw [h.active_one (h.ok.cabins_mono (by norm_num) hy), sub_self])⟩

variable [CompleteSpace E]
variable {u : ℝ → R3 → E} {A B : ℝ}

omit h in
private lemma masked {U : Set R3} {μ : R3 → ℝ}
    (a : Cheap c 0 (fun _ => blank μ) (p.a 821))
    (b : Price c 399 U u A)
    (ha : ∀ x ∈ venue c, μ x ≠ 0 → x ∈ U) :
    Price c 399 (venue c) (fun t x => μ x • u t x) (p.a 880.17 * A) := by
  obtain ⟨g, hg, e⟩ := b.patch
  have p' : Price c 399 (venue c) (fun t => g t ∘ c.e) A :=
    ⟨b.ok, by decide, g, hg, fun _ _ _ => rfl⟩
  refine ((a.price.lower.pair .smul p').weaken (by spend [b.nonneg])).congr (fun t x hx => ?_)
  change μ x • _ = μ x • (g t ∘ c.e) x
  by_cases v : μ x = 0
  · rw [v, zero_smul, zero_smul]
  · rw [e _ (ha _ hx v)]

/-- Two-piece pricing, using the active cutoff as partition. -/
lemma glue
    (g : Price c 399 (bright c) u A)
    (q : Price c 399 (side c) u B) :
    Price c 399 (venue c) u (p.a 880.17 * A + p.a 880.17 * B) := by
  have a := h.active_cheap
  have m := masked (a.weaken (by spend [])) g (fun _ => h.active_bright)
  have n := masked (μ := fun x => 1 - active c x)
    (((Cheap.const h.ok (1 : ℝ)).sub a).weaken (by rw [norm_one]; spend [])) q
    (fun _ => h.active_side)
  refine (m.add n).congr (fun t x _ => ?_)
  simp [← add_smul]

lemma join
    (g : Plus c (bright c) u A)
    (q : Plus c (side c) u B) :
    Plus c (venue c) u (p.a 880.17 * A + p.a 880.17 * B) :=
  ⟨venue_open, h.glue g.val q.val, h.glue g.grad q.grad⟩

end

/-! ## Flat and wall frames in the core -/

section

variable {v : StaffView}

lemma true_view (f : Staff) : f.toStaffView ∈ f.views := Or.inl rfl
lemma quiet_view (f : Staff) : f.o ∈ f.views := Or.inr rfl

variable (h : f.Primed c)
include h

lemma panel (hv : v ∈ f.views) : f.Panel c v := by
  rcases hv with rfl | hv
  · exact h.woven.panel
  · obtain rfl : v = f.o := hv
    exact h.woven.muted

lemma first_inverse {x} (hx : x ∈ c.C 1000) :
    fderiv ℝ c.h (c.e x) = (f.F f.a (x, 0)).inverse := by
  rw [h.woven.first_e hx, h.woven.chart.dh_eq hx]

lemma frame_eq (hv : v ∈ f.views) (t) {x} (hx : x ∈ c.C 1000) :
    v.F₀ t (c.e x) = v.F t (x, 0) * fderiv ℝ c.h (c.e x) := by
  rw [(h.panel hv).F_eq h.woven.chart _ _ hx, mul_assoc, h.woven.chart.de_dh hx, mul_one]

lemma frame_inverse_eq (hv : v ∈ f.views) (t) {x} (hx : x ∈ c.C 1000) :
    (v.F₀ t (c.e x)).inverse = f.F f.a (x, 0) * (v.F t (x, 0)).inverse := by
  rw [h.woven.first_e hx, (h.panel hv).frame_change h.woven.chart t hx]

variable [p.Ready]

lemma price_F (hv : v ∈ f.views) :
    Price c 400 (venue c) (fun t x => v.F t (x, 0)) (p.a 880.2) := by
  rcases hv with rfl | hv
  · exact (h.rich h.slate.F.rich).price.weaken (by spend [])
  obtain rfl : v = f.o := hv
  exact (h.thin h.slate.F).price.weaken (by spend [])

/-- Actual inverse price, without needing an exact probe
polynomial representative (use ball inversion on the localized determinant). -/
lemma price_inverse (hv : v ∈ f.views) :
    Price c 400 (venue c) (fun t x => (v.F t (x, 0)).inverse) (p.a 880.3) := by
  rcases hv with rfl | hv
  · have q := h.price_F (true_view f)
    have d := h.defect_rich.price.inv (by spend [])
    refine ((d.pair .smul (q.pair .adj q)).weaken (by spend [])).congr (fun t x hx => ?_)
    change (f.F t (x, 0)).inverse =
      (1 + defect _ _ _ _)⁻¹ • Recipe.adj.form _ _
    rw [h.denominator (h.room950 hx), Recipe.adj_self, inverse_eq_adjug]
  obtain rfl : v = f.o := hv
  exact (h.ice_cheap.price.weaken (by spend [])).congr (fun t _ hx =>
    (h.ice_eq _ (h.room950 hx)).symm)

lemma price_dh : Price c 400 (venue c) (fun _ => fderiv ℝ c.h ∘ c.e) (p.a 880.3) := by
  refine ((h.price_inverse (true_view f)).initial h).congr (fun _ x hx => ?_)
  exact h.first_inverse (h.whole hx)

/-- The ball derivative rule will apply with this chart. -/
lemma jacobian : c.Jac :=
  (h.price_dh.global (Strong.static (h.ok.h.fderiv_right (by simp)) h.ok.dh)).weaken (by spend [])

lemma price_frame (hv : v ∈ f.views) :
    Price c 400 (venue c) (fun t => v.F₀ t ∘ c.e) (p.a 880.4) :=
  (((h.price_F hv).pair .comp h.price_dh).weaken (by spend [])).congr
    (fun t _ hx => h.frame_eq hv t (h.whole hx))

lemma price_frame_inverse (hv : v ∈ f.views) :
    Price c 400 (venue c) (fun t x => (v.F₀ t (c.e x)).inverse) (p.a 880.4) :=
  ((((h.price_F (true_view f)).initial h).pair .comp (h.price_inverse hv)).weaken
    (by spend [])).congr (fun t _ hx => h.frame_inverse_eq hv t (h.whole hx))

lemma bright_F :
    Plus c (bright c) (fun t x => f.F t (x, 0)) (p.a 880.2) := by
  obtain ⟨g, g', b, e⟩ := h.slate.F_grad
  refine ⟨bright_open, (h.price_F (true_view f)).lower.restrict inter_subset_left, ?_⟩
  refine (((h.rich b.rich).price.lower.weaken (by spend [])).restrict inter_subset_left).congr
    (fun t x hx => ?_)
  exact (e t (x, 0) (interior_subset hx.2)).1

/-- The chart Jacobian through bright: differentiate via the
inverse price and `Plus` on the direct chart Jacobian (entrance frame). -/
lemma bright_dh :
    Plus c (bright c) (fun _ => fderiv ℝ c.h ∘ c.e) (p.a 880.4) := by
  have m := h.bright_F.inverse
    ((h.price_inverse (true_view f)).lower.restrict inter_subset_left)
    (fun _ _ hx => h.woven.panel.det_ne _ _ (h.whole hx.1))
  refine ((m.weaken (by spend [])).initial h).congr (fun _ x hx => ?_)
  exact h.first_inverse (h.whole hx.1)

/-- Wall frame through bright, differentiated by pieces. -/
lemma bright_frame :
    Plus c (bright c) (fun t => f.F₀ t ∘ c.e) (p.a 880.5) :=
  ((h.bright_F.pair .comp h.bright_dh).weaken (by spend [])).congr
    (fun t _ hx => h.frame_eq (true_view f) t (h.whole hx.1))

lemma bright_launch :
    Plus c (bright c) (fun _ => f.launch ∘ c.e) (p.a 880.5) := by
  have y : Plus c (bright c) (fun _ => slice f.η 0) (p.a 880.2) :=
    ⟨bright_open, (((h.rich h.slate.eta.rich).price.lower.restrict inter_subset_left).weaken
      (by spend [])), ((h.rich h.slate.eta_grad.rich).price.lower.restrict inter_subset_left).weaken
      (by spend [])⟩
  have a := h.bright_dh.pair .adj h.bright_dh
  simp only [Recipe.adj_self] at a
  exact ((a.pair .apply y).weaken (by spend [])).congr
    (fun _ _ hx => h.woven.launch_eq (h.whole hx.1))

lemma plus_launch : Plus c (venue c) (fun _ => f.launch ∘ c.e) (p.a 880.6) := by
  have z : Plus c (side c) (0 : ℝ → R3 → R3) 0 :=
    ⟨h.side_open, Price.zero h.ok (by decide),
      (Price.zero h.ok (by decide)).congr (fun _ _ _ => by simp)⟩
  refine (h.join h.bright_launch (z.congr (fun _ x hx => ?_))).weaken (by spend [])
  have a := h.slate.live x (fun hy => hx.2 (h.ok.cabins_mono (by norm_num) hy)) 0
  simp [h.woven.launch_eq (h.whole hx.1), a]

end

/-! ## From core prices to actual shuttered fields -/

section

/-- A cutoff like the shade or lens. -/
structure Lamp (c : Camera p) (q : ℝ → R3 → ℝ) : Prop where
  cut (t) : Seal p (q t) c.work
  good : Good q
  one (t) {x} : x ∈ c.C 1000 → q t (c.e x) = 1

variable [p.Ready] (h : f.Primed c)
include h

lemma shutter {i j : ℝ} (hi : 1.4 ≤ i) (hj : i + 0.0001 ≤ j) (hk : j ≤ 1.8) :
    Lamp c (c.wall.shutter i j) := by
  have d : 1 ≤ c.wall.D := h.ok.radius.1
  have i₀ : 0 ≤ i := by linarith
  have a : i < j := by linarith
  have s := Wall.shutter_strong p d i₀ hj (by decide : 400 ≤ 500)
  have g := Wall.shutter_fderiv_strong p d i₀ hj (by decide : 400 ≤ 500)
  have b := (Wall.shutter_kept h.ok.wall_pos i₀ a).weaken h.ok.wall_pos hk
  refine ⟨fun t => ⟨?_, b.tsupport t, s.good.smooth t,
    (s.sharp t).jetOn.weaken (by spend []), (g.sharp t).jetOn.weaken (by spend [])⟩, s.good, ?_⟩
  · intro x
    have e := c.wall.shutter_bounds i j t x
    exact (Real.norm_of_nonneg e.1).trans_le e.2
  exact fun _ _ hx => Wall.shutter_one h.ok.wall_pos a _ (h.ok.inside_of_le hx hi)

lemma lens : Lamp c c.wall.lens := h.shutter (by norm_num) (by norm_num) (by norm_num)
lemma shade : Lamp c c.wall.shade := h.shutter (by norm_num) (by norm_num) (by norm_num)

variable {w : ℝ → R3 → E} {q : ℝ → R3 → ℝ} {v : StaffView}

/-- Wall bounds on the working zone, without angle or probe charges. -/
structure Work (c : Camera p) (w : ℝ → R3 → E) : Prop where
  good : Good w
  jet (t) : JetBoundOn 401 1 1 (w t) c.work (p.a 879.3)

lemma frameJet (hv : v ∈ f.views) (t) : JetBoundOn 401 1 1 (v.F₀ t) c.work (p.a 879.1) := by
  have e := (h.panel hv).jet t 0
  exact ((e.order (by decide : 401 + 1 ≤ 800)).fderiv zero_lt_one).weaken (by norm_num; spend [])

lemma frameWork (hv : v ∈ f.views) : Work c v.F₀ :=
  ⟨((h.panel hv).moves 0).good.fderiv, fun t => (h.frameJet hv t).weaken (by spend [])⟩

lemma inverseWork (hv : v ∈ f.views) : Work c (fun t x => (v.F₀ t x).inverse) :=
  let m := (h.panel hv).moves 0
  ⟨m.good_inverse_jac, fun t x hx =>
    inverseJet (h.frameJet hv t x hx) (m.det_pos t x).ne' ((h.panel hv).inv t 0 hx)⟩

variable [CompleteSpace E]

omit h in
lemma Work.strong (hw : Work c w) (hq : Lamp c q) :
    Strong p 400 (q • w) (p.a 879.4) :=
  ⟨hq.good.smul hw.good, fun t =>
    ((hq.cut t).sharp (hw.jet t) (by spend [])).weaken (by spend [])⟩

omit h in
lemma Work.grad (hw : Work c w) (hq : Lamp c q) :
    Strong p 399 (fun t => fderiv ℝ ((q • w) t)) (p.a 879.4) :=
  ⟨(hq.good.smul hw.good).fderiv, fun t =>
    ((hq.cut t).gradSharp (hw.jet t) (by spend [])).weaken (by spend [])⟩

omit h [p.Ready] [CompleteSpace E] in
lemma Lamp.same (hq : Lamp c q) (t) {x} (hx : x ∈ c.C 1000) :
    (q • w) t (c.e x) = w t (c.e x) := by
  change q t (c.e x) • w t (c.e x) = _
  rw [hq.one _ hx, one_smul]

lemma light (hw : Work c w) (hq : Lamp c q)
    (a : Price c 400 (venue c) (fun t => w t ∘ c.e) (p.a 880.4)) :
    Ball c 400 0 (q • w) (p.a 880.5) := by
  refine ((a.congr ?_).global (hw.strong hq)).weaken (by spend [])
  exact fun _ _ hx => hq.same _ (h.whole hx)

/-- Use local prices to pay for actual wall fields in `PlusBall`
(after shuttering), given cruder spatial bounds at the wall. -/
lemma light_plus (hw : Work c w) (hq : Lamp c q)
    (a : Plus c (venue c) (fun t => w t ∘ c.e) (p.a 885)) :
    PlusBall c 380 0 (q • w) (p.a 890) := by
  have s := hw.strong hq
  have b : Plus c (venue c) (fun t => (q • w) t ∘ c.e) (p.a 885) :=
    a.congr (fun _ _ hx => hq.same _ (h.whole hx))
  refine ⟨((b.val.global (s.order (by decide))).weaken (by spend [])).order (by decide), ?_⟩
  have d := b.grad.pair .comp h.price_dh.lower
  refine (((d.congr ?_).global (hw.grad hq)).weaken (by spend [])).order (by decide)
  intro t x hx
  dsimp only [Function.comp_apply]
  rw [fderiv_comp _ (s.good.diff t _) (h.ok.e.differentiable (by decide) _)]
  change _ = ((fderiv ℝ ((q • w) t) (c.e x)).comp ((fderiv ℝ c.e x) * _))
  rw [h.woven.chart.de_dh (h.whole hx)]
  rfl

lemma launch_price : PlusBall c 380 0 f.η₀ (p.a 890) := by
  have w : Work c f.η₀ :=
    ⟨.of_contDiff h.woven.launch, fun _ => (((h.woven.jet.order (by decide)).subset
      (subset_univ _)).weaken (by spend []))⟩
  refine (h.light_plus w h.lens (h.plus_launch.weaken (by spend []))).congr (fun t x => ?_)
  by_cases hx : f.launch x = 0
  · change f.launch x = c.wall.lens t x • f.launch x
    rw [hx, smul_zero]
  obtain ⟨y, hy, rfl⟩ := h.woven.support hx
  exact (h.lens.same t (h.ok.cabins_inside (i := 0) (by norm_num) (by norm_num) hy)).symm

lemma speed_price : Ball c 380 0 (c.wall.lens • f.Yt₀) (p.a 890) := by
  have w : Work c f.Yt₀ :=
    ⟨h.woven.panel.good_slope 0, fun t =>
      ((h.woven.panel.jet_t t 0).order (by decide)).weaken (by spend [])⟩
  refine ((h.light w h.lens ?_).weaken (by spend [])).order (by decide)
  exact ((h.rich h.slate.yt.rich).price.weaken (by spend [])).congr (fun t _ hx =>
    (h.woven.panel.flat_t t 0 (h.whole hx)).self_of_nhds)

end

/-! ## Active coefficients and their sharp low cost -/

section

open RB

/-- The active axes for the return system: cutoff muted inverse `O`,
relative frame correction `Δ`, rate matrix `A`. -/
def axes (c : Camera p) (f : Staff) : Axes where
  O t z := active c z.1 • ice c f t z
  Δ t z := (f.F t z - f.o.F t z) * ice c f t z
  A t z := active c z.1 • (f.o.Ft t z * ice c f t z)

variable [p.Ready]
variable {u : ℝ → World → E} {B : ℝ}

omit [p.Ready] in
lemma Cheap.fixed_cost (hu : Cheap c 0 u B) (hb : B ≤ p.a 885) : Fixed c u := by
  have e := (hu.weaken hb).pack
  rw [zero_mul] at e
  exact e.order (by decide)

lemma Cheap.bit [CompleteSpace E] (hu : Cheap c 1 u B) (hb : B ≤ p.G ^ (-0.005 : ℝ)) :
    Bit c u :=
  ((hu.pack.order (by decide)).raise (by
    rw [one_mul]; exact Nat.ceil_mono (by spend []))).weaken (hu.ok.weights.law _) hb
      (hb.trans (by spend []))

variable (h : f.Primed c)
include h

lemma mild {q : R3 → E}
    (hj : JetBoundOn 401 1 1 q (cabins c 500) (p.a 880))
    (hv : ∀ x ∈ cabins c 500, ‖q x‖ ≤ p.S ^ (1.105 : ℝ)) :
    Sharp p 380 (active c • q) (p.S ^ (1.11 : ℝ)) :=
  ((h.active_seal.tight hj (by spend []) hv (by spend [])).order (by decide)).weaken (by spend [])

section
omit [p.Ready]

lemma seat_full : cabins c 500 ⊆ c.C 1000 :=
  h.ok.cabins_inside (by norm_num) (by norm_num)

lemma seat_ice (t z) (hx : z.1 ∈ cabins c 500) :
    ice c f t z = (f.o.F t z).inverse :=
  h.ice_eq _ (h.ok.cabins_inside (by norm_num) (by norm_num) hx)

end

lemma seat_jet (t b) {x} (hx : x ∈ cabins c 500) :
    JetBoundAt 401 1 1 (slice (ice c f t) b) x (p.a 879.3) := by
  have k := h.woven.muted.trim
  have j := k.active t b x (h.ok.cabins_mono (by norm_num) hx)
  have w := h.seat_full hx
  refine (inverseJet ((j.order (by decide)).weaken (by spend []))
    (h.woven.muted.det_ne t (x, b) w) (k.inv _ _ w)).congr ?_
  have g := h.ok.C.inner (j := 950) (by constructor <;> norm_num) (by norm_num)
    (h.ok.cabins_inside (by norm_num) (j := 0) le_rfl hx)
  filter_upwards [mem_interior_iff_mem_nhds.mp g] using fun y => h.ice_eq (z := (y, b)) t

lemma rate_mild : Mild p (axes c f).A := by
  intro t b
  have k := h.woven.muted.trim
  apply h.mild (q := fun x => f.o.Ft t (x, b) * ice c f t (x, b))
  · exact fun x hx => (Recipe.comp.jet
      ((k.active_t t b x (h.ok.cabins_mono (by norm_num) hx)).order (by decide))
      (h.seat_jet t b hx)).weaken (by spend [])
  · intro x hx
    rw [h.seat_ice t (x, b) hx]
    exact (k.speed t _ (h.seat_full hx)).trans (by spend [])

/-- For the active physical vorticity coefficient we need a sharp budget;
proceed as for `rate_mild`, but account for the probe change in `η`. -/
private lemma whirl_value (t z) (hx : z.1 ∈ cabins c 500) :
    ‖adjug (ice c f t z) (f.η z)‖ ≤ p.S ^ (1.105 : ℝ) := by
  have k := h.woven.muted.trim
  have x := h.seat_full hx
  have i := h.woven.muted.det_ne t z x
  rw [h.seat_ice t z hx]
  have j := mat_isInvertible.mpr i
  rw [adjug_eq_inverse (mat_isInvertible.mp j.inverse), j.inverse_inverse, det_inverse,
    smul_apply, norm_smul, norm_inv]
  have d : 0.5 ≤ ‖(f.o.F t z).det‖ := (k.det _ _ x).trans (le_abs_self _)
  have a := ((h.thin h.slate.F).pair .apply (h.peel h.slate.eta)).norm t z
  change ‖f.o.F t z (f.η z - f.o.η z)‖ ≤ _ at a
  rw [map_sub] at a
  refine (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans
    (add_le_add a (k.vorticity t z x))) (by positivity)).trans ?_
  spend [d]

lemma whirl_mild : Mild p (fun t z => adjug ((axes c f).O t z) (f.η z)) := by
  intro t b
  let v x := adjug (ice c f t (x, b)) (f.η (x, b))
  have eq : slice (fun z => adjug ((axes c f).O t z) (f.η z)) b = active c • v := by
    funext x
    change adjug (active c x • _) (f.η (x, b)) = active c x • adjug _ (f.η (x, b))
    by_cases hx : x ∈ cabins c 0
    · simp [h.active_one (h.ok.cabins_mono (by norm_num) hx)]
    · simp [h.slate.live x hx]
  rw [eq]
  refine h.mild (fun x hx => ?_) (fun x hx => h.whirl_value t (x, b) hx)
  exact (Recipe.apply.jet (h.seat_jet t b hx).adjug3
    ((h.woven.panel.trim.eta b).everywhere x |>.order (by decide))).weaken (by spend [])

lemma active_axes : Active c f (axes c f) := by
  have s := h.slate
  have o := h.active_cheap.smul h.ice_cheap
  have a := h.active_cheap.smul ((h.thin s.Ft).pair .comp h.ice_cheap)
  have ok (t z) (hx : z.1 ∈ cabins c 200) : ice c f t z * f.o.F t z = 1 := by
    have y : z.1 ∈ cabins c 500 := h.ok.cabins_mono (by norm_num) hx
    rw [h.seat_ice t z y, mat_inverse_mul (h.woven.muted.det_ne t z (h.seat_full y))]
  refine ⟨(h.peel s.eta).bit (by spend []), (h.thin s.eta).fixed_cost (by spend []),
    s.live, s.eta.rich.zoned 0, s.horizontal, ?_, ?_, ?_, o.zone, ?_,
    o.fixed_cost (by spend []), ?_, ((h.peel s.F).pair .comp h.ice_cheap).bit (by spend []),
    a.pack.good, h.rate_mild, h.whirl_mild⟩
  · intro t z hx
    change (active c z.1 • ice c f t z) * _ = _
    rw [h.active_one (h.ok.cabins_mono (by norm_num) hx), one_smul, ok _ _ hx]
  · intro t z hx
    change (1 + (_ - _) * _) * _ = _
    rw [add_mul, one_mul, mul_assoc, ok _ _ (Or.inl hx), mul_one, add_sub_cancel]
  · exact fun t z _ => (mul_smul_comm ..).symm
  · intro t x hx b
    change (_ - _) * _ = _
    rw [s.F.same_off t hx b b, sub_self, zero_mul]
  · intro t b
    exact ((h.active_seal.gradSharp (fun _ => h.seat_jet t b) (by spend [])).order
      (by decide)).weaken (by spend [])

end

/-! ## Differentiating the frame in the passive record

On this part of the core, even the angular variables are dummy.
Differentiate the *whole* flat expression instead of paying for
each derivative by itself. This trades one order from the scaled
spatial jet account, with its expensive `V` factor — but only on QC. The
ordinary sharp account can use the wall bound to avoid that factor. -/

section

def limelight (c : Camera p) (x : R3) := c.C.cut 500 x * (1 - c.A.cut 0 x)

/-- Probe-free expression for the frame (on passive). -/
def shadow (c : Camera p) (f : Staff) (t : ℝ) (z : World) :=
  f.o.F t z * ice c f f.a z

/-- Actual shuttered value. -/
def actual (c : Camera p) (f : Staff) (t : ℝ) := (c.wall.lens • f.F₀) t ∘ c.e

def sampled (c : Camera p) (f : Staff) (t : ℝ) :=
  limelight c • fderiv ℝ (actual c f t)

private lemma l₀ : 0 ∈ levels := by constructor <;> norm_num
private lemma l₅ : 500 ∈ levels := by constructor <;> norm_num

variable [p.Ready] (h : f.Primed c)
include h

lemma l_price : Cheap c 0 (fun _ => blank (limelight c)) (p.a 820) :=
  ((Cheap.cut h.ok h.ok.C l₅).smul
    ((Cheap.const h.ok (1 : ℝ)).sub (Cheap.cut h.ok h.ok.A l₀))).weaken
    (by rw [norm_one]; spend [])

lemma sh_price : Cheap c 0 (shadow c f) (p.a 880) :=
  ((h.thin h.slate.F).pair .comp (h.ice_cheap.initial h)).weaken (by spend [])

/-- Two readings agree under the passive mask. -/
lemma sampled_eq (t) :
    blank (sampled c f t) =
      fun z => limelight c z.1 • jac (shadow c f t) z := by
  funext ⟨x, b⟩
  change limelight c x • fderiv ℝ (actual c f t) x = limelight c x • _
  by_cases l : limelight c x = 0
  · rw [l, zero_smul, zero_smul]
  rw [limelight, ← Ne.eq_def, mul_ne_zero_iff] at l
  have hx := h.ok.C.support l₅ (p.tick_room (by norm_num : (500 : ℝ) + 0.0001 ≤ 501)) l.1
  have hx' : x ∈ (c.A 0)ᶜ := fun a => l.2 (by rw [(h.ok.A.one l₀ a).self_of_nhds, sub_self])
  have bfr := h.ok.C.inner (i := 501) (j := 950) (by constructor <;> norm_num) (by norm_num) hx
  suffices actual c f t =ᶠ[𝓝 x] slice (shadow c f t) b from congrArg _ this.fderiv_eq
  filter_upwards [mem_interior_iff_mem_nhds.mp bfr,
    (h.ok.A.closed _).isOpen_compl.mem_nhds hx'] with y hy hy'
  have y₀ := h.ok.C.mono (by norm_num : (950 : ℝ) ≤ 1000) hy
  simp only [actual, Function.comp_apply, slice, shadow]
  rw [h.lens.same t y₀, h.frame_eq (true_view f) t y₀,
    h.first_inverse y₀, h.ice_eq (z := (y, b)) _ hy, h.slate.F.same_off t hy' b 0,
    h.slate.F.same_off _ hy' b 0]

lemma sampled_ultra (t) : Ultra c 399 (blank (sampled c f t)) (p.V ^ 2) := by
  rw [h.sampled_eq]
  have s := h.l_price.pack.ultra t
  have j := (h.sh_price.pack.ultra t).deriv_spatial (k := 399) p.V_pos
  intro z
  exact (((s z).order (by decide)).smul (j z)).weaken (by push_cast; spend [])

lemma sampled_sharp : Strong p 399 (sampled c f) (p.a 881) := by
  have q := h.l_price.pack.ultra 0
  have l : Strong p 399 (fun _ => limelight c) (2 * p.a 820) :=
    Strong.static (smooth_slice q.smooth 0) ((q.sharp p.V_pos 0).order (by decide))
  have d := Strong.static (h.ok.e.fderiv_right (by simp)) (h.ok.de.order
    (by decide : 399 ≤ 400))
  have w := h.frameWork (true_view f)
  have m := (w.grad h.lens).comp_e h.ok.toChartOk (by decide)
  let R : Recipe (R3 →L[ℝ] M₃) M₃ _ := .comp
  refine ((l.smul (m.bilin R.form d)).weaken (by spend [R.small, norm_nonneg R.form])).congr
    (fun t x => ?_)
  change limelight c x • fderiv ℝ ((c.wall.lens • f.F₀) t ∘ c.e) x = _
  rw [fderiv_comp _ ((w.strong h.lens).good.diff _ _) (h.ok.e.differentiable (by decide) _)]
  rfl

/-- Derivative price on the passive side. The `V`-scale cost
in QC doesn't count thanks to the inflation allowed. -/
lemma passive_price :
    Price c 399 (side c) (fun t => fderiv ℝ (f.F₀ t ∘ c.e)) (p.a 882) := by
  have a := Price.from_packet h.ok (by decide) (Nat.zero_le _) (fun _ => zoned_blank _)
    (Packet.of_blank (h.ok.weights.law _) h.sampled_sharp h.sampled_ultra)
    (by rw [p.infl_zero]; spend [])
  have s : side c ⊆ venue c := fun _ hx => hx.1
  refine ((a.weaken (by spend [])).restrict s).congr (fun t x hx => ?_)
  have b : c.A.cut 0 x = 0 := by
    by_contra v
    exact hx.2 (Or.inl (h.ok.A.support l₀ (p.tick_room (by norm_num)) v))
  change _ = limelight c x • fderiv ℝ (actual c f t) x
  have m := h.ok.C.one l₅ (h.ok.C.mono (by norm_num) (interior_subset hx.1))
  rw [limelight, m.self_of_nhds, b, sub_zero, one_mul, one_smul]
  refine EventuallyEq.fderiv_eq ?_
  filter_upwards [venue_open.mem_nhds hx.1] with y hy
  exact (h.lens.same t (h.whole hy)).symm

lemma frame_plus : Plus c (venue c) (fun t => f.F₀ t ∘ c.e) (p.a 883) :=
  ⟨venue_open, (h.price_frame (true_view f)).lower.weaken (by spend []),
    (h.glue h.bright_frame.grad h.passive_price).weaken (by spend [])⟩

lemma frame_ball : PlusBall c 380 0 (c.wall.lens • f.F₀) (p.a 890) :=
  h.light_plus (h.frameWork (true_view f)) h.lens (h.frame_plus.weaken (by spend []))

lemma inverse_ball : PlusBall c 380 0
    (c.wall.lens • (fun t x => (f.F₀ t x).inverse)) (p.a 890) :=
  let v := true_view f
  h.light_plus (h.inverseWork v) h.lens
    ((h.frame_plus.inverse (h.price_frame_inverse v).lower
      (fun t x _ => ((h.woven.panel.moves 0).det_pos t (c.e x)).ne')).weaken (by spend []))

end

/-! ## Position difference at probe cost -/

variable [p.Ready] (h : f.Primed c)
include h

lemma difference_bill [CompleteSpace E]
    {u v : ℝ → World → E} (g : Duplex c u v) :
    Ball c 400 0 (fun t => c.push (slice (u t - v t) 0)) (p.G ^ (-0.03 : ℝ)) := by
  have a := h.peel g
  refine Ball.core (g := u - v) 0 le_rfl
    ((a.pack.raise (degree (by decide))).degree_zero h.ok) ?_ ?_
  · intro t x hx b
    exact sub_eq_zero.mpr (g.same_off t (fun hy =>
      hx (h.ok.A_into_C (i := 0) (by norm_num) (by norm_num) hy)) b b).symm
  · exact fun t => (a.zone t).mono (h.ok.A_into_W (i := 0) (by norm_num) (by simp))

omit [p.Ready] in
lemma diff_support (t) : Function.support (slice (f.y t - f.o.y t) 0) ⊆ c.A 0 :=
  fun _ hx => not_not.mp (fun hy => hx (sub_eq_zero.mpr (h.slate.y.same_off t hy 0 0).symm))

omit [p.Ready] in
lemma diff_id :
    f.Y₀ - f.o.Y₀ = (fun t => c.push (slice (f.y t - f.o.y t) 0)) := by
  funext t x
  by_cases a : x ∈ c.e '' c.A 0
  · obtain ⟨y, hy, rfl⟩ := a
    have iy : y ∈ c.C 1000 :=
      h.ok.A_into_C (i := 0) (by norm_num) (by norm_num) hy
    rw [h.ok.push_e _ iy]
    exact congrArg₂ (· - ·) (h.woven.panel.flat t 0 iy).self_of_nhds
      (h.woven.muted.flat t 0 iy).self_of_nhds
  · rw [h.ok.push_vanish (h.diff_support t) a]
    exact sub_eq_zero.mpr (h.woven.same t 0 a)

lemma difference :
    PlusBall c 390 0 (f.Y₀ - f.o.Y₀) (p.G ^ (-0.02 : ℝ)) := by
  rw [h.diff_id]
  refine ⟨((h.difference_bill h.slate.y).order (by decide)).weaken (by spend []), ?_⟩
  have a := ((h.peel h.slate.y).pack.good.slice 0).smooth
  have s (t) := (h.diff_support t).trans
    (h.ok.A_into_C (i := 0) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1000))
  refine ((Ball.push_fderiv ((h.difference_bill h.slate.F).congr ?_) a s h.ok h.jacobian
    Slot.ok_zero le_rfl).order (by decide)).weaken (by spend [])
  intro t x
  congr 2
  funext y
  exact fderiv_sub ((h.slate.y.rich.good.slice 0).diff t y)
    ((h.slate.y.thin.good.slice 0).diff t y)

/-! ## Geometry for the kernels and savings on the inverse difference -/

lemma look : f.Look c := by
  have w := h.woven.muted
  obtain ⟨ε, hε, pos⟩ := w.pos
  have s := h.slate
  refine ⟨w.good, w.outer, ⟨ε, hε, fun t z => pos t z.1 z.2⟩, ?_, w.cyclic, w.zoned, ?_,
    fun t x hx b => (w.flat t b (h.ok.C.mono (by norm_num) hx)).self_of_nhds,
    s.u_horizontal, s.u_live, s.y.thin.zoned, s.y.thin.wide, s.F.thin.wide,
    s.u_wide, s.u_grad, h.depth, h.static⟩
  · intro t b
    have e : p.a 879 ≤ p.a 880 := by spend []
    constructor <;> rw [show (1.80 : ℝ) = 1.8 by norm_num]
    · exact ((w.jet t b).order (by decide)).weaken e
    · intro x hx
      exact (w.inv t b (by simpa [Camera.work] using hx)).trans e
  · rintro t a ⟨x, b⟩
    by_cases hx : x ∈ c.e '' c.A 0
    · obtain ⟨x, hx, rfl⟩ := hx
      have m := h.ok.A_into_C (by norm_num) (j := 1000) (by norm_num) hx
      exact (w.flat t _ m).self_of_nhds.trans (((h.thin s.y).quiet t a (x, b)).trans
        (w.flat t b m).self_of_nhds.symm)
    exact w.zoned t x hx _ _

lemma sustains : f.Sustains c := by
  let v := quiet_view f
  have F := h.light (h.frameWork v) h.shade (h.price_frame v)
  have G := h.light (h.inverseWork v) h.shade (h.price_frame_inverse v)
  refine ⟨h.look, (F.order (by decide)).weaken (by spend []),
    (G.order (by decide)).weaken (by spend []), ?_, h.difference.weaken (by spend [])⟩
  intro t x hx
  refine sub_eq_zero.mpr (h.woven.same t 0 ?_)
  rintro ⟨y, hy, rfl⟩
  exact hx.not_ge (h.ok.inside_of_le
    (h.ok.A_into_C (i := 0) (by norm_num) (by norm_num) hy) (by norm_num))

/-- Even a saving between views on the wall inverse matrix, by an
exact algebraic identity from the position difference. -/
lemma delta : Ball c 380 0
    (c.wall.lens • (fun t x => (f.o.F₀ t x).inverse - (f.F₀ t x).inverse))
    (p.a 899.5)⁻¹ := by
  let v := true_view f
  have G := (h.light (h.inverseWork v) h.lens (h.price_frame_inverse v)).order
    (by decide : 390 ≤ 400)
  have e := G.mat_mul h.difference.grad h.ok Slot.ok_zero (by decide)
  refine (((e.mat_mul h.sustains.sh_inv h.ok Slot.ok_zero (by decide)).order (by decide)).weaken
    (by spend [])).congr (fun t x => ?_)
  simp only [Pi.mul_apply, Pi.smul_apply', Pi.sub_apply]
  rw [fderiv_sub (((h.panel v).moves 0).good.diff t x)
    ((h.woven.muted.moves 0).good.diff t x)]
  have d := h.ok.wall_pos
  have eq : c.wall.shade • c.wall.lens = c.wall.lens :=
    ((Wall.lens_kept d).weaken d (by norm_num)).shutter d (by norm_num)
  have eq' : c.wall.shade t x * c.wall.lens t x = c.wall.lens t x := congrFun₂ eq t x
  rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, eq',
    mul_sub, mat_inverse_mul (((h.panel v).moves 0).det_pos t x).ne', sub_mul, one_mul, mul_assoc,
    mat_mul_inverse ((h.woven.muted.moves 0).det_pos t x).ne', mul_one]

/-! ## Geometry estimates for the rough engine -/

private lemma stage : Entry.Stage p c := by
  have a := (h.rich h.slate.y.rich).initial h
  refine ⟨h.ok, h.jacobian, ?_, f.y f.a, ((a.weaken (by spend [])).pack.raise
    (degree (by decide))).order (by decide), ?_, ?_⟩
  · exact fun t z m _ => h.carat t z m
  · exact (a.zone f.a).mono (h.ok.A_into_W (i := 0) (by norm_num) (by norm_num))
  · intro x hx
    have flat := (h.woven.panel.flat f.a 0 (h.ok.C.mono (by norm_num) hx)).self_of_nhds
    change f.Y₀ f.a (c.e x) = _ at flat
    rw [h.woven.initial] at flat
    exact flat.symm

lemma propels : f.Propels c :=
  ⟨h.ok, h.jacobian, h.toll, h.woven, h.sustains, _, h.active_axes⟩

lemma textured : f.Textured c :=
  ⟨h.launch_price, h.frame_ball, h.inverse_ball, h.delta, h.speed_price⟩

lemma display : Entry.Stage p c ∧ Entry.ModelLaunch c f.launch :=
  ⟨h.stage, h.launch_price.weaken (by spend []), h.woven.support⟩

end PressureFeedback.ChamberPackets.Staff.Primed

end

end OAI.MathematicalPhysics.NavierStokes
