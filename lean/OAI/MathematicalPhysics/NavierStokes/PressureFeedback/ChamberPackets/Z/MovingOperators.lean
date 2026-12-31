module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.FixedTimePacketBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.PhysicalSpaceOperators
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.WholeSpaceKernelsForViscousPlay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Zones
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.PacketAlgebra


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function Filter Metric

namespace PressureFeedback.ChamberPackets.Z

open scoped FastNormed FastVector FastPacket ContDiff Topology

-- For uniformity the readiness hypothesis (and vector space assumptions
-- on outputs) may be in scope even on intermediate lemmas not needing them.

/-!
## Kernel estimates under a movement

Work in physical space. In auxiliary directions a family of
kernel sources is assumed to have QC **after movement**, that is,
when differentiating after a compactly supported spatial shift
which may also depend on the parameters. The shift starts at zero; its Jacobian is
QC small, at the microscopic scale. Then this type of QC estimate
survives application of the kernel (move the output by the same
shift). The key bound is `moving_aux`, absorbing feedback at
the microscopic scale.

This is an operator-theoretic step, used later both for horizontal-
angular QC estimates (where we also shift the observation point) and
for detecting the suppression of distant angles.
-/

section Conjugate

section

variable {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Purely parametric QC at zero. -/
abbrev AtZero (p : CostBounds) (k : ℕ) (g : ι → B) (u : R3 × B → E) :=
  QC p k p.T (extra g) u univ {0}

private abbrev Fine (p : CostBounds) (k : ℕ) (g : ι → B) (u : R3 × B → E) :=
  QC (micro p) k p.T (extra g) u univ {0}

/-- A movement for use with `Kernel.moving`. Note the order of
operations: kernel in space (at fixed parameter); move in space;
take parameter derivatives. -/
structure Movement (p : CostBounds) (g : ι → B) (δ : R3 × B → R3) : Prop where
  family : Family δ (reach p)
  start : slice δ 0 = 0
  small : QC (micro p) 390 p.T (extra g) (jac δ) univ {0} (p.a 700.0000001)⁻¹

def moved (δ : R3 × B → R3) (u : R3 × B → E) (z : R3 × B) : E := u (z.1 + δ z, z.2)

variable {p : CostBounds} {g : ι → B} {δ : R3 × B → R3}

theorem Movement.smooth (hd : Movement p g δ) {u : R3 × B → E} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (moved δ u) :=
  hu.comp ((contDiff_fst.add hd.family.smooth).prodMk contDiff_snd)

theorem Family.jac_zero {u : R3 × B → E} {r} (h : Family u r) {x}
    (hx : x ∉ closedBall 0 r) (b) : jac u (x, b) = 0 := by
  have hz : slice u b =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using h.zero hy _
  exact hz.fderiv_eq.trans (by simp)

theorem Movement.regular (hd : Movement p g δ) :
    ∀ᶠ b in 𝓝 (0 : B), ∀ x : R3, ((1 : M3) + jac δ (x, b)).det ≠ 0 := by
  let A (z : R3 × B) := (1 : M3) + jac δ z
  have hc : Continuous A := continuous_const.add (smooth_jac hd.family.smooth).continuous
  have h (x : R3) : ∀ᶠ z in 𝓝 (x, 0), (A z).det ≠ 0 :=
    (ContinuousLinearMap.continuous_det.comp hc).continuousAt.eventually_ne
      (by simp [A, jac, hd.start])
  filter_upwards [compact_tube (isCompact_closedBall (0 : R3) (reach p)) (fun x _ => h x)] with b hb
  intro x
  by_cases hx : x ∈ closedBall 0 (reach p)
  · exact hb x hx
  · simp [hd.family.jac_zero hx b]

variable [p.Ready] {k : ℕ} {A : ℝ}

private theorem finite_fine [Finite ι] {u : R3 × B → E} (h : Family u (reach p)) :
    ∃ C, Fine p k g u C := by
  refine exists_qc h.smooth fun l => ?_
  have ht := (h.dirs (extra g) l).test 0
  exact ⟨_, (contDiff_bc (ht.smooth.of_le (nat_le_infty _)) ht.compact).jetOn.holder
    convex_univ (by constructor <;> norm_num) valid_micro.pos⟩

private theorem fine_cofac (hd : Movement p g δ) (hk : k ≤ 390) :
    Fine p k g (fun z => cofac (jac δ z)) (p.a 700.00000009)⁻¹ := by
  simp_rw [cofac, ← linAdj_add, ← adjug₃CLM_self]
  have h := hd.small.order hk
  apply ((h.map _).add (h.bilin _ h)).weaken
  spend [linAdj_norm, norm_adjug₃CLM_le (𝕜 := ℝ)]

private theorem fine_transp (hd : Movement p g δ) (hk : k ≤ 390) :
    Fine p k g (fun z => transp (jac δ z)) (p.a 700.00000009)⁻¹ :=
  ((hd.small.order hk).map (transpCLM ℝ)).weaken
    (by spend [norm_transpCLM_le (m := 3) (n := 3) (𝕜 := ℝ)])

variable [RatesCZ p] [KernelTheory] {u : R3 × B → R3}

omit [KernelTheory] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem slice_apply {K : Op E} (b : B) :
    slice (applySlices K u) b = K (slice u b) := rfl

private theorem fine_H (hk : k ≤ 390) (hu : Family u (reach p))
    (h : Fine p k g u A) :
    Fine p k g (applySlices H u) (p.L ^ 2 / 2 * A) := by
  refine ⟨by spend [h.nonneg], hu.smooth_H, fun l hl b hb => ?_⟩
  rw [hu.dirs_H, slice_apply, mul_left_comm]
  exact cz_H valid_micro ((hu.dirs _ _).test b) ((hu.dirs _ _).supp b) (by omega) (h.bound l hl b hb)

private theorem fine_W (hk : k ≤ 390) (hu : Family u (reach p))
    (h : Fine p k g u A) :
    Fine p (k + 1) g (applySlices W u) (p.a 880.2 * A) := by
  refine ⟨by spend [h.nonneg], hu.smooth_W, fun l hl b hb => ?_⟩
  rw [hu.dirs_W, slice_apply, mul_left_comm]
  exact cz_W valid_micro ((hu.dirs _ _).test b) ((hu.dirs _ _).supp b) (by omega) (h.bound l hl b hb)

omit [RatesCZ p] [p.Ready] in
private theorem moving_feedback (hu : Family u (reach p)) (hd : Movement p g δ)
    (G : R3 × B → R3)
    (hG : ∀ z, G z = feed (jac δ z) (moved δ u z) (moved δ (applySlices H u) z)) :
    ∀ b x,
      moved δ (applySlices W u) (x, b) = applySlices W G (x, b) ∧
      moved δ (applySlices H u) (x, b) = applySlices H G (x, b) -
        transp (jac δ (x, b)) (moved δ (applySlices H u) (x, b)) := by
  intro b
  let φ := id + slice δ b
  have hs := hd.family.test b
  have hc : HasCompactSupport (φ - id) := by simpa [φ] using hs.compact
  have hj x : 1 + jac δ (x, b) = fderiv ℝ φ x := by
    rw [fderiv_add (differentiableAt_id) (hs.diff x), fderiv_id]
    rfl
  obtain ⟨hw, hh⟩ := feedback (φ := φ) (hu.test b) (contDiff_id.add hs.smooth) hc
    (g := slice G b) (e := slice (jac δ) b) hj (fun x => hG (x, b))
  exact fun x => ⟨congrFun hw x, hh x⟩

private theorem moving_aux [Finite ι] (hu : Family u (reach p)) (hd : Movement p g δ)
    (hk : k ≤ 390) (h : Fine p k g (moved δ u) A) :
    Fine p k g (moved δ (applySlices H u)) (2 * (p.L ^ 3 * A)) ∧
    Fine p (k + 1) g (moved δ (applySlices W u)) (p.a 880.3 * A) := by
  let v := moved δ u
  let Y := moved δ (applySlices H u)
  let G z := feed (jac δ z) (v z) (Y z)
  let T z := transp (jac δ z) (Y z)
  have hE := moving_feedback hu hd G (fun _ => rfl)
  have ha := h.nonneg
  have hs := hd.smooth hu.smooth_H
  have hC := fine_cofac hd hk
  have hD := fine_transp hd hk
  have tF : Family T (reach p) := by
    refine ⟨hD.smooth.clm_apply hs, fun b x hx => ?_⟩
    by_contra hn
    apply hx
    simp [slice, T, hd.family.jac_zero hn, transp_zero]
  have gF : Family G (reach p) := by
    refine ⟨(h.smooth.add (hC.smooth.clm_apply (h.smooth.add hs))).sub tF.smooth, fun b x hx => ?_⟩
    by_contra hn
    apply hx
    simp [slice, G, hd.family.jac_zero hn, feed_zero, v, moved, hd.family.zero hn, hu.zero hn]
  -- Feedback: Y = applySlices H G − T.
  have recovers {a d} (gQ : Fine p k g G a) (tQ : Fine p k g T d) :
      Fine p k g Y (p.L ^ 2 / 2 * a + d) := by
    have hY : Y = applySlices H G - T := funext fun z => (hE z.2 z.1).2
    rw [hY]
    exact (fine_H hk gF gQ).sub tQ
  have liftG {c} (hy : Fine p k g Y c) :
      Fine p k g G (16 * A + c / p.a 700.00000008) := by
    apply ((h.add (hC.clm_apply (h.add hy))).sub (hD.clm_apply hy)).weaken
    spend [ha, hy.nonneg]
  -- Obtain finiteness using the same identity: both auxiliary
  -- sources have compact support in space. Then absorb.
  have hy : Fine p k g Y (2 * (p.L ^ 3 * A)) := by
    apply QC.priceTest.absorb_half
    · obtain ⟨c, gQ⟩ := finite_fine (g := g) (k := k) gF
      obtain ⟨d, tQ⟩ := finite_fine (g := g) (k := k) tF
      exact ⟨_, recovers gQ tQ⟩
    · intro c _ hy
      apply (recovers (liftG hy) (hD.clm_apply hy)).weaken
      spend [ha, hy.nonneg]
  have hW : moved δ (applySlices W u) = applySlices W G := funext fun z => (hE z.2 z.1).1
  rw [hW]
  exact ⟨hy, (fine_W hk gF (liftG hy)).weaken (by spend [ha])⟩

end

/-! ### Kernels suited to the movement method -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The properties we need of each of the three whole-space operators.
Between orders k and l we can use a single argument for all of them. -/
structure Kernel (p : CostBounds) (k l : ℕ) (K : Op E) : Prop extends Acts K where
  lower : k ≤ 390
  upper : l ≤ 391
  good_joint {B} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {f : ℝ → R3 × B → R3} (hf : Good f)
      {U : Set R3} (hc : IsCompact U) (hs : ∀ t b, support (slice (f t) b) ⊆ U) :
    Good (fun t => applySlices K (f t))
  sharp {f} (hf : Test f) (hc : support f ⊆ closedBall 0 (reach p)) {A}
      (ha : Sharp p k f A) :
    Sharp p l (K f) (p.a 880.2 * A)
  moving {B ι} [NormedAddCommGroup B] [NormedSpace ℝ B] [Finite ι]
      {g : ι → B} {δ} (hd : Movement p g δ) {u} (hu : Family u (reach p)) {A}
      (h : AtZero p k g (moved δ u) A) :
    AtZero p l g (moved δ (applySlices K u)) (p.a 880.81 * A)

variable {p : CostBounds} {k l : ℕ}

variable {K : Op E}

theorem Kernel.good [CompleteSpace E] (hK : Kernel p k l K)
    {f : ℝ → R3 → R3} (hf : Good f)
    {U : Set R3} (hc : IsCompact U) (hs : ∀ t, support (f t) ⊆ U) :
    Good (fun t => K (f t)) :=
  (hK.good_joint (hf.comp (.of_contDiff contDiff_fst)) hc (fun t _ => hs t)).comp
    (Good.id.prodMk (.const (0 : ℝ)))

theorem Kernel.good_seen [CompleteSpace E] (hK : Kernel p k l K)
    {X} (hx : Moves X)
    {f : ℝ → R3 → R3} (hf : Good f)
    {U : Set R3} (hc : IsCompact U) (hs : ∀ t, support (f t) ⊆ U) :
    Good (fun t => seen K (X t) (f t)) := by
  obtain ⟨_, hc', hs'⟩ := hx.inv_support hc hs
  exact (hK.good (hf.comp hx.good_inv) hc' hs').comp hx.good

theorem Kernel.smooth_joint (hK : Kernel p k l K)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {f : R3 × B → R3} {r} (hf : Family f r) :
    ContDiff ℝ ∞ (applySlices K f) :=
  (hK.good_joint (.of_contDiff hf.smooth) (isCompact_closedBall ..) (fun _ => hf.supp)).smooth 0

variable [p.Ready] [RatesCZ p] [KernelTheory]

theorem kernel_W (hk : k ≤ 390) : Kernel p k (k + 1) W where
  toActs := acts_W
  lower := hk
  upper := by omega
  good_joint hf _ hc hs := hf.newtonDiv_joint hc hs 0
  sharp hf hc _ ha := cz_W .self hf hc (by omega) ha
  moving hd _ hu _ h :=
    (qc_from_micro (by omega) (moving_aux hu hd hk (qc_micro h)).2).weaken (by spend [h.nonneg])

theorem kernel_H (hk : k ≤ 390) : Kernel p k k H where
  toActs := acts_H
  lower := hk
  upper := by omega
  good_joint hf _ hc hs :=
    ((kernel_W (p := p) hk).good_joint hf hc hs).jac.map (sharpCLM 3)
  sharp hf hc _ ha := (cz_H .self hf hc (by omega) ha).weaken (by spend [ha.nonneg univ_nonempty])
  moving hd _ hu _ h :=
    (qc_from_micro (by omega) (moving_aux hu hd hk (qc_micro h)).1).weaken (by spend [h.nonneg])

theorem kernel_P (hk : k ≤ 390) : Kernel p k k P where
  toActs := acts_P
  lower := hk
  upper := by omega
  good_joint hf _ hc hs := hf.add ((kernel_H (p := p) hk).good_joint hf hc hs)
  sharp hf hc _ ha := (cz_P .self hf hc (by omega) ha).weaken (by spend [ha.nonneg univ_nonempty])
  moving hd _ hu _ h :=
    (h.add (qc_from_micro (by omega) (moving_aux hu hd hk (qc_micro h)).1)).weaken
      (by spend [h.nonneg])

end Conjugate

/-!
## Wall to physical space

Ordinary Hölder calculus for pushing and pulling along a label map with
`Airspace` bounds, hence localized to the wall. To pull physical fields
we may first clip the image map; to push wall fields we clip and mask
the inverse map.
-/

section Air

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : CostBounds} [p.Ready] {c : Camera p}
variable {k : ℕ} {A : ℝ}

/-- Sufficient control of a map for E composition to order up to 397. -/
structure Route (p : CostBounds) (f : R3 → R3) : Prop where
  smooth : ContDiff ℝ ∞ f
  sharp : Sharp p 397 (fderiv ℝ f) (p.a 880.4)

theorem Route.on {f} (hf : Route p f) {S U : Set R3}
    (hm : MapsTo f S U) (hk : k ≤ 397) {g : R3 → E}
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ p.V⁻¹)
    (h : HolderJetOn k (1 / 2) r g U A) :
    HolderJetOn k (1 / 2) r (g ∘ f) S (p.a 880.401 * A) :=
  chart_transfer h hf.smooth (hf.sharp.order (by omega)) (by omega) hm hr hr'
    (by spend []) (by spend [])

theorem Route.comp {f} (hf : Route p f) (hk : k ≤ 397)
    {g : R3 → E} (h : Sharp p k g A) : Sharp p k (g ∘ f) (p.a 880.401 * A) :=
  hf.on (mapsTo_univ ..) hk (by spend []) le_rfl h

theorem route_of_jet {f : R3 → R3} (hs : ContDiff ℝ ∞ f)
    (hf : JetBoundOn 500 1 1 f univ (p.a 880.3)) :
    Route p f where
  smooth := hs
  sharp := by
    have h₀ := (hf.order (show 397 + 1 + 1 ≤ 500 by decide)).holder convex_univ
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num) one_pos
    apply ((h₀.fderiv one_pos).shrink (by norm_num) (by spend [])).weaken
    push_cast
    spend []

/-- Part of the wall available for inputs and outputs. -/
abbrev port (c : Camera p) := closedBall (0 : R3) (1.77 * c.radius)

omit [p.Ready] in
theorem e_port (hc : c.Ok) {x} (hx : x ∈ c.C 1000) : c.e x ∈ port c :=
  mem_closedBall_zero_iff.mpr (hc.inside_of_le hx (by norm_num))

omit [p.Ready] in
theorem push_port (hc : c.Ok) {g : R3 → E} (hs : support g ⊆ c.C 1000) :
    support (c.push g) ⊆ port c := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hc.push_support g hx
  exact e_port hc (hs hy)

/-- Geometric bounds on one configuration at one time. -/
structure Gate (c : Camera p) (Y : R3 → R3) : Prop where
  ok : c.Ok
  air : Airspace c Y
  smooth : ContDiff ℝ ∞ Y
  smooth_inv : ContDiff ℝ ∞ (invFun Y)
  left : LeftInverse (invFun Y) Y
  right : RightInverse (invFun Y) Y
  det (x) : (fderiv ℝ Y x).det ≠ 0

omit [p.Ready] in
theorem gate_of_moves (hc : c.Ok) {Y} (hy : Moves Y) {t} (ha : Airspace c (Y t)) :
    Gate c (Y t) :=
  ⟨hc, ha, hy.good.smooth t, hy.good_inv.smooth t, hy.left t, hy.right t,
    fun x => (hy.det_pos t x).ne'⟩

/-- Clip through a little past the port. -/
def glass (c : Camera p) (Y : R3 → R3) : R3 → R3 :=
  c.wall.shutter 1.79 1.80 0 • Y

namespace Gate

variable {Y : R3 → R3} (h : Gate c Y)
include h

private abbrev outer (c : Camera p) := closedBall (0 : R3) (1.80 * c.radius)

private theorem shutter_jet {a b : ℝ} (ha : 0 ≤ a) (hab : a + 0.001 ≤ b) :
    JetBoundOn 500 1 1 (c.wall.shutter a b 0) univ p.L := by
  have j := (Wall.shutter_holder (w := c.wall) h.ok.radius.1 ha (show a < b by linarith)
    (show 500 ≤ 501 by decide) 0).jetOn
  exact ((j.scale (show (1 : ℝ) ≤ 2 ^ 40 by norm_num)).shrink (by linarith)).weaken
    (by spend [])

private theorem glass_jet {f} (jf : JetBoundOn 500 1 1 f (outer c) (p.a 880)) :
    JetBoundOn 500 1 1 (glass c f) univ (p.a 880.1) := by
  intro x _
  by_cases hx : x ∈ outer c
  · exact ((h.shutter_jet (by norm_num) (by norm_num) x trivial).smul (jf x hx)).weaken
      (by spend [])
  · refine (JetBoundAt.zero.weaken (by spend [])).congr ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    have hy' := (not_le.mp (mt mem_closedBall_zero_iff.mpr hy)).le
    simp [glass, Wall.shutter_zero h.ok.wall_pos
      (by norm_num : (0 : ℝ) ≤ 1.79) (by norm_num : (1.79 : ℝ) < 1.80) 0 hy']

theorem route_glass : Route p (glass c Y) :=
  route_of_jet ((c.wall.shutter_good ..).smooth 0 |>.smul h.smooth)
    ((h.glass_jet h.air.jet).weaken (by spend []))

omit [p.Ready] in
private theorem glass_eq_near (f) {x} (hx : ‖x‖ < 1.79 * c.radius) :
    glass c f =ᶠ[𝓝 x] f := by
  have eq := Wall.shutter_around (w := c.wall) h.ok.radius_pos
    (by norm_num : (1.79 : ℝ) < 1.80) 0 hx
  filter_upwards [eq] with y hy
  rw [glass, Pi.smul_apply', hy, Pi.one_apply, one_smul]

omit [p.Ready] in
theorem glass_eq {x} (hx : x ∈ port c) : glass c Y x = Y x :=
  (h.glass_eq_near Y ((mem_closedBall_zero_iff.mp hx).trans_lt
    (mul_lt_mul_of_pos_right (by norm_num) h.ok.radius_pos))).self_of_nhds

/-- The inverse map has jet control when over the wall, so can push
wall-supported fields with jet control without a cutoff. -/
private theorem jet_export {f : R3 → E}
    (hf : JetBoundOn 500 1 1 f univ (p.a 880.1))
    (hz : ∀ x, x ∉ outer c → f x = 0) :
    JetBoundOn 500 1 1 (f ∘ invFun Y) univ (p.a 880.3) := by
  intro x _
  by_cases hx : invFun Y x ∈ outer c
  · have hx' := mem_closedBall_zero_iff.mp hx
    have j : JetBoundAt 500 1 1 (invFun Y) x (p.a 880.2) := by
      refine ((h.air.jet _ hx).rightInverse_unit
        ((h.smooth_inv.of_le (nat_le_infty _)).contDiffAt) (Eventually.of_forall h.right)
        ?_ (h.air.inv hx') (by spend [])).weaken ?_
      · intro v
        rw [← mul_apply_eq_comp, mat_inverse_mul (h.det _), one_apply_eq_self]
      · spend [hx', h.ok.radius.1, h.ok.radius.2]
    exact ((hf _ trivial).comp_unit j).weaken (by rw [max_eq_right (by spend [])]; spend [])
  · refine (JetBoundAt.zero.weaken (by spend [])).congr ?_
    filter_upwards [h.smooth_inv.continuous.continuousAt
      (isClosed_closedBall.isOpen_compl.mem_nhds hx)] with y hy
    exact hz _ hy

private def back (c : Camera p) (Y : R3 → R3) := glass c id ∘ invFun Y

private theorem route_back : Route p (back c Y) := by
  refine route_of_jet (((c.wall.shutter_good ..).smooth 0 |>.smul contDiff_id).comp h.smooth_inv)
    (h.jet_export (h.glass_jet ?_) ?_)
  · intro x hx
    exact JetBoundAt.id.weaken (by
      rw [max_eq_right zero_le_one]
      spend [mem_closedBall_zero_iff.mp hx, h.ok.radius.1, h.ok.radius.2])
  · intro x hx
    exact ((Wall.shutter_kept (w := c.wall) h.ok.radius_pos (by norm_num)
      (by norm_num : (1.79 : ℝ) < 1.80)).smul (fun _ => id)) 0 x
      (not_le.mp (mt mem_closedBall_zero_iff.mpr hx))

variable {m : R3 → E}

/-- E control exports through the whole port. For this we DO use
cutoffs so Hölder estimates are global. -/
theorem export_sharp (hk : k ≤ 397)
    (hm : support m ⊆ port c) (ha : Sharp p k m A) :
    Sharp p k (m ∘ invFun Y) (p.a 880.41 * A) := by
  let b := c.wall.shutter 1.77 1.78 0
  have hp : 0 < c.wall.D := h.ok.wall_pos
  have hb := Wall.shutter_kept hp (by norm_num) (by norm_num : (1.77 : ℝ) < 1.78)
  have jb : JetBoundOn 500 1 1 (b ∘ invFun Y) univ (p.a 880.3) := by
    apply h.jet_export ((h.shutter_jet (by norm_num) (by norm_num)).weaken (by spend []))
    exact fun x hx => hb 0 x ((mul_lt_mul_of_pos_right (by norm_num) hp).trans
      (not_le.mp (mt mem_closedBall_zero_iff.mpr hx)))
  have eq : m ∘ invFun Y = (b ∘ invFun Y) • (m ∘ back c Y) := by
    funext x
    have he : back c Y x = invFun Y x ∨ b (invFun Y x) = 0 := by
      by_cases hx : 1.78 * c.wall.D < ‖invFun Y x‖
      · exact .inr (hb 0 _ hx)
      exact .inl (h.glass_eq_near id ((not_lt.mp hx).trans_lt
        (mul_lt_mul_of_pos_right (by norm_num) hp))).self_of_nhds
    simp only [comp_apply, Pi.smul_apply']
    calc
      _ = b (invFun Y x) • m (invFun Y x) := by
        by_cases hx : m (invFun Y x) = 0
        · rw [hx, smul_zero]
        have bx : b (invFun Y x) = 1 := Wall.shutter_one hp (by norm_num) _
          (mem_closedBall_zero_iff.mp (hm hx))
        rw [bx, one_smul]
      _ = _ := by rcases he with he | he <;> simp [he]
  have sb : Sharp p k (b ∘ invFun Y) (p.a 880.4) := by
    have sh := (jb.order (show 397 + 1 ≤ 500 by decide)).holder convex_univ
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num) one_pos
    exact ((sh.order hk).shrink (by norm_num) (by spend [])).weaken (by push_cast; spend [])
  rw [eq]
  exact (sb.smul (h.route_back.comp hk ha)).weaken (by spend [ha.nonneg univ_nonempty])

omit [NormedSpace ℝ E] in
theorem export_reach (hm : support m ⊆ port c) :
    support (m ∘ invFun Y) ⊆ closedBall 0 (reach p) := by
  intro x hx
  have hx' := mem_closedBall_zero_iff.mp (hm hx)
  have hy := h.air.jet (invFun Y x) (mem_closedBall_zero_iff.mpr
    (hx'.trans (mul_le_mul_of_nonneg_right (by norm_num) h.ok.radius_pos.le)))
  rw [mem_closedBall_zero_iff, ← h.right x]
  exact hy.norm_le.trans (by spend [])

open ContinuousLinearMap in
theorem export_gradient (hk : k ≤ 397) (hs : ContDiff ℝ ∞ m)
    (hm : support m ⊆ port c) (ha : Sharp p k (fderiv ℝ m) A) :
    Sharp p k (fderiv ℝ (m ∘ invFun Y)) (p.a 880.42 * A) := by
  have hd : support (fderiv ℝ m) ⊆ port c :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ..).trans
      (closure_minimal hm isClosed_closedBall))
  have eq : fderiv ℝ (m ∘ invFun Y) = fun x =>
      ((fderiv ℝ m ∘ invFun Y) x).comp (fderiv ℝ (back c Y) x) := by
    funext x
    rw [comp_apply, fderiv_comp x (hs.differentiable (by simp) _)
      (h.smooth_inv.differentiable (by simp) _)]
    by_cases hx : fderiv ℝ m (invFun Y x) = 0
    · simp [hx]
    have he : back c Y =ᶠ[𝓝 x] invFun Y := (h.glass_eq_near id
      ((mem_closedBall_zero_iff.mp (hd hx)).trans_lt
        (mul_lt_mul_of_pos_right (by norm_num) h.ok.radius_pos))).comp_tendsto
          h.smooth_inv.continuous.continuousAt
    rw [he.fderiv_eq]
  rw [eq]
  exact ((h.export_sharp hk hd ha).bilin_one (compL ℝ R3 R3 E)
    (norm_compL_le ..) (h.route_back.sharp.order hk)).weaken
    (by spend [ha.nonneg univ_nonempty])

theorem test (hs : ContDiff ℝ ∞ m) (hm : support m ⊆ port c) :
    Test (m ∘ invFun Y) :=
  .ball (hs.comp h.smooth_inv) (h.export_reach hm)

theorem response {l} {K : Op E} (hK : Kernel p k l K)
    {m : R3 → R3} (hs : ContDiff ℝ ∞ m)
    (hm : support m ⊆ port c) (ha : Sharp p k m A) :
    Sharp p l (K (m ∘ invFun Y)) (p.a 880.42 * A) :=
  (hK.sharp (h.test hs hm) (h.export_reach hm)
    (h.export_sharp (hK.lower.trans (by decide)) hm ha)).weaken
      (by spend [ha.nonneg univ_nonempty])

end Gate

end Air

/-!
## Exact estimates at a single angle

These do not need the QC geometry assumptions. In addition to
supremum and E bounds, we give the vent change-of-frame identity.
-/

section Vent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : CostBounds} [p.Ready] {c : Camera p}

def window (i : ℝ) := i ∈ Icc (80 : ℝ) 800

variable {i : ℝ}

theorem win : window 800 := ⟨by norm_num, le_rfl⟩

theorem window.level (hi : window i) : i ∈ levels :=
  ⟨le_trans (by norm_num) hi.1, hi.2.trans (by norm_num)⟩

theorem window.support (hi : window i) (hc : c.Ok) :
    Function.support (c.C.cut i) ⊆ c.C 810 :=
  hc.C.support hi.level (by linarith [hi.2, p.tick_le])

theorem window.outer (hi : window i) (hc : c.Ok) :
    Function.support (c.C.cut i) ⊆ c.C 1000 :=
  (hi.support hc).trans (hc.C.mono (by norm_num))

omit [p.Ready] in
theorem cut_smooth {n : Nest} (hn : n.Ok c) (hi : i ∈ levels) :
    ContDiff ℝ ∞ (n.cut i) :=
  smooth_slice (hn.ultra hi).smooth 0

theorem cut_sharp {n : Nest} (hn : n.Ok c) (hi : i ∈ levels) :
    Sharp p 400 (n.cut i) (p.a 815.1) :=
  ((hn.ultra hi).sharp (by spend []) 0).weaken (by spend [])

/-- Physical to flat labels through a core output mask. -/
def query (c : Camera p) (i : ℝ) (Y : R3 → R3) (w : R3 → E) (x : R3) : E :=
  c.C.cut i x • w (Y (c.e x))

section

variable {Y : R3 → R3} {w : R3 → E} {A B : ℝ} {k l : ℕ}

theorem Gate.query_sharp (h : Gate c Y) (hi : window i) (hk : k ≤ 397)
    (hw : Sharp p k w A) :
    Sharp p k (query c i Y w) (p.a 880.43 * A) := by
  have e : query c i Y w = c.C.cut i • ((w ∘ glass c Y) ∘ c.e) := by
    funext x
    simp only [query, Pi.smul_apply', comp_apply]
    by_cases hx : c.C.cut i x = 0
    · simp [hx]
    rw [h.glass_eq (e_port h.ok (hi.outer h.ok hx))]
  rw [e]
  exact (((cut_sharp h.ok.C hi.level).order (hk.trans (by decide))).smul
    ((h.route_glass.comp hk hw).comp_e h.ok.toChartOk (by omega) (mapsTo_univ ..))).weaken
      (by spend [hw.nonneg univ_nonempty])

variable [KernelTheory] {X : ℝ → R3 → R3}
  {m : R3 → R3} {t : ℝ}

omit [KernelTheory] [p.Ready] in
private theorem push_test (hc : c.Ok) (hm : ContDiff ℝ ∞ m) (hs : support m ⊆ c.C 1000) :
    Test (c.push m) :=
  .ball (hc.smooth_push hm) (push_port hc hs)

omit [p.Ready] in
theorem vent_eq (hc : c.Ok) (hx : Moves X) (hm : ContDiff ℝ ∞ m)
    (hs : support m ⊆ c.C 1000) (x) :
    c.vent (X t) m x = c.C.cut 800 x • seen P (X t) (c.push m) (c.e x) := by
  rw [Camera.vent, project_seen (push_test hc hm hs) hx]

theorem vent_test (hc : c.Ok) (hx : Moves X) (hm : ContDiff ℝ ∞ m)
    (hs : support m ⊆ c.C 1000) (t) :
    Test (c.vent (X t) m) where
  smooth := by
    rw [funext (vent_eq hc hx hm hs)]
    exact (cut_smooth hc.C win.level).smul
      (((acts_P.seen hx t).smooth (push_test hc hm hs)).comp hc.e)
  compact := .of_support_subset_isCompact hc.compact (fun x h =>
    win.outer hc fun he => h (by simp [Camera.vent, he]))

variable [RatesCZ p]

theorem vent_sharp (hc : c.Ok) (hx : Moves X) (h : Airspace c (X t))
    (hk : k ≤ 390) (hm : ContDiff ℝ ∞ m) (hs : support m ⊆ c.C 500)
    (hb : Sharp p k m B) :
    ContDiff ℝ ∞ (c.vent (X t) m) ∧ Sharp p k (c.vent (X t) m) (p.a 882 * B) := by
  have h₀ := gate_of_moves hc hx h
  have hs' : support m ⊆ c.C 1000 := hs.trans (hc.C.mono (by norm_num))
  refine ⟨(vent_test hc hx hm hs' t).smooth, ?_⟩
  rw [funext (vent_eq hc hx hm hs')]
  have hp := h₀.response (kernel_P hk) (hc.smooth_push hm) (push_port hc hs')
    (hb.push hc.toChartOk (by omega) (mapsTo_univ ..))
  exact (h₀.query_sharp win (by omega) hp).weaken (by spend [hb.nonneg univ_nonempty])

theorem vent_sup (hc : c.Ok) (hx : Moves X) (h : Airspace c (X t))
    (hk : k ≤ 390) (hm : ContDiff ℝ ∞ m) (hs : support m ⊆ c.C 500)
    (hb : Sharp p k m B) (ha : ∀ x, ‖m x‖ ≤ A) (hba : B ≤ p.V * A) (x) :
    ‖c.vent (X t) m x‖ ≤ p.L ^ 2 * A := by
  have h₀ := gate_of_moves hc hx h
  have hs' : support m ⊆ c.C 1000 := hs.trans (hc.C.mono (by norm_num))
  have ha' (y) : ‖c.push m y‖ ≤ A := by
    by_cases hy : c.push m y = 0
    · rw [hy, norm_zero]; exact (norm_nonneg _).trans (ha y)
    obtain ⟨z, hz, rfl⟩ := hc.push_support m hy
    rw [hc.push_e _ (hs' hz)]
    exact ha _
  have hc' := push_port hc hs'
  have sup := cz_sup (h₀.test (hc.smooth_push hm) hc') (h₀.export_reach hc')
    ((h₀.export_sharp (by omega) hc' (hb.push hc.toChartOk (by omega) (mapsTo_univ ..))).weaken
      (by spend [hba, ha x, hb.nonneg univ_nonempty]))
    (fun _ => ha' _) (X t (c.e x))
  rw [vent_eq hc hx hm hs', norm_smul, Real.norm_eq_abs]
  have hz := hc.C.mem win.level x
  rw [abs_of_nonneg hz.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans sup

end

private theorem feed_rewrite {e B : M3} {f g z : R3} (hB : 1 + e = B)
    (hz : B z = f + g) :
    feed e f g =
      transp B f - (transp B * B - B.det • 1) z := by
  rw [feed_alt hB, ← hz, ← mul_apply_eq_comp, adjug_mul_self,
    sub_apply, mul_apply_eq_comp, hz, map_add]
  abel

private theorem mul_inv (A : M3) (hd : A.det ≠ 0) (v : R3) : A (A.inverse v) = v := by
  rw [← mul_apply_eq_comp, mat_mul_inverse hd, one_apply_eq_self]

theorem vent_change [KernelTheory] (hc : c.Ok) {Y X}
    (hY : Moves Y) (hX : Moves X)
    {t} {B : R3 → M3} (hB : ContDiff ℝ ∞ B)
    (hb : ∀ x, x ∉ c.C 500 → B x = 1)
    (hb' : ∀ x, c.push (B - 1) x + 1 =
      (fderiv ℝ (X t) x) * (fderiv ℝ (Y t) x).inverse)
    {m} (hm : ContDiff ℝ ∞ m) (h : support m ⊆ c.C 500) :
    ∃ z : R3 → R3, ContDiff ℝ ∞ z ∧ HasCompactSupport z ∧
      (∀ x, B x (z x) = c.vent (X t) (fun y => transp (B y).inverse (m y)) x) ∧
      ∀ x, (B x).det • z x = c.vent (Y t)
        (fun y => m y - (transp (B y) * B y - (B y).det • 1) (z y)) x := by
  let e := c.push (B - 1)
  have sub : c.C 500 ⊆ c.C 1000 := hc.C.mono (by norm_num)
  have he (x) (hx : x ∈ c.C 1000) : 1 + e (c.e x) = B x := by
    simp [e, hc.push_e _ hx]
  have he' x := (add_comm 1 (e x)).trans (hb' x)
  have hd (x) : (B x).det ≠ 0 := by
    by_cases hx : x ∈ c.C 500
    · rw [← he x (sub hx), he', mat_det_mul, det_inverse]
      exact (mul_pos (hX.det_pos t _) (inv_pos.mpr (hY.det_pos t _))).ne'
    · simp [hb x hx]
  have hi : ContDiff ℝ ∞ (fun x => (B x).inverse) :=
    contDiff_iff_contDiffAt.mpr fun x => (contDiffAt_inverse (hd x)).comp x hB.contDiffAt

  -- Project the covector-transformed source; transform the output as a vector.
  let f x := transp (B x).inverse (m x)
  have sf : ContDiff ℝ ∞ f := ((transpCLM ℝ).contDiff.comp hi).clm_apply hm
  have cf : support f ⊆ c.C 500 := fun x hx => h fun h0 => hx (by simp [f, h0])
  let z x := (B x).inverse (c.vent (X t) f x)
  have tv := vent_test hc hX sf (cf.trans sub) t
  have sz : ContDiff ℝ ∞ z := hi.clm_apply tv.smooth
  have cz : HasCompactSupport z := .of_support_subset_isCompact tv.compact fun x hx =>
    subset_tsupport _ (fun h0 => hx (by simp [z, h0]))
  have hz x : B x (z x) = c.vent (X t) f x := mul_inv _ (hd _) _
  refine ⟨z, sz, cz, hz, ?_⟩

  -- Effective source agrees after pushing, since the perturbation's
  -- support is inside the observation window.
  let g x := m x - (transp (B x) * B x - (B x).det • 1) (z x)
  have sg : ContDiff ℝ ∞ g :=
    hm.sub (((((transpCLM ℝ).contDiff.comp hB).mul hB).sub
      ((contDiff_det.comp hB).smul contDiff_const)).clm_apply sz)
  have cg : support g ⊆ c.C 500 := by
    intro x hx
    by_contra hn
    have h0 : m x = 0 := by_contra fun h' => hn (h h')
    exact hx (by simp [g, hb x hn, h0])
  have push y : c.push g y = feed (e y) (c.push f y) (seen H (X t) (c.push f) y) := by
    by_cases hy : y ∈ c.e '' c.C 500
    · obtain ⟨x, hx, rfl⟩ := hy
      have key := hz x
      have one := (hc.C.one win.level (hc.C.mono (by norm_num : (500 : ℝ) ≤ 800) hx)).self_of_nhds
      rw [vent_eq hc hX sf (cf.trans sub), one, one_smul, P_seen hX] at key
      have tf : transp (B x) (f x) = m x := by
        unfold f
        rw [← mul_apply_eq_comp, ← transp_mul, mat_inverse_mul (hd x), transp_one,
          one_apply_eq_self]
      rw [feed_rewrite (he x (sub hx)) key, hc.push_e _ (sub hx), hc.push_e _ (sub hx), tf]
    · have cB : support (B - 1) ⊆ c.C 500 := by
        intro x hx
        by_contra hn
        exact hx (sub_eq_zero.mpr (hb x hn))
      have ez : e y = 0 := hc.push_vanish cB hy
      rw [ez, feed_zero, hc.push_vanish cf hy, hc.push_vanish cg hy]
  intro x
  change _ = c.vent (Y t) g x
  rw [vent_eq hc hY sg (cg.trans sub),
    feedback_proj (push_test hc sf (cf.trans sub)) hX hY he' push]
  have ev := hz x
  rw [vent_eq hc hX sf (cf.trans sub)] at ev
  calc
    _ = adjug (B x) (B x (z x)) := by rw [← mul_apply_eq_comp, adjug_mul_self]; simp
    _ = _ := by
      rw [ev, map_smul]
      by_cases hx : c.C.cut 800 x = 0
      · simp [hx]
      · rw [he x (win.outer hc hx)]

end Vent

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
