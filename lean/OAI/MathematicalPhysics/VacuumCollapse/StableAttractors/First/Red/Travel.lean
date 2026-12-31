module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.RaySizes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Cv -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Wind -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolvePace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns

-- internal

/-!
# Rays for nonperiodic (Wild) metrics

Treat ray evolution (global existence, covariance, jet stability) on
the punctured spacetime, parametrized with temporal speed equal to radius
and with frequency tracked. Wild suffices: temporal `C²` metric, uniform temporal
bound and scaled first derivatives. These hypotheses persist in suitable limits of
periodic metrics with non-fixed period (see Scales).

On bounded clock intervals an exponential speed estimate controls both
radius and frequency in both directions. Outgoing, the time coordinate
forces at least exponential growth of the radius. Thus the gentle-growth
condition gives exponential decay for the radiance factor used in transport.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter Function Topology
open RaySizes -- internal

section

variable {k : ℕ} {g : Met} {K : ℝ}

theorem Base.lower {s t : ℝ} (h : Base k s g K) (ht : t ≤ s) :
    Base k t g K := /-impl-/
  ⟨h.pos, h.one_le, h.has.lower ht, h.ub.lower ht, h.temp, h.bound⟩

end

-- begin internal

/-- Non-periodic metric with chosen bound. -/
private structure Mild (g : Met) (C : ℝ) : Prop where
  ok : ∀ x, x ≠ 0 → TemporalAt 2 g x
  size : ∀ x, x ≠ 0 → temporalSize (g x) ≤ C
  der : ∀ x, x ≠ 0 → len x * ‖fderiv ℝ g x‖ ≤ C

private theorem wild_iff {g : Met} : Wild g ↔ ∃ C, Mild g C :=
  ⟨fun ⟨o, C, e⟩ => ⟨C, o, fun x h => (e x h).1, fun x h => (e x h).2⟩,
   fun ⟨C, t⟩ => ⟨t.ok, C, fun x h => ⟨t.size x h, t.der x h⟩⟩⟩

private theorem mildBase (K : ℝ) :
    ∃ C, ∀ {k g}, Base k 6 g K → Mild g C := by
  obtain ⟨A, _, H⟩ := DSS.ub_embed 4 (Mat 4) 6 2 (by norm_num)
  refine ⟨max K (A*K), fun {k g} b => ?_⟩
  have d := H b.ub.2
  refine ⟨fun x hx => ⟨d.reg _ hx, (eventually_ne_nhds hx).mono b.temp⟩,
    fun x hx => (b.bound x hx).trans le_sup_left, fun x hx => le_sup_of_le_right ?_⟩
  simpa using d.bound 1 x (by decide) hx

-- end internal

theorem Base.wild {k : ℕ} {s K : ℝ} {g : Met}
    (hg : Base k s g K) (hs : 6 ≤ s) : Wild g := /-impl-/ by
  obtain ⟨_, m⟩ := mildBase K
  exact wild_iff.mpr ⟨_, m (hg.lower hs)⟩

section
open scoped Est

variable {g : Met}

-- begin internal

private theorem Mild.scale {C : ℝ} (h : Mild g C) {a : ℝ} (ha : 0 < a) :
    Mild (Gear.scale a g) C := by
  have ne {x} (hx : (x : X 4) ≠ 0) := smul_ne_zero ha.ne' hx
  constructor
  · intro x hx
    exact ⟨(h.ok _ (ne hx)).smooth.comp (f := (a • ·)) x (by fun_prop),
      (eventually_ne_nhds hx).mono fun y hy => (h.ok _ (ne hy)).temporal⟩
  · exact fun _ hx => h.size _ (ne hx)
  · intro x hx
    change len x * ‖fderiv ℝ (fun y => g (a • y)) x‖ ≤ C
    have d := h.der _ (ne hx)
    rw [len_smul, abs_of_pos ha] at d
    rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_left_comm, ← mul_assoc]
    exact d

-- end internal

theorem Wild.scale (hg : Wild g) {a : ℝ} (ha : 0 < a) :
    Wild (Gear.scale a g) := /-impl-/ by
  obtain ⟨C, h⟩ := wild_iff.mp hg
  exact wild_iff.mpr ⟨C, h.scale ha⟩

-- begin internal

variable {a b : ℝ}

private theorem field_scale (ha : 0 < a) (hb : 0 < b) (z) :
    rayField g (resize a b z) = resize a b (rayField (Gear.scale a g) z) := by
  obtain ⟨x, p⟩ := z
  have e := wind_stretch (g := g) ha hb x p
  apply Prod.ext
  · simp only [rayField, resize_eq, len_smul, abs_of_pos ha, Prod.smul_fst, e.1, mul_smul]
  · simp only [rayField, resize_eq, len_smul, abs_of_pos ha, Prod.smul_snd]
    rw [mul_comm, mul_smul, e.2, smul_comm]

private structure Speed (g : Met) (L : ℝ) : Prop where
  pos : 0 ≤ L
  bound : ∀ z ∈ rays, len (rayField g z).1 ≤ L * len z.1 ∧ len (rayField g z).2 ≤ L * len z.2

/-- Normalize radius and momentum separately; bound speeds on a compact set of jets. -/
private theorem speed (C : ℝ) : ∃ L, ∀ g, Mild g C → Speed g L := by
  have cp := isCompact_shell 3
  have cj := ((isCompact_temporal 3 C).prod (isCompact_closedBall (0 : Arr3 4) C)).prod cp
  obtain ⟨D, H⟩ := cj.bddAbove_image
    (f := fun u => max (len (uncurry gust u).1) (len (uncurry gust u).2)) (by
      rintro ⟨j, p⟩ ⟨⟨⟨t, _⟩, _⟩, e⟩
      have c := (gust_reg j t (ne_zero_of_mem_shell e)).continuousAt
      apply ContinuousAt.continuousWithinAt
      exact ((continuous_len.continuousAt.comp c.fst).max
        (continuous_len.continuousAt.comp c.snd)))
  have unit (g) (m : Mild g C) (x p) (hx : len x = 1) (hp : len p = 1) :
      max (len (rayField g (x, p)).1) (len (rayField g (x, p)).2) ≤ D := by
    have nx := ne_zero_of_mem_shell (mem_shell.mpr hx)
    have np := ne_zero_of_mem_shell (mem_shell.mpr hp)
    have d := m.der x nx
    rw [hx, one_mul] at d
    have t := m.ok x nx
    simp only [rayField, hx, one_smul, wind_eq (t.of_le (by decide)) np]
    refine H ⟨(air g x, p), ⟨⟨⟨t.temporal, m.size x nx⟩, ?_⟩, hp⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_) d
    exact norm_pd_le ..
  refine ⟨max D 0, fun g m => ⟨le_sup_right, ?_⟩⟩
  rintro ⟨x, p⟩ ⟨nx, np⟩
  have a := len_pos.mpr (show x ≠ 0 from nx)
  have b := len_pos.mpr (show p ≠ 0 from np)
  have u := unit _ (m.scale a) (ang x) (ang p) (len_ang nx) (len_ang np)
  have e := field_scale (g := g) a b (ang x, ang p)
  simp only [resize_eq, len_smul_ang] at e
  simp only [e, len_smul, abs_of_pos a, abs_of_pos b]
  rw [mul_comm (len x), mul_comm (len p)]
  exact ⟨mul_le_mul_of_nonneg_right (le_sup_of_le_left (le_sup_left.trans u)) a.le,
    mul_le_mul_of_nonneg_right (le_sup_of_le_left (le_sup_right.trans u)) b.le⟩

private theorem open_rays : IsOpen rays :=
  (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

private theorem fieldCV {G : ℋ Met} {n : ℕ∞} (h : Frost (n+1) G g) (w : Wild g)
    {z : ℋ RayPt} {z₀} (cz : Cv z z₀) (hz : z₀ ∈ rays) :
    CvJet n (rayField G) z (rayField g) z₀ := by
  have r : CAt n (fun z : RayPt => len z.1) z₀ := by est; exact hz.1
  exact (CvJet.fixed r cz).smul
    (cvWind cz (h _ hz.1 _ cz.fst_nhds) (w.good _ hz.1).temporal hz.2)

private theorem Wild.reg2 (w : Wild g) : COn 2 g {0}ᶜ := fun x h => (w.good x h).smooth

private theorem Wild.field_reg (w : Wild g) {z} (hz : z ∈ rays) :
    CAt 1 (rayField g) z :=
  (fieldCV (n := 1) (frost_const.mpr w.reg2) w cv_const hz).reg

open Set

private def box (L T r : ℝ) : Set ℝ :=
  Icc (Real.exp (-(L*T)) * r) (Real.exp (L*T) * r)

private theorem box_bound {d} {t T L : ℝ} {f v : ℝ → X d}
    (p : 0 ≤ L) (ht : |t| ≤ T)
    (h : ∀ r ∈ uIcc 0 t, f r ≠ 0 ∧ HasDerivAt f (v r) r ∧ len (v r) ≤ L * len (f r)) :
    len (f t) ∈ box L T (len (f 0)) := by
  let k (r : ℝ) := Real.log (len (f r))
  have d (r) (hr : r ∈ uIcc 0 t) : HasDerivAt k
      (ang (f r) ⬝ᵥ v r / len (f r)) r := by
    obtain ⟨n, d, _⟩ := h r hr
    rw [← fderiv_len_ang n]
    exact ((differentiableAt_len n).hasFDerivAt.comp_hasDerivAt r d).log (len_pos.mpr n).ne'
  obtain ⟨r, hr, e⟩ := mvt_uIcc d
  have a : |k t - k 0| ≤ L * T := by
    obtain ⟨n, _, m⟩ := h r hr
    have a := len_pos.mpr n
    rw [e, sub_zero, abs_mul]
    apply mul_le_mul _ ht (abs_nonneg _) p
    rw [abs_div, abs_of_pos a, div_le_iff₀ a]
    apply (abs_dot_le ..).trans
    rwa [len_ang n, one_mul]
  have a := abs_le.mp a
  have re (r) (hr : r ∈ uIcc 0 t) : len (f r) = Real.exp (k r) :=
    (Real.exp_log (len_pos.mpr (h _ hr).1)).symm
  rw [re 0 left_mem_uIcc, re t right_mem_uIcc]
  simp only [box, ← Real.exp_add, mem_Icc, Real.exp_le_exp]
  constructor <;> linarith only [a]

private theorem Speed.travel {z L t T} (s : Speed g L) (ht : |t| ≤ T)
    (f : Ode.Flows (fun _ => rayField g) 0 t z)
    (r : ∀ b ∈ uIcc 0 t, rayFlow g b z ∈ rays) :
    len (rayFlow g t z).1 ∈ box L T (len z.1) ∧
    len (rayFlow g t z).2 ∈ box L T (len z.2) := by
  have d (b) (hb : b ∈ uIcc 0 t) :
      HasDerivAt (fun t => rayFlow g t z) (rayField g (rayFlow g b z)) b :=
    (f.mono hb).hasDerivAt
  have e : rayFlow g 0 z = z := Ode.flow_self
  constructor
  · simpa only [e] using box_bound (f := fun t => (rayFlow g t z).fst)
      (v := fun t => (rayField g (rayFlow g t z)).fst) s.pos ht
      (fun b hb => ⟨(r b hb).1, (d b hb).fst, (s.bound _ (r b hb)).1⟩)
  · simpa only [e] using box_bound (f := fun t => (rayFlow g t z).snd)
      (v := fun t => (rayField g (rayFlow g t z)).snd) s.pos ht
      (fun b hb => ⟨(r b hb).2, (d b hb).snd, (s.bound _ (r b hb)).2⟩)

-- end internal

/-- Global existence on the rays. Bootstrap explicit (log-length) bounds;
the closed region D has both lengths above half their lower bounds. -/
theorem Wild.flows (h : Wild g)
    {z : RayPt} (hz : z ∈ rays) (t : ℝ) :
    Ode.Flows (fun _ => rayField g) 0 t z ∧ rayFlow g t z ∈ rays := /-impl-/ by
  obtain ⟨C, m⟩ := wild_iff.mp h
  obtain ⟨L, S⟩ := speed C
  have s := S g m
  let lo := Real.exp (-(L * |t|))
  let hi := Real.exp (L * |t|)
  let a := lo * len z.1 / 2
  let b := lo * len z.2 / 2
  let D := {q : ℝ × RayPt | a ≤ len q.2.1 ∧ b ≤ len q.2.2}
  have l0 : 0 < lo := Real.exp_pos _
  have l1 : lo ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg s.pos (abs_nonneg _)))
  have x := mul_pos l0 (len_pos.mpr hz.1)
  have y := mul_pos l0 (len_pos.mpr hz.2)
  have ok (q) (d : q ∈ D) : q.2 ∈ rays :=
    ⟨len_pos.mp ((half_pos x).trans_le d.1), len_pos.mp ((half_pos y).trans_le d.2)⟩
  have closed : IsClosed D :=
    (isClosed_le continuous_const (continuous_len.comp continuous_snd.fst)).inter
    (isClosed_le continuous_const (continuous_len.comp continuous_snd.snd))
  have init : ((0 : ℝ), z) ∈ D :=
    ⟨(half_lt_self x).le.trans (mul_le_of_le_one_left (len_nonneg _) l1),
      (half_lt_self y).le.trans (mul_le_of_le_one_left (len_nonneg _) l1)⟩
  have reg (q) (d : q ∈ D) : Ode.Regular (fun _ => rayField g) q.1 q.2 :=
    Ode.regular_of_contDiffAt
      ((h.field_reg (ok q d)).comp (f := Prod.snd) q contDiffAt_snd) (by simp)
  refine (Ode.flows_continue (t := t)
    (B := max (L * (hi * len z.1)) (L * (hi * len z.2)))
    closed reg init ?_).imp id (fun u => ok _ (u t right_mem_uIcc))
  intro u hu f d
  have ht : |u| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hu
  have r (b) (hb : b ∈ uIcc 0 u) := ok _ (d b hb)
  have n := r _ right_mem_uIcc
  obtain ⟨⟨xl, xu⟩, ⟨yl, yu⟩⟩ := s.travel ht f r
  constructor
  · exact max_le_max
      ((norm_le_len _).trans (((s.bound _ n).1).trans (mul_le_mul_of_nonneg_left xu s.pos)))
      ((norm_le_len _).trans (((s.bound _ n).2).trans (mul_le_mul_of_nonneg_left yu s.pos)))
  · have c := f.hasDerivAt.continuousAt
    apply mem_nhdsWithin_of_mem_nhds
    exact (((continuous_len.continuousAt.comp c.fst).eventually
      (le_mem_nhds ((half_lt_self x).trans_le xl))).and
      ((continuous_len.continuousAt.comp c.snd).eventually
        (le_mem_nhds ((half_lt_self y).trans_le yl))))

theorem Wild.flow_small (hg : Wild g) (T : ℝ) :
    ∃ C : ℝ, ∀ z ∈ rays, ∀ t, |t| ≤ T →
      len (rayFlow g t z).1 ≤ C * len z.1 ∧ len (rayFlow g t z).2 ≤ C * len z.2 := /-impl-/ by
  obtain ⟨C, m⟩ := wild_iff.mp hg
  obtain ⟨L, S⟩ := speed C
  refine ⟨Real.exp (L*T), fun z hz t ht => ?_⟩
  have a := (S g m).travel ht (hg.flows hz t).1 (fun r _ => (hg.flows hz r).2)
  exact ⟨a.1.2, a.2.2⟩

theorem Wild.deriv (hg : Wild g) {z : RayPt} (hz : z ∈ rays) (t : ℝ) :
    HasDerivAt (fun s => rayFlow g s z) (rayField g (rayFlow g t z)) t := /-impl-/
  (hg.flows hz t).1.hasDerivAt

-- `flow_self`, with domain hypotheses to pair with `deriv` and `add` in dot notation.

theorem Wild.zero (_hg : Wild g) {z : RayPt} (_hz : z ∈ rays) :
    rayFlow g 0 z = z := /-impl-/ Ode.flow_self

theorem Wild.add (hg : Wild g) {z : RayPt} (hz : z ∈ rays) (s t : ℝ) :
    rayFlow g (s+t) z = rayFlow g t (rayFlow g s z) := /-impl-/ by
  let v := fun _ : ℝ => rayField g
  have sh : ∀ p, v (p+s) = v p := fun _ => rfl
  rw [add_comm]
  change Ode.flow v 0 (t+s) z = Ode.flow v 0 t _
  rw [← Ode.flow_shift (s := 0) (t := t) sh, zero_add]
  exact ((hg.flows hz s).1.flow_change (hg.flows hz (t+s)).1).symm

/-- Jet stability of flows given convergence (one order higher) to a Wild limit. -/
theorem Frost.flow {g : ℋ Met} {g₀ : Met}
    {n : ℕ∞} (hg : Frost (n+1) g g₀) (hn : 1 ≤ n) (hw : Wild g₀)
    {z : ℋ RayPt} {z₀ : RayPt} (hz₀ : z₀ ∈ rays) (hz : Cv z z₀)
    {t : ℋ ℝ} {t₀ : ℝ} (ht : Cv t t₀) :
    CvJet n (Function.uncurry (rayFlow g)) (t, z) (Function.uncurry (rayFlow g₀)) (t₀, z₀) := /-impl-/ by
  have a := (Ode.cvJet_flow_of_family (v := fun _ => rayField g)
    hn (hw.flows hz₀ t₀).1 cv_const ht hz (fun r _ u _ cr y cy =>
      (fieldCV hg hw cy (hw.flows hz₀ u).2).comp (CvJet.id (cr.prodMk_nhds cy)).snd)).2
  exact a.comp (f := fun p => (0, p)) (f₀ := fun p => (0, p))
    (.fixed (by est) (ht.prodMk_nhds hz))

theorem Wild.flow_reg (hg : Wild g) {z : RayPt} (hz : z ∈ rays) (t : ℝ)
    {q : ℕ∞} (hq : COn (q+1) g {0}ᶜ) :
    CAt q (Function.uncurry (rayFlow g)) (t, z) := /-impl-/ by
  rcases le_total 1 q with p | p
  · exact (Frost.flow (frost_const.mpr hq) p hg hz cv_const cv_const).reg
  · exact (Frost.flow (n := 1) (frost_const.mpr hg.reg2) le_rfl hg hz cv_const cv_const).reg.lower p

theorem Wild.flow_cAt_one (hg : Wild g) {z : RayPt} (hz : z ∈ rays) (t : ℝ) :
    CAt 1 (Function.uncurry (rayFlow g)) (t, z) := /-impl-/
  hg.flow_reg hz t hg.reg2

theorem Wild.flow_scale (hg : Wild g) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : RayPt} (hz : z ∈ rays) (t : ℝ) :
    rayFlow g t (a • z.1, b • z.2) =
      let w := rayFlow (Gear.scale a g) t z
      (a • w.1, b • w.2) := /-impl-/ by
  let G := Gear.scale a g
  have w := hg.scale ha
  let f t := resize a b (rayFlow G t z)
  refine (hg.flows (resized ha hb hz) t).1.flow_of_sol (z := f) ?_
    (congrArg (resize a b) (w.zero hz))
  intro r _
  dsimp only [f]
  rw [field_scale ha hb]
  exact ((resize a b).hasFDerivAt.comp_hasDerivAt _ (w.deriv hz r)).hasDerivWithinAt

theorem Wild.tr_flow (hg : Wild g)
    {z : RayPt} (hz : z ∈ rays) (t : ℝ) {b : Br}
    (hd : DifferentiableAt ℝ (Function.uncurry b) (rayFlow g t z)) :
    let f (b : Br) (s : ℝ) :=
      let w := rayFlow g s z
      (len w.1)⁻¹ ^ 2 * b w.1 w.2
    HasDerivAt (f b) (f (tr g b) t) t := /-impl-/ by
  let w t := rayFlow g t z
  have r := (hg.flows hz t).2
  have l : CAt 1 (fun z : RayPt => (len z.1)⁻¹ ^ 2) (w t) := by
    est
    · exact (len_pos.mpr r.1).ne'
    · exact r.1
  let u z := (len z.1)⁻¹ ^ 2 * uncurry b z
  have d : DifferentiableAt ℝ u (w t) := l.diff1.mul hd
  change HasDerivAt (u ∘ w) ((len (w t).1)⁻¹ ^ 2 * tr g b (w t).1 (w t).2) t
  rw [tr, ite_eq_right r.2]
  have a : HasDerivAt (u ∘ w) (fderiv ℝ u (w t) (rayField g (w t))) t :=
    d.hasFDerivAt.comp_hasDerivAt _ (hg.deriv hz t)
  rw [rayField, map_smul, smul_eq_mul] at a
  have p : 0 < len (w t).1 := len_pos.mpr r.1
  rw [← mul_assoc, show (len (w t).1)⁻¹ ^ 2 * len (w t).1 ^ 3 = len (w t).1 by field_simp]
  exact a

theorem Wild.gas_flow (hg : Wild g) {b : Br} (hb : Gas 4 b) (h : tr g b = 0)
    {z : RayPt} (hz : z ∈ rays) (t : ℝ) :
    let w := rayFlow g t z
    b w.1 w.2 = (len w.1 / len z.1)^2 * b z.1 z.2 := /-impl-/ by
  let w r := rayFlow g r z
  let f r := (len (w r).1)⁻¹ ^ 2 * b (w r).1 (w r).2
  have d (r) : HasDerivAt f 0 r := by
    have m := (hg.flows hz r).2
    simpa [h, f, w] using hg.tr_flow hz r (b := b) ((hb.reg _ _ m.1 m.2).diff1)
  have e : f t = f 0 := is_const_of_deriv_eq_zero (fun r => (d r).differentiableAt)
    (fun r => (d r).deriv) t 0
  unfold f w at e
  rw [hg.zero hz] at e
  dsimp only
  have p := len_pos.mpr (hg.flows hz t).2.1
  rw [div_eq_mul_inv, mul_pow, mul_assoc, ← e]
  field_simp

-- begin internal

open Ode in
/-- The sublevel set is forward invariant on an autonomous orbit.
Non-strict fence condition; perturb the field by a positive infinitesimal
in a direction that makes the condition strict. -/
private theorem fence {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι] [CompleteSpace E]
    {v : E → E} {d : E → ℝ} {U : Set E} {z : E} {T : ℝ}
    (u : IsOpen U) (reg : COn 1 v U) (dd : ∀ x ∈ U, DifferentiableAt ℝ d x)
    (e : E)
    (boundary : ∀ x ∈ U, d x = 0 → fderiv ℝ d x (v x) ≤ 0 ∧ fderiv ℝ d x e < 0)
    (orbit : ∀ t, Flows (fun _ => v) 0 t z ∧ flow (fun _ => v) 0 t z ∈ U)
    (start : d z ≤ 0) (time : 0 ≤ T) :
    d (flow (fun _ => v) 0 T z) ≤ 0 := by
  obtain ⟨ε, ce, pos⟩ := exists_pos_cv_zero
  let w : ℋ (ℝ → E → E) := fun _ x => v x + ε • e
  let y : ℋ (ℝ → E) := fun r => flow w 0 r z
  have pert {r : ℋ ℝ} {t} (c : Cv r t) :
      Ev (Flows w 0 r z) ∧ Cv (y r) (flow (fun _ => v) 0 t z) := by
    refine (cvJet_flow_of_family (k := 1) (v := w)
      le_rfl (orbit t).1 cv_const c cv_const ?_).imp_right fun h => h.val
    intro a _ b _ ca x cx
    have c₁ := (CvJet.fixed (reg _ (orbit b).2) cx).comp (CvJet.id (ca.prodMk_nhds cx)).snd
    simpa using! c₁.add (CvJet.const (ce.smul (cv_const (a := e))))
  have inside : Ev (∀ t ∈ Icc 0 T, y t ∈ U) := by
    refine Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
    obtain ⟨t, _, c⟩ := exists_cv_mem isCompact_Icc hr
    exact (pert c).2 (u.mem_nhds (orbit t).2)
  refine le_of_tendsto ((pert (t := T) cv_const).2.post (dd _ (orbit T).2).continuousAt) ?_
  evt [inside, (pert (t := T) cv_const).1, pos] with inU orbit pos
  have der (t) (ht : t ∈ Icc 0 T) :
      HasDerivAt (d ∘ y) (fderiv ℝ d (y t) (w t (y t))) t :=
    (dd _ (inU _ ht)).hasFDerivAt.comp_hasDerivAt _
      (orbit.mono (Icc_subset_uIcc ht)).hasDerivAt
  refine image_le_of_deriv_right_lt_deriv_boundary
    (fun t h => (der t h).continuousAt.continuousWithinAt)
    (fun t h => (der t (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (by simpa [y]) (fun t => hasDerivAt_const _ 0) ?_ (right_mem_Icc.mpr time)
  intro t h ht
  obtain ⟨a, b⟩ := boundary _ (inU t (Ico_subset_Icc_self h)) ht
  change fderiv ℝ d (y t) (v (y t) + ε • e) < 0
  rw [map_add, map_smul]
  exact add_neg_of_nonpos_of_neg a (mul_neg_of_pos_of_neg pos b)

private def gap (z : RayPt) := lip * len z.1 - z.1 0

private theorem dgap {z : RayPt} (hz : z ∈ rays) :
    DifferentiableAt ℝ gap z ∧
    ∀ w, fderiv ℝ gap z w = lip * ((z.1 ⬝ᵥ w.1) / len z.1) - w.1 0 := by
  let L : RayPt →L[ℝ] X 4 := .fst ..
  let Q : RayPt →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp L
  have d : DifferentiableAt ℝ len (L z) := differentiableAt_len hz.1
  have h := ((d.hasFDerivAt.comp z L.hasFDerivAt).const_mul lip).sub (Q.hasFDerivAt (x := z))
  change HasFDerivAt gap _ z at h
  refine ⟨h.differentiableAt, fun w => ?_⟩
  rw [h.fderiv, ← fderiv_len hz.1]
  rfl

-- end internal

/-- Barrier up to the cap. Strict side is invariant in the past, even with
non-strict one-way condition on the field. -/
theorem Wild.barrier (hg : Wild g)
    (barrier : ∀ x : X 4, x ≠ 0 → x 0 = lip * len x →
      ∀ p : X 3, p ≠ 0 → lip * (x ⬝ᵥ (wind g x p).1) ≤ len x)
    {z : RayPt} (hz : z ∈ rays) (hx : z.1 0 < lip * len z.1)
    {t : ℝ} (ht : t ≤ 0) :
    (rayFlow g t z).1 0 < lip * len (rayFlow g t z).1 := /-impl-/ by
  by_contra! e
  apply (sub_pos.mpr hx).not_ge
  change gap z ≤ 0
  have back : rayFlow g (-t) (rayFlow g t z) = z := by rw [← hg.add hz, add_neg_cancel, hg.zero hz]
  rw [← back]
  refine fence open_rays (fun _ h => hg.field_reg h) (fun _ h => (dgap h).1)
    (axis (X 4) 0, 0) ?_ (hg.flows (hg.flows hz t).2)
    (sub_nonpos.mpr e) (neg_nonneg.mpr ht)
  intro w hw b
  have gate := (sub_eq_zero.mp b).symm
  have l := (len_pos.mpr hw.1).ne'
  rw [(dgap hw).2, (dgap hw).2]
  constructor
  · rw [rayField, Prod.smul_fst, dotProduct_smul, smul_eq_mul, mul_div_cancel_left₀ _ l,
      Pi.smul_apply, show (wind g w.1 w.2).1 0 = 1 by simp [wind], smul_eq_mul, mul_one]
    exact sub_nonpos.mpr (barrier _ hw.1 gate _ hw.2)
  · change lip * ((w.1 ⬝ᵥ axis (X 4) 0) / _) - axis (X 4) 0 0 < _
    rw [dot_axis, gate, mul_div_cancel_right₀ _ l, axis_pi, Pi.single_eq_same, ← sq,
      lip, inv_pow, Real.sq_sqrt (by positivity)]
    norm_num

end

-- begin internal

open Set

private theorem grows {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x) (p : ∀ x, f x ≤ g x)
    {a b} (h : a ≤ b) : Real.exp (b-a) * f a ≤ f b := by
  have m : Monotone (fun x => Real.exp (b-x) * f x) := by
    refine monotone_of_hasDerivAt_nonneg
      (fun x => ((hasDerivAt_id' x).const_sub b).exp.mul (d x)) ?_
    intro x
    rw [Pi.zero_apply]
    linear_combination Real.exp (b-x) * p x
  simpa using m h

private theorem face {t x : ℝ} (h : 0 ≤ t * x) :
    ∃ σ, |σ| = 1 ∧ 0 ≤ σ*x ∧ σ * |t| = t := by
  rcases mul_nonneg_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨1, by simp [b, abs_of_nonneg a]⟩
  · exact ⟨-1, by simp [b, abs_of_nonpos a]⟩

section
variable {g : Met} {z : RayPt} {σ : ℝ}

private theorem clock_d (h : Wild g) (hz : z ∈ rays) (hs : |σ| = 1) (r : ℝ) :
    HasDerivAt (fun r => σ * (rayFlow g (σ*r) z).1 0)
      (len (rayFlow g (σ*r) z).1) r := by
  have a := (hasDerivAt_pi.mp (h.deriv hz (σ*r)).fst 0).comp r
    ((hasDerivAt_id' r).const_mul σ)
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hs with rfl | rfl
  · simpa [rayField, wind, Function.comp_def] using a.const_mul 1
  · simpa [rayField, wind, Function.comp_def] using a.const_mul (-1)

private theorem outgoing (h : Wild g) (hz : z ∈ rays) (hs : |σ| = 1)
    (hx : 0 ≤ σ * z.1 0) {r} (hr : 0 ≤ r) :
    0 ≤ σ * (rayFlow g (σ*r) z).1 0 := by
  apply le_trans _ (monotone_of_hasDerivAt_nonneg (clock_d h hz hs) (fun _ => len_nonneg _) hr)
  simpa [h.zero hz]

private def gain (g : Met) (t : ℝ) (z : RayPt) :=
  len (rayFlow g t z).1 / len z.1

/-- Lower bound by exponential growth, in either outgoing direction:
the box estimate over a unit interval, then integrate
the clock equation: with correct sign, clock derivative is radius
and dominates clock. -/
private theorem gain_bound {L : ℝ} (s : Speed g L) (h : Wild g) (hz : z ∈ rays)
    {t} (ht : 0 ≤ t * z.1 0) :
    Real.exp (-(L+1)) * Real.exp |t| ≤ gain g t z := by
  have small (r : ℝ) (hr : |r| ≤ 1) : Real.exp (-L) * len z.1 ≤ len (rayFlow g r z).1 := by
    have a := s.travel hr (h.flows hz r).1 (fun b _ => (h.flows hz b).2)
    simpa using a.1.1
  apply (le_div_iff₀ (len_pos.mpr hz.1)).mpr
  rw [← Real.exp_add]
  rcases le_total |t| 1 with le | le
  · exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [le]))
      (len_nonneg _)) (small _ le)
  obtain ⟨σ, hs, hx, e⟩ := face ht
  let f (r : ℝ) := σ * (rayFlow g (σ*r) z).1 0
  have u (r) : f r ≤ len (rayFlow g (σ*r) z).1 := by
    refine (le_abs_self _).trans ?_
    unfold f
    rw [abs_mul, hs, one_mul]
    exact abs_apply_le_len ..
  have m : Real.exp (-L) * len z.1 ≤ f 1 := by
    obtain ⟨r, hr, d⟩ := mvt_uIcc (f := f) (a := 0) (b := 1) (fun r _ => clock_d h hz hs r)
    rw [sub_zero, mul_one] at d
    refine le_trans ?_ (sub_le_self (f 1) (show 0 ≤ f 0 by simpa [f, h.zero hz] using hx))
    rw [d]
    exact small _ (by simpa [hs] using abs_sub_left_of_mem_uIcc hr)
  calc
    _ ≤ Real.exp (|t|-1) * f 1 := by
      rw [show -(L+1)+|t| = (|t|-1) + -L by ring, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left m (Real.exp_pos _).le
    _ ≤ f |t| := grows (clock_d h hz hs) u le
    _ ≤ _ := by simpa only [e] using u |t|

end

-- end internal

theorem radius_uniform (K : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃k g⦄, Base k 6 g K →
      ∀ z ∈ rays, ∀ t, 0 ≤ t * z.1 0 →
        Real.exp |t| * len z.1 ≤ C * len (rayFlow g t z).1 := /-impl-/ by
  obtain ⟨C, m⟩ := mildBase K
  obtain ⟨L, S⟩ := speed C
  refine ⟨max (Real.exp (L+1)) 1, le_sup_right, fun k g b z hz t ht => ?_⟩
  have a := gain_bound (S g (m b)) (b.wild le_rfl) hz ht
  rw [Real.exp_neg, gain, le_div_iff₀ (len_pos.mpr hz.1), mul_assoc,
    inv_mul_le_iff₀ (Real.exp_pos _)] at a
  exact a.trans (mul_le_mul_of_nonneg_right le_sup_left (len_nonneg _))

section

variable {k : ℕ} {g : Met} {K : ℝ}

/-- Global flow and nonvanishing. -/
theorem Base.flows {s : ℝ} (h : Base k s g K) (hs : 6 ≤ s)
    {z : RayPt} (hz : z ∈ rays) (t : ℝ) :
    Ode.Flows (fun _ => rayField g) 0 t z ∧ rayFlow g t z ∈ rays := /-impl-/ (h.wild hs).flows hz t

/-- Radius grows at least exponentially in our clock. -/
theorem Base.radius {s : ℝ} (h : Base k s g K) (hs : 6 ≤ s) :
    ∃ C : ℝ, ∀ z ∈ rays, ∀ t, 0 ≤ t * z.1 0 →
      Real.exp |t| * len z.1 ≤ C * len (rayFlow g t z).1 := /-impl-/ by
  obtain ⟨C, _, m⟩ := radius_uniform K
  exact ⟨C, m (h.lower hs)⟩

end

theorem sixth {n : ℕ} (hn : 20 ≤ n) : (6 : ℝ) ≤ n+1 := /-impl-/ by
  exact_mod_cast (show 6 ≤ n+1 by omega)

/-- Consequence of gentle frequency growth and radial lower bound.
In terms of gain A = radius ratio and B = frequency ratio:
AB and the map losses grow at most like A^μ with (n+8) μ ≤ 1;
thus (AB)^4/A² gains an inverse A after paying n+4 map losses. -/
theorem Room.decay_gentle {n : ℕ} (hn : 20 ≤ n) (K : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃k g⦄, Room n k g K →
      ∀ z ∈ rays, ∀ t, 0 ≤ t * z.1 0 →
        ∃ L : ℝ, 1 ≤ L ∧ gentleStep g t z L ∧
          let w := rayFlow g t z
          L^(n+4) * ((len w.1 / len z.1)^2 * (len w.2 / len z.2)^4)
            ≤ C * Real.exp (-|t|) := /-impl-/ by
  obtain ⟨C, c, R⟩ := radius_uniform K
  refine ⟨max 1 (K^(n+8) * C^2), le_sup_left, ?_⟩
  intro _ g hg
  obtain ⟨k, μ, ⟨m, u⟩, S⟩ := hg.gentle
  have K0 := zero_lt_one.trans_le k
  have C0 := zero_lt_one.trans_le c
  have mu : μ * ↑(n+8 : ℕ) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    refine u.trans ((sub_le_self _ (by positivity)).trans ?_)
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith only [hn])
  intro z hz t ht
  let A := gain g t z
  let B := len (rayFlow g t z).2 / len z.2
  have b : 0 ≤ B := div_nonneg (len_nonneg _) (len_nonneg _)
  have d := len_pos.mpr hz.1
  have e := len_pos.mpr hz.2
  have x : Real.exp |t| ≤ C * A := by
    unfold A gain
    rw [← mul_div_assoc]
    exact (le_div_iff₀ d).mpr (R (hg.toBase.lower (sixth hn)) z hz t ht)
  have a : 0 < A := pos_of_mul_pos_right ((Real.exp_pos _).trans_le x) C0.le
  have xa := (Real.one_le_exp (abs_nonneg t)).trans x
  let L := K * (C*A)^μ
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le k (Real.one_le_rpow xa m)
  have h : gentleStep g t z L :=
    (S z hz t ht).weaken (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow a.le (le_mul_of_one_le_left a.le c) m) K0.le)
  have y : A * B ≤ L := by
    unfold A B gain
    rw [div_mul_div_comm]
    exact (div_le_iff₀ (mul_pos d e)).mpr h.1
  refine ⟨L, hL, h, ?_⟩
  change L^(n+4) * (A^2 * B^4) ≤ _
  have cost : L^(n+8) ≤ K^(n+8) * (C*A) := by
    unfold L
    rw [mul_pow, ← Real.rpow_mul_natCast (mul_nonneg C0.le a.le)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg K0.le _)
    exact (Real.rpow_le_rpow_of_exponent_le xa mu).trans (Real.rpow_one _).le
  clear_value L B A
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  apply le_sup_of_le_right
  apply le_of_mul_le_mul_left _ (pow_pos a 2)
  calc
    _ = L^(n+4) * (A*B)^4 * Real.exp |t| := by ring
    _ ≤ L^(n+4) * L^4 * (C*A) := by gcongr
    _ = L^(n+8) * (C*A) := by rw [← pow_add]
    _ ≤ K^(n+8) * (C*A) * (C*A) := by gcongr
    _ = _ := by ring

theorem Room.decay_uniform {n : ℕ} (hn : 20 ≤ n) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃k g⦄, Room n k g K →
      ∀ z ∈ rays, ∀ t, 0 ≤ t * z.1 0 →
        let w := rayFlow g t z
        (len w.1 / len z.1)^2 * (len w.2 / len z.2)^4 ≤ C * Real.exp (-|t|) := /-impl-/ by
  obtain ⟨C, c, h⟩ := Room.decay_gentle hn K
  refine ⟨C, zero_le_one.trans c, fun k g hg z hz t ht => ?_⟩
  obtain ⟨L, hL, _, e⟩ := h hg z hz t ht
  exact le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL)) e

theorem Room.decay {n k : ℕ} {g : Met} {K : ℝ}
    (hg : Room n k g K) (hn : 20 ≤ n) :
    ∃ C : ℝ, ∀ z ∈ rays, ∀ t, 0 ≤ t * z.1 0 →
      let w := rayFlow g t z
      (len w.1 / len z.1)^2 * (len w.2 / len z.2)^4 ≤ C * Real.exp (-|t|) := /-impl-/ by
  obtain ⟨C, _, m⟩ := Room.decay_uniform hn K
  exact ⟨C, m hg⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
