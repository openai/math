module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Crossing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Tilt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Jet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Lens

/-!
# The short Hamilton-Jacobi construction

Here we finish both the flat and through-tip cases of constructing eikonal
and transports on short passages, as in Visible I2.1. Some guideposts:

* `Sheet`: ordinary Hamilton flow of a phase gradient; the canonical
  variation identity; open chart properties and their stability at one
  derivative (includes the choice of inverse).
* `Tilt`: geometry, in particular small barriers and crossing time.
* `Jet`: nonlinear and linear ODE estimates for jets; the rescaled
  short leg (`Hop`).
* This file: halo geometry (`Layered`); analysis of the order estimates
  via the transverse gain mechanism, first for the momentum and phase,
  then for linear transports.

## Ideas and variants

As explained at the APIs (`Flat`, `Crossing`), we use **auxiliary** evolution,
keeping all spacetime variables. We can propagate a spacetime gradient graph
through a short Hamilton time interval even without being exactly characteristic.
Our phase solves
`σ φ_s + grad φ · A grad φ = 0`, with `σ = ±1`. A short passage
can be chosen before the launch phase is finalized: with gradient at the
base point fixed, non-focusing only needs an upper bound on launch Hessian
there (limiting background values).

In the through-tip case, the actual and under principal coefficients are
matched below the lower barrier; in the band their difference has weighted
order. The actual phase solution and gradient are only needed on this
restricted region of the passage halo, the under solution on the full halo.
By the tilt geometry, labels reaching the restricted region stay in that
region along the backwards characteristic to launch, and similarly for
labels reaching the low region. Thus the solutions agree in the low region.
Furthermore tight launch cohorts have tight support throughout, using
chart stability (on the actual side only up to exit; see `confined`).
On the full sheet one can do ordinary estimates. On the actual sheet at
the band proceed as follows. For simplicity write the weight as d^m,
d the depth.

* Working with lengths, depth and weight frozen at a band anchor, we do
  the estimates on a whole "scene": the low points plus the band points
  with comparable parameters. From any such band point outside the low
  region we can go backwards along the actual characteristic into the low
  region in time O(d), staying on scene.
* Use this short leg in Hamilton's equations in scaled coordinates
  (momentum unscaled), controlling all jets; the coefficient estimates
  hold throughout, the initial ones by low-region agreement. In contrast
  to using v as time in I2.1, here v itself is among the evolving
  coordinates and moves on scale d; so we don't appeal to a vector field
  tending to zero for invertibility of the scaled endpoint map.
  Its Jacobian determinant is bounded below simply by unscaled first-order
  stability (the scaling is by similarity). In particular we learn
  bounded scaled derivatives of momentum at every point on scene.
* Use the same actual direction throughout (saving a third flow for the
  sum of phase gradients). Any transported difference along the leg,
  zero in the low region, with zeroth order matrix of bounded scaled jets
  and source of size R in scaled estimates, improves to size Rd: solve
  along the leg and use the endpoint map as above.
* Instead of subtracting eikonal first, we apply this gain to momentum.
  Given a bound R on its difference (on scene), R ≥ d^(m−1), the transport
  derivative of the difference costs R. Indeed Hamilton RHS evaluated on
  both graphs differ by this amount, as do the transport fields, and the
  under momentum has even unscaled derivative bounds. So we can improve
  to Rd. In finitely many such steps we get size d^m for the momentum
  difference and hence also the difference of ray fields. Now differencing
  phase action gives size d^(m+1) for phase. Finally this gain also yields
  the orders in the system transports (here with control of additional
  overall scales and budgets); the contribution to source from difference
  of ray fields has sufficient order as in I2.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped Extensions.Matrix Ultra.Grow

open Filter Set Topology Ultra Laser.Cross Sheet
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

structure Frame where
  K : ℝ
  A : Hy (Bool → Principal)
  A₀ : Bool → Principal
  P : Passage
  W : Window
  ξ : Hy (V 4 → ℝ)

namespace Frame
open Ultra.Extensions

variable (r : Frame)

def S (i : Bool) : Hy Sheet := ⟨r.A i, r.P.σ, r.ξ, r.P.x 0⟩
def Z (i : Bool) : Hy (Label → V 5) := (r.S i).Z
def G (i : Bool) : Hy (V 5 → Label) := (r.S i).G
def phase : Pair ℝ := fun i => (r.S i).φ
def p : Pair (V 4) := fun i => (r.S i).p
def velo : Pair (V 5) := fun i => (r.S i).Velo

def region : Bool → Hy (V 5 → Prop)
  | false => fun _ => True
  | true => fun z => r.W.lower z ∨ r.W.band z

structure Entry (l : Hy Label) : Prop where
  ran : Ev (l.1 ∈ Icc 0 r.P.H)
  launch : Near (𝓝 (r.P.x 0)) l.2

/-- Labels near the launch and carried into the region of the sheet. -/
structure Reach (i : Bool) (l : Hy Label) : Prop extends r.Entry l where
  mem : Ev (r.region i (r.Z i l))

structure Centered : Prop extends Rails r.A r.A₀ r.K r.P where
  baseSheet : r.W.under = r.P.Halo
  launch : Launch r.K (r.P.x 0) (r.P.p 0) r.ξ
  shared (i j : Bool) {t : ℝ} {z : Hy (V 5)} : t ∈ Icc 0 r.P.H →
    Near (𝓝 (center r.A₀ r.P j t).1) (sp z) →
    Ev (r.region i z) → center r.A₀ r.P i t = (r.P.x t, r.P.p t)

structure Layered : Prop extends r.Centered where
  normal : r.W.Normal
  bounds : r.W.Bounds .base 1 r.W.w (lift r.A)
  back {i} {l : Hy Label} {s : Hy ℝ} : r.Reach i l → Earlier l s → r.Reach i (s, l.2)
  low {l : Hy Label} {s : Hy ℝ} : r.Reach true l → r.W.Low (r.Z true l) → Earlier l s →
    r.W.Low (r.Z true (s, l.2))
  finite (z : Hy (V 5)) : r.W.Band z → ∃ n : ℕ, r.W.d z ^ n ≲ r.W.w z
  leg {l : Hy Label} : ¬ r.W.Flat → r.Reach true l → r.W.Band (r.Z true l) →
    ∃ a, Stop r.W (fun t => r.Z true (t, l.2)) a l.1

variable {r} {l : Hy Label} {s : Hy ℝ} {t : ℝ} {i : Bool} {z y : Hy (V 5)}

lemma Entry.earlier (he : r.Entry l) (hs : Earlier l s) : r.Entry (s, l.2) :=
  ⟨(he.ran.and hs).mono (fun h => ⟨h.2.1, h.2.2.trans h.1.2⟩), he.launch⟩

lemma Entry.reach (he : r.Entry l) : r.Reach false l :=
  ⟨he, .of_forall trivial⟩

@[simp] lemma time [UIdx] (r : Frame) (i : Bool) (l : Label) : r.Z i l 0 = l.1 := rfl

namespace Centered
variable (h : r.Centered)
include h

lemma here : r.W.Here i z ↔ r.P.Halo z ∧ Ev (r.region i z) := by
  cases i <;> simp [region, Window.Here, Window.Low, Window.Band, h.baseSheet, ev_or, and_or_left]
  exact fun _ => .of_forall trivial

lemma lens (i : Bool) (ht : t ∈ Icc 0 r.P.H) :
    ∃ S₀ : Sheet, Lens (r.S i) S₀ (t, r.P.x 0) ∧
      S₀.orbit (t, r.P.x 0) = center r.A₀ r.P i t := by
  obtain ⟨ξ₀, tends, init, hk⟩ := h.launch.1
  let D : Sheet := ⟨r.A₀ i, r.P.σ, ξ₀, r.P.x 0⟩
  have hi : D.init D.x = root r.P := Prod.ext rfl init
  have he (u) : D.orbit (u, D.x) = center r.A₀ r.P i u := by
    simp only [orbit, hi]; rfl
  refine ⟨D, makeLens (S := D) tends hk ?_ ?_, he _⟩
  · rw [hi]; exact h.clear i ht
  rw [uIcc_of_le ht.1]
  intro u hu
  rw [he]
  exact h.matchAt i ⟨hu.1, hu.2.trans ht.2⟩

lemma orbit (he : r.Entry l) (hn : Near (𝓝 t) l.1) (i : Bool) :
    Near (𝓝 (center r.A₀ r.P i t)) ((r.S i).orbit l) := by
  obtain ⟨_, hl, eq⟩ := h.lens i (hn.closed isClosed_Icc he.ran)
  rw [← eq]
  exact hl.near_orbit (hn.prodMk he.launch)

lemma clean (he : r.Entry l) (i : Bool) : Clean (r.S i) l := by
  obtain ⟨t, ht, hn⟩ := isCompact_Icc.exists_near he.ran
  obtain ⟨S₀, hl, -⟩ := h.lens i ht
  have hn' := hn.prodMk he.launch
  have dz := hl.near_dZ hn'
  exact ⟨hl.valid hn', near_bound dz, .of_near hl.invertible dz, he.ran.mono (·.1),
    (abs_same _).2.trans (near_bound hn), near_bound he.launch,
    near_bound (hl.near_orbit hn'), Bound.const r.P.σ,
    h.launch.2 _ (little_sub he.launch (.const _))⟩

lemma arrive (he : r.Reach i l) : r.W.Here i (r.Z i l) := by
  obtain ⟨t, ht, hn⟩ := isCompact_Icc.exists_near he.ran
  have hx : Near (𝓝 (center r.A₀ r.P i t).1) (sp (r.Z i l)) := by
    simp only [Z, Z_sp]; exact (h.orbit he.toEntry hn i).fst
  rw [h.shared i i ht hx he.mem] at hx
  exact h.here.mpr ⟨halo h.good he.ran hn hx, he.mem⟩

lemma gz (he : r.Entry l) (i) : Ev (r.G i (r.Z i l) = l) :=
  (h.clean he i).valid.mono fun h => h.GZ

lemma inverse (hz : r.W.Here i z) :
    Ev ((r.S i).Here z) ∧ r.Reach i (r.G i z) ∧ ‖r.p i z - r.P.p (z 0)‖ ≺ 1 := by
  obtain ⟨hz, hr⟩ := h.here.mp hz
  obtain ⟨t, ht, hn⟩ := isCompact_Icc.exists_near hz.1
  have hx := spatial h.good hz hn
  obtain ⟨D, hl, he⟩ := h.lens i ht
  rw [h.shared i false ht (by rw [h.base ht]; exact hx) hr] at he
  have hnz : Near (𝓝 (D.Z (t, r.P.x 0))) z := by
    rw [Sheet.Z, he]
    exact tx_near hn hx
  have here := hl.here hnz
  have hp := hl.near_p hnz
  rw [he] at hp
  refine ⟨here, ⟨⟨?_, (hl.near_G hnz).snd⟩, ?_⟩,
    little_sub hp (hn.map_nhds (h.p_cont ht))⟩
  · filter_upwards [here, hz.1] with _ he ht
    rwa [G, he.time]
  · filter_upwards [here, hr] with _ he hr
    rwa [Z, G, he.ZG]

lemma sheet (hz : r.W.Here i z) : Ev ((r.S i).Here z) := (h.inverse hz).1
lemma label (hz : r.W.Here i z) : r.Reach i (r.G i z) := (h.inverse hz).2.1
lemma zg (hz : r.W.Here i z) : Ev (r.Z i (r.G i z) = z) :=
  (h.sheet hz).mono fun h => h.ZG

lemma low_zg (hz : r.W.Low z) : r.W.Low (r.Z true (r.G true z)) := by
  have here : r.W.Here true z := Or.inl hz
  have ar := h.arrive (h.label here)
  refine ⟨Or.elim ar (·.1) (·.1), ?_⟩
  filter_upwards [h.zg here, hz.2] with _ he hx
  rwa [he]

lemma band_zg (hz : r.W.Band z) : r.W.Band (r.Z true (r.G true z)) := by
  have here : r.W.Here true z := Or.inr hz
  have ar := h.arrive (h.label here)
  refine ⟨Or.elim ar (·.1) (·.1), ?_⟩
  filter_upwards [h.zg here, hz.2] with _ he hx
  rwa [he]

lemma tracks (hz : r.W.Here i z) : ‖cov (r.phase i) z - r.P.p (z 0)‖ ≺ 1 :=
  near_zero_iff.mp ((near_zero_iff.mpr (h.inverse hz).2.2).congr
    ((h.sheet hz).mono fun he => by rw [phase, he.cov]; rfl))

end Centered

/-! ## Gluing -/

namespace Layered
open SmoothBranching.Extensions
variable (h : r.Layered)
include h

lemma valid (he : r.Entry l) (i) : Ev (Back l (r.S i).Valid) :=
  ev_back (h.clean he i).nn fun _ hs => (h.clean (he.earlier hs) i).valid

lemma agree (hl : r.W.Low (r.Z true l)) :
    Ev (r.A true =ᶠ[𝓝 ((r.S true).orbit l).1] r.A false) := by
  filter_upwards [h.bounds.low _ hl] with _ he
  have ct := (continuousAt_const (y := l.1)).tx
    (continuousAt_id (x := ((r.S true).orbit l).1))
  filter_upwards [ct.eventually he] with y hy
  simpa [lift] using hy

lemma match_label (he : r.Reach true l) (hl : r.W.Low (r.Z true l)) :
    Ev (Match (r.S true) (r.S false) l) := by
  have ha := ev_back (P := fun k => r.A true =ᶠ[𝓝 ((r.S true).orbit k).1] r.A false)
    (h.clean he.toEntry true).nn fun _ hs => h.agree (h.low he hl hs)
  filter_upwards [ha, h.valid he.toEntry true, h.valid he.toEntry false]
    with _ ha ht hf using ⟨ht, hf, rfl, rfl, ha⟩

lemma match_low (hz : r.W.Low z) : Ev (Match (r.S true) (r.S false) (r.G true z)) :=
  h.match_label (h.label (Or.inl hz)) (h.low_zg hz)

lemma low_p (hz : r.W.Low z) : Ev (r.p true =ᶠ[𝓝 z] r.p false) := by
  filter_upwards [h.match_low hz, h.zg (i := true) (Or.inl hz)] with _ hm he
  rw [← he]
  exact hm.glue.mono fun _ h => h.2.1

lemma low_phase (hz : r.W.Low z) : Ev (r.phase true =ᶠ[𝓝 z] r.phase false) := by
  filter_upwards [h.match_low hz, h.zg (i := true) (Or.inl hz)] with _ hm he
  rw [← he]
  exact hm.glue.mono fun _ h => h.2.2

end Layered

/-! ## Core -/

variable {ι : Type}

def window (r : Frame) (c : Hy (V 4 → ι → ℂ)) : Window :=
  { r.W with core := fun i z => Ev ((r.G i z).2 ∈ tsupport c) }

namespace Centered
variable (h : r.Centered) {c : Hy (V 4 → ι → ℂ)}
include h

lemma core (he : r.Entry l) :
    (r.window c).core i (r.Z i l) ↔ Ev (l.2 ∈ tsupport c) := by
  change Ev ((r.G i (r.Z i l)).2 ∈ tsupport c) ↔ _
  constructor <;> intro hc <;>
    filter_upwards [hc, h.gz he i] with _ hc he
  · rwa [he] at hc
  · rwa [he]

variable [Fintype ι] {b : Budget}

def candidate (r : Frame) (c : Hy (V 4 → ι → ℂ)) (i : Bool) : Hy (V 5 → Prop) :=
  fun z => z 0 ∈ Icc 0 r.P.H ∧ r.region i z ∧ r.Z i (r.G i z) = z ∧ (r.G i z).2 ∈ tsupport c

lemma confined (hc : Kick b (r.P.x 0) c) (hz : Ev (candidate r c i z)) :
    r.P.dist z ≺ 1 := by
  have he : Ev (r.Z i (r.G i z) = z) := hz.mono fun h => h.2.2.1
  have reach : r.Reach i (r.G i z) := by
    have hn := hc.supp _ (hz.mono fun h => h.2.2.2)
    refine ⟨⟨?_, near_nhds_iff.mpr hn⟩, ?_⟩
    · filter_upwards [he, hz] with _ he hz
      rw [← r.time i, he]
      exact hz.1
    · filter_upwards [he, hz] with _ he hz
      rw [he]
      exact hz.2.1
  have halo := (h.here.mp (h.arrive reach)).1
  exact near_zero_iff.mp ((near_zero_iff.mpr halo.2).congr (he.mono (congrArg _)))

lemma tight (hc : Kick b (r.P.x 0) c) : (r.window c).Tight r.P := by
  obtain ⟨δ, hd, hp, hu⟩ := Budget.base.uniform_little
    (fun z => candidate r c false z ∨ candidate r c true z) r.P.dist (fun _ => 1)
    (fun z hz => Or.inr (Budget.strict_base.mpr
      ((ev_or.mp hz).elim (h.confined hc) (h.confined hc))))
  refine ⟨fun _ hz => show r.W.under _ from h.baseSheet ▸ hz,
    δ, hp, Budget.strict_base.mp hd, ?_⟩
  intro i z hz hm hh
  change r.W.Here i z at hz
  have hc : Ev (candidate r c i z) :=
    Ev.and hh.1 ((h.here.mp hz).2.and ((h.zg hz).and hm))
  filter_upwards [hc, hu] with _ hc hu
  have hi : candidate r c false z ∨ candidate r c true z := by
    cases i
    · exact .inl hc
    · exact .inr hc
  simpa [Passage.dist] using hu z hi

end Centered

/-! ## Through-tip layers -/

open Wedge Tip

structure Red (r : Frame) (T : Hy Sector) (τ h γ C : ℝ) (m : Hy ℝ) : Prop
    extends Sharp T τ h γ C r.A r.A₀ r.K r.P where
  red : r.W = redWindow r.P T m
  launch : Launch r.K (r.P.x 0) (r.P.p 0) r.ξ

namespace Red

variable {T : Hy Sector} {τ h γ C : ℝ} {m : Hy ℝ}
  (d : r.Red T τ h γ C m)
include d

lemma mem : Ev (r.region true z) ↔ Ev (sp z ∈ T.domain) := by
  simp only [region, d.red]
  constructor
  · exact fun hz => (d.sector.valid.and hz).mono fun h => h.2.elim
      (fun hl => h.1.lower_subset hl) (fun hb => hb.1)
  · intro hd
    refine hd.mono fun hd => ?_
    exact or_iff_not_imp_left.mpr fun hn => ⟨hd, hn⟩

lemma centered : r.Centered := by
  refine ⟨d.toRails, by rw [d.red]; rfl, d.launch, ?_⟩
  intro i j t z ht hx hm
  cases i
  · exact d.base ht
  exact d.shared _ ⟨ht.1, d.before _ ht hx (d.mem.mp hm)⟩

lemma sweep (he : r.Entry l) (hs : Earlier l s) :
    Ev (Sweep T γ C (sp ∘ (fun u => r.Z true (u, l.2))) s l.1) := by
  let X : Hy (ℝ → V 4) := fun u => ((r.S true).orbit (u, l.2)).1
  have hab : Ev (∀ u ∈ Icc s l.1, DifferentiableAt ℝ X u ∧ Tilt T γ C (X u) (deriv X u)) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    have hu' : Earlier l u := (Ev.and hs hu).mono fun h => ⟨h.1.1.trans h.2.1, h.2.2⟩
    have k := he.earlier hu'
    obtain ⟨t, ht, hn⟩ := isCompact_Icc.exists_near k.ran
    have hm := d.steep ht _ (d.centered.orbit k hn true)
    filter_upwards [hm, (d.centered.clean k true).valid] with _ hm hv
    have dx : HasDerivAt X _ u := dpos hv.run.deriv
    rw [dx.deriv]
    exact ⟨dx.differentiableAt, hm⟩
  filter_upwards [hab, hs] with _ ha hs
  rw [show sp ∘ _ = X by funext u; exact Z_sp _ _]
  exact ⟨hs.2, fun _ hu => (ha _ hu).2, fun _ hu => (ha _ hu).1⟩

lemma back (he : r.Reach i l) (hs : Earlier l s) : r.Reach i (s, l.2) := by
  have k := he.toEntry.earlier hs
  cases i
  · exact k.reach
  refine ⟨k, d.mem.mpr ?_⟩
  filter_upwards [d.mem.mp he.mem, d.sweep he.toEntry hs] with _ hm hw using hw.domain hm

lemma layered (hn : Ev (3 ≤ m)) (hm : m ≲ 1)
    (hb : r.W.Bounds .base 1 r.W.w (lift r.A)) : r.Layered where
  toCentered := d.centered
  normal := d.red ▸ normal d.sector hn
  bounds := hb
  back := d.back
  low he hl hs := by
    have ar := d.centered.arrive (d.back he hs)
    refine ⟨Or.elim ar (·.1) (·.1), ?_⟩
    rw [d.red] at hl ⊢
    filter_upwards [hl.2, d.sweep he.toEntry hs] with _ h hw using hw.lower h
  finite z hz := by
    rw [d.red] at hz ⊢
    obtain ⟨C, _, hm⟩ := hm
    obtain ⟨n, hc⟩ := exists_nat_gt C
    have hp := (normal d.sector hn z hz).d_pos
    refine ⟨n, .of_le (hp.mono fun h => pow_nonneg h.le n) ?_⟩
    filter_upwards [hp, hm, d.sector.valid, hz.2] with _ hp hm hv hb
    rw [abs_one, mul_one] at hm
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp (hv.ρ_lt_one_band hb).le
      (((le_abs_self _).trans hm).trans hc.le)
  leg _ he hb := by
    rw [d.red] at hb ⊢
    exact d.stop hn hm _ _
      (fun _ ha => (d.centered.here.mp (d.centered.arrive (d.back he ha))).1)
      (fun _ ha => d.sweep he.toEntry ha) (.of_forall rfl) hb

end Red

/-! ## Ordinary layers -/

variable {A : Hy Principal} {A₀ : Principal} {K : ℝ} {P : Passage} {ξ : Hy (V 4 → ℝ)}

lemma ordinary : Ordinary P (flatWindow P) := ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma layered_flat (ra : Rails (fun _ => A) (fun _ => A₀) K P)
    (ha : ∀ z : Hy (V 5), P.Halo z → AllJetAt .base 1 A (sp z))
    (hl : Launch K (P.x 0) (P.p 0) ξ) :
    Layered ⟨K, fun _ => A, fun _ => A₀, P, flatWindow P, ξ⟩ where
  toRails := ra
  baseSheet := rfl
  launch := hl
  shared _ _ _ _ ht _ _ := ra.base ht
  normal := ordinary.normal
  bounds := ordinary.common (fun _ hz => all_pre (spCLM 4) (ha _ hz)) _
  back {i} _ _ he hs := by
    refine ⟨he.toEntry.earlier hs, ?_⟩
    cases i
    · exact .of_forall trivial
    · exact .of_forall (.inr trivial)
  low _ h := h.2.exists.choose_spec.elim
  finite _ _ := ⟨0, by simp only [pow_zero]; exact .rfl⟩
  leg hf := (hf ordinary.flat).elim

end Frame

/-! ## Estimates anchored at a band point

To gain a depth we freeze all magnification lengths and orders at one band
point z. Bounds with these frozen lengths are available not only there but
at other points y ("scene"): those in the band with comparable parameters,
or in the low region where the errors vanish.
-/

variable {W : Window} {z y y' : Hy (V 5)}

def Scene (W : Window) (z y : Hy (V 5)) :=
  W.Low y ∨ (W.Band y ∧ Compare W z y)

lemma Scene.refl (hz : W.Band z) : Scene W z z :=
  Or.inr ⟨hz, .mk .rfl .rfl (fun _ => .rfl)⟩

lemma Scene.under (hy : Scene W z y) : W.under y := hy.elim (·.1) (·.1.1)
lemma Scene.actual (hy : Scene W z y) : W.Here true y := hy.imp_right (·.1)

lemma Compare.trans (h : Compare W z y) (h' : Compare W y y') : Compare W z y' :=
  ⟨h.depth.trans h'.depth, h.width.trans h'.width, fun i => (h.length i).trans (h'.length i)⟩

lemma Compare.eq (he : Ev (y = y')) : Compare W y y' :=
  ⟨.of_ev_eq (he.mono (congrArg _)), .of_ev_eq (he.mono (congrArg _)),
    fun i => .of_ev_eq (he.mono (congrArg fun x => W.L x i))⟩

variable {wt out : Hy (V 5 → ℝ)}
structure WeightAt (W : Window) (wt out : Hy (V 5 → ℝ)) (z : Hy (V 5)) : Prop where
  small : wt z ≲ 1
  big : W.w z ≲ wt z
  pos : Ev (0 < wt z)
  compare {y : Hy (V 5)} : Compare W z y → wt y ≲ wt z
  gain : wt z * W.d z ≲ out z

def Weight (W : Window) (wt out : Hy (V 5 → ℝ)) :=
  ∀ {z : Hy (V 5)}, W.NormalAt z → WeightAt W wt out z

lemma Weight.w : Weight W W.w W.wHJ := by
  intro z h
  exact ⟨by ugrow [h.w_le, h.d_le], .rfl, h.w_pos, fun he => he.width.2, .rfl⟩

lemma Weight.w2 : Weight W W.w2 W.w1 := by
  intro z h
  unfold Window.w1 Window.w2
  exact ⟨by ugrow [h.w_le, h.d_le],
    by ugrow [h.d_pos, h.d_le], by ugrow [h.w_pos, h.d_pos],
    fun he => by ugrow [he.width, he.depth], by ugrow []⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget}
  {R : Hy ℝ} {f : Pair E} {L M : Hy (V 5)}

def diff (f : Pair E) : Hy (V 5 → E) := fun y => f true y - f false y

lemma weaken (hn : W.Normal) (hb : W.Bounds b R W.w1 f) : W.Bounds b R W.w2 f where
  under := hb.under
  low := hb.low
  band z hz := (hb.band _ hz).mag.mono (by
    unfold Window.w1 Window.w2
    ugrow [(hn _ hz).d_le])

lemma move_point {f : Hy (V 5 → E)} (hf : Mag b L R f y) (he : Ev (y = y')) :
    Mag b L R f y' :=
  hf.jet.congr (he.mono fun he => by rw [he])

lemma rescale {f : Hy (V 5 → E)} (hf : Mag b M R f y) (ha : Awake M)
    (h : ∀ i, L i ≲ M i) : Mag b L R f y := by
  refine hf.pre (g := fun v => y + L * v) ha (.of_forall (by simp)) ?_
  simp only [add_sub_cancel_left]
  refine AllJetAt.pi fun i => ?_
  have hi : AllJetAt b 1 (fun v : V 5 => v) 0 := .id (.const _)
  have hb : L i / M i ≲[b] 1 := by ugrow [h i]
  simpa only [Pi.div_apply, Pi.mul_apply, mul_div_right_comm, smul_eq_mul, one_mul]
    using (hi.apply i).const_smul hb

omit [NormedSpace ℝ E] in
lemma diff_zero (he : Ev (f true =ᶠ[𝓝 y] f false)) : Ev (diff f =ᶠ[𝓝 y] fun _ => 0) :=
  he.mono fun he => he.mono fun _ he => sub_eq_zero.mpr he

lemma scene_diff (hn : W.Normal) (hw : WeightAt W wt out z) (hb : W.Bounds b R wt f)
    (hy : Scene W z y) : Mag b (W.L z) (R * wt z) (diff f) y := by
  rcases hy with hl|⟨hy, hc⟩
  · exact Mag.zero.congr (diff_zero (hb.low _ hl))
  exact (rescale (hb.band _ hy).mag (hn _ hy).awake (fun i => (hc.length i).1)).mono
    ((Budget.Bound.refl _).mul (b.of_bound (hw.compare hc)))

lemma scene_mag (hn : W.Normal) (hz : W.Band z) (hw : Weight W wt out)
    (hb : W.Bounds b R wt f) (hy : Scene W z y) : Mag b (W.L z) R (f true) y := by
  have n := hn _ hz
  have hd := (scene_diff hn (hw n) hb hy).mono (S := R) (by ugrow [(hw n).small])
  have h0 := Mag.of_plain (hb.under _ hy.under) (fun i => b.of_bound (n.L_le i))
  simpa only [diff, sub_add_cancel] using hd.add h0

def Full (W : Window) (i : Bool) := i = false ∨ W.Flat

lemma plain (hn : W.Normal) (hw : Weight W wt out) (hb : W.Bounds b R wt f)
    {i} (hi : Full W i) (hz : W.Here i z) : AllJetAt b R (f i) z := by
  cases i
  · exact hb.under _ hz
  rcases hz with hl|hz
  · exact (hb.under _ hl.1).congr (hb.low _ hl)
  have hf := (Or.resolve_left hi (by decide)) z hz
  exact (scene_mag hn hz hw hb (.refl hz)).unscale_easy (hn _ hz).awake fun i =>
    .of_ev_eq (hf.mono fun he => by simp [he.2.2])

namespace Frame

variable {r : Frame} {l : Hy Label} {i : Bool}

lemma Layered.white (h : r.Layered) (hi : Full r.W i) (he : r.Reach i l) :
    White (r.S i) l := by
  refine ⟨h.clean he.toEntry i, fun _ hs => h.clean (he.toEntry.earlier hs) i, ?_⟩
  intro s hs
  have j := Mag.one.mpr (plain h.normal Weight.w h.bounds hi (h.arrive (h.back he hs)))
  exact Mag.one.mp ((Mag.lift_iff (θ := s)).mp (by simpa only [tx_one]))

lemma Layered.phase_jet (h : r.Layered) (hi : Full r.W i) (hz : r.W.Here i z) :
    AllJetAt .base 1 (r.phase i) z :=
  (h.white hi (h.label hz)).φ.congr_point (h.zg hz)

lemma Layered.p_jet (h : r.Layered) (hz : r.W.under z) :
    AllJetAt .base 1 (r.p false) z :=
  (h.white (.inl rfl) (h.label hz)).p.congr_point (h.zg hz)

structure Anchor (r : Frame) (z : Hy (V 5)) : Prop extends r.Layered where
  red : ¬ r.W.Flat
  band : r.W.Band z

lemma Layered.package_estimate (h : r.Layered) (hw : Weight r.W wt out)
    (full : ∀ (i) (z : Hy (V 5)), Full r.W i → r.W.Here i z → AllJetAt b R (f i) z)
    (low : ∀ z : Hy (V 5), r.W.Low z → Ev (f true =ᶠ[𝓝 z] f false))
    (band : ∀ z : Hy (V 5), r.Anchor z →
      Mag b (r.W.L z) (R * wt z * r.W.d z) (diff f) z) :
    r.W.Bounds b R out f := by
  refine ⟨fun _ => full false _ (.inl rfl), low, ?_⟩
  intro z hz
  have n := h.normal _ hz
  by_cases hf : r.W.Flat
  · have j := (full true z (.inr hf) (.inr hz)).sub (full false z (.inl rfl) hz.1)
    have jm := Mag.of_plain j (fun i => b.of_bound (n.L_le i))
    have hd : Ev (r.W.d z = 1) := (hf z hz).mono (·.1)
    have he : Ev (r.W.w z = 1) := (hf z hz).mono (·.2.1)
    exact jm.mono (by ugrow [hd, he, (hw n).big, (hw n).gain])
  exact (band z ⟨h, hf, hz⟩).mono (by ugrow [(hw n).gain])

namespace Anchor
variable (a : r.Anchor z)
include a

lemma self : Scene r.W z z := .refl a.band
lemma sizes : r.W.NormalAt z := a.normal _ a.band

lemma mag {f : Hy (V 5 → E)} (j : AllJetAt b R f y) : Mag b (r.W.L z) R f y :=
  .of_plain j fun i => b.of_bound (a.sizes.L_le i)

lemma actual (hw : Weight r.W wt out) (hb : r.W.Bounds b R wt f) (hy : Scene r.W z y) :
    Mag b (r.W.L z) R (f true) y :=
  scene_mag a.normal a.band hw hb hy

lemma delta (hw : Weight r.W wt out) (hb : r.W.Bounds b R wt f) (hy : Scene r.W z y) :
    Mag b (r.W.L z) (R * wt z) (diff f) y :=
  scene_diff a.normal (hw a.sizes) hb hy

lemma metric_delta (hy : Scene r.W z y) :
    Mag .base (r.W.L z) (r.W.w z) (diff (lift r.A)) y := by
  simpa only [one_mul] using a.delta Weight.w a.bounds hy

end Anchor

def gradA (r : Frame) : Pair (Fin 4 → Mat 4 4) :=
  fun i y k => pd k (r.A i) (sp y)

lemma gradA_eq [UIdx] {y : V 5} (hy : DifferentiableAt ℝ (lift r.A i) y) (k : Fin 4) :
    r.gradA i y k = pd k.succ (lift r.A i) y := by
  have hd : DifferentiableAt ℝ (lift r.A i) (tx (y 0) (sp y)) := by simpa
  simpa only [lift, gradA, sp_tx, tx_sp] using pd_tx_right hd k

lemma Layered.metric_diff (h : r.Layered) (hy : r.W.Here i y) :
    Ev (∀ᶠ v in 𝓝 y, DifferentiableAt ℝ (lift r.A i) v) :=
  (h.bounds.cd h.normal 1 i y hy).mono fun hc =>
    (hc.eventually (by simp)).mono fun _ hd => hd.differentiableAt (by simp)

namespace Anchor
variable (a : r.Anchor z)
include a

lemma gradient_under (hy : Scene r.W z y) :
    Mag .base (r.W.L z) 1 (r.gradA false) y :=
  a.mag (.pi fun k => ((a.bounds.under y hy.under).pd k.succ).congr
    ((a.metric_diff (i := false) hy.under).mono fun h => h.mono fun _ hd => gradA_eq hd k))

lemma gradient_delta (hy : Scene r.W z y) :
    Mag .base (r.W.L z) (r.W.w z / r.W.d z) (diff r.gradA) y := by
  refine Mag.pi fun k => (((a.metric_delta hy).pd a.sizes.awake k.succ).mono
    (by ugrow [a.sizes.d_L k.succ, a.sizes.d_pos])).congr ?_
  filter_upwards [a.metric_diff hy.actual, a.metric_diff (i := false) hy.under] with _ ha hu
  filter_upwards [ha, hu] with v ha hu
  exact (congrArg₂ (· - ·) (gradA_eq ha k) (gradA_eq hu k)).trans (pd_sub ha hu).symm

lemma gradient (hy : Scene r.W z y) : Mag .base (r.W.L z) 1 (r.gradA true) y := by
  have hl : r.W.w z / r.W.d z ≲[.base] 1 := by ugrow [a.sizes.w_le, a.sizes.d_le]
  simpa only [diff, sub_add_cancel] using ((a.gradient_delta hy).mono hl).add (a.gradient_under hy)

end Anchor

/-! ## The short leg in a scene -/

lemma bound_pi {v : Hy (V 5)} (h : ∀ i, v i ≲ 1) : ‖v‖ ≲ 1 :=
  Budget.bound_base.mp (show AllJetAt .base 1 (fun _ : ℝ => v) 0 from
    .pi fun i => .const (Budget.bound_base.mpr (h i).abs)).val

lemma mvt (h : Hy Hop) (hc : ∀ u : Hy ℝ, Hop.Inside u → Clean h.S (h.row u))
    {u : Hy ℝ} (hu : Hop.Inside u) (i : Fin 5) :
    h.center u i - h.center 0 i ≲ h.δ := by
  let D : Hy (ℝ → V 5) := fun t => fderiv ℝ h.S.Z (h.row t) (h.δ, 0)
  have ht' (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 u)) : Hop.Inside t :=
    (ht.and hu).mono fun hi => ⟨hi.1.1, hi.1.2.trans hi.2.2⟩
  have hd : Ev (∀ t ∈ Icc 0 u, HasDerivAt h.center (D t) t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    filter_upwards [(hc _ (ht' t ht)).valid] with _ hv
    apply hv.cdZ.differentiableAt_one.hasFDerivAt.comp_hasDerivAt _ (f := h.row)
    have ha : HasDerivAt (fun v => h.δ * v) h.δ t := by
      simpa using (hasDerivAt_id' t).const_mul h.δ
    exact (ha.prodMk (hasDerivAt_const t (0 : V 4))).const_add h.l
  have he : Ev (∃ t ∈ Icc 0 u, h.center u i - h.center 0 i = D t i * (u - 0)) := by
    filter_upwards [hu, hd] with _ hu hd
    exact Tip.mvt (fun v => h.center v i) (fun v => D v i) hu.1
      fun t ht => hasDerivAt_pi.mp (hd t ht) i
  simp only [sub_zero] at he
  obtain ⟨t, he⟩ := ev_exists.mp he
  have ht := ht' t (he.mono (·.1))
  have hl : Ev (|D t i| ≤ ‖fderiv ℝ h.S.Z (h.row t)‖ * ‖(h.δ, (0 : V 4))‖) :=
    .of_forall ((norm_le_pi_norm (D t) i).trans (ContinuousLinearMap.le_opNorm ..))
  simp only [Prod.norm_def, norm_zero, max_eq_left (abs_nonneg (_ : ℝ)), Real.norm_eq_abs] at hl
  have hd' : D t i ≲ h.δ := by ugrow [hl, (hc t ht).dz]
  exact (Bound.of_ev_eq (he.mono (·.2))).trans (by simpa using hd'.mul hu.bound)

def ride (r : Frame) (z : Hy (V 5)) (k : Hy Label) (δ : Hy ℝ) : Hy Hop :=
  ⟨r.S true, k, δ, r.W.L z⟩

structure Leg (r : Frame) (z : Hy (V 5)) (k : Hy Label) (δ : Hy ℝ) : Prop where
  clean (u : Hy ℝ) : Hop.Inside u → Clean (r.S true) ((r.ride z k δ).row u)
  scene (u : Hy ℝ) : Hop.Inside u → Scene r.W z ((r.ride z k δ).center u)
  low : r.W.Low ((r.ride z k δ).center 0)
  span : δ ≲ r.W.d z
  pos : Ev (0 < δ)

namespace Anchor
variable (a : r.Anchor z)
include a

lemma ride_to (hy : Scene r.W z y) (hn : ¬ r.W.Low y) :
    ∃ (k : Hy Label) (δ : Hy ℝ), Leg r z k δ ∧ Ev ((r.ride z k δ).center 1 = y) := by
  let l : Hy Label := r.G true y
  have hr : r.Reach true l := a.label hy.actual
  have he : Ev (r.Z true l = y) := a.zg hy.actual
  obtain ⟨hb, hc⟩ := Or.resolve_left hy hn
  have hc' : Compare r.W z (r.Z true l) := hc.trans (.eq (he.mono Eq.symm))
  obtain ⟨s, hs⟩ := a.leg a.red hr (a.band_zg hb)
  let δ : Hy ℝ := l.1 - s
  let k : Hy Label := (s, l.2)
  have hp : Ev (0 < δ) := by
    by_contra nh
    refine hn ⟨hb.1, ?_⟩
    filter_upwards [hs.low.2, he, hs.range, ev_not.mpr nh] with _ hl he hr h
    rwa [hr.2.antisymm (sub_nonpos.mp (not_lt.mp h)), Prod.mk.eta, he] at hl
  have mid (u : Hy ℝ) (hu : Hop.Inside u) :
      Clean (r.S true) ((r.ride z k δ).row u) ∧ Scene r.W z ((r.ride z k δ).center u) := by
    let t : Hy ℝ := s + δ * u
    have ht : Ev (t ∈ Icc s l.1) := by
      filter_upwards [hp, hu] with _ hp hu
      refine ⟨le_add_of_nonneg_right (mul_nonneg hp.le hu.1), ?_⟩
      exact le_trans (add_le_add (le_refl s) (mul_le_of_le_one_right hp.le hu.2))
        (add_sub_cancel ..).le
    have ht' : Earlier l t := (hs.range.and ht).mono fun h => ⟨h.1.1.trans h.2.1, h.2.2⟩
    have row [UIdx] : (r.ride z k δ).row u = (t, l.2) := Prod.ext rfl (add_zero _)
    simp only [Hop.center, row]
    have hm := a.back hr ht'
    refine ⟨a.clean hm.toEntry true, ?_⟩
    rcases a.arrive hm with hl|hb
    · exact Or.inl hl
    · exact Or.inr ⟨hb, hc'.trans (hs.compare _ ht hb)⟩
  refine ⟨k, δ, ⟨fun _ hu => (mid _ hu).1, fun _ hu => (mid _ hu).2, ?_,
    hs.span.trans hc'.depth.2, hp⟩, ?_⟩
  · simp only [Hop.center, Hop.row_zero]
    exact hs.low
  · have row [UIdx] : (r.ride z k δ).row 1 = l :=
      Prod.ext (show s + δ * 1 = _ by rw [mul_one, add_sub_cancel]) (add_zero _)
    simp only [Hop.center, row]
    exact he

lemma low_momentum (hl : r.W.Low y) : Mag .base (r.W.L z) 1 (r.p true) y :=
  a.mag ((a.p_jet hl.1).congr (a.low_p hl))

lemma ready {k : Hy Label} {δ : Hy ℝ} (h : Leg r z k δ) : Hop.Ready (r.ride z k δ) where
  clean := h.clean
  span := h.span.trans a.sizes.d_le
  dim := Ev.mono a.sizes.awake fun hn => funext fun i => mul_inv_cancel₀ (hn i)
  ratio := bound_pi fun i => by
    change δ * (r.W.L z i)⁻¹ ≲ 1
    ugrow [h.span.trans (a.sizes.d_L i)]
  dist u hu := bound_pi fun i => by
    change (r.W.L z i)⁻¹ * (_ - _) ≲ 1
    have hd := (mvt (r.ride z k δ) h.clean hu i).trans (h.span.trans (a.sizes.d_L i))
    ugrow [hd]
  initial := a.low_momentum h.low
  metric _ hu := a.actual Weight.w a.bounds (h.scene _ hu)
  partials _ hu := (a.gradient (h.scene _ hu)).apply

lemma momentum (hy : Scene r.W z y) : Mag .base (r.W.L z) 1 (r.p true) y := by
  by_cases hn : r.W.Low y
  · exact a.low_momentum hn
  obtain ⟨_, _, h, he⟩ := a.ride_to hy hn
  exact move_point (a.ready h).p he

end Anchor

def drift (r : Frame) (f : Pair E) : Pair E := fun i y => fderiv ℝ (f i) y (r.velo i y)

/-- Forcing term for transporting the difference along the true field. -/
def residual (r : Frame) (f : Pair E) (M : Hy (V 5 → E →L[ℝ] E)) : Hy (V 5 → E) :=
  fun y => diff (r.drift f) y - M y (diff f y) - fderiv ℝ (f false) y (diff r.velo y)

lemma residual_eq {M : Hy (V 5 → E →L[ℝ] E)} [UIdx] {v : V 5}
    (h : DifferentiableAt ℝ (f true) v) (g : DifferentiableAt ℝ (f false) v) :
    fderiv ℝ (diff f) v (r.velo true v) = M v (diff f v) + r.residual f M v := by
  unfold residual diff drift
  simp only [fderiv_fun_sub h g, sub_apply, map_sub]
  abel

lemma Anchor.gain [CompleteSpace E] (a : r.Anchor z) (hy : Scene r.W z y)
    (M : Hy (V 5 → E →L[ℝ] E)) (hp : Ev (0 < R))
    (hd : ∀ (i) (y : Hy (V 5)), r.W.Here i y → Ev (ContDiffAt ℝ 1 (f i) y))
    (hl : ∀ y : Hy (V 5), r.W.Low y → Ev (f true =ᶠ[𝓝 y] f false))
    (hm : ∀ y : Hy (V 5), Scene r.W z y → Mag .base (r.W.L z) 1 M y)
    (hf : ∀ y : Hy (V 5), Scene r.W z y → Mag b (r.W.L z) R (r.residual f M) y) :
    Mag b (r.W.L z) (R * r.W.d z) (diff f) y := by
  by_cases hn : r.W.Low y
  · exact Mag.zero.congr (diff_zero (hl y hn))
  obtain ⟨k, δ, h, he⟩ := a.ride_to hy hn
  refine Mag.mono (R := δ * R) ?_ (by ugrow [h.span])
  refine move_point ?_ he
  apply (a.ready h).gain ((h.pos.and hp).mono fun hi => mul_pos hi.1 hi.2) _
    (fun _ hu => hm _ (h.scene _ hu)) (fun _ hu => hf _ (h.scene _ hu))
  · exact (Mag.zero (L := r.W.L z)).congr (diff_zero (hl _ h.low))
  intro u hu
  have hs := h.scene u hu
  filter_upwards [hd true _ hs.actual, hd false _ hs.under] with _ ha hb
  filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with v hv hw
  exact ⟨hv.differentiableAt_one.sub hw.differentiableAt_one,
    residual_eq hv.differentiableAt_one hw.differentiableAt_one⟩

/-! ## Applying the gain: momentum, then phase -/

variable {G F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma eval_mag {M : Hy (V 5 → E →L[ℝ] F)} {f : Hy (V 5 → E)} {S : Hy ℝ}
    (hm : Mag b L R M y) (hf : Mag b L S f y) :
    Mag b L (R * S) (fun v => M v (f v)) y :=
  hm.bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hf

/-- Order arithmetic on bounded pairs. -/
structure OrderJet (L : Hy (V 5)) (R : Hy ℝ) (f : Pair E) (y : Hy (V 5)) : Prop where
  both (i : Bool) : Mag .base L 1 (f i) y
  delta : Mag .base L R (diff f) y

namespace OrderJet

lemma mono (hf : OrderJet L R f y) {S : Hy ℝ} (h : R ≲ S) : OrderJet L S f y :=
  ⟨hf.both, hf.delta.mono (Budget.bound_base.mpr h)⟩

lemma map (T : E →L[ℝ] F) (hf : OrderJet L R f y) :
    OrderJet L R (fun i v => T (f i v)) y := by
  refine ⟨fun i => (hf.both i).map T, ?_⟩
  simpa only [diff, map_sub] using! hf.delta.map T

lemma smul (c : ℝ) (hf : OrderJet L R f y) :
    OrderJet L R (fun i v => c • f i v) y :=
  hf.map (c • ContinuousLinearMap.id ℝ E)

lemma bilinear (T : E →L[ℝ] F →L[ℝ] G) {g : Pair F}
    (hf : OrderJet L R f y) (hg : OrderJet L R g y) :
    OrderJet L R (fun i v => T (f i v) (g i v)) y where
  both i := by simpa only [one_mul] using (hf.both i).bilinear T (hg.both i)
  delta := by
    have h1 := hf.delta.bilinear T (hg.both true)
    have h2 := (hf.both false).bilinear T hg.delta
    simp only [mul_one] at h1
    simp only [one_mul] at h2
    simpa only [diff, map_sub, sub_apply, sub_add_sub_cancel] using! h1.add h2

lemma pi {I : Type} [Fintype I] {p : Pair (I → E)}
    (h : ∀ i, OrderJet L R (fun j v => p j v i) y) : OrderJet L R p y :=
  ⟨fun j => .pi fun i => (h i).both j, .pi fun i => (h i).delta⟩

lemma difference {g : Pair E} (hf : OrderJet L R f y)
    (he : ∀ i, Ev (g i =ᶠ[𝓝 y] f i)) : Mag .base L R (diff g) y :=
  hf.delta.congr (((he true).and (he false)).mono fun h => h.1.sub h.2)

end OrderJet

namespace Anchor
variable (a : r.Anchor z)
include a

lemma metric_pair (hy : Scene r.W z y) :
    OrderJet (r.W.L z) (r.W.w z) (lift r.A) y where
  both
    | true => a.actual Weight.w a.bounds hy
    | false => a.mag (a.bounds.under _ hy.under)
  delta := a.metric_delta hy

lemma grad_pair (hy : Scene r.W z y) (k) :
    OrderJet (r.W.L z) (r.W.w z / r.W.d z) (fun i v => r.gradA i v k) y where
  both
    | true => (a.gradient hy).apply k
    | false => (a.gradient_under hy).apply k
  delta := (a.gradient_delta hy).apply k

lemma both_p (hy : Scene r.W z y) (i) : Mag .base (r.W.L z) 1 (r.p i) y := by
  cases i
  · exact a.mag (a.p_jet hy.under)
  · exact a.momentum hy

lemma here_scene (hy : Scene r.W z y) (i) : Ev ((r.S i).Here y) := by
  cases i
  · exact a.sheet hy.under
  · exact a.sheet hy.actual

lemma velo_delta (hy : Scene r.W z y) (hw : r.W.w z ≲ R)
    (hp : OrderJet (r.W.L z) R r.p y) :
    Mag .base (r.W.L z) R (diff r.velo) y := by
  have hs := ((((a.metric_pair hy).mono hw).bilinear
    (mulVecB (m := Fin 4) (n := Fin 4)) hp).smul (2 * r.P.σ)).delta
  refine Mag.pi ?_
  intro i
  cases i using Fin.cases with
  | zero =>
    change Mag _ _ _ (fun _ => (1 : ℝ) - 1) _
    simp only [sub_self]
    exact .zero
  | succ i => exact hs.apply i

lemma drift_p (hy : Scene r.W z y) (hw : r.W.w z / r.W.d z ≲ R)
    (hp : OrderJet (r.W.L z) R r.p y) :
    Mag .base (r.W.L z) R (diff (r.drift r.p)) y := by
  have hi (k : Fin 4) := hp.bilinear (dotProductB (n := Fin 4))
    (((a.grad_pair hy k).mono hw).bilinear (mulVecB (m := Fin 4) (n := Fin 4)) hp)
  have hv : OrderJet (r.W.L z) R
      (fun i v k => r.p i v ⬝ᵥ (r.gradA i v k *ᵥ r.p i v)) y := OrderJet.pi hi
  refine (hv.smul (-r.P.σ)).difference (fun i => (a.here_scene hy i).mono
    fun h => h.near.mono fun _ h => h.dp)

lemma pure_gain [CompleteSpace E] (hy : Scene r.W z y) (hp : Ev (0 < R))
    (hd : ∀ (i) (y : Hy (V 5)), r.W.Here i y → Ev (ContDiffAt ℝ 1 (f i) y))
    (hl : ∀ y : Hy (V 5), r.W.Low y → Ev (f true =ᶠ[𝓝 y] f false))
    (hu : ∀ y : Hy (V 5), r.W.under y → AllJetAt .base 1 (f false) y)
    (est : ∀ y : Hy (V 5), Scene r.W z y →
      Mag .base (r.W.L z) R (diff r.velo) y ∧ Mag .base (r.W.L z) R (diff (r.drift f)) y) :
    Mag .base (r.W.L z) (R * r.W.d z) (diff f) y := by
  refine a.gain hy (fun _ => 0) hp hd hl (fun _ _ => .zero) (fun y hy => ?_)
  obtain ⟨hv, hf⟩ := est y hy
  unfold residual
  simp only [zero_apply, sub_zero]
  refine hf.sub ?_
  simpa only [one_mul] using eval_mag (a.mag (hu y hy.under).fderiv) hv

lemma boost_p (hy : Scene r.W z y) (hp : Ev (0 < R)) (hw : r.W.w z / r.W.d z ≲ R)
    (old : ∀ y : Hy (V 5), Scene r.W z y → OrderJet (r.W.L z) R r.p y) :
    OrderJet (r.W.L z) (R * r.W.d z) r.p y := by
  have hw' : r.W.w z ≲ R := by ugrow [hw, a.sizes.d_le, a.sizes.d_pos]
  exact ⟨a.both_p hy, a.pure_gain hy hp (fun _ _ hz => (a.sheet hz).mono (·.cdp))
    (fun _ => a.low_p) (fun _ => a.p_jet)
    (fun y hy => ⟨a.velo_delta hy hw' (old y hy), a.drift_p hy hw (old y hy)⟩)⟩

/-- Gain depth by depth: an error of size R/d goes into the source of
the difference transport (no derivatives of the error needed), giving an
improved size R. -/
lemma power_p (n : ℕ) (hp : Ev (0 < R)) (hw : r.W.w z ≲ R) (hn : r.W.d z ^ n ≲ R)
    (hy : Scene r.W z y) : OrderJet (r.W.L z) R r.p y := by
  have hd := a.sizes.d_pos
  induction n generalizing R y with
  | zero =>
    simp only [pow_zero] at hn
    exact ⟨a.both_p hy, ((a.both_p hy true).sub (a.both_p hy false)).mono
      (Budget.bound_base.mpr hn)⟩
  | succ n ih =>
    have hp' := (hp.and hd).mono (fun h => div_pos h.1 h.2)
    refine (a.boost_p hy hp' (by ugrow [hw])
      (fun _ => ih hp' (by ugrow [hd, a.sizes.d_le, hw]) ?_)).mono (by ugrow [])
    simp only [pow_succ] at hn
    ugrow [hd, hn]

lemma p_pair (hy : Scene r.W z y) : OrderJet (r.W.L z) (r.W.w z) r.p y := by
  obtain ⟨n, hn⟩ := a.finite _ a.band
  exact a.power_p n a.sizes.w_pos .rfl hn hy

lemma velocity_order (hy : Scene r.W z y) :
    Mag .base (r.W.L z) (r.W.w z) (diff r.velo) y :=
  a.velo_delta hy .rfl (a.p_pair hy)

omit a in
lemma along {S : Sheet} {v : V 5} (h : S.Here v) :
    fderiv ℝ S.φ v (S.Velo v) = H S.A S.σ (sp v, S.p v) := by
  rw [h.dφ, Velo, sp_tx, tx_zero, mul_one]
  have he := euler S.A S.σ (sp v, S.p v)
  rw [Prod.snd] at he
  rw [he]
  ring

lemma drift_phase (hy : Scene r.W z y) :
    Mag .base (r.W.L z) (r.W.w z) (diff (r.drift r.phase)) y := by
  have hp := a.p_pair hy
  have ho := (hp.bilinear (dotProductB (n := Fin 4))
    ((a.metric_pair hy).bilinear (mulVecB (m := Fin 4) (n := Fin 4)) hp)).smul r.P.σ
  exact ho.difference (fun i => (a.here_scene hy i).mono fun h =>
    h.near.mono fun _ h => along h)

lemma phase_delta :
    Mag .base (r.W.L z) (r.W.w z * r.W.d z) (diff r.phase) z :=
  a.pure_gain a.self a.sizes.w_pos (fun _ _ hz => (a.sheet hz).mono (·.cdφ))
    (fun _ => a.low_phase) (fun _ => a.phase_jet (.inl rfl))
    (fun _ hy => ⟨a.velocity_order hy, a.drift_phase hy⟩)

end Anchor

lemma Layered.eikonal (h : r.Layered) : r.W.Eikonal r.P (lift r.A) r.ξ r.phase where
  bounds := h.package_estimate Weight.w (fun _ _ => h.phase_jet) (fun _ => h.low_phase)
    (fun _ a => by simpa only [one_mul] using a.phase_delta)
  initial _ _ hz ht := ((h.sheet hz).and ht).mono fun e => e.1.initial e.2
  solves _ _ hz := (h.sheet hz).mono fun g => g.near.mono fun _ g => g.solves h.good.sign
  tracks _ _ := h.tracks

/-! ## Transport -/

structure Problem (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  wt : Hy (V 5 → ℝ)
  out : Hy (V 5 → ℝ)
  R : Hy ℝ
  b : Budget
  M : Pair (E →L[ℝ] E)
  F : Pair E
  data : Hy (V 4 → E)

def Problem.load (p : Problem E) (i : Bool) : Hy (Load E) :=
  ⟨p.M i, p.F i, p.data⟩

def solution (r : Frame) (p : Problem E) : Pair E := fun i => (p.load i).f (r.S i)

structure Prepared (r : Frame) (p : Problem E) : Prop extends r.Layered where
  weight : Weight r.W p.wt p.out
  scale : Ev (0 < p.R)
  matrix : r.W.Bounds .base 1 p.wt p.M
  force : r.W.Bounds p.b p.R p.wt p.F
  data (v : Hy (V 4)) : AllJetAt p.b p.R p.data v

namespace Prepared

variable {p : Problem E} (h : r.Prepared p)
include h

lemma along (he : r.Reach i l) : Ev ((p.load i).Along (r.S i) l) := by
  refine ev_back (h.clean he.toEntry i).nn (fun s hs => ?_)
  have hr := h.back he hs
  have ha := h.arrive hr
  filter_upwards [(h.clean hr.toEntry i).valid, h.matrix.cd h.normal 1 i _ ha,
    h.force.cd h.normal 1 i _ ha, (h.data l.2 1).cd] with _ hv hm hf hl
  norm_num at hm hf hl
  exact ⟨hv, hm, hf, hl⟩

lemma initial : r.W.Initial (r.solution p) p.data :=
  fun i _ hz ht => ((h.sheet hz).and ht).mono fun h => (p.load i).f_initial h.1 h.2

variable [CompleteSpace E]

lemma full (hi : Full r.W i) (hz : r.W.Here i z) :
    AllJetAt p.b p.R (r.solution p i) z := by
  have he := h.label hz
  exact ((h.white hi he).transport (h.along he) h.scale (h.data _)
    (fun _ hs => plain h.normal h.weight h.force hi (h.arrive (h.back he hs)))
    (fun _ hs => plain h.normal h.weight h.matrix hi (h.arrive (h.back he hs)))).congr_point
    (h.zg hz)

lemma cd (hz : r.W.Here i z) : Ev (ContDiffAt ℝ 1 (r.solution p i) z) := by
  filter_upwards [h.along (h.label hz), h.zg hz] with _ ha he
  rw [← he]
  exact ha.cdf

lemma law (hz : r.W.Here i z) :
    Ev (∀ᶠ y in 𝓝 z, r.drift (r.solution p) i y =
      p.M i y (r.solution p i y) + p.F i y) := by
  filter_upwards [h.along (h.label hz), h.zg hz] with _ ha he
  rw [← he]
  exact ha.here.valid.eventually (ha.near.mono fun _ ha => ha.equation)

lemma agree (hz : r.W.Low z) :
    Ev (r.solution p true =ᶠ[𝓝 z] r.solution p false) := by
  have hz' : r.W.Here true z := Or.inl hz
  have he := h.label hz'
  have hm : Ev (Back (r.G true z) fun k => ∀ᶠ v in 𝓝 (r.Z true k),
      p.M true v = p.M false v ∧ p.F true v = p.F false v) := by
    refine ev_back (h.clean he.toEntry true).nn (fun s hs => ?_)
    have hl := h.low he (h.low_zg hz) hs
    filter_upwards [h.matrix.low _ hl, h.force.low _ hl] with _ hm hf using hm.and hf
  filter_upwards [h.along he, h.along he.toEntry.reach, h.match_low hz, hm, h.zg hz']
    with _ ht hf hg hm he
  rw [← he]
  exact ht.glue hg hf rfl hm

variable {ι : Type} {c : Hy (V 4 → ι → ℂ)}

lemma supported (hd : ∀ y : Hy (V 4), Ev (y ∉ tsupport c) → Ev (∀ᶠ v in 𝓝 y, p.data v = 0))
    (hf : (r.window c).Supported p.F) : (r.window c).Supported (r.solution p) := by
  intro i z hz hc
  change r.W.Here i z at hz
  change ¬ Ev ((r.G i z).2 ∈ tsupport c) at hc
  have he := h.label hz
  have hm : Ev (Back (r.G i z) fun k => ∀ᶠ v in 𝓝 (r.Z i k), p.F i v = 0) := by
    refine ev_back (h.clean he.toEntry i).nn (fun s hs => ?_)
    have ha := h.back he hs
    exact hf i _ (h.arrive ha) (mt (h.core ha.toEntry).mp hc)
  filter_upwards [h.along he, hd _ (ev_not.mpr hc), hm, h.zg hz] with _ ha hd hm he
  rw [← he]
  exact ha.zero_germ hd hm

lemma error (hy : Scene r.W z y) :
    Ev (∀ᶠ v in 𝓝 y,
      diff (r.drift (r.solution p)) v - p.M true v (diff (r.solution p) v) =
        diff p.M v (r.solution p false v) + diff p.F v) := by
  filter_upwards [h.law hy.actual, h.law (i := false) hy.under] with _ ha hb
  filter_upwards [ha, hb] with _ ha hb
  simp only [diff, ha, hb, map_sub, sub_apply]
  abel

lemma forcing (a : r.Anchor z) (hy : Scene r.W z y) :
    Mag p.b (r.W.L z) (p.R * p.wt z) (r.residual (r.solution p) (p.M true)) y := by
  have j := h.full (.inl rfl) hy.under
  have e : Mag p.b (r.W.L z) (p.R * p.wt z)
      (fun v => diff (r.drift (r.solution p)) v - p.M true v (diff (r.solution p) v)) y := by
    have m := (a.delta h.weight h.matrix hy).mono_budget p.b.base_le
    exact (((eval_mag m (a.mag j)).mono (by ugrow [])).add (a.delta h.weight h.force hy)).congr
      (h.error hy)
  refine e.sub (eval_mag (a.mag j.fderiv) ?_)
  exact ((a.velocity_order hy).mono (Budget.base.of_bound (h.weight a.sizes).big)).mono_budget
    p.b.base_le

lemma estimates : r.W.Bounds p.b p.R p.out (r.solution p) := by
  refine h.package_estimate h.weight (fun _ _ => h.full) (fun _ => h.agree) (fun z a => ?_)
  exact a.gain a.self (p.M true)
    ((h.scale.and (h.weight a.sizes).pos).mono fun h => mul_pos h.1 h.2)
    (fun _ _ => h.cd) (fun _ => h.agree) (fun _ => a.actual h.weight h.matrix)
    (fun _ => h.forcing a)

end Prepared

/-! ### Conversion to the interface -/

lemma transport_eq [UIdx] (hs : r.P.σ = 1 ∨ r.P.σ = -1) {v : V 5}
    (hv : (r.S i).Here v) :
    transport r.P.σ (velocity (lift r.A) r.phase i v) (f i) v =
      r.P.σ • r.drift f i v := by
  have he : r.P.σ • r.velo i v = tx r.P.σ (velocity (lift r.A) r.phase i v) := by
    unfold velocity phase velo Velo
    rw [hv.cov]
    change r.P.σ • tx 1 ((2 * r.P.σ) • _) = _
    rw [← tx_smul, mul_one, smul_smul, show r.P.σ * (2 * r.P.σ) = 2 by
      rcases hs with e|e <;> rw [e] <;> norm_num]
    rfl
  rw [drift, ← map_smul, he, fderiv_apply_eq_sum_pd, Fin.sum_univ_succ]
  rfl

lemma Prepared.transport [CompleteSpace E] {p : Problem E} (h : r.Prepared p)
    (hz : r.W.Here i z) :
    Ev (∀ᶠ y in 𝓝 z, transport r.P.σ (velocity (lift r.A) r.phase i y) (r.solution p i) y =
      r.P.σ • (p.M i y (r.solution p i y) + p.F i y)) := by
  filter_upwards [h.law hz, h.sheet hz] with _ he hh
  filter_upwards [he, hh.near] with y he hh
  rw [transport_eq h.good.sign hh, he]

variable {ι : Type} [Fintype ι]

def mv : Matrix ι ι ℂ →L[ℝ] (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  (isBoundedBilinearMap_of_linear
    (Matrix.mulVecBilin (m := ι) (n := ι) (A := ℂ) ℝ ℝ)).toContinuousLinearMap

lemma bounds_smul (hf : W.Bounds b R wt f) (c : ℝ) :
    W.Bounds b R wt (fun i y => c • f i y) :=
  hf.map (c • ContinuousLinearMap.id ℝ E)

lemma supported_smul (hf : W.Supported f) (c : ℝ) :
    W.Supported (fun i y => c • f i y) :=
  fun _ _ hz hn => (hf _ _ hz hn).mono fun h =>
    h.mono fun _ he => (congrArg (c • ·) he).trans (smul_zero _)

variable {c : Hy (V 4 → ι → ℂ)}

omit [Fintype ι] in
lemma bounds_window : (r.window c).Bounds b R wt f ↔ r.W.Bounds b R wt f :=
  ⟨fun h => ⟨h.under, h.low, h.band⟩, fun h => ⟨h.under, h.low, h.band⟩⟩

lemma Layered.transports (h : r.Layered) (hc : Kick b (r.P.x 0) c) :
    (r.window c).Transports r.P.σ b (velocity (lift r.A) r.phase) c where
  scalar R F hr hf := by
    let p : Problem ℝ := ⟨r.W.w, r.W.wHJ, R, b,
      fun _ _ => 0, fun i y => r.P.σ • F i y, fun _ => 0⟩
    have k : r.Prepared p := by
      refine ⟨h, Weight.w, hr, ?_, bounds_smul (bounds_window.mp hf) r.P.σ, fun _ => .zero⟩
      refine ⟨fun _ _ => .zero, fun _ _ => .of_forall .rfl, fun _ _ => ?_⟩
      simp only [p, sub_self]; exact AllJetAt.zero
    refine ⟨r.solution p, bounds_window.mpr k.estimates, k.initial,
      fun i z hz => (k.transport hz).mono ?_⟩
    intro _ he
    exact he.mono fun y he => he.trans (by rcases h.good.sign with e|e <;> simp [p, e])
  system M R F launch hm hr hf hs hl := by
    let p : Problem (ι → ℂ) := ⟨r.W.w2, r.W.w1, R, b,
      fun i y => (-r.P.σ) • mv (M i y), fun i y => r.P.σ • F i y, if launch then c else fun _ => 0⟩
    have k : r.Prepared p := by
      refine ⟨h, Weight.w2, hr,
        bounds_smul ((weaken h.normal (bounds_window.mp hm)).map (mv (ι := ι))) (-r.P.σ),
        bounds_smul (bounds_window.mp hf) r.P.σ, fun y => ?_⟩
      simp only [p]
      split
      · rename_i hh
        exact (hc.jets y).mono (.of_ev_eq ((hl hh).mono Eq.symm))
      · exact .zero
    refine ⟨r.solution p, bounds_window.mpr k.estimates,
      k.supported ?_ (supported_smul hs _), k.initial, ?_⟩
    · intro y hy
      simp only [p]
      split
      · exact hy.mono fun h => notMem_tsupport_iff_eventuallyEq.mp h
      · exact .of_forall (Eventually.of_forall fun _ => rfl)
    · intro i z hz
      filter_upwards [k.transport hz] with _ he
      filter_upwards [he] with y he
      rw [he]
      change r.P.σ • ((-r.P.σ) • (M i y *ᵥ _) + r.P.σ • F i y) + _ = _
      rcases h.good.sign with e|e <;> simp [e]

/-! ## Both constructions are ready -/

omit [Fintype ι] in
lemma Layered.eikonal_window (h : r.Layered) (c : Hy (V 4 → ι → ℂ)) :
    (r.window c).Eikonal r.P (lift r.A) r.ξ r.phase :=
  ⟨bounds_window.mpr h.eikonal.bounds, h.eikonal.initial, h.eikonal.solves, h.eikonal.tracks⟩

lemma ready {K : ℝ} {A : Hy (Bool → Principal)} {P : Passage} (A₀ : Bool → Principal)
    (h : ∀ ξ : Hy (V 4 → ℝ), Launch K (P.x 0) (P.p 0) ξ → Layered ⟨K, A, A₀, P, W, ξ⟩) :
    Ready K A P W := by
  intro ξ hl b ι _ c hc
  let s : Frame := ⟨K, A, A₀, P, W, ξ⟩
  have k : s.Layered := h ξ hl
  exact ⟨(s.window c).core, s.phase, k.tight hc, k.eikonal_window c, k.transports hc⟩

end Frame

public theorem flatAPI : FlatAPI where
  flat {A A₀ x} hm p K := by
    obtain ⟨δ, hd, hr⟩ := short (A := fun _ => A) (A₀ := fun _ => A₀) (fun _ => hm) p K
    exact ⟨δ, hd, fun P hg tr hx hp ht ha =>
      Frame.ready _ (fun _ => Frame.layered_flat (hr P hg tr hx hp ht) ha)⟩

public theorem crossingAPI : CrossingAPI where
  crossing {S τ p σ A A₀} hd hs ht K _ hδ := by
    filter_upwards [Tip.passages hd hs ht K hδ] with h hp
    obtain ⟨P, tip, close, γ, C, sharp⟩ := hp
    refine ⟨P, tip, close, fun m hn hm =>
      ⟨Tip.normal hd.sector hn, fun hb => Frame.ready A₀ (fun _ hl =>
        Frame.Red.layered ⟨sharp, rfl, hl⟩ hn hm hb)⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Port.HJ.flatAPI SmoothBranching.Stab.Port.HJ.crossingAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ
