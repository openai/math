module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shield.EstimatesAlongTameFrame
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.DensityOfSmoothInputs
import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
import OAI.Analysis.Calculus.JetBounds.Basic

/-! # Storage in one port -/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff FastVector Analysis.NormEstimates.FastNormed FastVorticity

namespace VorticityPreparation.LocalizedVorticity.Shield
open Transport
open Chamber (ViscousTheory)
open scoped Finance Accounts

/-! ## Tokens -/

variable {c : Caps} [hW : Wallet c] {S : MotionSchedule} {A : Set R3} {G : Motion}
  {e : Env} {d : Port} {R t M : ℝ} {f u : VF}

abbrev tray (c : Caps) (d : Port) := { c.cell c.E0 with h := d.h }

namespace Shape

variable (hd : Shape c d R)
include hd

theorem pos : 0 < d.h := by pay [hd.h]

omit hW in
theorem positive : 0 < 4 * R := by pay [hd.rad]

theorem fits_wide : (tray c d).Fits d.center (4 * R) where
  L_pos := by change 0 < c.L; pay []
  h_pos := hd.pos
  small := by
    change ‖d.center‖ + d.h * _ < c.L / 2
    pay [hd.h, hd.rad, hd.center]

theorem fits : (tray c d).Fits d.center R :=
  hd.fits_wide.mono (by pay [hd.rad])

theorem well (hu : IsPacket R u) : WellField c.L (d.packet c.toRoom u) :=
  hd.fits.pack_field hu

theorem sup (hu : IsPacket R u) (hb : SupLe u M) : SupLe (d.packet c.toRoom u) M :=
  hd.fits.sup_pack hu.supp hb

theorem zone (hu : IsPacket R u) {x} (hx : x ∈ perBox c.L)
    (hout : d.h * (4 * R / 2) ≤ dist x d.center) :
    Vacant c (d.packet c.toRoom u) x := by
  intro y hy
  refine hd.fits.pack_eq_zero hu.supp ?_
  change d.h * R < perDist c.L _ _
  have gap := per_space hx hd.center (by pay [hd.rad, hd.h]) hout
  have hc : perDist c.L x y ≤ collar c :=
    (perDist_le ..).trans (by rw [dist_comm]; exact hy)
  rw [perDist_comm]
  linarith only [gap, hc, perDist_triangle c.L x y d.center,
    show collar c < d.h * R by pay [hd.h, hd.rad]]

theorem patches : Patches (tray c d) (4 * R) (fun _ : Unit => d.center) {()} :=
  ⟨hd.positive, hd.fits.L_pos, hd.pos, fun _ _ => hd.fits_wide,
    fun _ _ _ _ hn => (hn rfl).elim⟩

end Shape

/-- A field, typically in labels, fitted for storage with a single
inflation allowance. -/
structure Token (c : Caps) (d : Port) (R : ℝ) (f : VF) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  well : WellField c.L f
  bound : SupLe f ((1 + 2 * rate c) * M)
  tail {x} : x ∈ perBox c.L → d.h * (4 * R / 2) ≤ dist x d.center →
    ‖f x‖ ≤ tiny c ^ 2048 * M

namespace Token

variable (h : Token c d R f M) (hd : Shape c d R)
include h hd

omit hW in
theorem packet : IsPacket (4 * R) (d.extract (4 * R) f) :=
  d.extract_isPacket hd.positive h.well.toSol

theorem reassemble :
    SupLe (f - d.packet c.toRoom (d.extract (4 * R) f)) (tiny c * M) := by
  have e := hd.patches.discard (ε := tiny c ^ 2048 * M) h.well.cont h.well.per
    (by pay [h.nonneg]) (fun x hx hz => h.tail hx (hz _ (Finset.mem_singleton_self _)))
  rw [Patches.stack, Finset.sum_singleton] at e
  exact e.mono (by pay [extractCost_one, extractCost_le, h.nonneg])

theorem sup : SupLe (d.extract (4 * R) f) (inflation c * M) := by
  intro x
  by_cases hx : 4 * R < ‖x‖
  · rw [(h.packet hd).supp hx, norm_zero]
    pay [h.nonneg]
  let y := d.center + d.h • x
  have eq : d.packet c.toRoom (d.extract (4 * R) f) y = d.extract (4 * R) f x :=
    hd.fits_wide.pack_point (h.packet hd).supp (le_of_not_gt hx)
  have err := h.reassemble hd y
  rw [Pi.sub_apply, eq, norm_sub_rev] at err
  refine (norm_le_norm_sub_add ..).trans ((add_le_add err (h.bound y)).trans ?_)
  rw [← add_mul, add_left_comm]
  exact mul_le_mul_of_nonneg_right (add_le_add_right (by pay []) _) h.nonneg

end Token

omit hW in
theorem Rail.well (hg : Rail c S G) (t) (hf : WellField c.L f) :
    WellField c.L (pullVec (G t) f) := by
  refine ⟨⟨G.contDiff_pullVec t hf.smooth, ?_⟩, hg.per.pullVec t hf.per⟩
  rw [Motion.coordDivergence_pullVec G t (hf.smooth.of_le (by decide)), hf.div]
  rfl

namespace Tame

variable {q : ℝ → VF} {g : ℝ} {w : ℝ → VF}
  (h : Tame c S G e q g) (hd : Shape c d R)
  (hu : IsPacket R u) (hb : SupLe u M)
  (hw : Ride c.L e.ν (surrogate G e q) S.a S.b (d.packet c.toRoom u) w)
  (ht : t ∈ S.I)
include h hd hu hb hw ht

theorem token_close (hf : WellField c.L f)
    (close : SupLe (w t - f) (tiny c ^ 3000 * M)) :
    Token c d R (pullVec (G t) f) M := by
  have nn := hb.nonneg
  have tri x :
      ‖pullVec (G t) f x‖ ≤ tiny c ^ 2999 * M + ‖strands G w t x‖ := by
    refine (norm_le_norm_sub_add ..).trans (add_le_add ?_ le_rfl)
    rw [norm_sub_rev, strands, ← Pi.sub_apply, ← pullVec_sub]
    refine (h.rail.pull ..).trans ?_
    pay [close (G t x), nn]
  refine ⟨nn, h.rail.well t hf, fun x => (tri x).trans ?_,
    fun hx hout => (tri _).trans (by
      pay [(h.faint ht hw (hd.sup hu hb) (hd.zone hu hx hout)).1, nn])⟩
  refine (add_le_add le_rfl (h.all hw ht (hd.sup hu hb) x)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [show tiny c ^ 2999 ≤ rate c by pay []]) nn

omit ht in
theorem token_end : Token c d R (w S.b) M := by
  have e1 := h.token_close hd hu hb hw h.course.right (hw.slice h.course.right)
    (fun x => by rw [Pi.sub_apply, sub_self, norm_zero]; pay [hb.nonneg])
  rwa [h.rail.stop, pullVec_id] at e1

end Tame

/-! ## Actual storage -/

abbrev storedRun (c : Caps) (S : MotionSchedule) (e : Env) (f : VF) (d : Port) (u : VF) :=
  probe c.toRoom S e f (d.packet c.toRoom u)

theorem Busy.stock [KernelTheory] [Chamber.ViscousTheory]
    (h : Busy c S A e f) (hs : Stage c S A)
    (hd : Spare c A d R) (hu : IsPacket R u) (hb : SupLe u M) :
    Stored c S A e f d R u M ∧
    ∀ t ∈ S.I, Token c d R (strands (companionFrame c S A) (storedRun c S e f d u) t) M := by
  let F := companionFrame c S A
  let q := c.proxyOf (run c.toRoom S e f)
  let X := storedRun c S e f d u
  let w := shuttle c S F e q d u
  have tm := Wide.tame (hW.projection.busy h).wide hs.frame.toRail h.breeze
  have hw : Ride _ _ (surrogate F e q) _ _ _ w := tm.course.ride (hd.well hu)
  have hx := (h.prefix hs).test (hd.well hu)

  -- The replacement is accurate in the only region that matters (near the port).
  have close {t} (ht : t ∈ S.I) : SupLe (w t - X t) (tiny c ^ 3000 * M) := by
    refine h.reverse hs tm hx hw (hd.sup hu hb) ht ?_
    intro r hr y hy
    by_cases hout : d.h * (4 * R / 2) ≤ dist y d.center
    · exact .inl (hd.zone hu hy hout)
    right
    have zone z (hz : z ∈ A) : 1 ≤ dist y z := by
      have tri := dist_triangle d.center y z
      rw [dist_comm d.center y] at tri
      linarith only [hout, tri, hd.clear z hz, show d.h * (4 * R / 2) ≤ 1 by pay [hd.h, hd.rad]]
    have out : y ∉ A := fun hn => by linarith only [zone y hn, dist_self y]
    rw [hs.frame.speed_error hr hy out]
    exact h.project_error hs hs.frame hr (hs.far hy (by pay []) zone)

  have token {t} (ht : t ∈ S.I) : Token c d R (strands F X t) M :=
    tm.token_close hd.toShape hu hb hw ht (hx.slice ht) (close ht)
  have final : Token c d R (X S.b) M := by
    simpa only [strands, F, tm.rail.stop, pullVec_id] using token tm.course.right
  refine ⟨⟨final.sup hd.toShape, ?_, final.reassemble hd.toShape, ?_⟩, fun _ => token⟩
  · intro t ht x
    rw [← F.apply_symm_apply t x]
    refine (tm.rail.push ..).trans ?_
    change toll c * ‖strands F X t _‖ ≤ _
    pay [(token ht).bound (F.symm t x), hb.nonneg]
  · have hc := (hw.slice tm.course.right).cont
    intro q'
    rw [saved, show probe c.toRoom S e f (d.packet c.toRoom u) = X from rfl,
      show shuttle c S (companionFrame c S A) e q' d u = w from rfl]
    rw [← d.extract_sub hd.positive final.well.cont hc]
    refine (d.sup_extract hd.positive (final.well.cont.sub hc) (A := tiny c ^ 3000 * M)
      ?_).mono (by pay [Bog.one_le_totalCost, Bog.totalCost_le, hb.nonneg])
    intro x _
    rw [Port.localize, Pi.sub_apply, norm_sub_rev]
    exact close tm.course.right _

/-! ## Stability of model storage -/

theorem Shape.jet (hd : Shape c d R) (hu : IsPacket R u) {k D} (hj : Jets k D u) :
    JetBoundOn k 1 d.h (d.packet c.toRoom u) univ D := by
  have j := hd.fits.pack_jet hu.supp hj
  rw [mul_one] at j
  exact j

abbrev Mild (c : Caps) (S : MotionSchedule) (G : Motion) (e : Env) (q : ℝ → VF) :=
  Tame c S G e q (c.V ^ (-0.3 : ℝ))

namespace Mild

open LocalizedVorticity.Passive
variable {q : ℝ → VF} (h : Mild c S G e q) (hd : Shape c d R)
include h hd

theorem stay_drift (t) (ht : t ∈ Ioo S.a S.b) (x) :
    jetNorm 1 1 d.h (drift G (surrogate G e q) t) x ≤
      d.h * c.V ^ (-0.2 : ℝ) * transient (t - S.a) := by
  have ht1 := (sub_le_sub ht.2.le le_rfl).trans h.rail.duration
  have grad := h.drift_grad ht x
  rw [jetNorm_one]
  unfold transient at grad ⊢
  pay [grad, h.drift_norm (Ioo_subset_Icc_self ht) x, hd.h, sub_pos.mpr ht.1, ht1]

variable {D : ℝ} (hu : IsPacket R u) {w} (hw : Ride c.L e.ν (surrogate G e q) S.a S.b
    (d.packet c.toRoom u) w) (hj : Jets 2 D u)
include hu hw hj

theorem stay (x) :
    ‖w S.b x - d.packet c.toRoom u x‖ ≤ c.V ^ (-0.15 : ℝ) * D := by
  have j := hd.jet hu hj
  rw [← pullVec_id (w S.b), ← h.rail.stop]
  rw [← strands]
  have start := h.start hw
  refine ((h.estimates hw h.course.right).stationary
    (B := D) (A := 0) (σ := c.V ^ (-0.2 : ℝ))
    (r := d.h) (m := price c) ⟨by pay [hd.h], by pay [hd.h]⟩ ⟨by pay [], by pay []⟩
    (hd.well hu).smooth (fun y _ => (j y trivial).le)
    (fun y _ => by rw [start, sub_self, norm_zero])
    (fun y => start.symm ▸ (j y trivial).norm_le)
    (fun t _ y _ => (((h.rail.noise_jet2 t y).shrink (by pay [hd.h])).le.trans
      (by pay [hd.h]))) (by pay [])
    (fun t ht y _ => h.stay_drift hd t ht y) (by pay [])).trans ?_
  rw [show Real.exp (-price c) = tiny c from rfl]
  pay [hj.nonneg univ_nonempty]

theorem near :
    SupLe (d.extract (4 * R) (w S.b) - u) (c.V ^ (-0.1 : ℝ) * D) := by
  have hw' : SupLe (w S.b - Patches.stack (tray c d) (fun _ : Unit => d.center) {()} (fun _ => u))
      (c.V ^ (-0.15 : ℝ) * D) := by
    rw [Patches.stack, Finset.sum_singleton]
    exact h.stay hd hu hw hj
  have r := hd.patches.extract_model (g := fun _ => u) (by pay [hd.rad])
    (hw.slice h.course.right).cont (fun _ _ => hu.supp) hw' (Finset.mem_singleton_self ())
  rw [Patches.extract, show (tray c d).port d.center = d from rfl] at r
  exact r.mono (by pay [hj.nonneg univ_nonempty, extractCost_one, extractCost_le])

end Mild

/-! ## Reheated storage

Always we have a crude through price, and for storage an end-smoothing
price. In multiple uses where no good through price needs propagation,
this suffices.

But for launch into minus, under slightly stronger hypotheses, we
sharpen this into a very mild inflation of the entry unit, even for
jets. Price: spend one order, and need hypotheses through that higher
order as well. This uses the departure estimate of the passive packet
theory.
-/

open LocalizedVorticity.Passive

private abbrev coarse (c : Caps) (k : ℕ) := c.tax k ^ (0.001 : ℝ)

variable {q w : ℝ → VF} {k : ℕ}

private abbrev radius (c : Caps) := c.V ^ (-0.1 : ℝ)

private abbrev priceJet (c : Caps) := c.E0 ^ (-0.0001 : ℝ) / c.V

/-! ### Coefficients at departure -/

private abbrev Premium (c : Caps) (S : MotionSchedule) (k : ℕ) (q : ℝ → VF) :=
  ∀ t ∈ S.J, JetBoundOn k 2 (radius c) (q t) univ (priceJet c)

private theorem Premium.pace (he : Premium c S k q) (hk : k ≤ c.depth) :
    Pace S.J k (coarse c k) q :=
  fun t ht => (c.quote hk (by pay []) (he t ht)).weaken (by pay [])

namespace Rail

variable (hg : Rail c S G) (hd : Shape c d R)
include hg hd

private theorem compose {t x} {f : VF} {D}
    (hf : JetBoundAt k 2 (radius c) f (G t x) D) :
    JetBoundAt k 2 d.h (fun y => f (G t y)) x D :=
  hf.comp' ((contDiff_infty.mp (G.smooth_at t) k).contDiffAt)
    ((jetSeminorm_shrink' (r := c.pay.P⁻¹) hd.pos (by pay [hd.h])).trans
      (by pay [hd.h, hg.bound.spatial_jetSeminorm t k x]))

private theorem cov (x) :
    ‖covariance c.V G S.a S.b x‖ ≤ 100 * d.h ^ 2 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c.V ^ (-1.9 : ℝ))
    (fun t _ => (norm_mul_le ..).trans ?_)).trans ?_
  · rw [norm_transp]
    pay [(hg.noise_jet t 0 x).norm_le]
  · rw [abs_of_nonneg (sub_nonneg.mpr hg.le)]
    pay [hd.h, hg.duration, sub_nonneg.mpr hg.le]

private theorem variation (t) {x y} (hy : y ∈ closedBall x (radius c)) :
    JetBoundAt k 2 d.h (fun z => G.B t z - G.B t x) y (c.V ^ (-0.09 : ℝ)) := by
  have m := JetBoundOn.norm_sub_le (fun z _ => hg.B_jet t 1 z) (by pay []) le_rfl convex_univ
    (mem_univ y) (mem_univ x)
  have d : ‖y - x‖ ≤ radius c := hy
  exact (((hg.B_jet t k y).sub (JetBoundAt.const (G.B t x))).tighten hd.pos
    (by pay [hd.h])).weaken (by pay [hd.h, hg.B t x, m, d])

private theorem patch {Q} (hQ : c.N ^ (-1e-6 : ℝ) ≤ Q)
    (he : Premium c S (k + 1) e.w) (hq : Premium c S (k + 1) q) (x) :
    DeparturePatch k Q (c.tax (k + 1)) c.L c.V G (surrogate G e q)
      S.a S.b x d.h (radius c) where
  scale := by pay [hd.h]
  radius := ⟨by pay [hd.h, hQ], by pay []⟩
  noise_jet t _ y hy := by
    have eq : (fun z => (noise c.V G t x).inverse * noise c.V G t z - 1)
        = fun z => G.D t x * (G.B t z - G.B t x) := by
      funext z
      rw [inverse_noise_mul (by pay []), mul_sub, G.D_mul_B]
    rw [eq]
    exact ((JetBoundAt.const (G.D t x)).clm_comp (hg.variation hd t hy)).weaken
      (by pay [hQ, hg.D t x])
  offset_jet t ht y _ := by
    have eq : offset c.V G (surrogate G e q) t =
        (fun z => c.V • (e.w t (G t z) + q t (G t z))) := by
      funext z
      rw [offset, Tame.relative]; rfl
    rw [eq]
    have s := Ioo_subset_Ico_self ht
    exact ((hg.compose hd ((he t s _ trivial).add (hq t s _ trivial))).const_smul
      c.V).weaken (by rw [Real.norm_of_nonneg (by pay [])]; pay [hQ])
  covariance_le := hg.cov hd x

end Rail

namespace Mild

variable (h : Mild c S G e q) (hd : Shape c d R) (hu : IsPacket R u)
  (hw : Ride c.L e.ν (surrogate G e q) S.a S.b (d.packet c.toRoom u) w)
include h hd hu hw

private theorem stove {B} (hm : SupLe u M) (hk : k ≤ c.depth)
    (hl : c.Length (S.b - S.a)) (hb : 1 ≤ B)
    (he : Pace S.J k B e.w) (hq : Pace S.J k B q) :
    Caps.Heater.Lift k ((coarse c k * B) * (c.V * M))
      (coarse c k * (coarse c k * B) * (c.V * M)) S.a S.b w := by
  refine hW.fare.passive hk ⟨by pay [hl.1], hl.2⟩ h.charge.ν h.calm.viscosity
    h.course.reg (fun t ht => (h.speed t ht).mono (by pay [])) (by pay [hb]) ?_
    ⟨hw.toAdvects, fun _ ht => h.physical hw ht (hd.sup hu hm)⟩
  intro t ht
  have frame := c.quote hk (by pay []) (fun x _ => h.rail.jet t k x)
  exact ((frame.add (he t ht)).add (hq t ht)).weaken (by pay [hb])

private theorem silky {B} (hm : SupLe u M) (hk : k ≤ c.depth)
    (hl : c.Length (S.b - S.a)) (hb : 1 ≤ B)
    (he : Pace S.J k B e.w) (hq : Pace S.J k B q) :
    Silky k 0.75 (c.tax k ^ (0.1 : ℝ) * B * M) (d.extract (4 * R) (w S.b)) := by
  have high := hW.scissors.silk hk ⟨by norm_num, by norm_num⟩ ⟨hd.pos, by pay [hd.h]⟩
    (by pay [hd.rad] : 1 ≤ 4 * R) (h.stove hd hu hw hm hk hl hb he hq).endpt
  exact (high.softer (by norm_num) (by norm_num)).weaken (by pay [hm.nonneg, hb])

private theorem rough {D} (hk : k ≤ c.depth) (hl : c.Length (S.b - S.a))
    (he : Premium c S k e.w) (hq : Premium c S k q)
    (hj : Jets k D u) {t} (ht : t ∈ S.I) :
    JetBoundOn k 2 d.h (strands G w t) univ (D * c.tax k) := by
  have hm x := (hj x trivial).norm_le
  have stove := h.stove hd hu hw hm hk hl (by pay []) (he.pace hk) (hq.pace hk)
  have phy := stove.through (by
    rw [hw.start]
    exact (c.quote hk (by pay [hd.h]) ((hd.jet hu hj).mono le_rfl (by norm_num) le_rfl)).weaken
      (by pay [hm 0])) t ht
  intro x hx
  have comp := h.rail.compose hd
    ((phy (G t x) trivial).mono le_rfl (by norm_num) (by pay []))
  rw [strands, show pullVec (G t) (w t) = _ from funext (G.pullVec_apply t (w t))]
  exact (JetBoundAt.matrixAction ((h.rail.B_jet t k x).shrink (by pay [hd.h])) comp).weaken
    (by pay [hm x])

private theorem sharp {D} (hk : k + 1 ≤ c.depth) (hl : c.Length (S.b - S.a))
    (he : Premium c S (k + 1) e.w) (hq : Premium c S (k + 1) q)
    (hj : Jets (k + 1) D u) :
    Jets k (c.N ^ (0.0001 : ℝ) * D) (d.extract (4 * R) (w S.b)) := by
  have hk' := Nat.le_of_succ_le hk
  have rough t ht := h.rough hd hu hw hk hl he hq hj (t := t) ht
  have nn := hj.nonneg univ_nonempty
  obtain ⟨Q, hQ, _, _, loss, depart⟩ := (hW.fare.ticket k hk).permits
  have arr : JetBoundOn k 2 d.h (w S.b) univ (D / Q ^ (16 * (k + 1))) := by
    rw [← pullVec_id (w S.b), ← h.rail.stop, ← strands]
    rcases nn.eq_or_lt with z | pos
    · exact ((rough _ h.course.right).order (Nat.le_succ k)).weaken (by rw [← z]; simp)
    intro x _
    refine depart (h.setup.mono (by pay []) (by pay [hQ]) (by pay []))
      (Evolves.pull (by pay []) hw.reg hw.pde) (h.rail.patch hd hQ he hq x) pos
      (fun t ht => (rough t ht).subset (subset_univ _)) (.inl ?_)
    rw [← strands, h.start hw]
    exact fun y _ => (hd.jet hu hj y trivial).mono (Nat.le_succ _) (by norm_num) le_rfl
  exact (hW.scissors.extract_zoom hk' hd.pos (by pay [hd.rad]) arr).weaken (by pay [nn, loss])

private theorem payload (hb : SupLe u M) :
    Saved c S e q R u (d.extract (4 * R) (w S.b)) M := by
  have token := h.token_end hd hu hb hw
  exact ⟨token.packet hd, token.sup hd, h.near hd hu hw, h.silky hd hu hw hb,
    h.sharp hd hu hw⟩

end Mild

/-! ## The storage map on tests -/

variable [Chamber.ViscousTheory]

private theorem Mild.ride (h : Mild c S G e q) (hd : Shape c d R) (hu : IsPacket R u) :
    Ride c.L e.ν (surrogate G e q) S.a S.b (d.packet c.toRoom u)
      (shuttle c S G e q d u) :=
  h.course.ride (hd.well hu)

open SDK

variable [KernelTheory]

private theorem test_saved {m} {e : ℂ → Env} {q : ℂ → ℝ → VF} {u : ℂ → VF}
    (hd : Shape c d R) (hg : Rail c S G)
    (h : ∀ z ∈ disk, Mild c S G (e z) (q z))
    (hu : ∀ z ∈ disk, IsPacket R (u z)) (hb : ∀ z ∈ disk, SupLe (u z) M)
    (te : TestEnv m S.I e) (tq : TestTape m S.I q) (tu : TestVF m u) :
    TestVF m (fun z => d.extract (4 * R) (shuttle c S G (e z) (q z) d (u z) S.b)) := by
  have r z hz := (h z hz).ride hd (hu z hz)
  have ht : S.b ∈ S.I := ⟨hg.le, le_rfl⟩
  refine d.test_extract hd.positive (fun z hz => ((r z hz).slice ht).cont)
    (fun z hz => (h z hz).physical (r z hz) ht (hd.sup (hu z hz) (hb z hz))) ?_
  have tic : TestVF m (fun z => d.packet c.toRoom (u z)) := by
    intro x i
    obtain ⟨y, hy⟩ := hd.fits.select x
    exact Test.congr (tu y i) fun z hz => congrArg (fun a : C3 => a i) (hy (hu z hz).supp)
  have tv : TestTape m S.I (fun z => surrogate G (e z) (q z)) := by
    intro t ht
    have hr : RealVF (vane G t) := fun _ => imVec_ofRealVec _
    exact ((TestVF.const hr).add (te.w t ht)).add (tq t ht)
  cases m
  · exact TestVF.hol_iff.mpr (Flux.hol .passive (by pay []) hg.le
      ⟨isOpen_ball, ⟨_, _, fun z hz => (h z hz).calm.near⟩,
        fun z hz => (r z hz).course.meas, ⟨_, fun z hz => (h z hz).speed⟩,
        te.ν, fun t ht => TestVF.hol_iff.mp (tv t ht)⟩
      (fun z hz => (r z hz).flux) (fun z hz => (r z hz).start)
      (fun z hz => hd.sup (hu z hz) (hb z hz)) (TestVF.hol_iff.mp tic) _ ht)
  · exact TestVF.real_iff.mpr fun z hz => Flux.real .passive (by pay []) hg.le
      (r z hz).course.visc (r z hz).course.meas (r z hz).flux
      (fun t => te.ν t z hz) (fun t ht => TestVF.real_iff.mp (tv t ht) z hz)
      (by rw [(r z hz).start]; exact TestVF.real_iff.mp tic z hz) _ ht

theorem save (hs : Stage c S A) (hd : Shape c d R) :
    SaveLaw c S A d R := by
  have ht : S.b ∈ S.I := ⟨hs.le, le_rfl⟩
  have hg := hs.frame.toRail
  have tm {e q} (he : Breeze c S.I e) (hq : Wide c S.I q) :
      Mild c S (companionFrame c S A) e q := hq.tame hg he
  constructor
  · intro e q u M he hq hu hb
    rw [saved]
    have h := tm he hq
    exact h.payload hd hu (h.ride hd hu) hb
  · intro e q u v he hq hu hv
    have ru := (tm he hq).ride hd hu
    have rv := (tm he hq).ride hd hv
    rw [saved, saved, saved]
    rw [← d.extract_add hd.positive (ru.slice ht).cont (rv.slice ht).cont]
    refine congrArg (d.extract _) ?_
    rw [shuttle, Port.packet_add (by pay []) hd.pos hu.compact hv.compact]
    exact ((ru.add rv).eq_move ht).symm
  · intro z e q u he hq hu
    have r := (tm he hq).ride hd hu
    rw [saved, saved]
    rw [← d.extract_smul hd.positive (r.slice ht).cont]
    refine congrArg (d.extract _) ?_
    rw [shuttle, Port.packet_smul]
    exact ((r.smul z).eq_move ht).symm
  · intro e e' q q' u he hq he' hq' hu hv ew eq'
    have r := (tm he hq).ride hd hu
    have r' : Ride _ _ _ _ _ _ _ :=
      ⟨r.toAdvects.congr_Ico hv.symm
        (fun t ht => by simp only [surrogate, Pi.add_apply, ew ht, eq' ht])
        (eqOn_refl ..), (tm he' hq').course, r.start⟩
    rw [saved, saved]
    refine congrArg (d.extract _) ?_
    exact r'.eq_move ht
  · intro e q u m M he hq hu hb te tq tu
    simp only [saved]
    exact test_saved hd hg (fun z hz => tm (he z hz) (hq z hz)) hu hb te tq tu

end VorticityPreparation.LocalizedVorticity.Shield

end

end OAI.MathematicalPhysics.NavierStokes
