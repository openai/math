module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.Window
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.InterpolationForBroadEnergies
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.Test.Lens
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.RayKernel
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.Shells
import OAI.Analysis.AsymptoticField.OscillatoryIntegral.RayFold.BlockSum
import OAI.Analysis.AsymptoticField.RadialBesov.RadialGain
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open OAI.Analysis.AsymptoticField.OscillatoryIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.BroadInversion.Ray

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol RayFold.Fast

variable [Scale]


/-! ## Change of variables

First speed to earlier time at fixed delay and phase; then delay to
earlier position. -/

section

/-! ### Changing intervals -/

section Intervals
variable {I J : CIvl} {F G : 𝓡 → 𝓒}

theorem trim {a b} (hf : NearlyInternalOn F I.set)
    (ha : a ∈ I.set) (hb : b ∈ I.set)
    (hs : ∀ x ∈ I.set, F x ≠ 0 → x ∈ Icc a b) :
    I.vol.intC F = intervalIntegral a b F := by
  rw [I.intC_eq hf]
  exact hf.intervalIntegral_eq_of_support ordConnected_Icc ⟨le_rfl, I.le⟩ ⟨I.le, le_rfl⟩ ha hb
    fun _ hx hn => ⟨hx, hs _ hx hn⟩

theorem localize (hf : NearlyInternalOn F I.set) (hg : NearlyInternalOn G J.set)
    (h₁ : ∀ x ∈ I.set, F x ≠ 0 → x ∈ J.set) (h₂ : ∀ x ∈ J.set, G x ≠ 0 → x ∈ I.set)
    (he : ∀ x ∈ I.set, x ∈ J.set → F x = G x) :
    I.vol.intC F = J.vol.intC G := by
  let a := max I.lo J.lo
  let b := min I.hi J.hi
  have h : I.set ∩ J.set = Icc a b := Icc_inter_Icc
  by_cases hab : a ≤ b
  · have ha : a ∈ I.set ∩ J.set := h ▸ left_mem_Icc.mpr hab
    have hb : b ∈ I.set ∩ J.set := h ▸ right_mem_Icc.mpr hab
    rw [trim hf ha.1 hb.1 (fun _ hx hn => h.subset ⟨hx, h₁ _ hx hn⟩),
      trim hg ha.2 hb.2 (fun _ hx hn => h.subset ⟨h₂ _ hx hn, hx⟩)]
    apply intervalIntegral_congr
    rw [uIcc_of_le hab, ← h]
    exact fun _ hx => he _ hx.1 hx.2
  · have hd : ∀ x ∈ I.set, x ∉ J.set :=
      fun _ hi hj => hab (nonempty_Icc.mp ⟨_, h.subset ⟨hi, hj⟩⟩)
    apply Eq.trans (b := 0)
    · by_contra h
      obtain ⟨x, hx, ne⟩ := CMeasure.intC_witness h
      exact hd x hx (h₁ _ hx ne)
    · symm
      by_contra h
      obtain ⟨x, hx, ne⟩ := CMeasure.intC_witness h
      exact hd x (h₂ _ hx ne) hx

theorem reflect (c : 𝓡) (hf : NearlyInternalOn F I.set) (hg : NearlyInternalOn G J.set)
    (h₁ : ∀ x ∈ I.set, F x ≠ 0 → c - x ∈ J.set)
    (h₂ : ∀ y ∈ J.set, G y ≠ 0 → c - y ∈ I.set)
    (he : ∀ x ∈ I.set, c - x ∈ J.set → F x = G (c - x)) :
    I.vol.intC F = J.vol.intC G := by
  let K : CIvl := ⟨c - J.hi, c - J.lo, sub_le_sub le_rfl J.le⟩
  have h (x) : x ∈ K.set ↔ c - x ∈ J.set :=
    and_comm.trans (le_sub_comm.and sub_le_comm)
  have hk : NearlyInternalOn (fun x => G (c - x)) K.set :=
    hg.comp ((NearlyInternalOn.const c).sub NearlyInternalOn.id) (fun _ => (h _).mp)
  rw [localize hf hk (fun _ hx hn => (h _).mpr (h₁ _ hx hn))
    (fun x hx hn => sub_sub_cancel c x ▸ h₂ _ ((h _).mp hx) hn)
    (fun _ hx hx' => he _ hx ((h _).mp hx')), K.intC_eq hk, J.intC_eq hg]
  have hl : c + K.lo * -1 = J.hi := by rw [mul_neg_one, ← sub_eq_add_neg]; exact sub_sub_cancel ..
  have hr : c + K.hi * -1 = J.lo := by rw [mul_neg_one, ← sub_eq_add_neg]; exact sub_sub_cancel ..
  have e := intervalIntegral_affine (a := K.lo) (b := K.hi) (c := c) (d := -1) (f := G)
    (by rw [hl, hr, uIcc_comm, J.uIcc_eq]; exact hg)
  rw [hl, hr, neg_smul, one_smul, intervalIntegral_symm (f := G) (J.uIcc_eq ▸ hg), neg_inj] at e
  simpa only [mul_neg_one, ← sub_eq_add_neg] using e

end Intervals

/-! ### Speed to time -/

/-- Adequate input rectangle for computing the integral at s.
We stay in wake, can look back to the start time, and can reach every
source position in the lag integral not killed automatically by the
source vanishing hypothesis. -/
structure Cover (S : CRect) (s : Surf) : Prop where
  box : Box S
  wake : ∀ z ∈ S.z.set, Bs / 2 < z
  slab : s ∈ ySlab.dom
  earlier : ∀ d ∈ lagI.set, Bs < s.1.2 - d → s.1.2 - d ∈ S.z.set
  prior : Icc Time.start s.1.1 ⊆ S.t.set

abbrev tie (s : Surf) (z φ t : 𝓡) : RayFold.Point := (s.1, (t, z), s.2, φ)

abbrev reach (s : Surf) (d φ : 𝓡) := tie s (s.1.2 - d) φ

variable {S : CRect} {s : Surf} {d z : 𝓡}

theorem Cover.track (h : Cover S s) (hz : z ∈ S.z.set) (φ t) :
    tie s z φ t ∈ track :=
  ⟨h.slab.1.1, h.wake _ hz, h.slab.2⟩

namespace Geometry

def prior (k : Geometry) (s : Surf) (d φ q : 𝓡) := s.1.1 - d * k.scan s d φ q

theorem exists_prior (k : Geometry) (s d φ t) {p} (hp : k.send p = reach s d φ t) :
    k.prior s d φ p.q = t := by
  have hd : p.d = d := by
    rw [← k.delay_send p, hp]
    exact sub_sub_cancel ..
  obtain ⟨hs, hx⟩ := Prod.mk.inj hp
  obtain ⟨ht, hx⟩ := Prod.mk.inj hx
  obtain ⟨hy, hφ⟩ := Prod.mk.inj hx
  have he : shoot s d φ p.q = p := by
    rw [← hd, ← hφ, show s = ((p.t, p.z), p.y) from Prod.ext hs.symm hy.symm]
    rfl
  rw [prior, scan, he, ← hd, ← hs]
  exact (Prod.mk.inj ht).1

variable {k : Geometry}

theorem Regular.prior_ni (hk : k.Regular) (h : Shoot s d) (φ) :
    NearlyInternalOn (k.prior s d φ) speedI.set :=
  (NearlyInternalOn.const _).sub ((NearlyInternalOn.const _).mul (hk.reg_scan h φ).ni)

theorem Regular.mono (hk : k.Regular) (h : Shoot s d) (φ) :
    MonotoneOn (k.prior s d φ) speedI.set :=
  fun _ hx _ hy he => sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    ((hk.strict h φ).antitoneOn hx hy he) h.nonneg)

theorem Regular.deriv (hk : k.Regular) (h : Shoot s d) (φ) {q} (hq : q ∈ speedI.set) :
    HasDerivAt (k.prior s d φ) (k.jacobian (shoot s d φ q)) q := by
  apply HasRegularDerivAlongAt.hasDerivAt
  refine ((HasRegularDerivAlongAt.const _).sub
    ((HasRegularDerivAlongAt.const _).mul (hk.cd_scan h φ hq))).of_eq ?_
  rw [zero_mul, zero_add, mul_neg, zero_sub, neg_neg]
  rfl

theorem Regular.prior_le (hk : k.Regular) (h : Shoot s d) (φ) {q} (hq : q ∈ speedI.set) :
    k.prior s d φ q ≤ s.1.1 :=
  sub_le_self _ (mul_nonneg h.nonneg (le_trans (by tfast)
    (hk.vel (h.mem φ hq)).1))

end Geometry

namespace Window.Piece

variable {w : Window} {k : Data} {j : ℕ} {f : Surf → 𝓒}

abbrev swing (S : CRect) := S.t.vol.prod phaseI.vol

abbrev fiber (w : Window) (k : Data) (f : Surf → 𝓒) (s : Surf) (z : 𝓡) (x : 𝓡 × 𝓡) :=
  w.drive k f (tie s z x.2 x.1)

theorem ni_fiber (hk : w.Piece k j) (hf : FieldOn f) (hc : Cover S s) :
    NearlyInternalOn (Function.uncurry (fiber w k f s)) (S.z.set ×ˢ (swing S).base) :=
  (hk.reg_drive hf.reg).ni.comp ((NearlyInternalOn.const _).prod
    ((NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst).prod
      ((NearlyInternalOn.const _).prod NearlyInternalOn.id.snd.snd)))
    fun _ hp => ⟨hc.track hp.1 _ _, hc.box.sub ⟨hp.2.1, hp.1⟩, hc.slab.2⟩

theorem ni_d (hk : w.Piece k j) (hf : FieldOn f) (hv : Vanishes f)
    (hc : Cover S s) (hd : d ∈ lagI.set) :
    NearlyInternalOn (fun v : 𝓡 × 𝓡 => k.integrand f (shoot s d v.2 v.1)) speedPhase.base :=
  (ni_raw (Data.reg_integrand hk.geom hk.reg hf hv).ni hc.slab).holdLeft (Icc_lag hd)

/-- Speed substitution. Its image-time interval I lies in the past;
we can replace it by the interval of S, since the source vanishes at
early times and the kernel already imposes a speed in range. -/
theorem speed_time (hk : w.Piece k j) (hf : FieldOn f) (hv : Vanishes f)
    (hc : Cover S s) (hd : d ∈ lagI.set) (hz : s.1.2 - d ∈ S.z.set)
    {φ} (hφ : φ ∈ phaseI.set) :
    speedI.vol.intC (fun q => k.integrand f (shoot s d φ q)) =
      S.t.vol.intC (fun t => w.drive k f (reach s d φ t)) := by
  let g := k.prior s d φ
  let F t := w.drive k f (reach s d φ t)
  have h : Shoot s d := ⟨hc.slab, hd.1, Icc_lag hd, hc.wake _ hz⟩
  have hl : speedI.lo ∈ speedI.set := ⟨le_rfl, speedI.le⟩
  have hr : speedI.hi ∈ speedI.set := ⟨speedI.le, le_rfl⟩
  have hm := hk.geom.mono h φ
  let I : CIvl := ⟨g speedI.lo, g speedI.hi, hm hl hr speedI.le⟩
  have hm' : MapsTo g speedI.set I.set :=
    fun _ hq => ⟨hm hl hq hq.1, hm hq hr hq.2⟩
  have hle {t} (ht : t ∈ I.set) : t ≤ s.1.1 :=
    ht.2.trans (hk.geom.prior_le h φ hr)
  have ht : NearlyInternalOn F I.set := by
    refine (hk.reg_drive (reg_past hf hv)).ni.comp
      ((NearlyInternalOn.const _).prod ((NearlyInternalOn.id.prod (.const _)).prod (.const _)))
      (fun t ht => ⟨hc.track hz φ _, ?_, hc.slab.2⟩)
    rcases lt_or_ge t Time.start with hh | hh
    · exact .inr hh
    · exact .inl (Time.ordConnected.out Time.start_mem hc.slab.1.1 ⟨hh, hle ht⟩)
  have he : I.vol.intC F = S.t.vol.intC F := by
    refine localize ht (((hk.ni_fiber hf hc).holdLeft hz).holdRight hφ) ?_ ?_
      (fun _ _ _ => rfl)
    · intro t ht hn
      exact hc.prior ⟨le_of_not_gt fun hb =>
        seed_ne hn (hv _ hc.slab.2 (.inl hb.le)), hle ht⟩
    · intro t _ hn
      obtain ⟨-, p, hq, hs⟩ := hk.drive_support (hc.track hz φ t) hn
      exact k.exists_prior _ _ _ _ hs ▸ hm' hq
  rw [speedI.intC_eq ((hk.ni_d hf hv hc hd).holdRight hφ)]
  refine Eq.trans ?_ he
  rw [I.intC_eq ht]
  have hg : NearlyInternalOn g (uIcc speedI.lo speedI.hi) := speedI.uIcc_eq ▸ hk.geom.prior_ni h φ
  refine Eq.trans ?_ (intervalIntegral_substitution
    (g := g) ordConnected_Icc ht hg (speedI.uIcc_eq ▸ hm')
    (fun _ hq => (hk.geom.deriv h φ (speedI.uIcc_eq ▸ hq)).hasDerivWithinAt))
  apply intervalIntegral_congr
  rw [speedI.uIcc_eq]
  exact fun _ hq => (hk.drive_send f (h.mem φ hq) hq).symm

theorem lag_time (hk : w.Piece k j) (hf : FieldOn f) (hv : Vanishes f)
    (hc : Cover S s) :
    receive lagI (k.integrand f) s =
      S.z.vol.intC (fun z => (swing S).intC (fiber w k f s z)) := by
  have hd := ni_bundle (Data.reg_integrand hk.geom hk.reg hf hv).ni hc.slab
  have hz := hk.ni_fiber hf hc
  rw [receive, rawVol, CMeasure.intC_prod]
  refine reflect s.1.2 (hd.mono Icc_lag) (NearlyInternalOn.intC hz) ?_ ?_ ?_
  · intro d hd hn
    obtain ⟨x, hx, he⟩ := CMeasure.intC_witness hn
    have hr := in_rect hc.slab (Icc_lag hd) hx.1 x.2
    exact hc.earlier d hd (Data.support_integrand hv hr he).2.2
  · intro z hz hn
    obtain ⟨x, -, he⟩ := CMeasure.intC_witness hn
    exact (hk.drive_support (hc.track hz x.2 x.1) he).1
  · intro d hd hx
    exact (speedI.vol.intC_prod_symm phaseI.vol (hk.ni_d hf hv hc hd)).trans
      ((phaseI.vol.intC_congr (fun _ hφ => hk.speed_time hf hv hc hd hx hφ)).trans
        (S.t.vol.intC_prod_symm phaseI.vol (hz.holdLeft hx)).symm)

end Window.Piece

abbrev inputVol (S : CRect) := S.vol.prod phaseI.vol

abbrev attach (s : Surf) (x : RayFold.Plane × 𝓡) : RayFold.Point := (s.1, x.1, s.2, x.2)

namespace Window

theorem op_full (w : Window) (k : Data) (f) (S) (s) :
    RayFold.op S phaseI (w.kernel k) f s =
      (inputVol S).intC (fun x => w.drive k f (attach s x)) := by
  rw [inputVol, CMeasure.intC_prod]
  exact S.vol.intC_congr fun _ _ => (phaseI.vol.intC_mul_const _ _).symm

namespace Piece

variable {w : Window} {k : Data} {j : ℕ} {f : Surf → 𝓒}

theorem receive_op (hk : w.Piece k j) (hf : FieldOn f) (hv : Vanishes f)
    (hc : Cover S s) :
    receive lagI (k.integrand f) s = RayFold.op S phaseI (w.kernel k) f s := by
  have h : NearlyInternalOn
    (fun x : (𝓡 × 𝓡) × 𝓡 => Function.uncurry (fiber w k f s) (x.1.1, x.1.2, x.2))
      ((S.z.set ×ˢ S.t.set) ×ˢ phaseI.vol.base) :=
    (hk.ni_fiber hf hc).comp (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd))
      (fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩)
  rw [hk.lag_time hf hv hc, op_full, inputVol, CMeasure.intC_prod, CRect.vol,
    CMeasure.intC_prod]
  simp_rw [swing, CMeasure.intC_prod]
  exact S.z.vol.intC_swap S.t.vol (NearlyInternalOn.intC h)

end Piece
end Window

/-! ### Selecting the input rectangle

Given an output rectangle R, we can use a fixed input rectangle S even
for s near R, so that we can differentiate at fixed source coordinates.
For lag coverage, pad the position interval, then push it to the right
as needed for wake (if anything is lost it doesn't contribute). -/

open Time

structure Covers (S R : CRect) : Prop where
  box : Box S
  wake : ∀ z ∈ S.z.set, Bs / 2 < z
  near : ∀ s ∈ R.set ×ˢ yBand.dom, ∀ᶠ s' in 𝓝 s, Cover S s'

theorem timeI {b} (hb : b ∈ timeTile.dom) :
    ∃ I : CIvl, ‖I.len‖ = ‖emissionTimescale‖ ∧ I.set ⊆ timeTile.dom ∧ I.lo ≤ start ∧ b < I.hi := by
  have hp : 0 ≤ emissionTimescale := by tfast
  have ht := abs_le_mem (abs_of_nonneg hp).le
  have hb' : b + 1 ∈ timeTile.dom := Time.shift hb (by rw [add_sub_cancel_left]; tfast)
  obtain ⟨I, hs, hn, -, -, h, h'⟩ :=
    enHull Time.ordConnected zero_mem ht hp Time.norm_le start_mem hb'
  exact ⟨I, hn, hs, h.1, (lt_add_one _).trans_le h'.2⟩

theorem zI (I : CIvl) (h : ‖I.len‖ = ‖emissionTimescale‖) :
    ∃ J : CIvl, ‖J.len‖ = ‖emissionTimescale‖ ∧ Bs / 2 < J.lo ∧
      ∀ z ∈ I.set, ∀ᶠ x in 𝓝 z, ∀ d ∈ lagI.set, Bs < x - d → x - d ∈ J.set := by
  let a := I.lo - dMax
  let b := I.hi + dMax
  let L := I.len + 3 * dMax
  let e := max Bs (a - dMax)
  have hlo : a < I.lo := sub_lt_self _ dMax_pos
  have hhi : I.hi < b := lt_add_of_pos_right _ dMax_pos
  have hd := mul_nonneg (by norm_num : (0 : 𝓡) ≤ 3) dMax_pos.le
  refine ⟨⟨e, e + L, le_add_of_nonneg_right (add_nonneg I.len_nonneg hd)⟩, ?_,
    (half_lt_self (by tfast)).trans_le (le_max_left ..), fun z hz => ?_⟩
  · show ‖e + L - e‖ = _
    unfold L
    rw [add_sub_cancel_left, um_add_nonneg I.len_nonneg hd, h, norm_mul,
      norm_dMax, norm_ofNat_col, one_mul, max_self]
  filter_upwards [Ioo_mem_nhds (hlo.trans_le hz.1) (hz.2.trans_lt hhi)] with x hx
  intro d hd hb
  refine ⟨max_le hb.le (sub_le_sub hx.1.le hd.2), (sub_le_self _ hd.1).trans
    (hx.2.le.trans ?_)⟩
  exact (show b = a - dMax + L by unfold a b L CIvl.len; ring).trans_le
    (add_le_add_left (le_max_right ..) _)

theorem exists_covers {R : CRect} (h : Box R) : ∃ S, Covers S R := by
  have ht : (R.t.hi, R.z.hi) ∈ R.set := ⟨⟨R.t.le, le_rfl⟩, R.z.le, le_rfl⟩
  obtain ⟨I, hi, hs, he, hlt⟩ := timeI (h.sub ht).1
  obtain ⟨J, hj, hb, hz⟩ := zI R.z h.size.2
  have hS : Box ⟨I, J⟩ := ⟨⟨hi, hj⟩, fun _ hx => ⟨hs hx.1, trivial⟩⟩
  have hw : ∀ z ∈ J.set, Bs / 2 < z := fun _ hx => hb.trans_le hx.1
  refine ⟨_, hS, hw, fun s hm => ?_⟩
  have hn : ySlab.dom ∈ 𝓝 s := ySlab.isOpen.mem_nhds ⟨h.sub hm.1, hm.2⟩
  filter_upwards [hn, (continuous_fst.fst.tendsto s) (gt_mem_nhds (hm.1.1.2.trans_lt hlt)),
    (continuous_fst.snd.tendsto s).eventually (hz _ hm.1.2)] with s hs ht hz
  exact ⟨hS, hw, hs, hz, Icc_subset_Icc he (show s.1.1 < I.hi from ht).le⟩

end

/-! ## Fold certificate -/

open Test
namespace Window.Site

variable {x : RayFold.Point} {k : Geometry} {w : Window} {R : ℝ}
  (h : w.Site k x R)

open ContinuousLinearMap

/-- The spin coordinate is projective: linear numerator
`net (slope x)` over linear denominator delay, both normalized. -/
def lens (h : w.Site k x R) (δ : 𝓡) : Lens x where
  d := (delay x)⁻¹ • lengthMap
  f := (((δ * delay x)⁻¹ • net (slope x))).prod ((snd ..).comp (snd ..))
  one := inv_mul_cancel₀ h.ne

theorem lens_d (δ y) : (h.lens δ).d y = delay y / delay x :=
  (div_eq_inv_mul ..).symm

theorem lens_f (δ y) :
    (h.lens δ).f y = (net (slope x) y / (δ * delay x), y.2.2) := by
  rw [div_eq_inv_mul]
  rfl

theorem lens_n (δ y) :
    (h.lens δ).n y = (net (slope x) y / (δ * delay x), y.2.2 - x.2.2) := by
  rw [Lens.n, lens_f, lens_f, net_zero h.ne, zero_div]
  exact Prod.ext (sub_zero _) rfl

theorem chart (δ y) (hy : delay y ≠ 0) :
    (h.lens δ).chart y = ((slope y - slope x) / δ, y.2.2 - x.2.2) := by
  rw [Lens.chart, lens_n, lens_d, net_slope _ hy]
  congr 1
  simp only
  field_simp [hy, h.ne]

theorem chart_send (δ) (p : Pt) (hp : p.d ≠ 0) :
    (h.lens δ).chart (k.send p) = k.chart (k.pull w x) δ p := by
  rw [h.chart δ _ ((k.delay_send p).symm ▸ hp), k.slope_send hp,
    h.slope_germ.self_of_nhds]
  rfl

variable {δ a : 𝓡} {b : V → 𝓡}

/-- Ray-coordinate model error becomes lens approximation error for
the normalized phase, by the jet estimates on the straightening map. -/
theorem error
    (he : JetBound (skew k.u (k.pull w x).d)
      (fun p => k.ang p - a * b (k.chart (k.pull w x) δ p))
      (k.pull w x) (Real.exp (-0.001) * R)) :
    JetBound (w.shield k) (fun y =>
      w.phase k y - (delay x * a / w.carrier) * (h.lens δ).phase b y)
      x (Real.exp (-0.0001)) := by
  have hc := he.comp (h.pull_map.mono (slant_skew ..))
  refine (((h.pull_d.mul hc).div (.const _) w.carrier_ne le_rfl).mono
    (by trop [w.norm_carrier, h.act.scaled, h.act.pos])).congr ?_
  filter_upwards [h.exact_germ, h.delay_germ] with y hy e
  rw [← h.chart_send δ _ (pull_d_ne w k y), hy, phase, Lens.phase, Lens.pull, h.lens_d, e]
  field_simp [h.ne, w.carrier_ne]

/-! ### Orientation -/

def side : Bool → 𝓡
  | false => 1
  | true => -1

theorem norm_side (o) : ‖side o‖ = 1 := by cases o <;> simp [side]

theorem turn_delay (o) (i : RayFold.Point) :
    delay (Lens.turn o i) = side o * delay i := by
  cases o
  · exact (one_mul _).symm
  · rw [side, neg_one_mul, delay, delay, neg_sub]; rfl

theorem turn_net (o) (i : RayFold.Point) (s : 𝓡) :
    net s (Lens.turn o i) = side o * net s i := by
  cases o
  · exact (one_mul _).symm
  · rw [side, neg_one_mul]
    change _ = -(crossMap s i.1 - crossMap s i.2.1)
    rw [neg_sub]
    rfl

theorem turn_end (o) (i : RayFold.Point) : (Lens.turn o i).2.2 = i.2.2 := by
  cases o <;> rfl

variable (w k) in
theorem row_delay (u) : delay ((w.frame k).row u) = 0 :=
  show w.gap * 0 - 0 = 0 by simp

variable (w k) in
theorem row_net (s u) : net s ((w.frame k).row u) = w.gap / B * u.1 := by
  rw [net_def, row_delay]
  simp [RayFold.Frame.row, RayFold.Frame.scale, frame]

variable (w k) in
theorem col_delay (v) : delay ((w.frame k).col v) = -(w.gap * v.2.1) :=
  zero_sub _

variable (w k) in
theorem col_net (s v) :
    net s ((w.frame k).col v) = -(w.gap / B * (v.1 - ((s - k.u) * B) * v.2.1)) := by
  rw [net_def, col_delay]
  change 0 - (w.gap / _ * _ + k.u * (w.gap * _)) - _ = _
  field_simp [show B ≠ 0 by tfast]
  ring

theorem fits (lo : (‖B‖ * slack)⁻¹ ≤ ‖δ‖) (hi : ‖δ‖ ≤ slack / ‖B‖) (o) :
    ∃ a, (h.lens δ).Fits (w.frame k) o a := by
  let a : Shape :=
    { h := (slope x - k.u) * B
      s := side o * (w.gap / B) / (δ * delay x)
      t := -(side o * w.gap / delay x)
      lean := by trop [h.band]
      slope := by trop [norm_side o, w.d_pos, h.hi, h.lo, lo, hi]
      slope' := by trop [norm_side o, h.lo, lo]
      reach := by trop [norm_side o, w.d_pos, h.hi, h.lo]
      reach' := by trop [norm_side o, h.lo] }
  refine ⟨a, fun u => ⟨?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · rw [lens_f, turn_end, turn_net, row_net]
    refine Prod.ext ?_ rfl
    dsimp only [Shape.row, a]
    ring
  · rw [lens_d, turn_delay, row_delay, mul_zero, zero_div]
  · rw [lens_f, turn_end, turn_net, col_net]
    refine Prod.ext ?_ rfl
    dsimp only [Shape.col, a]
    ring
  · rw [lens_d, turn_delay, col_delay]
    dsimp only [Shape.lag, a]
    ring

include h in
theorem cert (hf : cond ^ 1000 < w.freq) :
    RayFold.Cert (w.frame k) cond (w.phase k) x := by
  obtain ⟨b, δ, a, j, ⟨lo, hi⟩, low, he⟩ := h.act.model (h.act.high hf)
  suffices hm : (h.lens δ).Model (w.frame k) b (delay x * a / w.carrier) (w.phase k) from
    hm.cert (h.fits lo hi)
  refine ⟨div_ne_zero w.gpos.ne' (by tfast), w.gpos.ne', ?_, j, h.phase_jet.reg, h.error he⟩
  rw [h.lag]
  trop [h.act.unscaled hf, w.norm_carrier, w.freq_one, low]

end Window.Site

/-! ## Window estimate -/

section

variable {w : Window} {k : Data} {j : ℕ} {R S : CRect} {I : CIvl}
  {M : ℝ} {f : Surf → 𝓒}

namespace Window.Piece

theorem good (hk : w.Piece k j) (hr : Box R)
    (hs : Covers S R) (hi : RangeI I) :
    RayFold.Good R S I phaseI (w.frame k.toGeometry) cond w.carrier
      (w.coeff k) (w.phase k.toGeometry) (w.budget j / w.d) track := by
  have sub : RayFold.box R S I phaseI ⊆ track :=
    fun _ hx => ⟨(hr.sub hx.1).1, hs.wake _ hx.2.1.2, hi.sub hx.2.2.1⟩
  refine ⟨hi.unit, phase_unit, div_ne_zero w.gpos.ne' (cpowN_pos _).ne',
    w.gpos.ne', by tfast, sub, isOpen_track, hk.reg_coeff, hk.reg_phase,
    (fun _ => hk.coeff_jet), ?_⟩
  intro x hx hn
  obtain ⟨_, h⟩ := hk.site hx hn
  refine ⟨h.support, h.phase_jet, h.act.phase_lo, h.act.phase_hi, fun hh => h.cert ?_⟩
  rwa [w.norm_carrier] at hh

theorem minus (hk : w.Piece k j)
    (hf : Plus f M) (hv : Vanishes f) :
    Minus (receive lagI (k.integrand f)) (w.price j * M) := by
  refine ⟨hk.field hf.toFieldOn hv, ?_⟩
  intro R hr I hi
  obtain ⟨S, hs⟩ := exists_covers hr
  have hm := RayFold.result (hk.good hr hs hi) (hf.bound hs.box hi)
  have he : ‖(w.frame k.toGeometry).w‖ = w.d / ‖B‖ := norm_div ..
  rw [RayFold.cost, he, w.norm_carrier, max_eq_right w.freq_one] at hm
  exact hm.congr fun _ hx => hk.receive_op hf.toFieldOn hv
    (hs.near _ ⟨hx.1, hi.sub hx.2⟩).self_of_nhds

end Window.Piece

/-! ### Endpoint jets

For windows with derivative savings. The source spacetime point
is fixed, and differentiating the exponential costs frequency but
gains from large lag. -/

abbrev sweep (r : ℝ) : Set Surf := capOf r⁻¹
abbrev edge (r : ℝ) : Set RayFold.Point := {x | ‖x‖ ≤ r⁻¹} ×ˢ {0}

namespace Window

abbrev toll (w : Window) := cond ^ 2 * w.speed

theorem toll_pos (w : Window) : 0 < w.toll := mul_pos (by tfast) w.speed_pos

theorem edge_scaled (ht : w.toll ≤ 1) {g : Geometry} (hg : g.Regular)
    {c : 𝓡} (hc : ‖c‖ ≤ cond * w.freq) (x) (hx : x ∈ edge w.toll) :
    c • x ∈ w.shield g := by
  have he : ‖c‖ * w.toll⁻¹ ≤ w.d / ‖B‖ * cond⁻¹ := by
    trop [hc, ht, w.speed_eq, w.d_pos, w.mpos]
  have hb {p : RayFold.Plane} (hp : ‖p‖ ≤ w.d / ‖B‖ * cond⁻¹) :
      ‖(w.frame g).coords p‖ ≤ cond⁻¹ := by
    rw [Prod.norm_def] at hp
    refine coords_iff.mpr ⟨?_, by trop [hp]⟩
    show ‖p.1 - g.u * p.2‖ ≤ _
    trop [hp, hg.center_norm]
  rcases x with ⟨p, x⟩
  obtain ⟨hp, hx⟩ := hx
  change x = 0 at hx
  subst x
  have hn : ‖(0 : 𝓡)‖ ≤ cond⁻¹ := by tfast
  rw [Prod.smul_mk, smul_zero]
  refine pack_iff.mpr ⟨hb ?_, hb (show ‖(0 : RayFold.Plane)‖ ≤ _ by rw [norm_zero]; trop), hn, hn⟩
  show ‖c • p‖ ≤ _
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans he

theorem Piece.endpoint (hk : w.Piece k j) (ht : w.toll ≤ 1) {x} (hx : x ∈ track) :
    JetBound (edge w.toll) (w.kernel k) x (w.budget j / w.d) := by
  have hn := isOpen_track.mem_nhds hx
  refine (hk.reg_kernel.regAt hn).cjet_of_nonzero
    (div_nonneg (w.budget_pos j).le w.d_pos.le) ?_
  filter_upwards [hn] with x hx
  intro he
  obtain ⟨_, h⟩ := hk.site hx (coeff_ne he)
  have hh : 1 ≤ cond * w.freq := by trop [w.freq_one]
  have sub : edge w.toll ⊆ w.shield k.toGeometry :=
    fun y hy => one_smul 𝓡 y ▸ edge_scaled ht hk.geom (norm_one.trans_le hh) y hy
  have ho := shrink_offset h.phase_jet.toOffset hh (fun _ => edge_scaled ht hk.geom)
  have hw := (ho.const_mul w.carrier).wave (by trop [w.norm_carrier, w.freq_one])
  exact (((hk.coeff_jet hx).mono_set sub).mul hw).mono (mul_one _).le

end Window

abbrev collar : Set (RayFold.Plane × 𝓡) := (timeTile.dom ×ˢ Ioi (Bs / 2)) ×ˢ univ

theorem in_track {s x} (hs : s ∈ ySlab.dom) (hx : x ∈ collar) :
    attach s x ∈ track ∧ seed (attach s x) ∈ ySlab.dom :=
  ⟨⟨hs.1.1, hx.1.2, hs.2⟩, ⟨hx.1.1, trivial⟩, hs.2⟩

theorem smooth_input (hs : Covers S R) : Smooth (inputVol S) collar :=
  ((smooth S.t timeTile.isOpen (fun t ht =>
    (hs.box.sub (show (t, S.z.lo) ∈ S.set from ⟨ht, le_rfl, S.z.le⟩)).1)).prod
    (smooth S.z isOpen_Ioi (fun _ => hs.wake _))).prod
    (smooth phaseI isOpen_univ (subset_univ _))

theorem input_mass (hs : Covers S R) :
    ‖(inputVol S).mass‖ = ‖emissionTimescale‖ * ‖emissionTimescale‖ := by
  have hp : ‖phaseI.len‖ = 1 := phase_unit
  simp only [inputVol, CRect.vol, CMeasure.mass_prod, CIvl.mass_vol, norm_mul,
    hs.box.size.1, hs.box.size.2, hp, mul_one]

theorem edges {r : ℝ} (hr : 0 < r) (s : Surf) (x) :
    PositiveOrderJetBound (sweep r) (fun s => attach s x) s (edge r) ∧
    PositiveOrderJetBound (sweep r) (fun s => seed (attach s x)) s bandCap := by
  have hz : 0 ∈ sweep r := ⟨norm_zero.trans_le (inv_nonneg.mpr hr.le), rfl⟩
  have i := PositiveOrderJetBound.id (x := s) hz Subset.rfl
  have h₁ : PositiveOrderJetBound (sweep r) (fun _ => x.1) s {0} := .const _ rfl
  have h₂ : PositiveOrderJetBound (sweep r) (fun _ => x.2) s {0} := .const _ rfl
  refine ⟨i.fst.prod ((h₁.prod (i.snd.prod h₂)).mono ?_),
    (PositiveOrderJetBound.const x.1
      (show 0 ∈ baseCap from norm_zero.trans_le zero_le_one)).prod i.snd⟩
  exact fun _ h => Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem Window.Piece.reach (hk : w.Piece k j) (hf : FieldOn f) (hv : Vanishes f)
    (ht : w.toll ≤ 1) :
    ∃ A, ∀ s ∈ ySlab.dom,
      JetBound (sweep w.toll) (receive lagI (k.integrand f)) s A := by
  obtain ⟨N, hN⟩ := hf.jet
  refine ⟨‖emissionTimescale‖ * ‖emissionTimescale‖ * (w.budget j / w.d * N), fun s hs => ?_⟩
  obtain ⟨R, hr, hx⟩ := exists_box hs.1
  obtain ⟨S, hc⟩ := exists_covers hr
  let F (p : Surf × (RayFold.Plane × 𝓡)) := w.drive k f (attach p.1 p.2)
  have hF : RegularOn F (ySlab.dom ×ˢ collar) :=
    (hk.reg_drive hf.reg).comp (RegularOn.id.fst.fst.prod (RegularOn.id.snd.fst.prod
      (RegularOn.id.fst.snd.prod RegularOn.id.snd.snd))) fun _ h => in_track h.1 h.2
  have hu := smooth_input hc
  rw [← input_mass hc]
  refine ((hu.param ySlab.isOpen hF).2 hs (fun x hx => ?_)).congr ?_
  · obtain ⟨ha, hb⟩ := in_track hs (hu.sub hx)
    obtain ⟨h₁, h₂⟩ := edges w.toll_pos s x
    exact ((hk.endpoint ht ha).comp (f := fun s => attach s x) h₁).mul
      ((hN _ hb).comp (f := fun s => seed (attach s x)) h₂)
  · filter_upwards [hc.near s ⟨hx, hs.2⟩] with _ hs
    exact (hk.receive_op hf hv hs).trans (w.op_full k f S _)

/-! ### Interpolation and payment -/

variable {r : ℝ}

theorem charge (hf : Minus f M) (hr : 0 < r) (ht : r⁻¹ ≤ ‖emissionTimescale‖)
    (hj : r ≤ 1 → ∃ A, ∀ s ∈ ySlab.dom, JetBound (sweep r) f s A)
    (vs : List Surf) (hv : ∀ v ∈ vs, v ∈ bandCap) :
    Minus (cds univ vs f) (M * r ^ vs.length) := by
  rcases le_total 1 r with h | h
  · exact (hf.cds hv).mono (le_mul_of_one_le_right hf.nonneg (one_le_pow₀ h))
  obtain ⟨_, hj⟩ := hj h
  have sub : bandCap ⊆ sweep r :=
    fun _ ha => ⟨le_trans ha.1 (show 1 ≤ r⁻¹ by trop [hr, h]), ha.2⟩
  induction vs with
  | nil => simpa only [cds_nil, List.length_nil, pow_zero, mul_one]
  | cons v vs ih =>
    rw [List.forall_mem_cons] at hv
    rw [cds_cons, List.length_cons, pow_succ, ← mul_assoc]
    exact (ih hv.2).dirDerivWithin_rate hr ht
      ⟨_, fun _ hx => (hj _ hx).cds vs fun _ he => sub (hv.2 _ he)⟩ hv.1

theorem single : Single := by
  intro w k j f M hk hf hv
  have hm := hk.minus hf hv
  have ht : w.toll⁻¹ ≤ ‖emissionTimescale‖ := by trop [w.speed_ge]
  refine ⟨hm.toFieldOn, fun vs hl ha =>
    (charge hm w.toll_pos ht (hk.reach hf.toFieldOn hv) vs ha).mono ?_⟩
  rw [hl, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (w.pay hk.le) hf.nonneg

end

/-- Retarded moment estimate. Compare Paper II, §A10. -/
public theorem Data.Good.estimate
    {j : ℕ} {k : Data} {f : Surf → 𝓒} {M : ℝ}
    (hk : k.Good j) (hf : Plus f M) (hv : Vanishes f) (hp : k.periodic f) :
    FieldOn (k.moment f) ∧
      ∀ vs : List Surf, vs.length = j → (∀ v ∈ vs, v ∈ bandCap) →
      Minus (cds univ vs (k.moment f)) (Real.exp (-0.02) * M) :=
  Ray.estimate single hk hf hv hp

end HarmonicTransfer.BroadInversion.Ray

end

end OAI.MathematicalPhysics.NavierStokes
