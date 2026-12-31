module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineClimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinString
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.CampaignErasePolicy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherRigging
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraShowtime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeatherLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Prize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Pier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# First certificate on axial eras

ADS dann; F D.

Certificate on joint-era offices:

* physical settings and solvency for each solve;
* weather guarantees on the optical answers;
* forming seeds and setting markers at transition frequencies.

The conclusions on these joint guarantees are packaged as `WellRigged`,
`Insured` near the end of this file, with the latter involving the
marker formation law. First we give the underlying geometry on angular
factors and domain warranties.

-/

/-!
# Angular factors for annular acquisition

ADS dann; F.D. We gather angular factors, including those used by
the earlier oracle, and close up enough to differentiate and multiply.
Which angular paths can we follow them on?

* On a halo around the onset they are sky-independent.
* At a **scan** momentum (small transverse momentum in the boosted
  frame and exact valuation of the ray component) they even admit
  the broad pose motion, as long as the momentum keeps scanning.
  This is where we need jets and there is no aperture cutoff getting
  in the way.
* In a larger slit (through the microscope zone) we give them isotropic
  width appropriate even for the high-cost inverse probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
@[expose] public section

open ZoomCalc Geo
open scoped Matrix
open E E.Engine G
variable [Request] [Design] [Forecast] [Zoom]

/-- Central momentum criterion in the halo. -/
def G.Issue.Scan (i : Issue) (u p : K4) : Prop :=
  u ∈ i.ann.pocketBand ∧ Fuzzy |u 2| (10 * i.d.Hdiam) ∧
  let q := (mer i.ann u false)ᵀ *ᵥ p
  ExactPrice 0 (q 0) ∧
  Price (Ark.stop i.y - 2 * Mic.pitch i) (q 1) ∧
  Price (Ark.stop i.y - Mic.pitch i) (q 2) ∧
  Price (Ark.stop i.y - Mic.pitch i) (q 3)

namespace E.Engine

/-- Ether conditions exposed in the solver. -/
structure Wireless (i : Issue) (r : Oracle) (χ : OH) (A : Ether) : Prop where
  fluid : A.Fluid
  previous (l) : r.ether l ≤ A
  hol {c} : A c → ∀ a, ∀ z ∈ r.Ω, Hol (Function.uncurry c) (disc r.w (a, z))
  sky {c} : A c → ∀ x p, Campaign.halo i x → ∀ a a', c a (x, p) = c a' (x, p)
  scan_slant {u p} : u ∈ i.ann.pocketBand → Fuzzy |u 2| (10 * i.d.Hdiam) →
    Ark.Slant i.y i.ann u p → i.Scan u p
  scan_price {u p} : u ∈ i.ann.pocketBand → Fuzzy |u 2| (10 * i.d.Hdiam) →
    Price 0 p → Low 0 (((mer i.ann u false)ᵀ *ᵥ p) 0) → i.Scan u p
  scan_on {u p} : i.Scan u p →
    ∀ z ∈ disc (2.15 * Mic.depth i) (i.ann.pocketChart u) ×ˢ disc 0 p, z ∈ r.Ω ∧ χ z = 1
  ether_scan {c u p} : A c → i.Scan u p →
    Hol (Function.uncurry c) (Set.univ ×ˢ
      (disc (2.15 * Mic.depth i) (i.ann.pocketChart u) ×ˢ disc 0 p))
  ether_poses {c u p} : A c → Campaign.PoseSafe i.y u → Arc p →
    (∀ t ∈ delta, i.Scan (u t) (p t)) →
    ∀ a : K → Air, Arc (fun t => c (a t) (i.ann.pocketChart (u t), p t))

  hol_legacy {c} : A c → ∀ a, ∀ z ∈ r.Ω,
    Hol (Function.uncurry c) (disc (1000 * Campaign.charge i.y) (a, z))

theorem Wireless.covers {i r χ A} (h : Wireless i r χ A) : A.Covers r.Ω r.w :=
  fun _ hc a z hz _ hx hm => h.hol hc a z hz ((Arc.const a).pair hx)
    (fun _ ht => mem_disc.mpr (High.pair (by rw [sub_self]; exact .zero) (mem_disc.mp (hm ht))))

/-- Microscopic breadth as well; and inclusion of the new optical factors. -/
structure Broadcast (i : Issue) (r : Oracle) (h : Mic.Haze) (A : Ether) :
    Prop extends Wireless i r h.χ A where
  cutoff : A (fun _ => h.χ)
  factor : A (fun _ => Mic.Local.factor i h)
  arc {z} : z ∈ Mic.zone i → Mic.close i 10 z.1 →
    ∀ c, A c → ∀ a, Hol (c a) (disc (2.15 * Mic.depth i) z)

namespace Broadcast

/-- Prerequisites. -/
structure Setting (i : Issue) (h : Mic.Haze) : Prop where
  credible : i.Credible
  haze : h.Ready i
  price (x) : Campaign.halo i x → Price 0 (i.ann.gCart x)
  chart {u} : Campaign.PoseSafe i.y u → Arc (i.ann.pocketChart ∘ u)
  perturb {u x} : Campaign.PoseSafe i.y u → Arc x →
    (∀ t ∈ delta, High (2.15 * Mic.depth i) (x t - i.ann.pocketChart (u t))) →
    ∃ v, Campaign.PoseSafe i.y v ∧ Set.EqOn (i.ann.pocketChart ∘ v) x delta ∧
      ∀ t ∈ delta, High (2.15 * Mic.depth i - 3 * i.cost) (v t - u t)

variable {i : Issue}

theorem diam_pos : 0 < i.d.Hdiam :=
  mul_pos (half_pos (Nat.cast_pos.mpr (c_pos (by decide)))) (mon_pos _)

theorem halo_price : ExactPrice i.y.nextDialPrices.W (10 * i.d.Hdiam) := by
  unfold Dial.Hdiam
  rw [← mul_assoc, show (10 : K) * ((c 42 : K) / 2) = K.real (10 * ((c 42 : ℝ) / 2)) by
    rw [map_mul, map_ofNat, map_div₀, map_natCast, map_ofNat]]
  have : 0 < 10 * ((c 42 : ℝ) / 2) :=
    mul_pos (by norm_num) (half_pos (Nat.cast_pos.mpr (c_pos (by decide))))
  have w : ExactPrice i.y.nextDialPrices.W i.d.W := ExactPrice.mon _
  simpa only [zero_add] using (ExactPrice.real this.ne').mul w

theorem halo_iff {x} : Campaign.halo i x ↔ Mic.close i 10 x := by
  simpa only [map_add, map_ofNat] using!
    (Fuzzy.upper (u := |i.h.level x|) (diam_pos (i := i)).le (by norm_num : (10:ℝ) ≠ 0))

theorem halo_shift (hi : i.Credible) {x y} (hx : Campaign.halo i x)
    (hy : High (i.y.nextDialPrices.W + i.cost) (y - x)) :
    Campaign.halo i y :=
  hx.perturb halo_price.low
    ((Door.high_level hi.regular hy).of_abs_le (abs_abs_sub_abs_le_abs_sub _ _))

theorem band (hi : i.Credible) {u : K4} (hu : High (100 * i.cost) (u 2)) :
    u ∈ i.ann.pocketBand := by
  apply Door.band hi.regular
  have a := hi.regular.a
  have q := hi.regular.quiet
  rw [← abs_of_pos (half_pos (mul_pos a.pos q.pos))]
  apply (hu.abs_lt _).le
  ezprice [a.pos, a.inv, q.pos, q.inv, i.y.pos]

theorem hazeDepth {t} (h : Fuzzy |t| (10 * i.d.Hdiam)) : Price i.y.nextDialPrices.W t :=
  (h.price (abs_nonneg _) halo_price.price).of_abs_le (by simp)

theorem band_haze (hi : i.Credible) {u : K4} (h : Fuzzy |u 2| (10 * i.d.Hdiam)) :
    u ∈ i.ann.pocketBand :=
  band hi ((hazeDepth h).high (by change _ < Depth.W i.y.x; eprice [i.y.pos]))

end Broadcast
end E.Engine

end

section
namespace E.Engine.Broadcast
open ZoomCalc Geo G T.Glide
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {i : Issue} {h : Mic.Haze}

open G.Mic (depth radial pitch aperture)

abbrev span (i : Issue) := 2.15 * depth i

/-! ## Beams of allowed momenta

`b` is the radial valuation (before boosting).
`m` is a margin inside the slit from the earlier oracle.
-/

def weight (i : Issue) (j : Fin 4) : ℝ :=
  ![0, 2 * pitch i, pitch i, pitch i] j

def basis (i : Issue) (u : K4) := mer i.ann u false

def q (i : Issue) (u p : K4) := (basis i u)ᵀ *ᵥ p

structure Beam (i : Issue) (b m : ℝ) (u p : K4) : Prop where
  halo : Fuzzy |u 2| (10 * i.d.Hdiam)
  axial : ExactPrice b (q i u p 0)
  other (j) : j ≠ 0 → Price (b + m - weight i j) (q i u p j)
  radius : |b| ≤ 2 * radial i
  pos : 0 < m
  tight : m ≤ pitch i

variable {b m : ℝ} {u p v t : K4}

theorem scan_iff (hi : i.Credible) :
    i.Scan u p ↔ Beam i 0 (Ark.stop i.y) u p := by
  constructor
  · rintro ⟨-, ha, b, c, d, e⟩
    refine ⟨ha, b, ?_, by rw [abs_zero]; eprice [i.y.pos], Ark.stop_pos _, ?_⟩
    · intro j hj
      rw [zero_add]
      fin_cases j
      · contradiction
      · exact c
      · exact d
      · exact e
    · exact ((Ark.stop_lt_step _).trans (Ark.step_lt_pitch _)).le
  · intro a
    have o := a.other
    simp only [zero_add] at o
    exact ⟨band_haze hi a.halo, a.halo, a.axial,
      o 1 (by decide), o 2 (by decide), o 3 (by decide)⟩

namespace Beam

variable (a : Beam i b m u p)
include a

theorem band' (hi : i.Credible) : u ∈ i.ann.pocketBand := band_haze hi a.halo

theorem halo_chart (hi : i.Credible) : Campaign.halo i (i.ann.pocketChart u) := by
  unfold Campaign.halo
  -- switch from h.level
  change Fuzzy |i.ann.level _| _
  rw [Door.level_chart hi.regular (a.band' hi)]
  exact a.halo

omit a in
theorem weight_le (j : Fin 4) : weight i j ≤ 2 * pitch i := by
  have hp : 0 ≤ pitch i := (Ark.pitch_pos _).le
  fin_cases j <;> simp [weight] <;> linarith

theorem tight_le {j} (hj : j ≠ 0) : m ≤ weight i j := by
  have t := a.tight
  fin_cases j <;> simp [weight] <;> first | contradiction | linarith [a.pos]

theorem price_q : Price (b - 2 * pitch i) (q i u p) := by
  intro j
  by_cases e : j = 0
  · subst j; exact a.axial.price.mono (by linarith [a.pos, a.tight])
  · exact (a.other j e).mono (by linarith [a.pos, weight_le (i := i) j])

theorem slit : Campaign.Slit i b u p :=
  have g j hj : High (b - weight i j) (q i u p j) :=
    (a.other j hj).high (by linarith [a.pos])
  ⟨a.axial, g 1 (by decide), g 2 (by decide), g 3 (by decide)⟩

variable [StaffTheory] (s : Setting i h)
include s

theorem price_p : Price (b - 2 * pitch i) p := by
  have hs := (StaffTheory.line s.credible.regular).staff (a.band' s.credible) false
  have hp := (hs.price_inv (s.price _ (a.halo_chart s.credible))).transposeZ.mulVec a.price_q
  unfold q basis at hp
  rwa [zero_add, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ hs.det.isUnit,
    Matrix.transpose_one, Matrix.one_mulVec] at hp

end Beam

theorem buffers :
    0 < i.cost ∧ 1000 * i.cost < i.y.nextDialPrices.W ∧
    i.y.nextDialPrices.W < radial i := by
  change 0 < i.cost ∧ 1000 * i.cost < Depth.W i.y.x ∧ Depth.W i.y.x < radial i
  exact ⟨by eprice [i.y.pos], by eprice [i.y.pos], by eprice [i.y.pos]⟩

theorem spanBuffer : 32 * radial i + i.y.nextDialPrices.W + 3000 * i.cost < span i := by
  change 32 * radial i + Depth.W i.y.x + 3000 * i.cost < span i
  eprice [i.y.pos]

theorem pocket_shift {u v : K4} (hu : Fuzzy |u 2| (10 * i.d.Hdiam))
    (hv : High (span i - 3 * i.cost) (v - u)) :
    Fuzzy |v 2| (10 * i.d.Hdiam) := by
  apply hu.perturb halo_price.low
  refine ((high_pi_iff.mp hv 2).mono ?_).of_abs_le (abs_abs_sub_abs_le_abs_sub _ _)
  have ⟨h, h', h''⟩ := buffers (i := i)
  linarith only [h, h', h'', spanBuffer (i := i)]

theorem band_disc (hi : i.Credible) (hu : Fuzzy |u 2| (10 * i.d.Hdiam)) :
    disc (1000 * i.cost) u ⊆ i.ann.pocketBand := by
  intro v hv
  have ⟨h, h', _⟩ := buffers (i := i)
  apply band hi
  have a := (high_pi_iff.mp (mem_disc.mp hv) 2).add ((hazeDepth hu).high h')
  rw [Pi.sub_apply, sub_add_cancel] at a
  exact a.mono (by linarith)

variable [ArcTheory] [StaffTheory]

namespace Beam
variable (s : Setting i h) (a : Beam i b m u p)
include s a

theorem shift (hv : High (span i - 3 * i.cost) (v - u))
    (ht : High b (t - p)) :
    Beam i b m v t := by
  have ⟨hf, hf', hf''⟩ := buffers (i := i)
  have bound := spanBuffer (i := i)
  have hu := a.band' s.credible
  have hs := StaffTheory.line s.credible.regular
  have sub := band_disc s.credible a.halo
  have hol : Hol (basis i) (disc (1000 * i.cost) u) :=
    (hs.hol hu false).mono fun _ h => ⟨h, sub h⟩
  have hvm : v ∈ disc (1000 * i.cost) u := mem_disc.mpr (hv.mono (by linarith))
  have rate := hol.high_sub_disc (fun _ h => (hs.staff (sub h) false).price)
    hvm mem_disc_self hv
  have step : High b (q i v t - q i u p) := by
    apply High.sub_trans (b := q i v p)
    · unfold q
      rw [← Matrix.mulVec_sub]
      obtain ⟨_, hlt, hp⟩ := ht
      exact ((hs.staff (sub hvm) false).price.transposeZ.mulVec hp).high
        (by rw [zero_add]; exact hlt)
    · unfold q
      rw [← Matrix.sub_mulVec, ← Matrix.transpose_sub]
      apply (rate.price.transposeZ.mulVec (a.price_p s)).high
      have : pitch i ≤ radial i :=
        s.haze.pitch_le.trans s.haze.scale_le
      linarith only [this, hf, hf', hf'', bound]
  have step := high_pi_iff.mp step

  refine ⟨pocket_shift a.halo hv, ?_, ?_, a.radius, a.pos, a.tight⟩
  · simpa using a.axial.add (step 0)
  · intro j hj
    have hle : b + m - weight i j ≤ b := by linarith only [a.tight_le hj]
    simpa using ((step j).price.mono hle).add (a.other j hj)

end Beam

section
omit [ArcTheory] [StaffTheory]

/-! ## Comparing boosted-frame widths -/

def taper (i : Issue) : K4 := ![1, i.d.pi ^ 2, i.d.pi, i.d.pi]

theorem unit (hi : i.Credible) :
    ∃ u₀, ExactPrice u₀ i.ann.pocketUnit ∧ |u₀| ≤ 2 * i.cost := by
  obtain ⟨u₀, hu⟩ := exists_exact hi.regular.pocketUnit_pos.ne'
  refine ⟨_, hu, abs_le.mpr ⟨?_, ?_⟩⟩
  · exact hu.price_iff.mp (by
      rw [Spine.pocketUnit]
      ezprice [hi.regular.len.val, hi.regular.a.inv])
  · have h : -(2 * i.cost) ≤ -u₀ := hu.inv.price_iff.mp (by
      rw [Spine.pocketUnit, inv_div]
      ezprice [hi.regular.len.inv, hi.regular.a.val])
    exact neg_le_neg_iff.mp h

theorem taper_price (j : Fin 4) :
    ExactPrice (weight i j) (taper i j) := by
  fin_cases j
  · exact ExactPrice.one
  · have e := (Ark.pitch_price i.y).pow 2
    norm_num at e
    exact e
  · exact Ark.pitch_price _
  · exact Ark.pitch_price _

def Q (i : Issue) (u p : K4) := (Mic.axes i u)ᵀ *ᵥ p

theorem boost (hi : i.Credible) (u p : K4) (j : Fin 4) :
    Q i u p j = taper i j * (i.ann.pocketUnit * q i u p j) := by
  have e : Mic.axes i u = (i.ann.pocketUnit • basis i u) * Matrix.diagonal (taper i) := by
    unfold Mic.axes basis mer
    rw [← Matrix.smul_mul, smul_inv_smul₀ hi.regular.pocketUnit_pos.ne']
    rfl
  unfold Q q
  rw [e, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_smul,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul]

theorem unboost (hi : i.Credible) (u p : K4) (j : Fin 4) :
    q i u p j = i.ann.pocketUnit⁻¹ * ((taper i j)⁻¹ * Q i u p j) := by
  rw [boost hi, inv_mul_cancel_left₀ (taper_price j).ne_zero,
    inv_mul_cancel_left₀ hi.regular.pocketUnit_pos.ne']

variable {u₀ : ℝ}

theorem Beam.narrow (hi : i.Credible) (a : Beam i b m u p)
    (hu : ExactPrice u₀ i.ann.pocketUnit) {m' : ℝ} (hm : m' < m) :
    Mic.narrow (u₀+b) m' (Q i u p) := by
  constructor
  · rw [boost hi]
    change ExactPrice _ (1 * _)
    rw [one_mul]
    exact hu.mul a.axial
  · intro j hj
    rw [boost hi]
    apply ((taper_price j).price.mul (hu.price.mul (a.other j hj))).high
    linarith

namespace Setting
variable (s : Setting i h)
include s

theorem from_zone {x : K4} (hx : Mic.close i 10 x) (hz : (x, p) ∈ Mic.zone i) :
    ∃ u b, i.ann.pocketChart u = x ∧ Beam i b (aperture i) u p := by
  obtain ⟨-, u, hub, rfl, b, hb, ax, oth⟩ := hz
  change ExactPrice b (Q i u p 0) at ax
  have hh := halo_iff.mpr hx
  change Fuzzy |i.ann.level (i.ann.pocketChart u)| _ at hh
  rw [Door.level_chart s.credible.regular hub] at hh
  obtain ⟨u₀, hu, bnd⟩ := unit s.credible
  refine ⟨u, -u₀ + b, rfl, hh, ?_, ?_, ?_, s.haze.aperture_pos, s.haze.aperture_le⟩
  · rw [unboost s.credible, show taper i 0 = 1 from rfl, inv_one, one_mul]
    exact hu.inv.mul ax
  · intro j hj
    rw [unboost s.credible]
    exact (hu.inv.price.mul ((taper_price j).inv.price.mul (oth j hj).price)).mono (by linarith)
  · apply (abs_add_le _ _).trans
    rw [abs_neg]
    have ⟨pc, hc, hw⟩ := buffers (i := i)
    linarith only [pc, hc, hw, bnd, hb]

omit s in
theorem margin : 3 * aperture i < Ark.stop i.y := by
  eprice [i.y.pos]

theorem to_core (a : Beam i 0 (Ark.stop i.y) u p) :
    (i.ann.pocketChart u, p) ∈ Mic.core i := by
  obtain ⟨u₀, hu, bnd⟩ := unit s.credible
  exact ⟨s.haze.close_mono (halo_iff.mp (a.halo_chart s.credible)) (by norm_num),
    u, a.band' s.credible, rfl, u₀ + 0,
    by rw [add_zero]; exact bnd.trans (by eprice [i.y.pos]),
    a.narrow s.credible hu margin⟩

end Setting

/-! ## Transverse shifts along poses

A beam always comes with a width in both position and momentum.
We cannot rely on the phase-space aperture being open at the
same price as the beam's momentum width; use the halo pose
rule instead.
-/

namespace Setting

theorem constant_pose (hi : Fuzzy |u 2| (10 * i.d.Hdiam)) :
    Campaign.PoseSafe i.y (fun _ => u) :=
  ⟨⟨hazeDepth hi, .const _, fun _ _ => mem_box_self⟩, hi⟩

def Path (i : Issue) (b m : ℝ) (x p : K → K4) : Prop :=
  Arc x ∧ Arc p ∧
    ∃ u, Campaign.PoseSafe i.y u ∧ Set.EqOn (i.ann.pocketChart ∘ u) x delta ∧
      ∀ t ∈ delta, Beam i b m (u t) (p t)

theorem static (a : Beam i b m u p) :
    Path i b m (fun _ => i.ann.pocketChart u) (fun _ => p) :=
  ⟨.const _, .const _, _, constant_pose a.halo, fun _ _ => rfl, fun _ _ => a⟩

end Setting
end
namespace Setting

theorem widen (s : Setting i h) {x p y t : K → K4} (hx : Path i b m x p)
    (hy : Arc y) (ht : Arc t)
    (hxc : ∀ l ∈ delta, High (span i) (y l - x l))
    (hpc : ∀ l ∈ delta, High b (t l - p l)) :
    Path i b m y t := by
  obtain ⟨-, -, u, hu, e, ha⟩ := hx
  obtain ⟨v, hv, g, k⟩ := s.perturb hu hy (fun l hl => by
    simpa only [← e hl] using! hxc l hl)
  exact ⟨hy, ht, v, hv, g, fun l hl => (ha l hl).shift s (k l hl) (hpc l hl)⟩

omit [ArcTheory] [StaffTheory] in
theorem legacy_arc {z : Slip} {r : Oracle} (L : Campaign.Legacy i z r) {l f}
    (hf : r.ether l f) {x p} (hp : Path i b m x p) (a : K → Air) :
    Arc (fun t => f (a t) (x t, p t)) := by
  obtain ⟨-, hp, u, hu, e, g⟩ := hp
  have hb : b ≤ Campaign.width i.y :=
    (le_abs_self _).trans ((g 0 zero_mem_delta).radius.trans (by eprice [i.y.pos]))
  exact (L.ether_pose hf hu hp hb (fun t ht => (g t ht).slit) a).congr fun _ ht => by
    rw [← e ht]; rfl

end Setting

namespace Setting

omit [ArcTheory] [StaffTheory] in
theorem pose_tiny {u : K → K4} (hu : Campaign.PoseSafe i.y u)
    {t} (ht : t ∈ delta) :
    u t ∈ disc (1000 * i.cost) (u 0) := by
  have le : 1000 * i.cost ≤ Campaign.over i.y := by eprice [i.y.pos]
  have kn : 0 ≤ Wx.kappa i.y (u 0 2) := by
    rw [Wx.le_kappa]
    have ⟨pc, hc, _⟩ := buffers (i := i)
    exact ⟨by change 0 ≤ 2 * depth i; eprice [i.y.pos], hu.1.depth.mono (by linarith)⟩
  rw [mem_disc, high_pi_iff]
  intro j
  refine (hu.1.move ht j).mono ?_
  have cost := (buffers (i := i)).1
  fin_cases j <;> simp [Campaign.poseWidths] <;> linarith

omit [ArcTheory] in
theorem boost_arc (hi : i.Credible) {u p : K → K4} (hu : Campaign.PoseSafe i.y u)
    (hp : Arc p) :
    Arc (fun t => Q i (u t) (p t)) := by
  have band := band_disc hi hu.2
  have a := (StaffTheory.line hi.regular).hol (band mem_disc_self) false hu.1.arc
    (fun _ ht => ⟨pose_tiny hu ht, band (pose_tiny hu ht)⟩)
  intro j
  simp only [boost hi]
  exact (Arc.const _).mul ((Arc.const _).mul ((a.transposeZ.mulVecZ hp) j))

omit [ArcTheory] in
theorem haze_arc (s : Setting i h) {x p : K → K4}
    (hx : Path i 0 (Ark.stop i.y) x p) :
    Arc (fun t => h.χ (x t, p t)) ∧ Arc (fun t => h.s (x t, p t)) := by
  obtain ⟨-, hp, u, hu, e, a⟩ := hx
  obtain ⟨u₀, hb, -⟩ := unit s.credible
  have k := s.haze.aperture_pos
  have mar : 2 * aperture i < Ark.stop i.y :=
    lt_trans (by linarith) (margin (i := i))
  refine s.haze.arc (z := fun t => (x t, p t)) ?_ ?_ (boost_arc s.credible hu hp)
    (fun _ ht => ((a _ ht).narrow s.credible hb mar).1) ?_
  · intro t ht
    change Mic.close _ _ (x t)
    rw [← e ht]
    exact s.haze.close_mono (halo_iff.mp ((a _ ht).halo_chart s.credible)) (by norm_num)
  · exact fun _ ht => ⟨_, (a _ ht).band' s.credible, e ht, rfl⟩
  · intro t ht j hj
    exact (((a _ ht).narrow s.credible hb mar).2 j hj).price.sub
      (((a _ zero_mem_delta).narrow s.credible hb mar).2 j hj).price

end Setting

/-! ## Tuning the ether -/

abbrev broad (i : Issue) := 1000 * Campaign.charge i.y

open Setting (Path)

structure Tends (i : Issue) (r : Oracle) (v : ℝ) (c : Air → OH) : Prop where
  uniform : UniformZ v (Function.uncurry c)
  base (a) {z} : z ∈ r.Ω → Hol (Function.uncurry c) (disc (broad i) (a, z))
  sky (x p) : Campaign.halo i x → ∀ a a', c a (x, p) = c a' (x, p)
  zone {z} : z ∈ Mic.zone i → Mic.close i 10 z.1 → ∀ a, Hol (c a) (disc (span i) z)
  path {x p} : Path i 0 (Ark.stop i.y) x p → ∀ a : K → Air, Arc (fun t => c (a t) (x t, p t))

namespace Tends
variable {r : Oracle} {v : ℝ} {f g : Air → OH}

section
omit [ArcTheory] [StaffTheory]

theorem const (k : KC) : Tends i r v (fun _ _ => k) :=
  ⟨.const _, fun _ _ _ => .const _, fun _ _ _ _ _ => rfl,
    fun _ _ _ => .const _, fun _ _ => .const _⟩

theorem momentum (j : Fin 4) : Tends i r v (fun _ z => (z.2 j : K)) :=
  ⟨(UniformZ.id.snd.snd.apply j).ofK, fun _ _ _ _ h _ => (h.snd.snd j).ofK,
    fun _ _ _ _ _ => rfl, fun _ _ _ => fun _ h _ => (h.snd j).ofK,
    fun h _ => (h.2.1 j).ofK⟩

theorem mul (a : Tends i r v f) (b : Tends i r v g) : Tends i r v (f * g) where
  uniform := a.uniform.mul' b.uniform
  base _ _ hz := (a.base _ hz).mul (b.base _ hz)
  sky x p h _ _ := congrArg₂ (· * ·) (a.sky x p h _ _) (b.sky x p h _ _)
  zone j k _ := (a.zone j k _).mul (b.zone j k _)
  path h _ := (a.path h _).mul (b.path h _)

def deriv (f : Air → OH) (d : K4 × K4) : Air → OH :=
  fun a z => difZ (f a) z d

omit [Request] [Design] [Forecast] in
theorem joint (d : K4 × K4) :
    Function.uncurry (deriv f d) =
      (fun x => difZ (Function.uncurry f) x (0, d)) := by
  funext x
  apply difZ_congr_line
  exact Filter.Eventually.of_forall fun _ => by simp [Function.uncurry]

end

theorem diff [TransferTheory] [FilterTheory]
    (s : Setting i h) (a : Tends i r v f) (d : K4 × K4) :
    Tends i r v (deriv f d) where
  uniform := by rw [joint]; exact a.uniform.difZ_dir _
  base _ _ hz := by rw [joint]; exact (a.base _ hz).hol_difZ_const (.disc ..) _
  sky x p hx _ _ := by
    apply difZ_congr
    filter_upwards [eventually_high_nhdsZ (i.y.nextDialPrices.W + i.cost)] with z hz
    exact a.sky _ _ (halo_shift s.credible hx hz.fst) _ _
  zone j k _ := (a.zone j k _).hol_difZ_const (.disc ..) _
  path {x p} hx air := by
    apply arc_of_hasDifZ (fun t _ => ((a.uniform.fix_fst (air t)).holAt (x t, p t)).hasDifZ d)
    obtain ⟨q, hq⟩ := exists_price d
    filter_upwards [eventually_high_nhdsZ (span i - q)] with z hz
    rw [sub_zero] at hz
    have hd := hz.smul_price hq
    rw [sub_add_cancel] at hd
    have x' := hx.1.add (Arc.const (z • d.1))
    have p' := hx.2.1.add (Arc.const (z • d.2))
    have nn : 0 ≤ span i := by eprice [i.y.pos]
    exact a.path (s.widen hx x' p'
      (fun _ _ => by rw [add_sub_cancel_left]; exact hd.fst)
      (fun _ _ => by rw [add_sub_cancel_left]; exact hd.snd.mono nn)) air

theorem previous (s : Setting i h) {z : Slip} (L : Campaign.Legacy i z r)
    (uni : UniformZ v (Function.uncurry f)) {l} (hf : r.ether l f) :
    Tends i r v f where
  uniform := uni
  base a _ hz := L.ether_hol hf a _ hz
  sky := L.ether_sky hf
  path hp := Setting.legacy_arc L hf hp
  zone := by
    rintro ⟨x, p⟩ hz ha a y hy hmap
    obtain ⟨u, b, rfl, a₀⟩ := s.from_zone ha hz
    refine Setting.legacy_arc L hf (s.widen (Setting.static a₀) hy.fst hy.snd
      (fun _ ht => (mem_disc.mp (hmap ht)).fst)
      (fun _ ht => (mem_disc.mp (hmap ht)).snd.mono ?_)) (fun _ => a)
    exact (le_abs_self _).trans (a₀.radius.trans (by eprice [i.y.pos]))

omit [ArcTheory] [StaffTheory] in
theorem through {k : OH} (hv : Mic.width i ≤ v) (hk : UniformZ (Mic.width i) k)
    (ha : ∀ ⦃x p⦄, Path i 0 (Ark.stop i.y) x p → Arc (fun t => k (x t, p t))) :
    Tends i r v (fun _ => k) where
  uniform := (hk.mono' hv).comp UniformZ.id.snd fun _ _ hz => mem_disc.mpr (mem_disc.mp hz).snd
  base _ _ _ := ((hk.mono' (by eprice [i.y.pos])).hol _).comp Hol.id.snd
    (fun _ hz => mem_disc.mpr (mem_disc.mp hz).snd)
  sky := fun _ _ _ _ _ => rfl
  zone _ _ _ := (hk.mono' (by eprice [i.y.pos])).hol _
  path hp _ := ha hp

end Tends

namespace Setting

omit [ArcTheory] [StaffTheory] in
theorem scan_slant (hu : u ∈ i.ann.pocketBand) (hf : Fuzzy |u 2| (10 * i.d.Hdiam))
    (hs : Ark.Slant i.y i.ann u p) : i.Scan u p :=
  ⟨hu, hf, hs.1.symm ▸ ExactPrice.one.neg,
    hs.2.1.price, hs.2.2.1.price, hs.2.2.2.price⟩

omit [ArcTheory] in
theorem scan_price (s : Setting i h) (hu : u ∈ i.ann.pocketBand)
    (hf : Fuzzy |u 2| (10 * i.d.Hdiam)) (hp : Price 0 p) (h₀ : Low 0 (q i u p 0)) :
    i.Scan u p := by
  have a := ((StaffTheory.line s.credible.regular).staff hu false).price.transposeZ.mulVec hp
  rw [add_zero] at a
  have sp : Ark.stop i.y < pitch i :=
    (Ark.stop_lt_step _).trans (Ark.step_lt_pitch _)
  have pp := Ark.stop_pos i.y
  exact ⟨hu, hf, ⟨a 0, h₀⟩, (a 1).mono (by linarith),
    (a 2).mono (by linarith), (a 3).mono (by linarith)⟩

omit [ArcTheory] in
theorem aperture (s : Setting i h) (a : Beam i 0 (Ark.stop i.y) u p) :
    (i.ann.pocketChart u, p) ∈ Campaign.aperture i.y := by
  have pp : 0 < pitch i := s.haze.pitch_pos
  change Price (-3 * pitch i) p ∧ Low (3 * pitch i) p
  refine ⟨(a.price_p s).mono (by linarith), ?_⟩
  rintro ⟨z, hz, hp⟩
  have k := ((StaffTheory.line s.credible.regular).staff
    (a.band' s.credible) false).price.transposeZ.mulVec hp
  exact a.axial.low ((k 0).high (by linarith))

theorem onScan (s : Setting i h) (a : i.Scan u p)
    (x) (hx : x ∈ disc (span i) (i.ann.pocketChart u) ×ˢ disc 0 p) :
    x ∈ Campaign.aperture i.y ∧ h.χ x = 1 := by
  rcases x with ⟨x, p'⟩
  obtain ⟨-, -, v, -, e, b⟩ := s.widen (static ((scan_iff s.credible).mp a))
    (.const x) (.const p') (fun _ _ => mem_disc.mp hx.1) (fun _ _ => mem_disc.mp hx.2)
  have e₀ : i.ann.pocketChart (v 0) = x := e zero_mem_delta
  rw [← e₀]
  exact ⟨s.aperture (b 0 zero_mem_delta), s.haze.plateau (s.to_core (b 0 zero_mem_delta))⟩

variable [TransferTheory] [FilterTheory]

/-- Choosing an ether valid with this oracle and the aperture haze. -/
public theorem broadcast (s : Setting i h) {z r} (L : Campaign.Legacy i z r) :
    ∃ A, Broadcast i r h A := by
  obtain ⟨v, hv⟩ := L.ether_uniform
  refine ⟨Tends i r (max v (Mic.width i)), {
    fluid := {
      one := Tends.const 1
      momentum := Tends.momentum
      mul := Tends.mul
      dx := fun a _ => a.diff s _
      dp := fun a _ => a.diff s _
      width := ⟨_, fun _ a => a.uniform⟩ }
    previous := fun l _ a => Tends.previous s L ((hv l _ a).mono' (le_max_left ..)) a
    hol := fun a _ _ hz => (a.base _ hz).mono
      (disc_anti (by rw [L.width]; eprice [i.y.pos]))
    sky := fun a => a.sky
    scan_slant := scan_slant
    scan_price := s.scan_price
    scan_on := fun a x hx => by rw [L.aperture]; exact s.onScan a x hx
    ether_scan := ?_
    ether_poses := ?_
    hol_legacy := fun a _ _ hz => a.base _ hz
    cutoff := Tends.through (le_max_right ..) s.haze.width_χ (fun _ _ hx => (s.haze_arc hx).1)
    factor := (Tends.const _).mul
      (Tends.through (le_max_right ..) s.haze.width_s (fun _ _ hx => (s.haze_arc hx).2))
    arc := fun hz k _ a => a.zone hz k }⟩
  · intro _ _ _ a hs γ hγ k
    exact a.path (s.widen (static ((scan_iff s.credible).mp hs)) hγ.snd.fst hγ.snd.snd
      (fun _ ht => mem_disc.mp (k ht).2.1) (fun _ ht => mem_disc.mp (k ht).2.2))
      (fun t => (γ t).1)
  · exact fun a hu hp hs => a.path ⟨s.chart hu, hp, _, hu, fun _ _ => rfl,
      fun _ ht => (scan_iff s.credible).mp (hs _ ht)⟩

end Setting
end E.Engine.Broadcast
end

/-!
# Domain and beam geometry in the joint design

ADS dann; F.D. Assemble bounds shared by both kinds of wave and
both styles of solve.

* On the transition setup the extra pulse can safely use its
  natural depth aperture (the apron). And either window system
  talks to the same background: one forecast suffices.
* We arrange the localization-width and window taper premises
  by cheap checks — one isotropic width and one pocket criterion;
  one developed-depth test for clearance.
* The rig takes the max cost and min gain across all its
  sectors, and also allows the microscope. We can afford all
  of this at the earlier oracle's width.
* Also check **solvency** for the receipt claims. In particular
  even a two-calendar situation leaves room: a denomination
  from the axial pallet handles costs on the prospective sheet.
-/

@[expose] public section

section
namespace E.Engine.Lookup

open ZoomCalc Aurora Place G Geo
open G.Mic (depth)
variable [Request] [Design] [Forecast] [Zoom]

/-- Reducible spelling of the book for this issue. -/
abbrev roll (i : Issue) : Book :=
  ⟨i.y, i.h.ann, Book.fare i.y, i.h.mz, i.h.lam⟩

variable {i : Issue}

theorem depth_pos (i : Issue) : 0 < depth i := by
  eprice [i.y.pos]

variable {x y : K4}

theorem halo_level {t : K} (h : Price (2 * depth i) t) :
    Fuzzy |t| (10 * i.d.Hdiam) := by
  apply Fuzzy.of_le
  rw [← abs_of_pos (mul_pos (by norm_num : (0:K) < 10) i.y.nextScale.Hdiam_pos)]
  exact ((h.high (by change Depth.W i.y.x < _; eprice [i.y.pos])).abs_lt
    Broadcast.halo_price.low).le

theorem halo_tube (hi : i.Credible) (hx : Campaign.halo i x) : x ∈ i.ann.tube := by
  apply Door.tube hi.regular
  have a := hi.regular.a
  have q := hi.regular.quiet
  rw [← abs_of_pos (half_pos (mul_pos a.pos q.pos))]
  have k : Price (Depth.W i.y.x) (i.ann.level x) := Broadcast.hazeDepth hx
  apply ((k.high (by eprice [i.y.pos] : 100 * i.cost < _)).abs_lt _).le
  ezprice [a.pos, a.inv, q.pos, q.inv, k, i.y.pos]

theorem area_halo (hx : x ∈ i.area) : Campaign.halo i x := by
  apply Fuzzy.of_le
  apply (hx.2 1 one_pos).trans
  unfold Dial.Hdiam
  rw [map_one, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ i.y.nextScale.W_pos.le
  have h : (1:K) ≤ c 42 := by exact_mod_cast (show 1 ≤ c 42 from c_pos (by decide))
  linarith

theorem admit_perturb (hi : i.Credible) {t} (hx : i.d.Admit i.ann t x)
    (hy : High (2.15 * depth i) (y - x)) (hy' : Campaign.halo i y) :
    i.d.Admit i.ann t y := by
  have hh : 0 ≤ i.y.nextDialPrices.Δ := by change 0 ≤ i.y.f * Dial.room i.menu; eprice [i.y.pos]
  refine hx.perturb hi.regular hh i.y.nextScale.Δ_pos.le i.y.nextScale.Δ.low (hy.mono ?_)
    (halo_tube hi hy')
  change i.y.f * Dial.room i.menu + _ ≤ _
  eprice [i.y.pos]

theorem lit_halo (ha : (roll i).Aperture) (hx : (roll i).Lit x) : Campaign.halo i x :=
  halo_level (((ha.lit_iff x).mp hx).2.1)

theorem lit_perturb (hi : i.Credible) (ha : (roll i).Aperture) (hx : (roll i).Lit x)
    (hy : High (2.15 * depth i) (y - x)) : (roll i).Lit y := by
  obtain ⟨ad, hp, hf⟩ := (ha.lit_iff x).mp hx
  have k := Door.high_level (p := 2 * depth i) hi.regular
    (hy.mono (by linarith only [show i.cost ≤ 0.15 * depth i by eprice [i.y.pos]]))
  have p : Price (2 * depth i) (i.ann.level y) := by simpa using k.price.add hp
  refine (ha.lit_iff y).mpr ⟨admit_perturb hi ad hy (halo_level p), p, hf.perturb_right ?_ k⟩
  have hq : Low (2 * depth i) i.d.Ldiam := i.y.nextScale.Ldiam.low
  change Low _ (1e-20 * i.d.Ldiam)
  ezprice [hq]

section
variable [Head.Flute] {j : Jar (roll i)}

theorem usage (hi : i.Credible) (geom : j.Geometry) (field : j.a.FieldOK)
    (lam : Price (-Book.fare i.y) i.h.lam) :
    i.Usage (some j.eChi) := by
  have ha := geom.aperture
  have fee : Book.fare i.y ≤ (i.alter j.eChi).fee := by
    change i.y.x / _ ≤ i.y.f * _
    eprice [i.y.pos]
  refine ⟨⟨_, ⟨_, fee, field.clear⟩, fun _ _ => rfl, ?_, ?_⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · intro x _ hx y hy
    refine lit_perturb hi ha hx ((mem_disc.mp hy).mono ?_)
    change 2.15 * (i.y.f * db i.menu) ≤ i.y.f * (db i.menu * 2.15)
    exact le_of_eq (by ring)
  · intro p hp _ hl η hη _
    have ph := ((ha.lit_iff _).mp hl).2.1
    change Price (2 * depth i) (i.ann.level _) at ph
    rw [Door.level_chart hi.regular hp] at ph
    have sh := (ha.lit (ph.high (show depth i < _ by linarith [depth_pos i]))).mp hl
    have h := geom.seating.yaw 0 sh
    rw [show (roll i).fly 0 p = p by
      simp [Book.fly, T.Glide.slide]
      funext t; fin_cases t <;> rfl] at h
    change KC.wave (η * _) = _
    rw [KC.wave_eq_wave_iff, ← mul_sub]
    exact hη.mul h
  · rintro _ rfl
    exact lam.ofK.mono (neg_le_neg fee)
  · funext x
    change KC.wave (0 * _) = 1
    simp

end

/-! ## Background conditions

One trust radius = oracle width suffices for the GE tests simultaneously.
The G nominal-shift upgrade works over the entire halo, not just the shutter:
this will give an alignment lemma for the microscope.
-/

open G.Lyre
open Aurora.Weather (Guest)

abbrev label (i : Issue) := depth i * c 13.1

structure Forecasts (i : Issue) (g : MF) : Prop where
  width : UniformZ (Campaign.width i.y) g
  symm (x : K4) : (g x).IsSymm
  negative (x : K4) : (g x).det.re < 0
  close {x : K4} : Campaign.halo i x →
    Price (10 ^ 6 * Campaign.width i.y) (g x - nominal i.ann x)
  shift [Head.Flute] {x : K4} : Campaign.halo i x →
    ∀ e, (i.alter e).Shift x (g - nominal i.ann)

variable {z : Slip} {r : Oracle} (L : Campaign.Legacy i z r) {a : Air} {g : MF}
section
include L

theorem nominal_eq (hx : Campaign.halo i x) :
    nominal i.ann x = r.venue a x :=
  Matrix.ext fun _ _ => (L.venue_exact _ _ hx _ _).symm

theorem ready_venue [ArcTheory] (l b) : r.Ready l b (r.venue b) :=
  ⟨L.venue_symm b, (L.venue_width.fix_fst _).mono' (by rw [L.width]; eprice [i.y.pos]),
   by rw [sub_self]; exact .zero⟩

theorem patched [RawTheory] [ArcTheory] (h : r.Ready .bare a g) (x : K4) : Raw.Patch r.w g x :=
  have q := L.valid.patch a x
  (add_sub_cancel _ _ : r.venue a + (g - r.venue a) = g) ▸
  Raw.patch_add q ((h.width.hol x).sub q.hol)
    (fun y hy => (h.symm y).sub (q.symm _ hy))
    (Raw.priceOn_of_price h.price) (by change _ < 10 ^ 6 * r.w; linarith only [L.valid.pos])

theorem forecasts [RawTheory] [ArcTheory] (hi : i.Credible) (h : r.Ready .bare a g) :
    Forecasts i g where
  width := L.width ▸ h.width
  symm := h.symm
  negative x := by simpa using (patched L h x).pos
  close hx := by rw [nominal_eq L (a := a) hx, ← L.width]; exact h.price _
  shift := by
    intro _ x hx e
    rw [← sub_add_sub_cancel g (r.venue a) (nominal i.ann)]
    apply Skin.Shift.add
    · refine .shock r.w ?_ ((h.width.hol _).sub (L.valid.patch a x).hol)
        (fun _ _ => (h.price _).mono ?_)
      · rw [L.width]
        change 1000 * (i.y.f * _) ≤ _
        eprice [i.y.pos]
      · change _ ≤ 10 ^ 6 * r.w
        linarith only [L.valid.pos]
    · apply Skin.Shift.localZero
      filter_upwards [eventually_high_nhdsZ (i.y.nextDialPrices.W + i.cost)] with y hy
      exact sub_eq_zero.mpr (nominal_eq L (Broadcast.halo_shift hi hx hy)).symm

end
namespace Forecasts

variable (h : Forecasts i g)
include h

theorem trust [ArcTheory] (ha : (roll i).Aperture) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ x, (roll i).Lit x →
      Hol g (disc u x) ∧ Price (label i + 2 * u) (g x - nominal i.ann x) := by
  have l : label i ≤ Campaign.width i.y := by eprice [i.y.pos]
  have p : 0 ≤ Campaign.width i.y := by eprice [i.y.pos]
  exact ⟨_, p, fun _ hx => ⟨h.width.hol _, (h.close (lit_halo ha hx)).mono (by linarith)⟩⟩

theorem guest [ArcTheory] (ha : (roll i).Aperture) : Guest (roll i) g := by
  have l : (roll i).d ≤ Campaign.width i.y := by change depth i ≤ _; eprice [i.y.pos]
  have p : 0 ≤ Campaign.width i.y := by eprice [i.y.pos]
  exact ⟨_, p, fun _ hx => ⟨h.width.hol _, (h.close (lit_halo ha hx)).mono (by linarith)⟩⟩

variable [Head.Flute]

theorem weather (e) : (i.alter e).Weather i.ann g :=
  ⟨fun hx => h.shift (area_halo hx.1.1) _, ⟨_, h.width⟩, h.symm, h.negative⟩

theorem alignment [ArcTheory] (e : EChi) (ml : Mic.Light i)
    {ι : Type} [Finite ι] {l : Mic.Local ι} {w} (legal : l.Legal i w) :
    l.Alignment i g :=
  legal.alignment ml (s := i.alter e) rfl fun _ _ hk =>
    h.shift (Broadcast.halo_iff.mpr (legal.focus hk).close) e

end Forecasts

/-! ## Width and taper

On developed regions the room width (here the width for localization
in windows) is small enough for G. The G taper is identically one.
-/

variable [Head.Flute] {e : EChi}

theorem wide {U} (h : Avg.Wide (2.15 * depth i) U) : (i.alter e).Wide U := by
  constructor
  · intro _ hx
    refine Set.Subset.trans (disc_anti ?_) (h _ hx)
    change _ ≤ i.y.f * (db i.menu * 10 ^ 6)
    rw [← mul_assoc _ _ (10 ^ 6), mul_comm _ (10 ^ 6)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (depth_pos i).le
  · intro _ x hx
    refine Set.Subset.trans (disc_anti ?_) (h _ hx.1.1)
    change 2.15 * (i.y.f * db i.menu) ≤ _
    change _ ≤ i.y.f * _
    exact le_of_eq (by ring)

theorem taper (hi : i.Credible) (hx : (roll i).Developed x) :
    NearZ x {p | (i.alter e).kit.cut p = 1} := by
  refine ⟨2 * depth i + i.cost, ?_⟩
  intro y hy
  have low : Low (2 * depth i) (1e-19 * i.d.Ldiam) := by
    ezprice [show Low (2 * depth i) i.d.Ldiam from i.y.nextScale.Ldiam.low]
  have f : Fuzzy (1e-19 * i.d.Ldiam) (i.ann.level y) :=
    hx.1.perturb_right low (Door.high_level hi.regular (mem_disc.mp hy))
  apply K.smoothTransition.one_of_one_le
  change 1 ≤ i.ann.level y / (1e-20 * i.d.Ldiam) - 2
  have ld : 0 < i.d.Ldiam := i.y.nextScale.Ldiam_pos
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith only [ld, f.two_mul (f.nonneg (by positivity))]

open Axis

variable [Size]

theorem idle_zero (hi : i.Credible) (hx : (roll i).Developed x) (k) :
    (i.alter e).Idle k 0 x :=
  ⟨taper hi hx, fun _ => rfl, fun _ _ _ _ => ⟨0, NearZ.univ.mono (fun _ _ =>
    by rw [Set.mem_ofPred, (Pixel.linear_emit _).map_zero, smul_zero]; rfl)⟩⟩

end E.Engine.Lookup
end

/-! ## Localization budget for each dock -/

section
namespace E.Engine.Dock

open ZoomCalc Lookup Place G

variable [Request] [Design] [Forecast] [Zoom] [Size] [Head.Flute]

/-- On common geometry, at a cost and a gain. -/
structure Equipped (i : Issue) (e : EChi) (d : Dock (Fin (G.dim i.menu))) (c ε : ℝ) : Prop where
  lambda : d.plan.Λ = {(i.h.lam : KC)}
  weight : Clock.Weight d.plan.range c
  wide {U} : Avg.Wide (2.15 * Mic.depth i) U → (roll i).PocketWide U →
    ∀ k, d.plan.Has k → ∀ w ∈ d.plan.windows k, w.Wide (w.S ∩ w.chart ⁻¹' U)
  solid {U} : Avg.Wide (2.15 * Mic.depth i) U → (roll i).PocketWide U →
    (∀ ⦃x y⦄, x ∈ U → (roll i).Step x y → y ∈ U) →
    (i.alter e).Holds U → d.Solid U c ε
  clear (k) : d.plan.Has k → ∀ w ∈ d.plan.windows k, ∀ z ∈ w.S,
    (roll i).Developed (w.chart z) → w.Clear z 0

namespace Equipped

variable {i : Issue} {e : EChi} {d d' : Dock (Fin (G.dim i.menu))} {c ε : ℝ}
  (h : Equipped i e d c ε)

include h

theorem all : d.Solid Set.univ c ε :=
  h.solid (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)

theorem gain : 0 < ε := h.all.gain

variable [GraftTheory]

theorem weaken {c' ε'} (le : c ≤ c') (le' : ε' ≤ ε) (pos : 0 < ε') :
    Equipped i e d c' ε' :=
  { h with
    weight := h.weight.mono le
    solid := fun a b k l => (h.solid a b k l).weaken le le' pos }

variable [ClockTheory]

theorem merge_with (h' : Equipped i e d' c ε) {p} (hp : Pair d d' p) :
    Equipped i e (merge d d' p) c ε where
  lambda := h.lambda
  weight := Clock.weight_union h.weight h'.weight
  wide a b k hk w hw := by
    cases eq : p k
    · have j := hp.runs_right eq
      exact h'.wide a b k (j.has.mp hk) w (j.windows ▸ hw)
    · have j := hp.runs_left eq
      exact h.wide a b k (j.has.mp hk) w (j.windows ▸ hw)
  solid a b k l := hp.solid (h.solid a b k l) (h'.solid a b k l)
  clear k hk w hw := by
    cases eq : p k
    · have j := hp.runs_right eq
      exact h'.clear k (j.has.mp hk) w (j.windows ▸ hw)
    · have j := hp.runs_left eq
      exact h.clear k (j.has.mp hk) w (j.windows ▸ hw)

end Equipped

/-! Include forecast protection to assemble. -/

structure Armed (i : Issue) (e : EChi) (d : Dock (Fin (G.dim i.menu))) : Prop where
  safe : d.Safe
  license : ∃ ε, Equipped i e d (label i) ε
  background {g} : Forecasts i g → d.plan.Background g

namespace Armed
variable {i : Issue} {e : EChi} {d d' : Dock (Fin (G.dim i.menu))}

theorem lambda (h : Armed i e d) : d.plan.Λ = {(i.h.lam : KC)} := by
  obtain ⟨_, l⟩ := h.license
  exact l.lambda

theorem weight (h : Armed i e d) : Clock.Weight d.plan.range (label i) := by
  obtain ⟨_, l⟩ := h.license
  exact l.weight

theorem pair [GraftTheory] [ClockTheory] (h : Armed i e d) (h' : Armed i e d')
    {p} (hp : Pair d d' p) : Armed i e (merge d d' p) where
  safe := hp.safe h.safe h'.safe
  license := by
    obtain ⟨_, a⟩ := h.license
    obtain ⟨_, b⟩ := h'.license
    have pos := lt_min a.gain b.gain
    exact ⟨_, (a.weaken le_rfl (min_le_left ..) pos).merge_with
      (b.weaken le_rfl (min_le_right ..) pos) hp⟩
  background hx := hp.background.mpr ⟨h.background hx, h'.background hx⟩

/-! ### The pure pulse dock -/

open Aurora.Weather

theorem pure [GraftTheory] [ClockTheory] [ArcTheory]
    {a : Atlas (roll i)} (ha : (roll i).Aperture) (I : Ice a d) : Armed i e d where
  safe := I.safe
  background hx := by
    refine ⟨⟨_, hx.width⟩, hx.symm, hx.negative, ?_⟩
    intro k hk w hw Λ hΛ
    rw [I.lambda] at hΛ
    rcases hΛ with rfl
    obtain ⟨η, hη, rfl⟩ := (I.has _).mp hk
    exact (I.window _ hη w hw).fits _ (hx.guest ha)
  license := by
    have le : 10000 * (roll i).d ≤ label i := by
      change 10000 * Mic.depth i ≤ _
      eprice [i.y.pos]
    have le' : (roll i).band ≤ 10000 * (roll i).d := by
      change i.y.f * Rung.band i.menu ≤ 10000 * Mic.depth i
      eprice [i.y.pos]
    have lic : Equipped i e d (10000 * (roll i).d) (roll i).band :=
      { lambda := I.lambda
        weight := (hail_weight (b := roll i) (fun _ h hc => (I.has _).mp ⟨hc, h⟩)).mono le'
        solid := fun _ hw _ _ => I.solid _ hw
        wide := fun _ hw k hk w hw' => ((I.solid _ hw).checks k hk w hw').2.2.1
        clear := by
          intro k hk w hw z _ _
          obtain ⟨η, hη, rfl⟩ := (I.has _).mp hk
          have f := I.window _ hη w hw
          exact ⟨f.taper _, by rw [w.lin_rest.map_zero]; rfl,
            by simp [f.secular], by simp [f.secular]⟩ }
    exact ⟨_, lic.weaken le le_rfl lic.gain⟩

end Armed

section
omit [Head.Flute]
variable [Place.Socket]

theorem sepG {m} {s : G.Lyre.Skin m} {k} (hk : s.plan.Has k) :
    eh k = 0 ∧ gh k ≠ 0 := by
  have h : s.Legal k := hk.2
  constructor
  · unfold eh
    simp only [h.other]
    exact eh_zero
  · have play : (gh k).play = true := h.play
    rintro eq
    rw [eq, Head.Score.play_zero] at play
    contradiction

open Aurora.Weather

theorem enc_hail (b : Book) (η) : hail b η = enc 0 0 η := by
  funext n
  obtain ⟨g|(_|e), rfl⟩ := (G.dial b.page).surjective n
  · rw [hail, enc_left, Pi.single_eq_of_ne (by simp)]
    rw [← enc_left 0 0 0 g, enc_zero]
    rfl
  · rw [hail, enc_none, Pi.single_eq_same]
  · rw [hail, enc_some, Pi.single_eq_of_ne (by simp)]
    rw [← enc_some 0 0 0 e, enc_zero]
    rfl

theorem sepPure {b : Book} {a : Atlas b} {d} (I : Ice a d) {k} (hk : d.plan.Has k) :
    eh k = 0 ∧ gh k = 0 := by
  obtain ⟨η, -, rfl⟩ := (I.has _).mp hk
  simp only [enc_hail, eh_enc, gh_enc, and_self]

end

end E.Engine.Dock
end

/-! ## Budgets in the axial setup -/

section
namespace E.Engine

open ZoomCalc G

variable [Request] [Design] [Forecast] [Zoom]

/-- The domain guarantee on optics, before use. -/
structure Lenient (i : Issue) (r : Oracle) {ι : Type} [Finite ι]
    (b : Beacon ι) : Prop where
  per : Clock.LiftsSeq b.per
  readies {Ω w ε} : Avg.Wide (2.15 * Mic.depth i) Ω →
    r.w ≤ w → 0 < ε → ε ≤ Mic.gain i →
    ∀ ⦃a g⦄, r.Ready .bare a g → b.Ready Ω w ε g

/-- A solve-depth commitment. -/
structure Credit (i : Issue) (z : Slip) (w : ℝ) (n : ℕ) : Prop where
  now : i.y.page.v 245 ≤ n
  next : z.page.v 245 ≤ n
  span : i.y.f * i.y.page.v 242 ≤ w * n
  fund : 10 ^ 9 * z.year.cap ≤ w * n
  amount : 24 ≤ n

theorem Credit.exists_count (i : Issue) (z : Slip) {w : ℝ} (hw : 0 < w) :
    ∃ n, Credit i z w n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max
    ((max (max (i.y.page.v 245) (z.page.v 245)) 24 : ℕ) : ℝ)
    (max (i.y.f * i.y.page.v 242) (10 ^ 9 * z.year.cap) / w))
  obtain ⟨a, b⟩ := max_le_iff.mp hn.le
  obtain ⟨⟨c, d⟩, e⟩ := (max_le_iff.trans (and_congr_left' max_le_iff)).mp
    (Nat.cast_le.mp a)

  rw [div_le_iff₀ hw, mul_comm _ w, max_le_iff] at b
  exact ⟨_, c, d, b.1, b.2, e⟩

open Campaign.Erase

/-- All the budget setting, including solvency. -/
structure Backing [Head.Flute] [Size] (i : Issue) (z : Slip) (e : EChi)
    (r : Rig (Fin (G.dim i.menu))) : Prop where
  equipped : Dock.Equipped i e r.dock r.cost r.gain
  sound : r.Sound
  cost : r.cost = Lookup.label i
  gain_le : r.gain ≤ Mic.gain i
  cap : Credit i z r.oracle.w r.cap
  wide_aperture : Avg.Wide (2.15 * Mic.depth i) r.oracle.Ω
  glass {W : Score.World} : Avg.Wide (2.15 * Mic.depth i) W.Ω → r.oracle.w ≤ W.w → r.Glass W

namespace Backing

variable {i : Issue} {z : Slip}

theorem aperture : Avg.Wide (2.15 * Mic.depth i) (Campaign.aperture i.y) := by
  intro x hx y hy
  have k : High (3 * Mic.pitch i) (y.2 - x.2) :=
    (mem_disc.mp hy).snd.mono (by change 3 * Depth.pitch i.y.x ≤ _; eprice [i.y.pos])
  have l : -3 * Mic.pitch i ≤ 3 * Mic.pitch i :=
    by linarith only [show 0 < Mic.pitch i from Ark.pitch_pos _]
  refine ⟨?_, ?_⟩
  · simpa using (k.price.mono l).add hx.1
  · intro e
    exact hx.2 (by simpa using e.sub k)

variable [Head.Flute] [Size] {e : EChi}

theorem take [RawTheory] [ArcTheory] [GraftTheory]
    (hi : i.Credible) {q : Oracle} (L : Campaign.Legacy i z q)
    {d} (hd : Dock.Armed i e d) {b : Beacon (Fin (G.dim i.menu))}
    (hb : Lenient i q b) (mp : 0 < Mic.gain i) :
    ∃ r, Backing i z e r ∧ r.oracle = q ∧ r.dock = d ∧ r.beacon = b := by
  obtain ⟨n, hn⟩ := Credit.exists_count i z L.valid.pos
  obtain ⟨ε, hε⟩ := hd.license
  obtain ⟨u, hu, he, hm, hq⟩ : ∃ u, 0 < u ∧ u ≤ ε ∧ u ≤ Mic.gain i ∧ u ≤ q.w :=
    ⟨_, lt_min hε.gain (lt_min mp L.valid.pos), min_le_left ..,
      min_le_of_right_le (min_le_left ..), min_le_of_right_le (min_le_right ..)⟩
  have license := hε.weaken le_rfl he hu
  have aw : Avg.Wide (2.15 * Mic.depth i) q.Ω := L.aperture.symm ▸ aperture
  refine ⟨⟨q, n, d, b, Lookup.label i, u⟩,
    ⟨license, ?_, rfl, hm, hn, aw, fun a c => hb.readies a c hu hm⟩, rfl, rfl, rfl⟩
  refine ⟨⟨L.valid, le_trans (by decide) hn.amount, hu, hq, hb.per,
      fun h => hb.readies aw le_rfl hu hm h⟩,
    hd.safe, license.all, ?_, ?_, fun h => hd.background (Lookup.forecasts L hi h)⟩

  · change 300 * Lookup.label i ≤ q.w
    rw [L.width]
    eprice [i.y.pos]
  · change q.Λ ∈ d.plan.Λ
    rw [hd.lambda, L.lambda]
    exact Set.mem_singleton _

end Backing

namespace Register

/-- Marker rate available for any launch in idle. -/
abbrev entry (i : Issue) : ℝ := i.y.f * i.y.page.v 233.47
abbrev run (i : Issue) : ℝ := i.y.f * i.y.page.v 233.469
abbrev cushion (i : Issue) : ℝ := i.y.f * i.y.page.v 233.46

abbrev desk (i : Issue) (z : Slip) (q : Oracle) :=
  cashbox i.h.lam z.year q.Ω

structure Ledger (i : Issue) (z : Slip) (q : Oracle) : Prop
    extends Campaign.Legacy i z q where
  x : z.x = i.y.f
  page : i.menu.Next z.page

variable {i : Issue} {z : Slip}

namespace Ledger
open scoped XPay
variable {q : Oracle} (L : Ledger i z q)
include L

theorem width_le : q.w ≤ z.x * c 191 := by
  rw [L.width]
  xpay i.y.pos [L.x]

theorem ok : (desk i z q).OK where
  pos := by change 0 < z.x * _; eprice [z.pos]
  lt := by change z.x * _ < z.x * _; eprice [z.pos]
  reserve := by change z.x * _ + 10000 * (z.x * _) ≤ z.x * _; xpay z.pos []
  wide _ hx _ hy := L.valid.wide _ hx (disc_anti L.width_le hy)
  lambda := by
    change Price (-(z.x * _)) (i.h.lam : KC)
    rw [← L.lambda]
    exact L.valid.lambda.mono (neg_le_neg L.width_le)
  momentum a ha := by
    change a ∈ q.Ω at ha
    rw [L.aperture] at ha
    apply ha.1.mono
    change -(z.x * _) ≤ -3 * Depth.pitch i.y.x
    xpay i.y.pos [L.x]

theorem step : run i + q.w ≤ entry i := by
  rw [L.width]
  xpay i.y.pos []

theorem room : z.year.reserve + q.w + 10^5 * q.w ≤ run i := by
  rw [L.width]
  change z.x * z.page.v 215 + _ + _ ≤ _
  xpay i.y.pos [L.x, L.page]

theorem margin : cushion i + q.base + 10^6 * q.w ≤ run i := by
  rw [L.base, L.width]
  xpay i.y.pos [L.x, L.page]

theorem base_ok : q.base + 10^6 * q.w ≤ run i := by
  rw [L.base, L.width]
  xpay i.y.pos [L.x, L.page]

theorem daily (l) : 4 * run i ≤ q.cost l := by
  rw [L.cost]
  let a := z.f * z.page.v 234.5
  have ap : 0 ≤ a := by change 0 ≤ z.f * _; eprice [z.pos]
  calc
    _ ≤ 0.9 * (a / 10^14) := by unfold a; xpay i.y.pos [L.x, L.page]
    _ ≤ 0.9 * (a * (10^32)^(Campaign.rank l).val / 10^14) := by
      gcongr
      exact le_mul_of_one_le_right ap (one_le_pow₀ (by norm_num))

theorem run_cost (l) : run i ≤ q.cost l :=
  le_trans (by linarith only [show 0 ≤ run i by eprice [i.y.pos]]) (L.daily l)

end Ledger

variable {ι : Type} {r : Rig ι}
  (L : Ledger i z r.oracle)
include L

theorem covers : r.Covers (desk i z r.oracle) :=
  ⟨L.ok, L.lambda, L.width_le, Set.Subset.rfl⟩

theorem threshold (cr : Credit i z r.oracle.w r.cap) (l) :
    r.Threshold l (desk i z r.oracle) (run i) r.oracle.w := by
  have pos := L.valid.pos
  refine ⟨Or.inr (le_min (L.run_cost _) (le_min (L.run_cost _) (L.run_cost _))),
    pos.le, L.room, ?_⟩
  have n : 0 ≤ z.year.cap := by change 0 ≤ z.f * z.page.v _; eprice [z.pos]
  change z.year.cap ≤ _
  linarith only [pos, cr.fund, n]

omit L [Zoom] in
theorem royal (y : Year) : Fee.royal.amount y ≤ y.cap := by
  change 100 * (y.f * y.menu.v 234.5 * (10^32)^31 * 10^15) ≤ y.f * y.menu.v 241
  eprice [y.pos]

end Register
end E.Engine
end

/-!
# Solver certificates
-/

section
namespace E.Engine

open ZoomCalc Place Aurora G Lookup
variable [Request] [Design] [Forecast] [Size]

namespace Office

variable [Zoom]

/-- Real and ready for use in idle stage solves. -/
structure Asset [Socket] {b : Book} (o : Office b) (τ : Season) (y : Seed b) : Prop where
  wave : (o.idle τ).Wave y
  price : Price (b.f * b.page.v 233.47) y
  moving : b.Moving y
  real (a θ x j k) : star (y a (θ, x) j k) = y a (θ, x) j k
  clear : o.Clear y

/-- Regularity certificate on optical components without clocks. -/
structure Outlook (i : Issue) (o : Office (roll i)) (s : Show o.toJar)
    (τ : Season) (j : Air → OH) : Prop where
  lifts : LiftsOn (Function.uncurry j) (Set.univ ×ˢ o.oracle.Ω)
  hol (a) (z) : z ∈ o.oracle.Ω → Hol (Function.uncurry j) (disc o.oracle.w (a, z))
  axial : s.program.stage = .idle → τ = .warm →
    ∀ z ∈ o.oracle.Ω, i.ann.level z.1 ∈ Wx.field i.y →
       ∀ t u u' v, j ![t, u, v] z = j ![t, u', v] z
  probe {s' a u p} : s' ∈ o.scopes s τ → Wx.Probe i.ann s' a u → Arc p →
    (∀ t ∈ delta, i.Scan (u t) (p t)) →
      Arc (fun t => j (a t) (i.ann.pocketChart (u t), p t))

variable [Socket]

/-- Width guarantees. -/
structure Temperate (i : Issue) (o : Office (roll i)) : Prop where
  outlook {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid →
    ∀ ⦃t j⦄, (o.house s τ).Nice (o.rig.furnace t) (fun a => inert (j a)) →
      Outlook i o s τ j

  idle_valid : (Age.idle.showing o.toJar).Valid
  idle_lit {τ : Season} : τ.Valid → ∀ t l, (o.idle τ).Lit (o.rig.furnace t) l
  soft_idle (τ) : τ.Valid → ∀ ⦃g⦄,
    (o.idle τ).Met g ↔
      UniformZ (Campaign.width i.y) (Function.uncurry g) ∧ Wx.Test i.ann (o.climate τ) g
  widens {τ τ' : Season} : τ.Valid → τ'.Valid → τ.Widens τ' →
    (o.idle τ).space ≤ (o.idle τ').space

/-- Some width, marker and solvency guarantees. -/
structure Vault (i : Issue) (o : Office (roll i)) : Prop extends Temperate i o where
  enters_iff {τ : Season} : τ.Valid → ∀ ⦃g⦄,
    o.Enters τ g ↔ (o.idle τ).Accepts (o.rig.furnace .full) .full g

  stamp_zero {τ : Season} : τ.Valid → o.Stamp τ 0
  stamp_add {τ : Season} : τ.Valid → ∀ ⦃x y⦄, o.Stamp τ x → o.Stamp τ y → o.Stamp τ (x + y)
  stamp_smul {τ : Season} : τ.Valid → ∀ ⦃x⦄, o.Stamp τ x → ∀ c : KC, o.Stamp τ (c • x)
  stamp_mono {τ τ' : Season} : τ.Valid → τ'.Valid → τ.Widens τ' →
    ∀ ⦃x⦄, o.Stamp τ x → o.Stamp τ' x
  strip {τ : Season} : τ.Valid → ∀ ⦃x⦄, o.Stamp τ x →
    ∀ ⦃a θ X⦄, x a (θ, X) ≠ 0 → X ∈ i.area
  invariant {y} : o.Identity y → ∀ u (t : K) a θ x,
    y a (θ + Pi.single (G.dial i.menu (.inl u)) t, x) = y a (θ, x)

  mark_baton : o.Mark .warm o.baton
  mark_zero {τ : Season} : τ.Valid → o.Mark τ 0
  mark_add {τ : Season} : τ.Valid → ∀ ⦃x y⦄, o.Mark τ x → o.Mark τ y → o.Mark τ (x + y)
  mark_neg {τ : Season} : τ.Valid → ∀ ⦃x⦄, o.Mark τ x → o.Mark τ (-x)
  mark_mono {τ τ' : Season} : τ.Valid → τ'.Valid → τ.Widens τ' →
    ∀ ⦃x⦄, o.Mark τ x → o.Mark τ' x

  identity {τ : Season} : τ.Valid → ∀ ⦃y⦄, o.Identity y → o.Asset τ y
  asset {τ : Season} : τ.Valid → ∀ ⦃y x⦄,
    o.Identity y → o.Mark τ x → o.Asset τ (o.total y x)
  paid {τ : Season} : τ.Valid → ∀ ⦃g y⦄, o.Enters τ g → o.Asset τ y →
    (o.idle τ).Paid (o.rig.furnace .full) .full (g, y)

end Office

/-! ## Algebra of clears -/

section Clear
open Axis

variable [Zoom]

omit [Request] [Design] [Forecast] [Size] in
theorem windowClear_add {w : Window} {z f g} (h : w.Clear z f) (h' : w.Clear z g) :
    w.Clear z (f + g) where
  taper := h.taper
  rest := by rw [w.lin_rest.map_add, Pi.add_apply, h.rest, h'.rest, add_zero]
  socket hw hr := by
    rw [w.lin_label.map_add, Pi.add_apply, h.socket hw hr, h'.socket hw hr, add_zero]
  along hw r hr := by
    rw [w.lin_label.map_add]
    exact ⟨(h.along hw _ hr).1,
      (add_zero (0 : SW.Lane KC)) ▸ ((h.along hw _ hr).2.add (h'.along hw _ hr).2)⟩

omit [Request] [Design] [Forecast] [Size] in
theorem windowClear_smul {w : Window} {z f} (h : w.Clear z f) (c : KC) :
    w.Clear z (c • f) where
  taper := h.taper
  rest := by rw [w.lin_rest.map_smul, Pi.smul_apply, h.rest, smul_zero]
  socket hw hr := by rw [w.lin_label.map_smul, Pi.smul_apply, h.socket hw hr, smul_zero]
  along hw r hr := by
    have d := (h.along hw _ hr).2.linear
      (c • (LinearMap.id : (SW.Lane KC) →ₗ[K] SW.Lane KC))
    rw [map_zero] at d
    rw [w.lin_label.map_smul]
    exact ⟨(h.along hw _ hr).1, d⟩

namespace Office.Clear

variable {b : Book} {o : Office b} {x y : Seed b}

theorem add (hx : o.Clear x) (hy : o.Clear y) : o.Clear (x + y) := by
  intro a k hk w hw z hz hd
  rw [Pi.add_apply, Clock.mode_add]
  exact windowClear_add (hx _ _ hk _ hw _ hz hd) (hy _ _ hk _ hw _ hz hd)

theorem smul (hx : o.Clear x) (c : KC) : o.Clear (c • x) := by
  intro a k hk w hw z hz hd
  rw [Pi.smul_apply, Clock.mode_smul]
  exact windowClear_smul (hx _ _ hk _ hw _ hz hd) _

theorem neg (hx : o.Clear x) : o.Clear (-x) := by
  simpa only [neg_one_smul] using hx.smul (-1)

theorem sub (hx : o.Clear x) (hy : o.Clear y) : o.Clear (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

end Office.Clear
end Clear

/-! ## Equipped solving -/

namespace Office

open G.Lyre

variable [Zoom] [Socket] [Head.Flute] [Geo.Camera] [Bank]

/-- Agenda agreements and physics warranties. -/
structure WellRigged (i : Issue) (z : Slip) (o : Office (roll i)) :
    Prop extends Backing i z o.eChi o.rig, Wireless i o.oracle o.rig.beacon.χ o.ether where
  usage : i.Usage (some o.eChi)
  festival : Wx.Festival i.y i.concert i.reel
  climate (τ) : o.climate τ = τ.scopes i
  good (s τ) : o.good s τ = (s.wharf i τ).Good
  baton : o.baton = i.baton o.eChi
  wharf (s : Show o.toJar) : s.Sound → 0.9 * (roll i).band ≤ s.x →
    ∀ τ : Season, τ.Valid → (s.wharf i τ).Valid
  valid_wharf {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid → (s.wharf i τ).Valid

  armor : (i.alter o.eChi).Armor i.ann
  coupled : o.rig.dock.Coupled (i.alter o.eChi).dock o.ehDock o.pureDock
  beacon_clear : o.rig.beacon.Clear o.oracle.Ω o.ether
  held {k} : o.plan.Has k → o.rig.dock.buzz .wall k ≠ 0 →
    eh k = 0 ∧ gh k ≠ 0 ∧ chi k = 0 ∧ (gh k).hard ≠ 0
  wall {k} : o.plan.Has k → ∀ w ∈ o.plan.windows k, ∀ z ∈ w.S,
    o.rig.dock.buzz .wall k ≠ 0 → w.secular = true ∧
      ∀ y, w.Y (y - o.rig.dock.buzz .wall k y) z = w.rest y z

/-- Full warrants including admission. -/
structure Insured (i : Issue) (z : Slip) (o : Office (roll i)) :
    Prop extends WellRigged i z o, Vault i o where
  clear_seed {s : Show o.toJar} {f} : s.Valid → s.Contract f → o.Clear (o.seed f)
  stamp {τ : Season} : τ.Valid → let g := (Age.idle.showing o.toJar).wharf i τ
    ∀ ⦃y⦄, (∀ j k, g.Good (fun z => y z.1 z.2 j k)) →
      g.yard.Quiet (fun z => y z.2.1 (z.1, z.2.2)) → o.Stamp τ y

end Office

variable [Socket] [Head.Flute] [Geo.Camera] [Bank]

/-- Each honored office is insured. -/
class Chest [Charter] : Prop where
  insured [Zoom] {i z o} : Office.Honest i z o → Office.Insured i z o

namespace Office.Honest

export Chest (insured)

end Office.Honest

namespace Office

variable [Zoom] {i : Issue} {z : Slip} {o : Office (roll i)}

theorem WellRigged.clear_zero (w : WellRigged i z o) : o.Clear 0 := by
  intro _ k hk v hv z hz hd
  rw [Pi.zero_apply, Clock.mode_zero]
  exact w.equipped.clear _ hk _ hv _ hz hd

theorem WellRigged.cold (w : WellRigged i z o) (s : Show o.toJar) (τ : Season) :
    (s.wharf i τ).cold = o.scopes s τ := by
  rw [scopes, w.climate]; rfl

omit [Head.Flute] [Geo.Camera] [Bank] in
theorem Vault.asset_base (v : Vault i o) {τ : Season} (ht : τ.Valid)
    {y} (hy : o.Identity y) : o.Asset τ (o.base y) := by
  simpa only [total, add_zero] using v.asset ht hy (v.mark_zero ht)

end Office

/-! ## Equipping the transition sector -/

omit [Geo.Camera] [Bank]

namespace Dock

open G.Lyre

omit [Socket] in
theorem Armed.transition [Zoom] [GraftTheory] [ClockTheory] [ArcTheory]
    {i : Issue} (hi : i.Credible) (j : Aurora.Jar (roll i))
    (ha : (i.alter j.eChi).Armor i.ann) :
    Armed i j.eChi (i.alter j.eChi).dock where
  safe := ha.safe
  background hf := ha.weather (hf.weather _)
  license := by
    let s := i.alter j.eChi
    have lic : Equipped i j.eChi s.dock s.cost s.fee :=
      { lambda := rfl
        weight := ha.issued.entropy
        wide := by
          intro U hu _ k hk w hw
          change w = s.window k at hw
          subst w
          exact (ha.issued.responds _ hk).wide (wide hu).1
        solid := fun hu _ _ => ha.issued.solid (wide hu)
        clear := by
          intro k hk w hw
          change w = s.window k at hw
          subst w
          exact fun _ hz hd => ha.issued.clear_here hk hz (idle_zero hi hd k) }
    have le : s.cost ≤ label i := by
      change i.y.f * (db i.menu * c 11.9) ≤ _
      eprice [i.y.pos]
    exact ⟨_, lic.weaken le le_rfl lic.gain⟩

omit [Head.Flute]
variable [Zoom] {m : Menu}

def Silent (d : Dock (Fin (G.dim m))) : Prop :=
  ∀ k, d.plan.Has k → d.buzz .wall k = 0

theorem Coupled.wall {s : Skin m} {d e c : Dock (Fin (G.dim m))}
    (h : d.Coupled s.dock e c) (hs : s.Issued) (he : e.Silent) (hc : c.Silent)
    {k} (hk : d.plan.Has k) (hb : d.buzz .wall k ≠ 0) :
    (eh k = 0 ∧ gh k ≠ 0 ∧ chi k = 0 ∧ (gh k).hard ≠ 0) ∧
    ∀ w ∈ d.plan.windows k, ∀ z ∈ w.S,
    w.secular = true ∧ ∀ y, w.Y (y - d.buzz .wall k y) z = w.rest y z := by
  have hz : eh k = 0 := by
    by_contra hh
    exact hb (((h.runsE hh).buzz _).trans (he _ ((h.runsE hh).has.mp hk)))
  have hn : gh k ≠ 0 := fun hh =>
    hb (((h.runsPure hz hh).buzz _).trans (hc _ ((h.runsPure hz hh).has.mp hk)))
  have r := h.runsG hz hn
  have bu : d.buzz .wall k = s.kit.buzz k := r.buzz _
  have hp : Kit.pure (gh k) (chi k) = true := by
    by_contra hh
    exact hb (bu.trans (funext fun y => s.kit.buzz_zero k (Bool.eq_false_iff.mpr hh) y))
  have pure_ok := hp
  simp only [Kit.pure, Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨⟨hz, hn, hp.2, ?_⟩, ?_⟩
  · intro eq
    have h := Head.Hard.play_of_sec (Head.Score.sec_iff.mp hp.1.1).2
    rw [eq, Pi.zero_apply, Head.Hard.play_zero] at h
    contradiction
  · rw [r.windows, bu]
    intro w hw
    change w = s.window k at hw
    subst w
    exact fun _ hz' => ⟨hp.1.1, fun y => hs.rest_buzz (r.has.mp hk) pure_ok y _ hz'⟩

end Dock

/-! ## Sky displacements and deck periods -/

omit [Size] [Socket] [Head.Flute]

theorem Dance.returns [Zoom] {b : Book} (hb : b.Ready) {a a' φ}
    (h : Dance b a a' φ) :
    ∃ t z, φ = .az t z ∧
      IntK ((t + a' 0 - a 0) / (2 * K.pi)) ∧
      IntK (b.mz * (z + a' 1 - a 1) / (2 * K.pi)) := by
  cases h with
  | rest _ e =>
    refine ⟨_, _, e, ?_, ?_⟩
    · rw [Pi.sub_apply, sub_add_cancel, sub_self, zero_div]
      exact .zero
    · rw [Pi.sub_apply, sub_add_cancel, sub_self, mul_zero, zero_div]
      exact .zero
  | beat h e =>
    refine ⟨0, 0, e.trans Rotate.Iso.az_zero.symm, ?_, ?_⟩
    · have ht := hb.time_int.mul h.round.fast
      rw [Pi.sub_apply, ← mul_div_assoc, inv_mul_cancel_left₀ hb.time_pos.ne'] at ht
      rw [zero_add, ← neg_sub, neg_div]
      exact ht.neg
    · rw [zero_add, ← neg_sub, mul_neg, neg_div]
      exact h.spin.neg

end E.Engine
end

/-! ## Guides and agendas -/

namespace E.Engine

open ZoomCalc Place Aurora
variable [Request] [Design] [Forecast] [Zoom] {i : G.Issue} {z : Slip}

theorem Office.Hot.venue [Size] [Socket] [ArcTheory]
    {o : Office (Book.openSet i.y i.h)} (ht : o.Hot) (L : Campaign.Legacy i z o.oracle)
    {s : Show o.toJar} {τ : Season} (hs : s.Valid) (hτ : τ.Valid) (t l) :
    (o.house s τ).Accepts (o.rig.furnace t) l o.oracle.venue :=
  ⟨fun j k => (ht.room hs hτ (l := l)).heard.signal (L.venue _ j k), Lookup.ready_venue L _⟩

variable [Touch.Battery] {r : Oracle}

theorem Prerequisites.ledger (h : Prerequisites i z r) :
    Register.Ledger i z r :=
  ⟨h.legacy, h.x, h.page⟩

namespace Guide

open Elastic Elastic.Symbol G.Head
variable [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
  {j : Jar (.openSet i.y i.h)} (H : Guide i z r j)
include H

theorem dawn : Weather.Dawn j.a := by
  obtain ⟨_, -, c⟩ := H.sprite
  obtain ⟨_, -, -, arr⟩ := c.furnishes
  refine ⟨rfl, H.ready.regular, H.ready.lam, c.toFieldOK, ?_⟩
  exact fun y hy => ⟨arr.at_eye y hy, arr.lit y hy,
    arr.port.comp (.pair (.const y) .id) (fun _ h => ⟨hy, h⟩)⟩

theorem geometry [ShowtimeTheory] : j.Geometry := by
  obtain ⟨s, -, hs⟩ := H.sprite
  have : ∃ s' : Sprite (Book.openSet i.y i.h) j.g,
      j.a.Record s' (testPack (program i)) Touch.Battery.tests := by
    rw [H.roll]
    exact ⟨s, hs.toRecord⟩
  obtain ⟨_, h⟩ := this
  exact ShowtimeTheory.geometry h

theorem usage [ShowtimeTheory] : i.Usage (some j.eChi) :=
  Lookup.usage H.credible H.geometry H.dawn.field H.ready.lam

variable [Geo.Camera] [Pen.Press] [G.Heads]

theorem huge_limit : KHuge j.g.limit := by
  rw [H.roll]
  have h := H.credible.receipt.well.register
  exact (khuge_iff h.limit_pos.le).mpr h.growing

theorem wharf [ShowtimeTheory] [G.Calendar]
    (s : Show j) (hs : s.Sound) (hx : 0.9 * (Book.openSet i.y i.h).band ≤ s.x)
    (τ : Season) (ht : τ.Valid) : (s.wharf i τ).Valid :=
  hs.wharf_valid H.credible H.roll H.huge_limit H.credible.reel H.usage hx ht

end Guide
end E.Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
