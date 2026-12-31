module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Torch
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Sundial
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintGain
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics
import OAI.NumberTheory.Langlands.BlochKato.Radar.Clamp
import Mathlib.Tactic.LinearCombination

/-!
# Ray beacons

Paint a score on an ordinary arc, and read at an exceptional phase.
For a single meeting ('echo'), all the pull comes from one ordinary Sun.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

open _root_.MeasureTheory _root_.Filter

variable {s : Scale} {X Y : Score2 F.Generic}

def beacon (d : B.D) (Y : Score2 F.Generic) := F.free.paint (D.phys d) Y

/-- Beacon profile (positive and relative support compact). -/
def Windowed (d : B.D) : Prop := 0 ≤ d ∧ (B.age d).Compact

/-- Echo at an exceptional ray. The beacon reaches through one ordinary
sunspot (score Y, calibrated depth v, multiplier c). -/
structure Echo (d : B.D) (Y) (p) (r) (z) (g : Gauge F) (c v : ℝ) : Prop where
  reads : g.Reads
  nonneg : 0 ≤ c
  depth : 0 ≤ v
  span : B.foot z r (D.phys d) = D.u⁻¹ * (c*v)
  pull (x) : D.radar.pull p r z x (D.beacon d Y) =
    c * g.scope.J (.ind x) (sunspot g.scope Y (D.u⁻¹*v))

variable {d : B.D}

theorem Windowed.phys (hd : Windowed d) : Windowed (D.phys d) :=
  ⟨D.phys_nn hd.1, by rw [D.phys_eq, map_smul]; exact hd.2.smul _⟩

variable {D} [F.Sound] [VentAPI] {p : Nat.Primes} {r t : ℝ}
  (h : D.Valid) (w : FarRay B s p r t)

theorem Torch.filled (hy : D.Torch s Y) (hd : 0 ≤ d) :
    D.Filled ((s 60) • d) (D.beacon d Y) where
  nonneg := smul_nonneg (s.nn _) hd
  lo := by
    simpa [beacon] using F.free.paint_lower (D.phys_nn hd) hy.bdd hy.range.1
  hi := by
    rw [← D.tw_free, tw, map_smul]
    exact F.free.paint_upper (D.phys_nn hd) hy.bdd hy.range.2

include h

theorem Valid.tame (hy : D.Torch s Y) (hd : Windowed d) : (D.beacon d Y).Tame where
  adm := h.affine.free.paint h.affine (D.phys_nn hd.1) hy.finite hy.reg
  box := ⟨_, (hd.phys D).1, (hd.phys D).2, F.free.near_paint (D.phys_nn hd.1) hy.bdd⟩

include w

theorem Valid.beacon_norm [SecondCountableTopology G] (hy : D.Torch s Y) (hd : Windowed d) :
    ∀ᵐ z ∂legMeasure G p,
      dist (D.radar.moor p r z (D.beacon d Y)) 0 ≤ B.foot z r (D.phys d) * dist Y 0 :=
  h.toAnchorLaws.moor_norm_paint (D.phys_nn hd.1) hy.bdd hy.act h.toCore (hd.phys D).2
    (h.tame hy hd) w.good w.rpos hy.nn

variable {z : PhasePair G p} {g : Gauge F} {c v : ℝ}

theorem Valid.echo_eq (hx : D.Torch s X) (e : D.Echo d Y p r z g c v) :
    D.shadow s p r (D.beacon d Y) X z =
      D.dusk s p r X z + D.u*(D.radar.ray p r z).J X (D.radar.moor p r z (D.beacon d Y)) -
      D.u*c*g.scope.J X (sunspot g.scope Y (D.u⁻¹*v)) := by
  rw [Samples.J hx.samples (h.ray_valid w.good w.rpos z), Samples.J hx.samples e.reads.valid]
  simp only [shadow, dusk, wick, Radar.depth, Radar.shade, e.pull, mul_sub, mul_add,
    FinLaw.expect_const_mul, FinLaw.expect_sub, FinLaw.expect_add]
  ring

private theorem echo_dist (hy : D.Torch s Y) (e : D.Echo d Y p r z g c v)
    (hn : dist (D.radar.moor p r z (D.beacon d Y)) 0 ≤ B.foot z r (D.phys d) * dist Y 0)
    (hs : 0 ≤ D.shadow s p r (D.beacon d Y) Y z) :
    (D.u * dist (sunspot (D.radar.ray p r z) Y (D.u⁻¹*(c*v)))
        (D.radar.moor p r z (D.beacon d Y)))^2 ≤ 2*(c*v)*D.dusk s p r Y z := by
  have sf := (h.ray_valid w.good w.rpos z).sf
  have up := D.pos
  have cp := e.nonneg
  have lam := mul_nonneg cp e.depth
  have vp := mul_nonneg D.upos.le e.depth
  have lp := mul_nonneg D.upos.le lam
  have j := e.reads.valid.sf.J_sunspot_ge Y Y vp
  rw [pairing_self] at j
  rw [e.span] at hn
  set q := D.radar.moor p r z _
  have a : c*v*dist Y 0^2 ≤ D.dusk s p r Y z + D.u*(D.radar.ray p r z).J Y q := by
    apply le_trans _ (sub_nonneg.mp ((h.echo_eq w hy e) ▸ hs))
    apply le_trans _ (mul_le_mul_of_nonneg_left j (mul_nonneg up.le cp))
    apply le_of_eq; field_simp

  have j2 := sf.J_pairing (dilate (D.u⁻¹*(c*v)) Y) q
  rw [sf.J_dilate _ _ lp] at j2
  change _ ≤ pairing (sunspot ..) q at j2
  rw [pairing, sf.sunspot_norm Y lp] at j2
  have e1 : D.u^2 * (D.u⁻¹*(c*v)*dist Y 0)^2 = (c*v*dist Y 0)^2 := by field_simp
  have e2 : D.u^2 * (D.u⁻¹*(c*v)) = D.u*(c*v) := by field_simp
  linear_combination 2*(c*v) * a + 2*D.u^2 * j2 +
    D.u^2 * pow_le_pow_left₀ dist_nonneg hn 2 + 2 * e1 -
    2 * (D.radar.ray p r z).J Y q * e2

omit h w [VentAPI] in
private theorem tilt {e k d a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : s.Cap 60 k) (he : e ≤ k*d) (hd : d^2 ≤ 2*a*b) :
    2*e ≤ a*s (-300) + s 500*b := by
  have pp := mul_nonneg ha (s.nn (-300))
  have qq := mul_nonneg (s.nn 500) hb
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans
  apply le_of_sq_le_sq _ (add_nonneg pp qq)
  have g : 2 * k^2 ≤ s (-300)*s 500 := by rw [s.mul]; exact (s.two.mul hk.sq).atMost _
  linear_combination 4*a*b*g + 4*k^2*hd + sq_nonneg (a*s (-300)-s 500*b)

private theorem echo_tilt (hx : D.Torch s X) (hy : D.Torch s Y)
    (e : D.Echo d Y p r z g c v)
    (hn : dist (D.radar.moor p r z (D.beacon d Y)) 0 ≤ B.foot z r (D.phys d) * dist Y 0)
    (hs : 0 ≤ D.shadow s p r (D.beacon d Y) Y z) :
    |D.tintSq (D.radar.ray p r z) X Y (c*v) - c*D.tintSq g.scope X Y v -
        2*(D.dusk s p r X z - D.shadow s p r (D.beacon d Y) X z)| ≤
      c*v*s (-300) + s 500 * D.dusk s p r Y z := by
  have jd := echo_dist h w hy e hn hs
  let spot := sunspot (D.radar.ray p r z) Y (D.u⁻¹*(c*v))
  let q := D.radar.moor p r z (D.beacon d Y)

  have lip := mul_le_mul_of_nonneg_left
    ((h.ray_valid w.good w.rpos z).sf.abs_J_right X spot q) D.pos.le
  rw [mul_left_comm _ (dist X 0)] at lip
  apply le_trans _ (tilt (mul_nonneg e.nonneg e.depth) (h.dusk_nn w hy z) hx.norm lip jd)
  rw [tintSq_eq, tintSq_eq, h.echo_eq w hx e]
  have factor (x : ℝ) : 2*(D.u*|x|) = |-(2*D.u*x)| := by
    rw [abs_neg, abs_mul, abs_of_pos (mul_pos (by norm_num) D.pos), mul_assoc]
  rw [factor]; apply le_of_eq; congr 1; dsimp only [spot, q]; ring

/-- Echo transfer: ray tint is close to ordinary tint. Forward direction
pays for both dusks, but doesn't need beacon shadow budget. Converse gives
haze bound using beacon shadow. -/
theorem Valid.echo [SecondCountableTopology G] (hx : D.Torch s X) (hy : D.Torch s Y)
    (hd : Windowed d) :
    ∀ᵐ z ∂legMeasure G p, ∀ {g c v}, D.Echo d Y p r z g c v →
      D.tintSq (D.radar.ray p r z) X Y (c*v) ≤
        c*D.tintSq g.scope X Y v + 2*D.dusk s p r X z +
        (c*v*s (-300) + s 500 * D.dusk s p r Y z) ∧
      D.haze (D.radar.ray p r z) X Y (c*v) ≤
        c*D.haze g.scope X Y v + 2*D.shadow s p r (D.beacon d Y) X z +
        (c*v*s (-300) + s 500 * D.dusk s p r Y z) := by
  have hm := h.tame hy hd
  have lo := (hy.filled hd.1).lo
  filter_upwards [h.beacon_norm w hy hd, h.shadow_nn w hx hm lo, h.shadow_nn w hy hm lo]
    with z hn sx sy g c v e
  have u := abs_le.mp (echo_tilt h w hx hy e hn sy)
  constructor
  · linear_combination u.2 + 2*sx
  · unfold haze
    linear_combination u.1 + 2*h.dusk_nn w hx z

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Ray echoes

Readings reached from one ordinary arc.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

open Analysis.Langlands

variable (D : Deck F)

open _root_.MeasureTheory _root_.Filter

variable {s : Scale} {p : Nat.Primes} {r t : ℝ}

/-- Vertical pulse profile on a single prime axis. -/
def pulseD (B : Surface G) (p : Nat.Primes) (v : ℝ) : B.D :=
  B.axis true (B.prime p (Mask.const v))

theorem pulse_deg (v : ℝ) : B.D.deg (pulseD B p v) = wp true (logPrime p * v) 0 := by
  simp [pulseD, B.mass_prime]

theorem pulse_window {v : ℝ} (hv : 0 ≤ v) : Windowed (pulseD B p v) :=
  ⟨(B.axis true).nonneg ((B.prime p).nonneg (Mask.const.nonneg hv)),
   by simp [pulseD, Age.Compact.zero]⟩

variable {D} [F.Sound] [VentAPI] {Y : Score2 F.Generic}

private theorem read_beacon (hy : D.Torch s Y) {d} (hd : 0 ≤ d) {g : Gauge F} (hg : g.Reads)
    {v} (ev : g.val d = v) (x) :
    g.J x (D.beacon d Y) =
      g.scope.J (.ind x) (sunspot g.scope Y (D.u⁻¹*v)) := by
  have gp : g.scope.pt (D.beacon d Y) = g.scope.sun (Y.scale (g.val (D.phys d))) :=
    F.pf.global_paint hg (D.phys_nn hd) hy.bdd hy.act
  rw [Gauge.J, gp, phys_eq, hg.smul, ev, sunspot, Score2.dilate_eq]

private theorem read_zero (hy : D.Torch s Y) {d} (hd : 0 ≤ d) {g : Gauge F} (hg : g.Reads)
    (ev : g.val d = 0) (x) : g.J x (D.beacon d Y) = 0 := by
  rw [read_beacon hy hd hg ev, sunspot, mul_zero, zero_dilate, hg.valid.sf.sun_zero, hg.valid.sf.J_zero_right]

variable [SecondCountableTopology G] (h : D.Valid) (w : FarRay B s p r t)
include h w

theorem Valid.vertical (hy : D.Torch s Y) {v} (hv : 0 ≤ v) :
    ∀ᵐ z ∂legMeasure G p, D.Echo (pulseD B p v) Y p r z (D.radar.axis true p z.2) r v := by
  let d := pulseD B p v
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.axis_val false w.good d),
    Measure.quasiMeasurePreserving_snd.ae (h.axis_val true w.good d),
    ae_all_iff.mpr (fun n => (quasiMeasurePreserving_phaseLeg p (B.phi p) n).ae (h.rel_val d))]
    with z a b c
  have hh := (h.axis_laws false w.good).reads z.1
  have hvv := (h.axis_laws true w.good).reads z.2
  refine ⟨hvv, w.rpos.le, hv, ?_, ?_⟩
  · rw [phys_eq, B.foot_smul, pulseD, B.foot_vertical]; simp
  intro x
  simp [d, pulseD] at a b c
  have hd := (pulse_window (B:=B) (p:=p) hv).1
  rw [Radar.pull, Surface.rayPull, read_zero hy hd hh a, read_beacon hy hd hvv b]
  simp [fun n => read_zero hy hd (h.rel_laws.reads _) (c n) x]

theorem Valid.relative (hy : D.Torch s Y) {a b : ℝ} (short : b-a < logPrime p)
    {f : Age G} (hf : 0 ≤ f) (hw : f.InPitch (Set.Icc a b)) (n : ℤ) :
    ∀ᵐ z ∂legMeasure G p,
      let y := phaseLeg (B.phi p) n z
      y.1.toAdd ∈ Set.Icc a b →
        D.Echo (B.rel f) Y p r z (D.radar.rel y) (Surface.rayFactor r y) (f y) := by
  let d := B.rel f
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h.axis_val false w.good d),
    Measure.quasiMeasurePreserving_snd.ae (h.axis_val true w.good d),
    ae_all_iff.mpr (fun n => (quasiMeasurePreserving_phaseLeg p (B.phi p) n).ae (h.rel_val d))]
    with z u v c
  intro y hz
  have hg := h.rel_laws.reads y
  refine ⟨hg, Surface.rayFactor_nonneg w.rpos.le _, hf y, ?_, ?_⟩
  · rw [phys_eq, B.foot_smul, B.foot_rel_leg z r short hw hz]
  intro x
  simp [d] at u v c
  have hd := B.rel_nonneg.mpr hf
  rw [Radar.pull, Surface.rayPull,
      read_zero hy hd ((h.axis_laws false w.good).reads _) u,
      read_zero hy hd ((h.axis_laws true w.good).reads _) v,
      mul_zero, zero_add, zero_add, finsum_eq_single _ n, read_beacon hy hd hg (c n)]
  intro m ne
  have val := (c m).trans (hw _ (fun hm => ne (phaseLeg_unique p _ z short hm hz)))
  rw [read_zero hy hd (h.rel_laws.reads _) val, mul_zero]

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
