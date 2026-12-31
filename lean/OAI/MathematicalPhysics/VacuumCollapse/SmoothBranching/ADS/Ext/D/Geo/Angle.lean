module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Knot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.PairReader
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Short chords: the probes

Here we complete the `Pair` checks. First readings along walks
and lanterns (`Glass` criterion), then velocity measurements
for pairs of short chords. Verifying `Reader` gives the criteria
even for the mixed cases against other kinds of pen; the
velocity verification will use a phrase (`Stamp`) which talks
only about direction measurements locally.

# Signatures and positions on short sectors

Single-sector readings for ADS dann. We work through a pocket lift.
We know the wing pose, even a number of its finer details (such as
the variation of the calibrated chirp coordinates). A `Walk` is
a particular sector test resulting from the anisotropic probe widths.
We prove what we can read along it, even if the sector placement is
being changed arbitrarily by time and longitude translations.

We get one-wing palette and geometry readings, **excluding** yaw
measurements (these come later).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith

section

open ZoomCalc T.Glide DSL Silo Silo.Tabs Wing
open scoped Matrix

variable [Zoom]

namespace Knot

/-! ## Signature law -/

def span (c : Coil) : K := 1000 * c.ℓ

/-- Second coordinate at the slope corresponding to the affine parameter. -/
def chirp (c : Coil) (a : Coord K) : K :=
  c.wing.warp.g (c.wing.warp.bend a)

variable {c : Coil} {y : K} {a : Coord K}

theorem Sector.span_price (h : Sector c y) : ExactPrice c.fee (span c) := by
  have k : ExactPrice 0 (1000 : K) := ⟨.ofNat _, low_small (by norm_num)⟩
  simpa only [zero_add, span] using k.mul h.valid.length

theorem Sector.span_pos (h : Sector c y) : 0 < span c := mul_pos (by norm_num) h.valid.ℓ_pos

private theorem pair_q (c : Coil) (A : M2) :
    Wing.pair A (c.scale ^ 2 • calibrateQ c.ℓ) =
      (span c)⁻¹ * (c.scale ^ 2 * A.trace) := by
  simp [Wing.pair, calibrateQ, Matrix.trace_fin_two, Fin.sum_univ_two, span]
  ring

namespace Site
variable (h : Site c y a)
include h

theorem chirp_eq :
    chirp c a = (span c)⁻¹ * ((c.chord y).w a).trace := by
  rw [chirp, ← (h.tuned.signature h.wave).wq, h.tuned.q, pair_q, h.place.w,
    Matrix.trace_smul, smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero _ h.tuned.thread.scale.pos.ne')]

theorem slope_eq :
    c.wing.warp.slope a = (span c)⁻¹ * (c.chord y).τ a := by
  rw [h.place.slope, div_eq_inv_mul, span]

theorem ht_eq : ((c.chord y).screen c.toPattern a)⁻¹.trace = 2 * (c.chord y).ht a := by
  rw [h.safe.ht h.window, Matrix.trace_fin_two]
  ring

theorem rate : ExactPrice 0 ((c.chord y).dτ a) :=
  near_one (h.safe.dτ_bound h.window)

theorem ht : ExactPrice 0 ((c.chord y).ht a) :=
  near_one (h.safe.ht_bound h.window)

variable [ArcTheory]

/-- The slope derivative too has exact normalization on the window. -/
theorem dif_slope : difZ c.wing.warp.slope a (0, 1) =
    (span c)⁻¹ * (c.chord y).dτ a := by
  have ht : HolAt (c.chord y).τ a := ⟨_, h.τ.hol.mono (window_disc h.window)⟩
  rw [← h.safe.dτ h.window]
  refine (difZ_congr ?_ _).trans (ht.difZ_const_smul (span c)⁻¹ (0, 1))
  exact (eventually_wavy h.wavy).mono fun _ hb => slope_eq ⟨h.toSector, hb⟩

theorem dif_chirp : difZ (chirp c) a (0, 1) = (span c)⁻¹ * (c.chord y).ht a := by
  let L := (span c)⁻¹ • Matrix.traceLinearMap (Fin 2) K K
  have hw : HolAt (c.chord y).w a := ⟨_, h.w.hol.mono (window_disc h.window)⟩
  have hd := hw.difZ_linear L (0, 1)
  rw [difZ_congr _ _, hd, h.safe.dif_w h.window]
  · simp only [L, LinearMap.smul_apply, Matrix.traceLinearMap_apply, smul_eq_mul]
    rw [Matrix.trace_smul, h.ht_eq, smul_eq_mul]
    ring
  · exact (eventually_wavy h.wavy).mono fun _ hb => chirp_eq ⟨h.toSector, hb⟩

variable {b w : ℝ} {chart : Chart K}

theorem stretch (k : c.wing.warp.Rich b w chart) :
    c.wing.warp.stretch (c.wing.warp.bend a) = span c * ((c.chord y).dτ a)⁻¹ := by
  rw [← inv_inv (c.wing.warp.stretch _), ← k.slope_dif, h.dif_slope, mul_inv, inv_inv]

theorem gSlope (k : c.wing.warp.Rich b w chart) :
    c.wing.warp.gSlope (c.wing.warp.bend a) = (c.chord y).ht a * ((c.chord y).dτ a)⁻¹ := by
  have hs : HolAt c.wing.warp.slope a := ⟨_, k.slope.hol _⟩
  have hb : HolAt c.wing.warp.bend a := HolAt.id.fst.pair hs
  have hg : HolAt c.wing.warp.g (c.wing.warp.bend a) := ⟨_, k.g.hol _⟩
  have db : difZ c.wing.warp.bend a (0, 1) =
      ((span c)⁻¹ * (c.chord y).dτ a) • ((0, 1) : Coord K) := by
    refine (HolAt.id.fst.difZ_pair hs _).trans ?_
    rw [HolAt.id.difZ_fst, difZ_id, h.dif_slope]
    simp [Prod.smul_mk]
  have dc := h.dif_chirp
  unfold chirp at dc
  rw [hg.difZ_comp hb, db, hg.difZ_dir_smul, smul_eq_mul, mul_assoc] at dc
  rw [← mul_left_cancel₀ (inv_ne_zero h.span_pos.ne') dc, mul_comm ((c.chord y).dτ a),
    mul_inv_cancel_right₀ h.rate.ne_zero]
  rfl

end Site

theorem Sector.slope (h : Sector c y) :
    ShortScale c y 0 c.wing.warp.slope where
  hol := ((Hol.const (span c)⁻¹).mul h.τ_short.hol).congr
    (fun _ ha => (Site.slope_eq ⟨h, ha⟩).symm)
  price ha := by
    rw [Site.slope_eq ⟨h, ha⟩]
    simpa only [neg_add_cancel] using h.span_price.inv.price.mul (h.τ_short.price ha)

theorem Sector.hol_chirp (h : Sector c y) :
    Hol (chirp c) {a | c.wavy y a} := by
  refine ((h.w.short h).hol.linear ((span c)⁻¹ • Matrix.traceLinearMap (Fin 2) K K)).congr ?_
  exact fun _ ha => (Site.chirp_eq ⟨h, ha⟩).symm

theorem Line.w_chirp [ArcTheory] {a} (l : Line c y a) :
    Arc (fun t => chirp c (a t)) := by
  refine ((l.start.w.arc l).linear ((span c)⁻¹ • Matrix.traceLinearMap (Fin 2) K K)).congr ?_
  exact fun t ht => (l.site t ht).chirp_eq.symm

/-! ## Polarization observations -/

variable {w : Wing K}

namespace Held

variable (hw : Held c w)
include hw

theorem pol : w.pol = c.wing.pol := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem warp : w.warp = c.wing.warp := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem leg : w.leg = c.wing.leg := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem w_eq : w.w = c.wing.w := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem theta : w.theta = c.wing.theta := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem skew : w.skew = c.wing.skew := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem unskew : w.unskew = c.wing.unskew := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem drift : w.drift = c.wing.drift := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem u : w.u = c.wing.u := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem shine : w.shine = c.wing.shine := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem canvas : w.canvas = c.wing.canvas := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem hinge : w.hinge = c.wing.hinge := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem q : w.q = c.wing.q := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem p : w.p = c.wing.p := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem knit : w.knit = c.wing.knit := by obtain ⟨_, _, rfl⟩ := hw; rfl
theorem fine : w.fine = c.wing.fine := by obtain ⟨_, _, rfl⟩ := hw; rfl

theorem mesh : w.mesh = c.wing.mesh := by funext l; rw [Wing.mesh, Wing.mesh, hw.knit]

end Held

namespace Site
variable (h : Site c y a)
include h

theorem cq (hw : Held c w) (z : K) :
    Wing.pair (w.pol z a * (w.pol z a)ᵀ) (w.q a.1) =
      ((span c)⁻¹ * 2) * (c.chord y).ht a := by
  have ortho := h.safe.ortho h.window
  rw [mul_eq_one_comm, ← mul_assoc] at ortho
  rw [hw.pol, h.place.pol, hw.q, h.tuned.q, pair_q, Matrix.transpose_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Matrix.inv_eq_left_inv ortho, Matrix.trace_smul, smul_eq_mul, h.ht_eq,
    ← mul_inv, ← pow_two, mul_inv_cancel_left₀ (pow_ne_zero _ h.tuned.thread.scale.pos.ne'),
    mul_assoc]

def polar (c : Coil) (y : K) (a : Coord K) : M2 :=
  ((c.chord y).pol a)ᵀ * (c.chord y).screen c.toPattern a

theorem polar_price : Price 0 (polar c y a) := by
  unfold polar
  simpa only [add_zero] using
    (h.safe.pol h.window).transposeZ.matMul (h.safe.screen h.window)

theorem inv_pol (hw : Held c w) (z : K) :
    (w.pol z a)⁻¹ = c.scale • polar c y a := by
  rw [hw.pol, h.place.pol]
  apply Matrix.inv_eq_left_inv
  rw [polar, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ h.tuned.thread.scale.pos.ne', one_smul]
  exact h.safe.ortho h.window

end Site

/-! ## Other label and pose ingredients -/

namespace Site

theorem eventually_pure (h : Site c y a) :
    ∀ᶠ l in nhdsZ a.1, c.pure y l := by
  apply Filter.eventually_of_mem (disc_mem_nhdsZ (2 * c.fee))
  intro l hl
  rw [Pattern.pure, ← sub_add_sub_cancel _ (a.1 2)]
  exact (High.apply hl 2).price.add h.wavy.1

variable [ArcTheory]

private theorem linear {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    (L : Launch K →ₗ[K] E) {f : Launch K → E} (hf : ∀ l, c.pure y l → f l = L l)
    (h : Site c y a) (d) : difZ f a.1 d = L d := by
  have hd := HolAt.id.difZ_linear (x := a.1) L d
  rw [difZ_id] at hd
  exact (difZ_congr (h.eventually_pure.mono fun l hl => hf l hl) d).trans hd

theorem mesh_eq {b} (h : Site c y a) (k : Site c y b) :
    c.wing.mesh a.1 = c.wing.mesh b.1 := by
  obtain ⟨M, hM⟩ := (h.tuned.coherent h.center).knit
  ext i j
  simp only [Wing.mesh, Matrix.of_apply,
    linear M.mulVecLin hM h, linear M.mulVecLin hM k]

theorem fine_eq {b} (h : Site c y a) (k : Site c y b) (d) :
    difZ c.wing.fine a.1 d = difZ c.wing.fine b.1 d := by
  obtain ⟨v, hv⟩ := (h.tuned.coherent h.center).fine
  let L : Launch K →ₗ[K] K := ⟨⟨_, dotProduct_add v⟩, fun s x => dotProduct_smul s v x⟩
  rw [linear L hv h, linear L hv k]

end Site

namespace Held
variable [ArcTheory] (hw : Held c w) (h : c.Tuned)
include hw h

theorem dif_u (z l d) :
    difZ (Function.uncurry w.u) (z, l) d = c.scale ^ 2 * d.2 0 := by
  have hz : HolAt (fun x => x) ((z, l) : K × Launch K) := .id
  rw [hw.u,
    show Function.uncurry c.wing.u = (fun x => (c.scale ^ 2) • x.2 0) by
      funext x; exact h.u _ _,
    (hz.snd.apply 0).difZ_const_smul, hz.snd.difZ_apply, hz.difZ_snd, difZ_id]
  rfl

theorem root (z) : w.opt z a 0 = c.scale ^ 2 := by
  rw [← mul_one (c.scale ^ 2)]
  refine (difZ_congr_line ?_).trans
    (hw.dif_u h z a.1 ((w.direction a 0).1, (w.direction a 0).2.1))
  exact Filter.Eventually.of_forall fun _ => rfl

end Held

/-! ## Position Jacobian -/

theorem Held.dif (hw : Held c w) (h : c.Tuned) (z) (j : Fin 4) :
    (fun i => w.jac z a i j) = difZ w.chart.pos a (unit j) := by
  unfold Wing.jac
  apply difZ_congr_line
  apply Filter.Eventually.of_forall
  intro s
  simp [Wing.hit, enter, hw.skew, h.plain.skew, direction]

theorem Held.last (hw : Held c w) (h : c.Tuned) (z) :
    Pair.last w z a = difZ w.chart.pos a (0, 1) := by
  rw [← unit_last]; exact hw.dif h z _

theorem coord (d : Coord K) : ∑ j, Chord.vec d j • unit j = d := by
  apply Prod.ext
  · funext i
    rw [Fin.sum_univ_four]
    fin_cases i <;> simp [Chord.vec, unit]
  · simp [Fin.sum_univ_four, Chord.vec, unit]

theorem Site.jac_mul [ArcTheory] (h : Site c y a) (d : Coord K) :
    difZ (c.chord y).pos a d = (c.chord y).jac a *ᵥ Chord.vec d := by
  have ha : HolAt (c.chord y).pos a := ⟨_, h.hol_pos.mono (window_disc h.window)⟩
  nth_rw 1 [← coord d]
  rw [ha.difZ_dir_sum]
  funext i
  rw [Finset.sum_apply]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha.difZ_dir_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

private theorem det {A B : Mat K} (h : B * A = 1) (p : Price 0 B) :
    Low 0 A.det := by
  intro bad
  apply low_small (x := 1) (by norm_num)
  rw [← Matrix.det_one (n := Fin 4), ← h, Matrix.det_mul]
  simpa only [mul_zero, add_zero] using p.detZ.mul_high bad

theorem Site.low (h : Site c y a) : Low 0 ((c.chord y).jac a).det :=
  det (h.safe.inverse h.window) (h.safe.readJac (h.safe.region h.window))

theorem mirror_price (c : Coil) : Price 0 (mirror c) := by
  refine price_matrix_iff.mpr fun i j => ?_
  rw [mirror, Matrix.diagonal_apply]
  split
  · fin_cases i <;> first | exact Tether.price_sign _ | exact Price.one
  · exact Price.zero

theorem mirror_low (c : Coil) : Low 0 (mirror c).det :=
  det (Tether.mirror_sq _) (mirror_price c)

end Knot
open Knot

/-! ## Arc tools -/

private theorem quiet01 [ArcTheory] {f : K → K}
    (ha : Arc f) (hb : ∀ t ∈ delta, f t ∈ Set.Icc 0 1) :
    arc.Quiet 0 f := by
  have p := fun t ht => price01 (hb t ht)
  exact arc_quiet.mpr ⟨ha, fun _ ht => ha.high_sub p ht zero_mem_delta⟩

private theorem firm_const {b : ℝ} {f : K → K} (h₀ : f 0 ≠ 0)
    (h : ∀ t ∈ delta, f t = f 0) : arc.Firm b f := by
  obtain ⟨p, hp⟩ := exists_exact h₀
  exact arc_firm.mpr ⟨_, hp, fun t ht => by rw [h t ht, sub_self]; exact High.zero⟩

private theorem firm_scaled {k : K} {f g : K → K}
    (h : Steady 0 0 g) (hl : Low 0 (g 0))
    (hk : k ≠ 0) (he : ∀ t ∈ delta, f t = k * g t) :
    arc.Firm 0 f := by
  obtain ⟨p, hp⟩ := exists_exact hk
  have hs := ((Steady.const hp.price).mul h).congr (fun t ht => (he t ht).symm)
  have hf : Low (p + 0) (f 0) := (he 0 zero_mem_delta).symm ▸ hp.2.mul hl
  exact (hs.clear hf).2

/-! ## Precision on a walk -/

namespace Walk

variable {c : Skein} {ω : ℝ} {w : K → Wing K} {x u : K → K4}
    {y : K} {a : K → Coord K} {t : K}

section
variable (s : Walk c ω w x u y a)

include s

section
variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {p : ℝ} {f : Coord K → A}

theorem steady (g : ShortScale c.toCoil y p f) :
    Steady c.ζ p (fun t => f (a t)) where
  arc := g.arc s.toLine
  price t ht := g.price (s.site t ht).wavy
  variation t ht := g.high (s.touch t ht)

/-- Extra relative precision, used e.g. for reading radial velocity. -/
theorem extra (g : Broad c.toCoil y p f) :
    Steady (c.fee + c.ζ / 2) p (fun t => f (a t)) where
  arc := g.arc s.toLine
  price t ht := g.price (s.site t ht).window
  variation t ht := by
    have hb : c.broad ≤ c.ζ / 2 := by
      unfold Pattern.broad
      linarith only [s.spun.ζ_lo, s.spun.pattern.buffer_pos]
    exact (g.high (s.touch t ht)).mono (by rarith [hb])

theorem precise (g : Broad c.toCoil y p f) :
    Steady ω p (fun t => f (a t)) :=
  (s.extra g).weaken (by rarith [s.fee, s.wage, Tether.wage s.spun])

end

theorem quiet_pad [ArcTheory] [ElemTheory] :
    arc.Quiet 0 (fun t => (w t).chart.pad (x t)) :=
  quiet01 (s.light.congr (fun _ ht => (s.pad ht).symm)) fun t _ => (s.legal t).pad _

theorem held (t) : Held c.toCoil (w t) := s.holds t

theorem warp (t) : (w t).warp = c.wing.warp := (s.held t).warp

/-! ### Position -/

def jac (c : Skein) (u : K4) (y : K) (a : Coord K) : M4 :=
  Mer.N c.b u * (mirror c.toCoil * (c.chord y).jac a)

section
variable [ArcTheory] [StaffTheory]

theorem dif (ht : t ∈ delta) (d) :
    difZ (w t).chart.pos (a t) d =
      c.b.pocketUnit • (jac c (u t) y (a t) *ᵥ Chord.vec d) := by
  rw [difZ_pos s.start.tuned (s.held _) s.start.center (s.site t ht).wavy
      (s.sweep.band ht) (s.position ht),
    (s.site t ht).jac_mul, ← mirror_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [mul_assoc]
  rfl

theorem jac_eq (ht : t ∈ delta) (z) :
    (w t).jac z (a t) = c.b.pocketUnit • jac c (u t) y (a t) := by
  ext i j
  have e := congrFun ((s.held t).dif (a := a t) s.start.tuned z j) i
  have v : Chord.vec (unit j) = Pi.single j 1 := by
    funext k
    fin_cases k <;> simp [unit, Chord.vec, Pi.single_apply]
  rw [e, s.dif ht, v, Matrix.mulVec_single_one]
  rfl

variable [ElemTheory]

theorem frame : Steady ω 0 (Mer.N c.b ∘ u) where
  arc := s.sweep.N_arc
  price _ ht := ((StaffTheory.line s.spun.pattern.regular).bars (s.sweep.band ht)).price
  variation _ ht := by rw [zero_add]; exact s.sweep.N_high s.shallow ht

theorem jac_steady :
    Steady ω 0 (fun t => jac c (u t) y (a t)) := by
  simp only [jac]
  simpa only [add_zero, Function.comp_apply] using
    s.frame.mmul ((Steady.const (mirror_price _)).mmul (s.precise s.start.jac))

theorem velocity :
    Steady ω (-(c.pitch / 2)) (fun t => difZ (w t).chart.pos (a t) (0, 1)) := by
  have k : Price 0 (Chord.vec (0, 1)) := by
    intro i
    fin_cases i <;> first | exact Price.zero | exact Price.one
  have g := (Steady.const (Spring.unit s.spun.pattern.regular).val).smul
    (s.jac_steady.mulVec (Steady.const k))
  refine (g.mono (u := ω) (q := -(c.pitch / 2)) ?_ ?_).congr fun _ ht => (s.dif ht _).symm <;>
    rarith [s.cost, s.spun.pattern.cost_pos]

end

/-! ### Competence for palette and pose readings -/

structure Competent (c : Skein) (W ω : ℝ) (w : K → Wing K) (x u : K → K4)
    (y : K) (a : K → Coord K) : Prop extends Walk c ω w x u y a where
  paid : W ≤ c.ζ
  rich : ∃ b r chart, c.wing.warp.Rich b r chart
  low : Low 0 (Mer.N c.b (u 0)).det

end

namespace Competent

variable {W : ℝ} (s : Competent c W ω w x u y a)
include s

theorem det : Low 0 (jac c (u 0) y (a 0)).det := by
  rw [jac, Matrix.det_mul, Matrix.det_mul]
  simpa only [add_zero] using s.low.mul ((mirror_low _).mul s.start.low)

variable [ArcTheory]

section
variable [ElemTheory] [StaffTheory]

theorem solid (z) :
    Solid arc (fun t => (w t).jac z (a t)) where
  shape i j := by
    have fj := (s.jac_steady.entry i j).arc
    exact ((Arc.const c.b.pocketUnit).mul fj).congr
      fun _ ht => by rw [s.jac_eq ht z]; rfl
  det := by
    refine firm_scaled (s.jac_steady.det.weaken s.wage) s.det
      (pow_ne_zero (Fintype.card (Fin 4)) s.spun.pattern.regular.pocketUnit_pos.ne') ?_
    intro t ht
    rw [s.jac_eq ht, Matrix.det_smul]

theorem pos (d i) :
    Arc (fun t => difZ (w t).chart.pos (a t) d i) := by
  suffices h : Arc (fun t => difZ (w t).chart.pos (a t) d) from h.apply i
  exact ((Arc.const c.b.pocketUnit).smul
    (s.jac_steady.arc.mulVecZ (Arc.const _))).congr fun _ ht => (s.dif ht d).symm

theorem inverts : Inverts arc (fun t => ruling (w t)) a := by
  let b (t) (v : K4) := (jac c (u t) y (a t))⁻¹ *ᵥ (c.b.pocketUnit⁻¹ • v)
  have g (v) : Arc (fun t => b t v) :=
    (s.jac_steady.mat_inv s.wage s.det).arc.mulVecZ (.const _)
  refine ⟨fun t v => (fun i => b t v i.castSucc, b t v 3), ?_,
    fun v i => (g v).apply _, fun v => (g v).apply _⟩
  intro t ht d
  have e : b t (difZ (ruling (w t)).chart.pos (a t) d) = Chord.vec d := by
    have hj := (s.jac_steady.det.low s.wage s.det t ht).ne_zero
    change b t (difZ (w t).chart.pos (a t) d) = _
    rw [s.dif ht]
    unfold b
    rw [inv_smul_smul₀ s.spun.pattern.regular.pocketUnit_pos.ne',
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hj),
      Matrix.one_mulVec]
  dsimp only
  rw [e]
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

end

theorem stretch_eq (ht : t ∈ delta) :
    (w t).warp.stretch ((w t).warp.bend (a t)) =
      span c.toCoil * ((c.chord y).dτ (a t))⁻¹ := by
  obtain ⟨_, _, _, rich⟩ := s.rich
  rw [s.warp, (s.site t ht).stretch rich]

theorem inv_rate :
    Steady c.ζ 0 (fun t => ((c.chord y).dτ (a t))⁻¹) := by
  simpa only [neg_zero] using (s.steady (s.start.dτ.short s.start.toSector)).inv
    (Tether.wage s.spun) s.start.rate.2

theorem stretch :
    Steady W c.fee (fun t => (w t).warp.stretch ((w t).warp.bend (a t))) := by
  have m := ((Steady.const s.start.span_price.price).mul s.inv_rate).weaken s.paid
  rw [add_zero] at m
  exact m.congr fun _ ht => (s.stretch_eq ht).symm

theorem stretch_low :
    Low c.fee ((w 0).warp.stretch ((w 0).warp.bend (a 0))) := by
  rw [s.stretch_eq zero_mem_delta]
  simpa only [neg_zero, add_zero] using s.start.span_price.2.mul s.start.rate.inv.2

theorem slope :
    Steady W 0 (fun t => (w t).warp.slope (a t)) := by
  simp only [s.warp]
  exact (s.steady s.start.slope).weaken s.paid

theorem chirp :
    Arc (fun t => (w t).warp.g ((w t).warp.bend (a t))) := by
  simp only [s.warp]
  exact s.w_chirp

theorem gSlope :
    Steady W 0 (fun t => (w t).warp.gSlope ((w t).warp.bend (a t))) := by
  obtain ⟨_, _, _, rich⟩ := s.rich
  have k := s.steady (s.start.toSector.ht.short s.start.toSector)
  exact ((k.mul_zero s.inv_rate).weaken s.paid).congr fun _ ht =>
    by rw [s.warp, (s.site _ ht).gSlope rich]

theorem range [StaffTheory] [Jump] [ElemTheory] :
    Range arc W (fun t => ruling (w t)) a where
  pos := s.pos
  inv := s.inverts
  stretch := s.stretch.arc
  slope := s.slope.quiet (le_of_eq (zero_add W).symm)
  g := s.chirp
  gSlope := s.gSlope.quiet (le_of_eq (zero_add W).symm)
  plus := by
    simp only [s.warp]
    exact .inr (quiet01 s.plus fun _ _ => s.start.tuned.warp_legal.plus _)
  minus := by
    simp only [s.warp]
    exact .inr (quiet01 s.minus fun _ _ => s.start.tuned.warp_legal.minus _)

theorem w_arc (z) :
    Arc (fun t => (w t).w z (a t)) :=
  ((Arc.const _).smul (s.start.w.arc s.toLine)).congr fun t ht =>
    by rw [(s.held t).w_eq, (s.site t ht).place.w]

theorem pol_arc (z) :
    Arc (fun t => (w t).pol z (a t)) :=
  ((Arc.const _).smul (s.start.pol.arc s.toLine)).congr fun t ht =>
    by rw [(s.held t).pol, (s.site t ht).place.pol]

theorem relative (z) :
    Steady ω 0 (fun t => ((w 0).pol z (a 0))⁻¹ * (w t).pol z (a t)) := by
  have hs := (Steady.const s.start.polar_price).mmul (s.precise s.start.pol)
  rw [add_zero] at hs
  refine hs.congr fun t ht => ?_
  rw [s.start.inv_pol (s.held 0), (s.held t).pol, (s.site t ht).place.pol, smul_mul_assoc,
    mul_smul_comm, smul_inv_smul₀ s.start.tuned.thread.scale.pos.ne']

theorem focus [StaffTheory] [ElemTheory] (z) : Focus arc w a z where
  jac := s.solid z
  root := by
    simp only [fun t => (s.held t).root s.start.tuned (a := a t)]
    exact firm_const (pow_ne_zero _ s.start.tuned.thread.scale.pos.ne') fun _ _ => rfl
  w_ := (s.w_arc z).entry
  pol := (s.pol_arc z).entry
  relative := arc_little.mpr fun t ht => ((s.relative z).variation t ht).mono
    (by rw [zero_add]; exact s.wage)
  cq :=
    firm_scaled ((s.precise s.start.toSector.ht).weaken s.wage) s.start.ht.2
      (mul_ne_zero s.start.span_price.inv.ne_zero two.ne_zero) fun t ht =>
        (s.site t ht).cq (s.held t) z

omit [ArcTheory] in
theorem p_arc :
    Arc (fun t => (w t).p (a t).1) := by
  simp only [fun t => (s.held t).p, s.start.tuned.p]
  exact Arc.const _

theorem leg :
    Arc (fun t => (w t).leg ((w t).warp.bend (a t))) := by
  have g : Arc (fun t => Wing.pair ((w t).w 0 (a t)) ((w t).p (a t).1)) := by
    unfold Wing.pair
    exact Arc.sum fun i _ => Arc.sum fun j _ => ((s.w_arc _).entry i j).mul (s.p_arc.entry i j)
  refine ((s.slope.arc.mul s.chirp).sub g).congr fun t ht => ?_
  dsimp only
  rw [s.warp, (s.held t).w_eq, (s.held t).p, (s.held t).leg,
    (s.start.tuned.signature (s.site t ht).wave).wp, sub_sub_cancel]

theorem mesh_const (ht : t ∈ delta) : (w t).mesh (a t).1 = (w 0).mesh (a 0).1 := by
  rw [(s.held t).mesh, (s.held 0).mesh]
  exact (s.site t ht).mesh_eq s.start

set_option backward.isDefEq.respectTransparency.types false in
/-- This particular lift yields the single-wing ingredients we need. -/
theorem snap [StaffTheory] [Jump] [ElemTheory]
    (r) (g : K → K4 → M4) (h : ∀ t, (w t).Legal r (g t)) :
    Snap arc r W w a where
  palette := s.range
  leg := s.leg
  shine := quiet01 (s.shine.congr fun t _ => by rw [(s.held t).shine])
    fun t _ => (h t).aperture.shine _
  canvas := quiet01 (s.canvas.congr fun t _ => by rw [(s.held t).canvas])
    fun t _ => (h t).aperture.canvas _
  hinge := s.hinge.congr fun t _ => by rw [(s.held t).hinge]
  q i j := by
    simp only [fun t => (s.held t).q, s.start.tuned.q]
    exact Arc.const _
  p := s.p_arc.entry
  theta _ := by
    simp only [fun t => (s.held t).theta, s.start.tuned.plain.theta,
      Pi.zero_def, difZ_const]
    exact Arc.const _
  mesh i j :=
    (Arc.const _).congr fun _ ht => by rw [s.mesh_const ht]
  mesh_det :=
    firm_const ((h 0).mesh (s.lit 0 zero_mem_delta).1).det_low.ne_zero
      fun _ ht => by rw [s.mesh_const ht]
  fine d := by
    simp only [fun t => (s.held t).fine]
    exact (Arc.const _).congr fun t ht => s.start.fine_eq (s.site t ht) d
  u z d := (Arc.const _).congr fun t _ => ((s.held t).dif_u s.start.tuned _ _ _).symm
  skew_fst _ _ := by
    simp only [fun t => (s.held t).skew, s.start.tuned.plain.skew, Pi.zero_apply]
    exact Arc.const _
  skew_snd _ := by
    simp only [fun t => (s.held t).skew, s.start.tuned.plain.skew, Pi.zero_apply]
    exact Arc.const _
  unskew_fst _ _ := by
    simp only [fun t => (s.held t).unskew, s.start.tuned.plain.unskew, Pi.zero_apply]
    exact Arc.const _
  unskew_snd _ := by
    simp only [fun t => (s.held t).unskew, s.start.tuned.plain.unskew, Pi.zero_apply]
    exact Arc.const _
  drift _ := by
    simp only [fun t => (s.held t).drift, s.start.tuned.plain.drift, Pi.zero_apply]
    exact arc_quiet.mpr ⟨.const _, fun _ _ => by rw [sub_self]; exact High.zero⟩
  pose _ := s.focus _

end Competent
end Walk

namespace Pair

theorem lantern [ArcTheory] [ElemTheory] [StaffTheory] : Lantern where
  pitch h := h.pattern.pitch_pos.le
  read h _ ho hle _ hold legal _ see meet := by
    obtain ⟨_, _, a, s⟩ := Walk.exists_walk h ho hle hold legal see meet
    exact ⟨s.quiet_pad, a, s.lit, s.velocity⟩

end Pair

end

/-!
# Short-chord directions; pair proof

Measurement of velocities in the pocket frame; completing the
short-chord probe tests by angular clearance.

* `arrow`: time-normalized velocity after possible reversal.
* `Notch`: the arrow at a given place (even a different
  representative) with light.
* `Notch.separate`: velocity difference for distinct short
  chords is visible at the length price. If lengths differ in
  price, the longer chord meets at a transverse point. For equal
  prices we use two local readings: displacement from a sector
  center (by the radial speed), and pitch (by longitude momentum).
* `Stamp`: reading one optical covector along an arc, admitting
  pocket positions and time-normalized choices.
* The actual stamping along walks. Both for an earlier ruling
  speed and for the direction coming from a later wing Jacobian.
* `pairTheory`.
-/

section
open ZoomCalc DSL T.Glide
open scoped Matrix

variable [Zoom]

namespace Knot

/-! ## Short chord velocities -/

/-- Future-oriented velocity in pocket frame. We normalize
by the covariant time component. -/
def arrow (c : Coil) (y : K) (a : Coord K) : K4 :=
  sign c • c.place ((c.chord y).vel a)

variable {c : Coil} {y : K} {a : Coord K} {u : K4}

theorem sign_place (c : Coil) (x : K4) :
    sign c • c.place x = ![x 0, x 1, sign c * x 2, x 3] := by
  simp only [sign, Coil.place]
  split <;> funext i <;> fin_cases i <;> simp [T.Glide.flip]

theorem arrow_t : arrow c y a 0 = (c.chord y).vel a 0 := by rw [arrow, sign_place]; rfl

theorem arrow_y : arrow c y a 3 = (c.chord y).vel a 3 := by rw [arrow, sign_place]; rfl

theorem arrow_x : arrow c y a 2 = sign c * (c.chord y).vel a 2 := by
  rw [arrow, sign_place]; rfl

theorem exact_sign : ExactPrice 0 (sign c) := by
  have g : ExactPrice 0 (1 : K) := ⟨.one, low_small (by norm_num)⟩
  unfold sign
  split
  · exact g.neg
  · exact g

namespace Site

variable (h : Site c y a)
include h

theorem y_range [Jump] : arrow c y a 3 ∈ Set.Icc 0.97 1.03 := by
  rw [arrow_y]; exact (h.rise.velocity h.wavy).1

theorem y_speed [Jump] : ExactPrice 0 (arrow c y a 3) := near_one h.y_range

theorem t_range [MeridianTheory] : arrow c y a 0 ∈ Set.Icc 0.97 1.03 := by
  have hs := (h.valid.isDirection_center y h.tuned.thread.k).forward_bound 0
  change |c.start y c.k 0 - 1| ≤ 0.01 at hs
  have g := ((h.safe.velocity h.wavy).high h.valid.buffer_pos).apply 0
  have k := g.abs_lt (low_small (x := 0.01) (by norm_num))
  rw [Pi.sub_apply, abs_of_pos (a := 0.01) (by norm_num), abs_lt] at k
  rw [arrow_t]
  constructor <;> linarith only [k, abs_le.mp hs]

theorem play_band : c.spindle.play a ∈ c.b.pocketBand :=
  h.valid.band_region (h.valid.region h.short)

theorem band : c.pocket a ∈ c.b.pocketBand := h.tuned.band h.wave

theorem null_velocity :
    (c.chord y).vel a ⬝ᵥ (c.b.gPocket (c.spindle.play a) *ᵥ (c.chord y).vel a) = 0 := by
  have h' := h.safe.rosen h.window 3
  rw [Chord.metric, mul_assoc, Matrix.mul_apply, ite_eq_right (by decide : (3 : Fin 4) ≠ 0)] at h'
  rw [h.place.play, Chord.vel, ← unit_last]
  exact h'

end Site

theorem mirror_metric [PocketTheory] (h : c.Tuned) (hu : u ∈ c.b.pocketBand) :
    c.b.gPocket (c.place u) = mirror c * c.b.gPocket u * mirror c := by
  by_cases r : c.rev = true
  · simp only [Coil.place, mirror, sign, ite_eq_left r]
    exact h.pattern.regular.pocket_flip_metric hu
  · have k : mirror c = 1 := by
      ext i j; simp [mirror, sign, r, Matrix.diagonal_apply, Matrix.one_apply]
      fin_cases i <;> rfl
    simp only [Coil.place, ite_eq_right r, k, one_mul, mul_one]

theorem mirror_dot (c : Coil) (x y) :
    (sign c • c.place x) ⬝ᵥ (sign c • c.place y) = x ⬝ᵥ y := by
  simp only [sign_place, dotProduct, Fin.sum_univ_four]
  have k : sign c * x 2 * (sign c * y 2) = x 2 * y 2 := by
    rw [mul_mul_mul_comm, sign_mul_sign, one_mul]
  simp [k]

namespace Site

section
variable [PocketTheory] (h : Site c y a) (p : Peer c.b u (c.pocket a))
include h p

theorem mirror_eq :
    c.b.gPocket u *ᵥ arrow c y a =
      sign c • c.place (c.b.gPocket (c.spindle.play a) *ᵥ (c.chord y).vel a) := by
  rw [p.metric h.valid.regular h.band, Coil.pocket, mirror_metric h.tuned h.play_band, arrow,
    Matrix.mulVec_smul, ← mirror_mulVec, Matrix.mulVec_mulVec, mul_assoc (_ * _) _ _,
    Tether.mirror_sq, mul_one, ← Matrix.mulVec_mulVec, mirror_mulVec]

theorem null : arrow c y a ⬝ᵥ (c.b.gPocket u *ᵥ arrow c y a) = 0 := by
  rw [h.mirror_eq p, arrow, mirror_dot, h.null_velocity]

theorem time : (c.b.gPocket u *ᵥ arrow c y a) 0 = -1 := by
  rw [h.mirror_eq p, sign_place, h.place.play]; exact h.safe.time h.window

theorem axial : (c.b.gPocket u *ᵥ arrow c y a) 1 = -(c.chord y).q := by
  rw [h.mirror_eq p, sign_place, h.place.play]; exact h.safe.axial h.window

end

/-! ## Parabolic speed -/

/-- Angle measured from the effective center (on the unwrapped pocket chart). -/
def offsetY (c : Coil) (y : K) (a : Coord K) : K :=
  sign c * (c.Y a - y)

theorem pocket_angle :
    c.pocket a 3 = offsetY c y a + sign c * y := by
  rw [Coil.pocket, Tether.place_angle, offsetY, Coil.Y, mul_sub, sub_add_cancel]

theorem price_offset (h : Site c y a) : Price c.fee (offsetY c y a) := by
  rw [← zero_add c.fee]
  exact (Tether.price_sign c).mul h.short.2

theorem parabolic (h : Site c y a) :
    High c.fee (arrow c y a 2 + 2 * bend c.b y * offsetY c y a * arrow c y a 3) := by
  rw [arrow_x, arrow_y, offsetY, mul_left_comm (2 * _), mul_assoc (sign c), ← mul_add,
    h.tuned.Y_eq h.center h.wavy, ← zero_add c.fee]
  exact (Tether.price_sign c).mul_high
    ((h.safe.depth h.wavy).high (lt_add_of_pos_right _ h.valid.buffer_pos))

variable [Jump]

theorem bend_price (h : Site c y a) : ExactPrice 0 (bend c.b y) := by
  obtain ⟨ha, hb⟩ := h.rise.bend
  exact ⟨Price.one.of_le (by linarith only [ha]) (by linarith only [hb]),
    low_small (le_trans (by norm_num) ha)⟩

theorem radial (h : Site c y a) : Price c.fee (arrow c y a 2) := by
  have k := ((two.price.mul h.bend_price.price).mul h.price_offset).mul h.y_speed.price
  rw [add_zero, add_zero, zero_add] at k
  simpa using h.parabolic.price.sub k

omit [Jump] in
theorem shallow {x : K} (h : c.Tuned) (z : High (2 * c.fee) x) : x ≤ c.floor := by
  obtain ⟨k, -⟩ := Signals.cut_range c.roof
  have g := (low_small (le_trans (by norm_num) k)).mul h.pattern.diam.2
  rw [zero_add] at g
  have hp : 0 < c.floor := mul_pos (lt_of_lt_of_le (by norm_num) k) h.pattern.diam_pos
  exact (le_abs_self x).trans ((z.abs_lt g).le.trans (abs_of_pos hp).le)

/-- At a very shallow light, the radial speed has true length price. -/
theorem transverse (h : Site c y a) (l : 0 < c.wing.chart.light a)
    (z : High (2 * c.fee) (c.depth a)) :
    Low c.fee (arrow c y a 2) := by
  have floor := shallow h.tuned z
  have hr := Jump.coil h.tuned
  have glint := hr.glint l
  have low : Low c.fee (c.vel a 2) := by
    have k := (low_small (x := 1e-4) (by norm_num)).mul h.valid.length.2
    rw [zero_add] at k
    apply k.of_abs_le
    rw [abs_of_pos (mul_pos (by norm_num) h.valid.ℓ_pos)]
    rcases le_total (c.switch a.1) a.2 with k | k
    · have e := glint.right (by linarith only [k, hr.half_pos]) floor
      exact le_trans (by linarith only [e]) (neg_le_abs (c.vel a 2))
    · exact le_trans (glint.left (by linarith only [k, hr.half_pos]) floor) (le_abs_self _)
  rw [arrow_x, ← zero_add c.fee]
  rw [Coil.vel, h.center_eq] at low
  exact exact_sign.2.mul low

end Site

theorem tangent [Jump] [MeridianTheory] [PocketTheory] {c : Skein}
    (h : Site c.toCoil y a) (p : Peer c.b u (c.pocket a)) :
    let v := arrow c.toCoil y a
    c.Tangent u ((v 3)⁻¹ • v) := by
  intro v
  refine ⟨p.mem h.band, inv_mul_cancel₀ h.y_speed.ne_zero, ?_, ?_, ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    obtain ⟨k, k'⟩ := h.y_range
    have hy : 0 < v 3 := lt_of_lt_of_le (by norm_num) k
    obtain ⟨l, l'⟩ := h.t_range
    refine ⟨(le_div_iff₀ hy).mpr ?_, (div_le_iff₀ hy).mpr ?_⟩ <;>
      linarith only [k, k', l, l']
  · rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, h.null p, smul_zero, smul_zero]
  · intro hz
    rw [Matrix.mulVec_smul, Pi.smul_apply, h.axial p, h.safe.q, hz, zero_mul, zero_mul,
      neg_zero, smul_zero]
  · simpa only [neg_zero, zero_add, Pi.smul_apply, smul_eq_mul] using
      h.y_speed.inv.price.mul h.radial

/-! ## Reading pitch

We can read it right at the local position because it's already
small, and the metric changes very little on the short window.
-/

def normZ (G : Mat K) : K := K.sqrt (G 1 1)

variable {G H : Mat K}

theorem normZ_range (h : Meridian.Close G) :
    normZ G ∈ Set.Icc 0.5 2 ∧ (normZ G) ^ 2 = G 1 1 := by
  have hb : |G 1 1 - 1| ≤ 2e-4 := h.bound 1 1
  rw [abs_le] at hb
  have k := K.sq_sqrt (a := G 1 1) (by linarith only [hb])
  refine ⟨⟨?_, ?_⟩, k⟩ <;>
    rw [normZ] <;> nlinarith only [k, hb, K.sqrt_nonneg (G 1 1)]

theorem normZ_price (h : Meridian.Close G) : ExactPrice 0 (normZ G) :=
  near_one (normZ_range h).1

theorem normZ_high {p} (h : Meridian.Close G) (k : Meridian.Close H)
    (w : High p (G - H)) : High p (normZ G - normZ H) := by
  obtain ⟨⟨hg, -⟩, g⟩ := normZ_range h
  obtain ⟨⟨hk, -⟩, l⟩ := normZ_range k
  have low : Low 0 (normZ G + normZ H) := low_small (by linarith only [hg, hk])
  have s : High p ((normZ G - normZ H) * (normZ G + normZ H)) := by
    rw [mul_comm, ← sq_sub_sq, g, l]
    exact w.entry 1 1
  simpa only [mul_inv_cancel_right₀ low.ne_zero, neg_zero, add_zero] using s.mul_price low.inv

theorem normZ_mirror :
    normZ (mirror c * G * mirror c) = normZ G := by
  simp [normZ, mirror]
  rw [mul_right_comm, sign_mul_sign, one_mul]

theorem pitch_price (h : c.Tuned) : Price c.pitch (c.k * c.d.pi) := by
  have k : Price 0 c.k := (Price.ofNat _).of_le h.thread.k.1 h.thread.k.2
  simpa only [zero_add] using k.mul h.pattern.pi.price

theorem Sector.q_price (h : Sector c y) : Price c.pitch (c.chord y).q := by
  rw [h.safe.q, ← add_zero c.pitch]
  exact (pitch_price h.tuned).mul (normZ_price (h.valid.close_center _)).price

namespace Site

variable [PocketTheory] [ArcTheory] (h : Site c y a) (p : Peer c.b u (c.pocket a))
include h

private theorem metric_move :
    High (c.fee - c.pitch) (c.b.gPocket (c.spindle.play a) - c.centerMetric y) := by
  let v := c.spindle.play a
  let z : K4 := ![v 0, v 1, 0, y]
  have hb : z ∈ c.b.pocketBand := Cove.band h.valid.regular High.zero
  have peer : Peer c.b ![0, 0, 0, y] z := ⟨rfl, by
    change Turn ((y - y) / _)
    rw [sub_self, zero_div]
    exact Spring.turn_zero⟩
  have hv : Price c.fee (v - z) := by
    intro i
    fin_cases i
    · simp [z]
    · simp [z]
    · rw [Pi.sub_apply, show z _ = 0 by rfl, sub_zero]
      exact h.short.1.mono (by rarith [h.valid.fee_pos])
    · exact h.short.2
  rw [Pattern.centerMetric, peer.metric h.valid.regular hb]
  refine (h.valid.regular.pocket_reg.high_diff hb (p := c.fee - c.cost) (hv.high ?_) ?_).mono ?_ <;>
    rarith [h.valid.cost_pos, h.valid.fee_ge, Tether.cost_scale h.valid]

include p

theorem pitch :
    High c.fee ((c.b.gPocket u *ᵥ arrow c y a) 1 +
      (c.k * c.d.pi) * normZ (c.b.gPocket u)) := by
  rw [h.axial p, h.safe.q, p.metric h.valid.regular h.band, Coil.pocket,
    mirror_metric h.tuned h.play_band, normZ_mirror, neg_add_eq_sub, ← mul_sub]
  have g := normZ_high (Cove.close h.valid.regular h.play_band)
    (h.valid.close_center y) h.metric_move
  exact ((pitch_price h.tuned).mul_high g).mono (by rarith)

omit [PocketTheory] in
theorem bend_current [Locate] : High 0 (bend c.b (u 3) - bend c.b y) := by
  have b := Locate.bend_ok h.valid.regular
  rw [show u 3 = c.pocket a 3 + c.b.a * ((u 3 - c.pocket a 3) / c.b.a) by
        rw [mul_div_cancel₀ _ h.valid.regular.a.pos.ne', add_sub_cancel],
      b.turn _ p.turn,
      Coil.pocket, Tether.place_angle]
  change High 0 (bend c.b (sign c * c.Y a) - _)
  have k : High 0 (bend c.b (c.Y a) - bend c.b y) := by
    refine (b.rate.high_diff trivial (p := c.broad) (h.short.2.high h.valid.broad_lt_fee) ?_).mono ?_ <;>
      unfold Pattern.broad <;> linarith only [h.valid.cost_pos, h.valid.buffer_ge]
  unfold sign
  split <;> simpa [b.rev] using k

omit [PocketTheory] in
theorem parabolic_current [Locate] [Jump] :
    High c.fee (arrow c y a 2 + 2 * bend c.b (u 3) * offsetY c y a * arrow c y a 3) := by
  have g := ((two.price.mul_high (h.bend_current p)).mul_price h.price_offset).mul_price
    h.y_speed.price
  rw [add_zero, add_zero, zero_add, mul_sub, sub_mul, sub_mul] at g
  convert h.parabolic.add g using 1
  abel

end Site
end Knot
open Knot

/-! ## Separation of arrows -/

/-- A short arrow in an indicated lift of the common observation point. -/
structure Notch (c : Skein) (u : K4) (y : K) (a : Coord K) (v : K4) : Prop extends
    Site c.toCoil y a where
  peer : Peer c.b u (c.pocket a)
  light : 0 < c.wing.chart.light a
  eq : v = arrow c.toCoil y a

namespace Notch
open Knot.Site

variable [Jump]
variable {c d : Skein} {y z : K} {a b : Coord K} {u v w : K4}
variable (i : Notch c u y a v) (j : Notch d u z b w)
include i

omit [Jump] in
theorem depth : u 2 = c.depth a := i.peer.depth.trans (c.pocket_depth _)

omit [Jump] in
theorem band' : u ∈ c.b.pocketBand := i.peer.mem i.band

theorem speed : ExactPrice 0 (v 3) := i.eq.symm ▸ i.y_speed

theorem radial_price : Price c.fee (v 2) := i.eq.symm ▸ i.radial

omit [Jump] in
theorem move {u'} (p : Peer c.b u' u) : Notch c u' y a v :=
  { i with peer := p.trans i.peer }

include j in
theorem longer (h : c.fee < d.fee) : Low c.fee (v - w) := by
  have g : High (2 * c.fee) (c.depth a) := by
    rw [← i.depth, j.depth]
    exact j.short.1.high (by gcongr)
  have k : Low c.fee (v 2) := i.eq.symm ▸ i.transverse i.light g
  exact fun bad => (k.sub (j.radial_price.high h)) (bad.apply 2)

variable [ArcTheory] [Locate]

theorem bend_now : ExactPrice 0 (2 * bend c.b (u 3)) := by
  have k := i.bend_price
  have g := i.bend_current i.peer
  have s : ExactPrice 0 (bend c.b (u 3)) := by
    rw [← add_sub_cancel (bend c.b y) (bend c.b (u 3))]
    exact ⟨k.1.add g.price, k.2.add g⟩
  simpa only [zero_add] using two.mul s

theorem y_law :
    High c.fee (v 2 + 2 * bend c.b (u 3) * offsetY c.toCoil y a * v 3) :=
  i.eq.symm ▸ i.parabolic_current i.peer

include j in
theorem offset (same : c.b = d.b) (h : c.fee = d.fee)
    (near : High c.fee (v - w)) :
    High c.fee (offsetY c.toCoil y a - offsetY d.toCoil z b) := by
  by_contra! low
  have k := j.y_law
  rw [← h, ← same] at k
  have e := i.bend_now
  apply (e.2.mul (show Low c.fee _ from low)).mul i.speed.2
  rw [zero_add, add_zero]
  have g := (e.1.mul (j.price_offset.mono j.valid.fee_pos.le)).mul_high (near.apply 3)
  rw [add_zero, zero_add] at g
  convert (((i.y_law.sub k).sub (near.apply 2)).sub g) using 1
  simp only [Pi.sub_apply]
  ring

variable [PocketTheory]

omit [Jump] [Locate] in
theorem axial_law :
    High c.fee ((c.b.gPocket u *ᵥ v) 1 +
      (c.k * c.d.pi) * normZ (c.b.gPocket u)) :=
  i.eq.symm ▸ i.pitch i.peer

include j

omit [Jump] [Locate] in
theorem pitch_close (same : c.b = d.b) (h : c.fee = d.fee)
    (near : High c.fee (v - w)) :
    High c.fee (c.k * c.d.pi - d.k * d.d.pi) := by
  have k := j.axial_law
  rw [← h, ← same] at k
  have g := Pair.high_mulVec (Spring.price_metric i.valid.regular i.band') near
  rw [zero_add, Matrix.mulVec_sub] at g
  by_contra! low
  apply Low.mul low (normZ_price (Cove.close i.valid.regular i.band')).2
  rw [add_zero, sub_mul]
  convert (i.axial_law.sub k).sub (g.apply 1) using 1
  rw [Pi.sub_apply]
  abel

omit [Jump] [ArcTheory] [Locate] [PocketTheory] i j in
private theorem angle_eq :
    c.pocket a 3 = offsetY c.toCoil y a + c.center y := by
  rw [pocket_angle (y := y)]
  unfold sign Skein.center
  split <;> simp

/-- Two short chords meeting in the pocket band. Distinguish first
by length. With the same length price, a pitch or center separation
is also effective. -/
theorem separate (g : c.Distinct d) :
    Low (min c.fee d.fee) (v - w) := by
  rcases lt_trichotomy c.fee d.fee with h | h | h
  · rw [min_eq_left h.le]
    exact i.longer j h
  · rw [min_eq_left h.le]
    intro near
    rcases g.split h with pitch | gap
    · exact pitch (i.pitch_close j g.same h near)
    · have p := j.peer
      rw [← g.same] at p
      apply gap y z i.center j.center _ (p.symm.trans i.peer).turn
      rw [angle_eq (y := z), angle_eq (y := y)]
      convert (i.offset j g.same h near).neg using 1
      abel
  · rw [min_eq_right h.le, ← neg_sub]
    exact (j.longer i h).neg

end Notch

namespace Pair

/-! ## Language for short-sector covectors -/

open Silo Silo.Tabs Wing

structure Stamp (c : Skein) (W σ b : ℝ) (x X u U : K → K4)
    (A : K → K) : Prop extends
    Writing W σ b c.fee c.b.red (CartG c x) (Mer.N c.b ∘ u)
      (c.b.gPocket ∘ u) x X U A where
  band : Set.MapsTo u delta c.b.pocketBand
  lift : Set.EqOn x (c.b.pocketChart ∘ u) delta
  notch : ∃ y a, Notch c (u 0) y a (U 0)

def code : Language := fun c W σ b x X => ∃ u U A, Stamp c W σ b x X u U A

variable {c d : Skein} {W σ b : ℝ} {x X Y : K → K4}

theorem stamp_cash [Jump] [ArcTheory] [StaffTheory] [Locate] [PocketTheory]
    (s : code c W σ b x X) (t : code d W σ b x Y)
    (g : c.Distinct d) :
    Cash W b (fun t => gram (CartG c x t) (X t) (Y t)) := by
  obtain ⟨u, U, A, s⟩ := s
  obtain ⟨v, V, B, t⟩ := t
  obtain ⟨_, _, i⟩ := s.notch
  obtain ⟨_, _, j⟩ := t.notch
  have band := t.band
  have eq := t.lift
  have k := t.toWriting
  unfold CartG at k
  rw [← g.same] at band eq k
  apply s.cash k
  · intro r hr
    exact ((StaffTheory.line i.valid.regular).bars (s.band hr)).deck (band hr)
      ((s.lift hr).symm.trans (eq hr))
  · exact i.separate (j.move (g.same ▸ Peer.of_chart i.valid.regular
      (s.band zero_mem_delta) (band zero_mem_delta)
      ((s.lift zero_mem_delta).symm.trans (eq zero_mem_delta)))) g

/-! ## Writing the direction at a lifted point -/

private theorem earlier_speed [ChartTheory] {ρ : Type} [Finite ρ]
    {r : (ρ → K) → Ruling} (h : Standard b r) {v a}
    (l : 0 < (r v).chart.light a) :
    (r v).velocity ((r v).chart.pos a) = (r v).speed a := by
  have g : (palette r 0).Quality b b b :=
    ⟨le_rfl, h.nonneg, h.nonneg, h.nonneg, fun _ => h.chart, fun _ => h.warp⟩
  exact g.vision.velocity_pos (b := ()) (v := v) l

/-- Scaling from framed, future-oriented velocity. -/
def size (c : Skein) : K := c.b.pocketUnit * sign c.toCoil

theorem script [StaffTheory] [PocketTheory] {y a u} (i : Site c.toCoil y a)
    (p : Peer c.b u (c.pocket a)) {x v : K4} {A : K}
    (he : x = c.b.pocketChart u)
    (hv : v = A • (Mer.N c.b u *ᵥ arrow c.toCoil y a)) :
    Script c.b.red (c.b.gCart x) (Mer.N c.b u) (c.b.gPocket u)
      x (c.b.gCart x *ᵥ v) (arrow c.toCoil y a) A := by
  subst x; subst v
  have band := p.mem i.band
  have bars := (StaffTheory.line i.valid.regular).bars band
  refine ⟨?_, ?_, bars.basis, i.time p, i.null p, rfl⟩
  · intro j
    simpa [Pi.single_apply] using congrFun bars.col_time j
  · intro j
    rw [Mer.N, Matrix.smul_apply, i.valid.regular.pocket_axis band, smul_eq_mul]
    field_simp [i.valid.regular.pocketUnit_pos.ne']

namespace ProbeWalk

variable {ρ : Type} {P : Weather ρ} {w : (ρ → K) → Wing K}
  {v : K → ρ → K} {u : K → K4} {y : K} {a : K → Coord K}
  (f : c.Funded w P W σ b)

include f

theorem wage : 0 ≤ W + 2 * σ := by rarith [f.width, f.yaw]

theorem pitch : 10 * (W + 2 * σ) ≤ c.pitch := f.limit.trans f.spun.ζ_hi

theorem lo : W + 2 * σ ≤ c.fee := by
  rarith [wage f, pitch f, f.spun.pattern.fee_ge]

theorem hi : c.fee ≤ b / 16 := by
  rarith [f.spun.cut_ge, f.pays, f.spun.pattern.fee_pos]

theorem cost : W ≤ b := by rarith [f.width, f.yaw, lo f, hi f]

theorem size_cash : Cash W (b / 16) (fun _ => size c) := by
  have k := (Spring.low_unit f.spun.pattern.regular).mul (exact_sign (c := c.toCoil)).2
  have h : Low (b / 16) (size c) := k.mono (by
    rarith [hi f, f.spun.pattern.fee_ge, Tether.cost_scale f.spun.pattern, f.spun.pattern.cost_pos])
  obtain ⟨_, hp⟩ := exists_exact h.ne_zero
  exact ⟨h, (Steady.const hp.price).clear hp.2⟩

theorem point (v x) (hx : Stave.Bright ((w v).chart.pad x)) :
    c.Sees (W + 2 * σ) (fun _ => x) := by
  have legal : (w v).chart.Legal := f.standard.chart.legal v
  obtain ⟨a, rfl, ha⟩ := Tether.bright_lift legal hx
  have hw := wavy f.spun.toTuned (f.holds v) ha.pos
  obtain ⟨u, hu, he⟩ := reach f.spun.toTuned (f.holds v) hw
  exact ⟨_, Echo.Pose.constant hu, fun _ _ => he⟩

theorem walk [ArcTheory] [ElemTheory] (see : c.Sees (W + 2 * σ) x)
    (t : touches (w ∘ v) x) :
    ∃ u y a, Walk c (W + 2 * σ) (w ∘ v) x u y a :=
  Walk.exists_walk f.spun (wage f) (by linarith only [wage f, pitch f])
    (fun _ => f.holds _) (fun _ => f.standard.chart.legal _) see t

variable (s : Walk c (W + 2 * σ) (w ∘ v) x u y a)
include s

theorem healthy : ∀ t ∈ delta, Healthy (CartG c x t) :=
  fun _ ht => f.healthy _ _ (s.bright ht)

variable [StaffTheory] [MeridianTheory]

theorem det : Low 0 (Mer.N c.b (u 0)).det :=
  Spring.low_N s.sweep.regular (s.sweep.band zero_mem_delta)
    (by
      have e : x 0 = c.b.pocketChart (u 0) := s.cart zero_mem_delta
      rw [← e]; exact (healthy f s 0 zero_mem_delta).price)

theorem competent [Finite ρ] [ChartTheory] :
    Walk.Competent c W (W + 2 * σ) (w ∘ v) x u y a := by
  refine ⟨s, by rarith [f.width, f.yaw, f.limit], ?_, det f s⟩
  rw [← s.warp 0]
  have k := f.standard
  exact ⟨_, _, _, (k.warp.warpVision k.nonneg k.nonneg).rich _⟩

variable [ArcTheory] [ElemTheory] [PocketTheory]

theorem pace : Pace (W + 2 * σ) (CartG c x) := by
  have m : Steady (W + 2 * σ) 0 (c.b.gPocket ∘ u) :=
    ⟨s.sweep.metric_arc,
     fun _ ht => Spring.price_metric s.sweep.regular (s.sweep.band ht),
     fun _ ht => by rw [zero_add]; exact s.sweep.metric_high ht⟩
  have n := s.frame.mat_inv s.wage (det f s)
  have k := (n.transpose.mmul m).mmul n
  rw [add_zero, add_zero] at k
  refine ⟨healthy f s, k.congr (fun t ht => ?_)⟩
  have hd := s.frame.det.low s.wage (det f s) t ht
  have h := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.ne_zero)
  simp only [CartG, Function.comp_apply] at h ⊢
  rw [← ((StaffTheory.line s.sweep.regular).bars (s.sweep.band ht)).basis, s.cart ht,
    mul_assoc, mul_assoc (_ * _) _ _, h, mul_one, ← mul_assoc,
    ← Matrix.transpose_mul, h, Matrix.transpose_one, one_mul]
  rfl

omit [StaffTheory] [MeridianTheory] [ElemTheory] [PocketTheory] in
theorem precision :
    Steady (c.fee + W) 0 (fun t => arrow c.toCoil y (a t)) := by
  have k := (Steady.const (mirror_price c.toCoil)).mulVec (s.extra s.start.vel)
  have m := (Steady.const (Tether.price_sign c.toCoil)).smul k
  simp only [mirror_mulVec, zero_add] at m
  exact m.weaken (by rarith [f.limit, f.yaw, f.width])

/-- Lower and write a direction. -/
theorem write {V : K → K4} {A : K → K} (cash : Cash W (b / 8) A)
    (e : ∀ t ∈ delta, V t = A t • (Mer.N c.b (u t) *ᵥ arrow c.toCoil y (a t))) :
    code c W σ b x (fun t => CartG c x t *ᵥ V t) := by
  refine ⟨u, _, A, {
    width := f.width
    yaw := f.yaw
    lo := by rarith [lo f, f.width]
    hi := by rarith [hi f, f.standard.nonneg]
    dilation := Spring.red s.sweep.regular
    pace := pace f s
    frame := s.frame
    det := det f s
    precision := precision f s
    factor := cash
    script t ht := script (s.site t ht) (s.peer ht) (s.cart ht) (e _ ht)
    axial := ?_
    band := s.sweep.band
    lift := s.cart
    notch := ⟨y, a 0, s.start, s.peer zero_mem_delta, ?_, rfl⟩
  }⟩
  · rw [Function.comp_apply, s.start.axial (s.peer zero_mem_delta)]
    exact (s.start.q_price.high (by rarith [pitch f, f.width, s.start.valid.pitch_pos])).neg
  · rw [← light (s.held 0)]
    exact (s.lit _ zero_mem_delta).1.pos

omit f [MeridianTheory] [ElemTheory] [PocketTheory] in
theorem dif {t} (ht : t ∈ delta) :
    difZ ((w ∘ v) t).chart.pos (a t) (0, 1) =
      size c • (Mer.N c.b (u t) *ᵥ arrow c.toCoil y (a t)) := by
  rw [difZ_pos s.start.tuned (s.held _) s.start.center (s.site t ht).wavy
      (s.sweep.band ht) (s.position ht),
    arrow, Matrix.mulVec_smul, smul_smul, size, mul_assoc, sign_mul_sign, mul_one]
  rfl

theorem later (z) {d} (lit : Lit arc x (fun t => ((w ∘ v) t).chart) d) :
    code c W σ b x (fun t => CartG c x t *ᵥ last ((w ∘ v) t) z (d t)) := by
  apply write f s ((size_cash f).weaken (by rarith [f.standard.nonneg]))
  intro t ht
  rw [(s.held t).last s.start.tuned, ← dif s ht, (s.legal t).deck_dif (b := a t)]
  obtain ⟨kd, ed⟩ := lit t ht
  obtain ⟨ka, ea⟩ := s.lit t ht
  exact ⟨kd.pos, ka.pos, ed.trans ea.symm⟩

variable [Finite ρ] [ChartTheory]

theorem earlier :
    code c W σ b x (fun t => CartG c x t *ᵥ (ruling ((w ∘ v) t)).velocity (x t)) := by
  have k := competent f s
  have cs := (Cash.mk' k.stretch k.stretch_low).mul (size_cash f) f.width
  apply write f s (cs.weaken (by rarith [hi f]))
  intro t ht
  obtain ⟨l, e⟩ := s.lit t ht
  rw [← e, ← smul_smul, ← dif s ht]
  exact earlier_speed f.standard l.pos

theorem reading [Jump] : Reading code c W σ b (w ∘ v) x where
  moves := s.moves
  quiet := s.quiet_pad
  bright _ ht := s.bright ht
  sees := by
    have k := competent f s
    exact ⟨a, s.lit, k.range, k.stretch, k.snap⟩
  earlier := earlier f s
  later z _ := later f s z

end ProbeWalk

theorem reader [StaffTheory] [MeridianTheory] [PocketTheory] [Locate] [ArcTheory]
    [ElemTheory] [Jump] [ChartTheory] :
    Reader code where
  minor h := by obtain ⟨_, _, _, s⟩ := h; exact s.minor
  cash := stamp_cash
  cost := ProbeWalk.cost
  point := ProbeWalk.point
  shift f _ _ see meet _ arc d := by
    obtain ⟨_, _, _, s⟩ := ProbeWalk.walk f see meet
    exact s.sees f.pays arc d
  read f _ _ see meet := by
    obtain ⟨_, _, _, s⟩ := ProbeWalk.walk f see meet
    exact ProbeWalk.reading f s

end Pair
end

section

open ZoomCalc T.Glide

theorem pairTheory [StaffTheory] [MeridianTheory] [PocketTheory] [Locate]
    [ArcTheory] [ElemTheory] [Jump] [DSL.ChartTheory] [Silo.Tabs.Theory] :
    Pair :=
  Pair.reduce ⟨_, Pair.reader⟩ Pair.lantern

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.pairTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
