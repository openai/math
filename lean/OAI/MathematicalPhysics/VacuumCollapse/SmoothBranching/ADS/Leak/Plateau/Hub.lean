module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau.Surface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPISign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIXbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLeakCellsCombPrincipal

/-!
# Preview and multiplier turn

This is the preparation for the nonlinear gradient estimates.
Following ADS Y leak: we work on the pair and pass from a backup
representation all the way through the work seams.

* `Depot`, `warehouse`: broad preview in the budgets of this comparison.
* `Engine.turn`: the probes into the gradient. The hub of a turn
  is spectral: on the elliptic slots take a simple high-pass
  signed in temporal frequency; on the wave slots take the
  transported wave high-pass signed by sense. The signs agree
  in the wave cone.
* For the multiplier, the hub is wrapped in time weighting and
  rotation by the imaginary unit (and a reality flip to convert the
  Hermitian pairing into our bilinear one).
* The probes for the sliced and through-seam work obey budgets
  gotten respectively from the current memo and from the tight
  preview. Compatibility with red frequencies (essential when
  doing work much more accurately than individual linear probes):
  above red, both types of probe can be delivered by the same
  operation "chirp then multiply by a clock", the model we already
  analyzed for quadratic work.

## Charges for the broad preview

A wager with very small floor bounds the leakage score on the pair.
Take a meter witness on a pane, giving a local **weak** approximation
in boot bandwidths. This file passes to stronger norms. A packet of
local estimates is then calculated. Both for the original and for
the sliced pair: the same boot-width reference point works for both.

Crucially, we need a bill small enough for nonlinear error terms,
even compared to the wager floor! Interpolating the weak costs
with coarse derivative bounds works: we have smallness relative
to very high powers of the local frequency. There are two reasons
for this: either the time weight is still high, and then the leakage
score gives very small weak costs; or it's low, in which case we're
already in a regime of rather low frequencies.

We get the reference point for each pane as-is from the meter,
but to show it works also for the sliced pair we run a saturation
argument, using the leakage approximation on the halo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Auction

section
open Ultra Micro RM Years Action

open Front
open scoped Years.TimePrice

variable [Request] [Design]

section
variable [Moment] [Tempo] [Horizon]

/-- Crude powers of the top frequency, to budget secant errors. -/
def freight (i : Pane) : ℝ := P (mark i) ^ ((Years.D : ℝ) ^ 2)

/-- Our sharp bill, for weak fares. -/
def bill (f : ℝ) (i : Pane) : ℝ := min (m ^ (0.02 : ℝ)) (f / W (mark i))

/-- The floor we can afford on several derivatives. -/
def grub (f : ℝ) (i : Pane) : ℝ := bill f i ^ (0.72 : ℝ)

end

variable [Scene] [Pace] [Span]

section
attribute [local price_def] grub

section
variable [Timing] [GoodSpan] (i : HPane)

theorem freight_large : 1 ≲[faint] freight i := by
  unfold freight; price [P_large (mark i)]

theorem freight_poly : freight i ≐[coarse] 1 := by
  unfold freight; price [Timing.P_lower (mark i), Timing.P_upper (mark i), coarse_m]

theorem freight_big : P (mark i) ^ (100000:ℝ) ≲[faint] freight i := by
  unfold freight; price [P_large (mark i)]

theorem P_freight : P (mark i) ≲[faint] freight i := by
  unfold freight; price [P_large (mark i)]

theorem freight_ok : Allowance i (freight i) :=
  ⟨freight_large i, freight_poly i, by price [freight_big i, P_large (mark i)]⟩

theorem W_small : Ev (W (mark i) ≤ 2 / m) := by
  price [Timing.W_amp (mark i), Timing.amp_lower (mark i), Timing.mu_lower (mark i)]

theorem W_lane : W (mark i) ≲[coarse] 1 := by price [W_small i, coarse_m]

theorem W_poly (hi : Significant i) : W (mark i) ≐[coarse] 1 := ⟨W_lane i, hi⟩

omit [Timing] [GoodSpan] in
theorem W_moot (hi : ¬ Significant i) : W (mark i) ≺[coarse] 1 := by
  unfold Significant at hi
  aprice [hi]

theorem brim_hi : brim (mark i) ≲[faint] m ^ (0.02:ℝ) := by
  unfold brim; price [Timing.amp_upper (mark i)]

theorem brim_lo : m ≲[faint] brim (mark i) := by
  unfold brim; price [Timing.amp_lower (mark i), Timing.mu_lower (mark i)]

theorem brim_poly : brim (mark i) ≐[coarse] 1 := by
  price [brim_hi i, brim_lo i, faint_le, coarse_m]

theorem brim_le : brim (mark i) ≲[faint] 1 := by price [brim_hi i]

variable {i} {j : HPane}

theorem brim_halo (h : Halo i j) : brim (mark i) ≲[faint] brim (mark j) := by
  have hd := Timing.drift (mark i) (mark j) (by
    change Ev (arc _ _ ≤ _)
    unfold Halo at h
    price [h])
  have ha := hd.mono fun g => g.2.2.1
  unfold brim; price [ha]

end

structure Tight (f : Hy ℝ) : Prop where
  plus : Ev (0 < f)
  regular : f ≐[coarse] 1
  tiny : f ≲[faint] m ^ ((Years.D : ℝ)^30)

namespace Tight

variable {f : Hy ℝ} (hf : Tight f) (i : HPane)
include hf

theorem bill_pos : Ev (0 < bill f i) := by unfold bill; price [hf.plus]

theorem grub_pos : Ev (0 < grub f i) := by aprice [hf.bill_pos i]

theorem tail : W (mark i) * bill f i ≲[faint] f := by unfold bill; price [hf.plus]

theorem bill_hi : bill f i ≲[faint] m ^ (0.02:ℝ) := by unfold bill; price [hf.plus]

theorem bill_poly [Timing] [GoodSpan] : bill f i ≐[coarse] 1 := by
  unfold bill
  price [hf.regular, hf.plus, W_lane i, coarse_m]

theorem grub_poly [Timing] [GoodSpan] : grub f i ≐[coarse] 1 := by
  aprice [hf.bill_poly i, hf.bill_pos i]

theorem bill_halo [RatioAPI] [GoodSpan] {i j : HPane} (h : Halo i j) :
    bill f i ≲[faint] bill f j := by
  unfold bill
  price [hf.plus, RatioAPI.W_flow.halo h]

theorem grub_halo [RatioAPI] [GoodSpan] {i j : HPane} (h : Halo i j) :
    grub f i ≲[faint] grub f j := by
  aprice [hf.bill_halo h, hf.bill_pos i, hf.bill_pos j]

variable [Timing] [GoodSpan]

theorem close : W (mark i) * grub f i ≲[faint] N ^ (-eps) := by
  price [hf.tail i, hf.bill_pos i, hf.tiny, W_small i]

theorem warm (h : Ev (1 ≤ W (mark i))) : grub f i ≲[faint] brim (mark i) := by
  price [h, hf.bill_pos i, hf.tail i, hf.tiny, brim_lo i]

/-- Our choice of sharp bill decays very rapidly compared with the
top frequency, even where the time weight turns off. -/
theorem gain : freight i ^ 300 * bill f i ≲[faint] m ^ (0.01:ℝ) := by
  by_cases h : Ev (1 ≤ W (mark i))
  · unfold freight
    price [h, hf.tail i, hf.tiny, Timing.P_upper (mark i)]
  · have s := Timing.low (mark i) (by price [h, Timing.mu_upper (mark i)])
    unfold freight
    price [s, hf.bill_hi i]

theorem spare : freight i ^ 30 * grub f i ≲[faint] credit := by
  unfold credit
  price [hf.gain i, hf.bill_pos i, freight_large i]

theorem square :
    W (mark i) * (freight i ^ 30 * grub f i ^ 2) ≲[faint] credit * f := by
  unfold credit
  price [hf.gain i, hf.bill_pos i, hf.tail i, freight_large i]

theorem cube :
    W (mark i) ^ 2 * (freight i ^ 30 * grub f i ^ 3) ≲[faint] credit * f ^ 2 := by
  unfold credit
  price [hf.gain i, hf.bill_pos i, hf.tail i, freight_large i]

end Tight
end

omit [Pace] [Span] in
theorem credit_le : credit ≲[faint] 1 := by unfold credit; price []

namespace Tight
variable [Timing] [GoodSpan] {f : Hy ℝ} (hf : Tight f) (i : HPane)
include hf

theorem small : grub f i ≲[faint] P (mark i) ^ (-100000:ℝ) := by
  price [hf.spare i, freight_large i, freight_big i, credit_le]

theorem saving :
    W (mark i) * grub f i ^ 2 ≲[faint] f * P (mark i) ^ (-100000:ℝ) := by
  price [hf.square i, freight_large i, freight_big i, credit_le]

theorem affordable : grub f i ≲[faint] freight i := by
  aprice [hf.spare i, freight_large i, credit_le]

end Tight

/-! ## Packages -/

variable [Kit]

abbrev Broad {I : Type} (i : HPane) (x : Hy (CField I)) : Prop :=
  Bw (bootL (mark i)) (bootP (mark i)) x

/-- The meter representative z for x at the pane i. -/
structure Package (i : HPane) (f : Hy ℝ) (x z : Hy RunField) : Prop where
  around : Around z i
  aligned : Ev (Aligned 0.04 z)
  broad : Broad i z
  bz : Beacon 27 z
  big : Ticket (.sob 27) faint z (freight i)
  cap : Ticket .strong faint z (brim (mark i))
  weak : Ticket .weak faint (Wide i x - z) (bill f i)
  good : Ticket (.sob 6) faint (Wide i x - z) (grub f i)

/-- Passing a seam: w is the slice but only the properties are needed
in most arguments. -/
structure Depot (i : HPane) (f : Hy ℝ) (u : Slide) (x w z : Hy RunField) : Prop
    extends Package i f x z where
  fee : Tight f
  ax : Ev (Aligned 0.01 x)
  bx : Beacon 27 x
  aw : Ev (Aligned 0.02 w)
  bw : Beacon 27 w
  cap_w : Ticket .strong faint (Wide i w) (brim (mark i))
  dim_w : Dim (seam u (mark i)) (Wide i w)
  loud_d : Loud (seam u (mark i)) (Wide i (x - w))
  weak_d : Ticket .weak faint (Wide i (x - w)) (bill f i)
  good_d : Ticket (.sob 6) faint (Wide i (x - w)) (grub f i)

namespace Depot
variable [RoughAPI] {i : HPane} {f : Hy ℝ} {u : Slide}
  {x w z : Hy RunField} (h : Depot i f u x w z)
include h

theorem good_w : Ticket (.sob 6) faint (Wide i w - z) (grub f i) := by
  simpa only [map_sub, sub_sub_sub_cancel_left] using h.good.sub h.good_d

theorem weak_w : Ticket .weak faint (Wide i w - z) (bill f i) := by
  simpa only [map_sub, sub_sub_sub_cancel_left] using h.weak.sub h.weak_d

omit [RoughAPI] in
theorem tail_cost : W (mark i) * weakSize (Wide i (x-w)) ≲[faint] f := by
  aprice [h.weak_d.size, h.fee.tail i]

end Depot

/-! ## From the wager to packages -/

structure Stock (x : Hy RunField) : Prop where
  aligned : Ev (Aligned 0.01 x)
  beacon : Beacon 27 x
  cap (i : HPane) : Ticket .strong faint (Wide i x) (brim (mark i))
  high (i : HPane) : Ticket (.sob 27) faint (Wide i x)
    (mu (mark i) * P (mark i) ^ (Years.D + 120))

variable {x : Hy RunField} {f : Hy ℝ}

section
omit [Kit]
variable [Timing] [GoodSpan] (i : HPane)

theorem stock_poly : mu (mark i) * P (mark i) ^ (Years.D + 120) ≐[coarse] 1 := by
  have hp : P (mark i) ≐[coarse] 1 := by
    price [Timing.P_lower (mark i), Timing.P_upper (mark i), coarse_m]
  price [Timing.mu_lower (mark i), Timing.mu_upper (mark i), coarse_m, hp]

theorem stock_cold (h : ¬ Ev (1 ≤ W (mark i))) :
    bootP (mark i)^27 * (mu (mark i) * P (mark i) ^ (Years.D + 120)) ≲[faint] brim (mark i) := by
  have hk : Ev (amp (mark i) = mu (mark i) * P (mark i) ^ (Years.D + 500)) := by
    have low := Timing.amp_upper (mark i)
    unfold amp at *
    price [h, low]
  unfold bootP brim
  price [hk, Timing.P_lower (mark i)]

end

section
variable [RoughAPI] [SplitAPI] [ConAPI] [JointAPI]

theorem stock [AlignedAPI] [Dial] [Fleet] [Cargo] [Tow] [Null.Tie] [Voyage] [Shot]
    (hx : Manifest) : Stock pairX := by
  have h (i : HPane) := Ticket.of_cone (k := 27) (by norm_num)
    (hx.aligned.mono fun g => (g.aligned_Wide i).cone) ((hx.wideX i).lower (by price []))
  exact ⟨hx.aligned,
    Ticket.of_cone (by norm_num) (hx.aligned.mono fun g => g.cone) (hx.motifX.lower (by price [])),
    fun i => .of_dn (h i).ok (hx.cap i), h⟩

variable [GraphAPI] [BandAPI] [Timing] [GoodSpan]

/-- On a local window, meter chooses a reference for x. Its strong
fare stays capped, and a reasonable number of derivatives on the error
fit our tight bill (raised to a power). -/
theorem Stock.package [Meter] [MeterAPI] (hx : Stock x) (hf : Tight f)
    (hs : score x ≲[faint] f) (i : HPane) : ∃ z, Package i f x z := by
  obtain ⟨z, az, cz, bz, hz, wz⟩ := MeterAPI.approximate hx.beacon.ball hx.aligned i
  have hx₀ := hx.cap i
  have hx₁ := hx.high i

  have new {A : Hy ℝ} (h : OBall faint 1 (Wide i x) A) : OBall faint 1 z A :=
    RBall.iff.mpr ⟨bz.fits, hz.trans h.norm⟩
  have zhigh := Ticket.of_cone (by norm_num) (cz.mono fun h => h.cone)
    (bz.motif_amp (new hx₁.ball) (stock_poly i).2 27)

  have hi : Ticket (.sob 27) faint z (freight i) := by
    apply zhigh.mono
    unfold freight bootP
    price [Timing.P_lower (mark i), Timing.mu_upper (mark i)]
  have big : Ticket (.sob 27) faint (Wide i x - z) (freight i) := by
    refine (hx₁.mono ?_).sub hi
    unfold freight
    price [Timing.P_lower (mark i), Timing.mu_upper (mark i)]

  have weak : Ticket .weak faint (Wide i x - z) (bill f i) := by
    have l2 := hx₀.l2.sub (new hx₀.l2)
    have g := (Ticket.of_l2 big.ok l2).mono (brim_hi i)
    apply Ticket.of_size big.ok
    unfold bill
    price [wz, hs, g.size, hf.plus]

  have good : Ticket (.sob 6) faint (Wide i x - z) (grub f i) := by
    have mid := Ticket.interp (k := 13) big weak (C := bill f i ^ (0.48 : ℝ))
      (by price [hf.gain i, freight_large i, hf.bill_pos i])
    apply Ticket.interp mid weak
    unfold grub
    price [hf.bill_pos i, hf.bill_hi i]

  refine ⟨z, az, cz, bz, (hi.mono_b faint_le).mono (freight_poly i).1, hi, ?_, weak, good⟩
  by_cases hw : Ev (1 ≤ W (mark i))
  · simpa only [sub_sub_cancel] using hx₀.sub (good.strong.mono (hf.warm i hw))
  · exact zhigh.strong.mono (stock_cold i hw)

/-! ## The sliced version -/

variable [GalaxyAPI] [BrightSky] [SplitDeepAPI] [MirrorOK] [PitchAPI] [CombAPI]
  [Sparse] [RatioAPI] [DimAPI] [BaseAPI] [AlignedAPI]

theorem Stock.store [Meter] [MeterAPI] (hx : Stock x) (hf : Tight f)
    (hs : score x ≲[faint] f) (u : Slide) (i : HPane) :
    ∃ z, Depot i f u x (slice u x) z := by
  have pack := hx.package hf hs
  have bx := hx.beacon
  have bw := bx.beacon_slice u
  have split := split_Wide bx.ball hx.aligned i u
  have ag (j : HPane) := agree_Wide j bx.ball
  have ag' (j : HPane) := (tether_slice u).agree (bx.win_Wide j).ball bx.ball (ag j)

  -- Through the slice, away from the broad band.
  have high (j : HPane) (h : Halo i j) :
      ∃ y : Hy RunField, Beacon 27 y ∧ Agree y (x - slice u x) j ∧
        Ticket .weak faint y (bill f i) ∧ Ticket (.sob 6) faint y (grub f i) := by
    obtain ⟨z, p⟩ := pack j
    have q := (bx.win_Wide j).sub p.bz
    refine ⟨_, q.sub (q.beacon_slice u), ?_,
      (p.weak.sub (p.weak.sliced u)).mono (hf.bill_halo h.symm),
      (p.good.sub (p.good.sliced u)).mono (hf.grub_halo h.symm)⟩

    have m := low_slice (by norm_num) p.broad p.around (RatioAPI.boot_lt_seam u (mark j))
      (p.aligned.mono fun g => g.cone)
    refine Agree.trans (.of_moot (m.neg.congr (.of_forall ?_))) ((ag j).sub (ag' j))
    intro; rw [map_sub]; abel

  obtain ⟨z,p⟩ := pack i
  refine ⟨z, p, hf, hx.aligned, bx,
    hx.aligned.mono (fun g => (slice_aligned g u).mono (by norm_num)),
    bw, ?_, split.1, split.2, ?_, ?_⟩
  · exact bw.saturate (brim_poly i).2 (fun j h =>
      ⟨_, (bx.win_Wide j).beacon_slice u, ag' j, ((hx.cap j).sliced u).mono (brim_halo h.symm)⟩)
  · refine (bx.sub bw).saturate (hf.bill_poly i).2 (fun j h => ?_)
    obtain ⟨y, b, a, w, -⟩ := high j h
    exact ⟨y, b, a, w⟩
  · refine (bx.sub bw).saturate (hf.grub_poly i).2 (fun j h => ?_)
    obtain ⟨y, b, a, -, g⟩ := high j h
    exact ⟨y, b, a, g⟩

theorem warehouse [Dial] [Fleet] [Meter] [Tow] [Cargo] [Null.Tie] [MeterAPI]
    [Voyage] [Shot] (hx : Manifest) (hf : Wager f) (u : Slide) (i : HPane) :
    ∃ z, Depot i f u pairX (slice u pairX) z :=
  (stock hx).store ⟨hf.pos, hf.poly, hf.low⟩ hf.score_le u i

end

theorem Depot.preview [Timing] [GoodSpan] [RoughAPI] [SplitAPI] [ConAPI]
    [Dial] [Fleet] [Tow] [Voyage] [Shot] {i : HPane} {u : Slide} {z : Hy RunField}
    (h : Depot i f u pairX (slice u pairX) z) : Preview f i u (grub f i) z :=
  ⟨h.around, h.aligned, h.broad, h.cap.dn, h.good.motif, h.good_w.motif,
    h.fee.grub_pos i, h.fee.grub_poly i, h.fee.small i, h.fee.close i, h.fee.saving i⟩

end

section
open Ultra Micro RM Years Action

open Front

theorem comb_provider [Request] [Design] [Scene] [Pace] [Kit] [GalaxyAPI] [Sparse]
    [RatioAPI] [RoughAPI] [BaseAPI] [MirrorOK] [JointAPI] [BrightSky] [FlashGate] [BandAPI]
    [SpectralAPI] [SymbolAPI] [GraphAPI] : CombAPI :=
  comb_given (fun u => Steady.of_smooth (smooth_comb u) (.of_forall (sense_comb u)))

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Plateau.comb_provider

section
open scoped Extensions.Matrix
open Ultra Micro RM Years Action Front

/-! ## Sign on conical waves -/

section
variable [Period] [JointAPI]

theorem sense_scalar (f : ESU → ℂ) (x : Wave) :
    senseOp (scalarOp f x) = scalarOp f (senseOp x) := by
  rw [← rowFin_senseOp.mul_ap, senseOp_comm_scalarOp, senseOp_diag, MatOp.mul_diag_ap]

theorem sense_chirp {x : Wave} {w} (hw : w < 1) (hx : InCone w x) : senseOp x = chirp x := by
  rw [← hx.fixed, ← rowFin_senseOp.mul_ap, chirp, ← MatOp.diag_mul_ap]
  congr 2
  rw [← cjoint_right (fun _ l _ => Real.sign (tau l))]
  joint_norm
  refine cjoint_congr fun s l m k _ => ?_
  split
  next h =>
    have hs : 0 < s.val * tau l := by
      linarith only [(abs_le.mp h).1, mul_pos (sub_pos.mpr hw) (waveFreq_pos m k)]
    have hs' : Real.sign (tau l) = s.val := by
      cases s
      · exact Real.sign_of_pos (by simpa [Sense.val] using hs)
      · exact Real.sign_of_neg (by simpa [Sense.val] using hs)
    rw [hs']
  · simp

end

/-! ## Tickets for turnovers -/

variable [Request] [Design] [Scene]
variable {I : Type}

section
variable {x : Hy (CField I)} [Swap I]
omit [Request] [Design] [Scene] in
theorem ball_turn {b : Budget} {A : Hy ℝ} (h : OBall b 1 x A) : OBall b 1 (cbar x) A :=
  let ⟨_,h,g⟩ := h
  ⟨_, h.mono (fun h => h.cbar .one), g⟩

theorem moot_turn (h : Moot x) : Moot (cbar x) :=
  let ⟨_,h,g⟩ := h
  ⟨_, h.mono (fun h => h.cbar .one), g⟩
end

theorem Ticket.bar [Kit] [KitBasic] [JointAPI] [BaseAPI] [GraphAPI] [ConAPI]
    {x : Hy RunField} {f : Fare} {b : Budget} {A : Hy ℝ} (h : Ticket f b x A) :
    Ticket f b (cbar x) A := by
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · simp only [wavePart, sumLeft_cbar]
    exact fun s => (h.ok.wave s).mono fun g => g.cbar (.full _)
  · simp only [ellPart, sumRight_cbar]
    obtain ⟨_, g⟩ := h.ok.ell.exists_motif 1 b
    exact g.cbar.conorm
  · cases f <;> simp only [wavePart, sumLeft_cbar]
    · exact ball_turn h.wave
    · exact Budget.Bound.trans
        (.of_ev_eq (filter_all _ => (¡Xr_cbar) _ _ ¡(h.ok.wave 1))) h.wave
    · exact cbar_lane (l := .F) h.wave
  · cases f <;> simp only [ellPart, sumRight_cbar]
    · exact cbar_lane (l := .T) h.ell
    · exact ball_turn h.ell
    · exact h.ell.cbar

abbrev Chime (b : Budget) (f : Hy (ℝ → ℝ)) : Prop := Coeff b 1 fun p => f p.1

variable {b : Budget} {f g : Hy (ℝ → ℝ)}

section
variable [RoughAPI]

theorem Chime.mul' (hf : Chime b f) (hg : Chime b g) : Chime b (f*g) :=
  by simpa only [one_mul] using! hf.mul hg

theorem Chime.coarsen (hf : Chime faint f) : Chime coarse f := hf.mono_budget faint_le

theorem Ticket.tick [Kit] [BaseAPI] [ConAPI] [JointAPI] [GraphAPI] [SymbolAPI]
    {x : Hy RunField} {k : Fare} {A : Hy ℝ} (h : Ticket k b x A)
    (hf : Chime b f) : Ticket k b (clockMul f x) A :=
  h.map
    (.of_steady (.of_smooth hf.ofReal.smooth_scalarOp (.of_forall (senseOp_comm_scalarOp _))))
    (.of_rough hf.ofReal.rough_scalarOp)
    ((clock_left hf h.ok.l2).mono fun e => e.symm)
    ((clock_right hf h.ok.l2).mono fun e => e.symm)

variable [Fintype I]

theorem Chime.omb (hf : Chime b f) : OMB b 1 1 (clockMul (I := I) f) 1 := by
  simpa only [add_zero, Lane.wt_T, SobWt.zero] using
    (hf.ofReal.rough_scalarOp (I := I) (i := .T)).shift.bound 0

theorem Chime.tether [GalaxyAPI] (hf : Chime coarse f) :
    Tether (clockMul (I := I) f) :=
  ⟨deep_scalarOp hf.ofReal.memLp, hf.omb⟩

theorem Chime.flank (hf : Chime faint f) {p : Hy ℝ} (hp : 1 ≺[faint] p) :
    Flank p 1 1 (clockMul (I := I) f) :=
  Flank.of_zero hp (by aprice []) (hf.ofReal.rough_scalarOp (i := .T)) le_rfl

variable [BaseAPI] {x : Hy (CField I)}

theorem Chime.prod (hf : Chime b f) (hg : Chime b g) (hx : BL x) :
    Ev (clockMul f (clockMul g x) = clockMul (f*g) x) := by
  filter_upwards [hf.ofReal.memLp (p := 2), hg.ofReal.memLp (p := 2),
    (hf.omb (I := I)).maps, (hg.omb (I := I)).maps, hx.fits] with _ mf mg u v hx
  rw [← u.mul_ap v hx]
  simp only [clockMul, scalarOp_mul_scalarOp mf mg, Pi.mul_apply, Complex.ofReal_mul]

theorem Chime.bar [Swap I] (hf : Chime b f) (hx : BL x) :
    Ev (clockMul f (cbar x) = cbar (clockMul f x)) := by
  filter_upwards [(hf.omb (I := I)).maps, hx.fits] with _ u hx
  rw [← cbarMat_ap_cbar (.of_mmaps u hx), clockMul,
    Corners.cbarMat_clock (fun p => _)]

omit [Fintype I]

theorem Chime.left (hf : Chime b f) {z : Hy RunField} (hz : BL z) :
    Ev (wavePart (clockMul f z) = clockMul f (wavePart z)) :=
  clock_left hf hz.fits

theorem Chime.right (hf : Chime b f) {z : Hy RunField} (hz : BL z) :
    Ev (ellPart (clockMul f z) = clockMul f (ellPart z)) :=
  clock_right hf hz.fits

end

omit [Request] [Design] [Scene] in
theorem dag_clock [Period] (f : ℝ → ℝ) : (clockMul (I := I) f)† = clockMul f := by
  rw [clockMul, dag_scalarOp]
  simp

/-! ## Hub operators -/

/-- A bounded self-adjoint wheel. -/
structure Spindle (T : Hy (COp I I)) : Prop where
  bop : BOp T
  adj : Ev (T† = T)

namespace Spindle

variable {T : Hy (COp I I)} {x y : Hy (CField I)}

theorem bl (t : Spindle T) (hx : BL x) : BL (T x) := t.bop.bl hx

theorem law (t : Spindle T) (hx : BL x) (hy : BL y) :
    Ev (pair (T x) y = pair x (T y)) := by
  filter_upwards [t.adj, t.bop.maps, hx.fits, hy.fits] with _ ta tm hx hy
  rw [tm.law hx (by simpa using hy), ta]

end Spindle

theorem Chime.spindle [RoughAPI] [Fintype I] (hf : Chime coarse f) :
    Spindle (clockMul (I := I) f) :=
  ⟨hf.omb, .of_forall (dag_clock _)⟩

section
omit [Scene]
variable [Moment] [Tempo] [Horizon]

/-- Wave spindle. -/
def rotor (Q : COp WaveIx WaveIx) := senseOp ⊚ Q

def hub (Q : COp WaveIx WaveIx) : COp RunIx RunIx :=
  sumDiag (rotor Q) twist

end

open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

theorem deep_sense [JointAPI] [BaseAPI] [GalaxyAPI] : Deep senseOp := by
  simp only [senseOp_matrixOp]
  exact deep_matrixOp (.of_forall (MeasureTheory.memLp_const _))

variable [Pace] [Kit] [Span]
variable {a : Slide} {Q : Hy (COp WaveIx WaveIx)}

structure Engine (a : Slide) (Q : Hy (COp WaveIx WaveIx)) : Prop where
  ok : WaveOK none a Q
  gear : Balanced faint Q
  sense : BOp senseOp
  bal : Balanced faint (rotor Q)
  stab {b : Budget} : faint ≤ b → Stable b twist
  wave : Spindle (rotor Q)
  ell : Spindle twist
  tie : Tether (hub Q)

theorem Engine.make [JointAPI] [BaseAPI] [GraphAPI] [RoughAPI] [SymbolAPI]
    [GalaxyAPI] [FlashGate] [SplitDeepAPI] [GoodSpan] [RatioAPI] [Sparse] [ConAPI]
    (h : WaveOK none a Q) : Engine a Q := by
  have s := Balanced.of_steady (steady_senseOp faint)
  have q : Balanced faint Q := ⟨h.ob, h.Xbound⟩
  have r := s.compose q
  have dt : Tether twist := ⟨deep_twist, (stable_twist faint_le).l2⟩
  have ds : Tether senseOp := ⟨deep_sense, s.l2.mono faint_le⟩
  have dr := ds.compose (T := Q) ⟨h.deep, q.l2.mono faint_le⟩
  refine ⟨h, q, ds.bop, r, fun l => stable_twist l, ⟨dr.bop, ?_⟩,
    ⟨dt.bop, .of_forall dag_twist⟩, dr.diag dt⟩
  filter_upwards [h.comm_S, h.adj] with _ c e
  rw [rotor, MatOp.dag_mul, dag_senseOp, e, ← c]

namespace Engine
variable (e : Engine a Q) {i : HPane} {p : Hy ℝ}
include e

theorem spindle : Spindle Q := ⟨e.gear.l2.mono faint_le, e.ok.adj⟩
theorem tether : Tether Q := ⟨e.ok.deep, e.spindle.bop⟩

variable {x : Hy RunField}

theorem left (hx : BL x) :
    Ev (wavePart (hub Q x) = rotor Q (wavePart x)) :=
  diag_wave _ e.wave.bop.maps hx.fits

theorem right (hx : BL x) :
    Ev (ellPart (hub Q x) = twist (ellPart x)) :=
  diag_ell _ e.ell.bop.maps hx.fits

theorem ticket [RoughAPI] [ConAPI] {k : Fare} {A : Hy ℝ}
    (hb : faint ≤ b) (hx : Ticket k b x A) : Ticket k b (hub Q x) A :=
  hx.diag (e.bal.mono hb) (e.stab hb)

variable [DimAPI] [BandAPI] [RatioAPI] [GoodSpan]

section
variable {y : Hy Wave}

theorem dim_lo (hy : BL y) (ha : Around y i) (hf : Full y) :
    Dim (bootP (mark i)) (y - Q y) :=
  (Dim.of_bw (e.ok.smooths hf hy ha).bw).mono
    (RatioAPI.wheel_lt_boot a (mark i)).bound

theorem high_raw [GalaxyAPI] [BrightSky]
    (hy : BL y) (ha : Around y i) (hf : Full y) (hl : Loud p y)
    (hp : bootP (mark i) ≺[faint] p) : Moot (Q y - y) := by
  have hd := hy.sub (e.spindle.bl hy)
  have lo := e.dim_lo hd (ha.sub (e.tether.around hy ha)) (e.ok.smooths hf hy ha).full

  have eqn : Ev (‖pair ((y-Q y) - Q (y-Q y)) y‖ = wnorm 1 (y-Q y)^2) := by
    filter_upwards [e.spindle.law hd hy, hd.fits] with _ h hd'
    rw [pair_sub_left, h, ← pair_sub_right, hd'.pair_self,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have tiny := lo.gap hl hp (hd.sub (e.spindle.bl hd)) hy
  have m : Moot (y - Q y) := RBall.iff.mpr ⟨hd.fits, (by
    have : wnorm 1 (y-Q y) ≺[coarse] 1 := by aprice [tiny, eqn]
    exact this.little)⟩
  simpa only [neg_sub] using m.neg

theorem dim_rotor [JointAPI]
    (hy : BL y) (ha : Around y i) (hf : Full y) (hd : Dim p y)
    (hp : bootP (mark i) ≲[faint] p) : Dim p (rotor Q y) := by
  have hw : Dim p (Q y) := by
    simpa only [sub_sub_cancel] using hd.sub ((e.dim_lo hy ha hf).mono hp)
  simp only [rotor, rowFin_senseOp.mul_ap]
  refine hw.dim_op (e.spindle.bl hy) e.sense (.of_forall ?_)
  intro _ j k h
  rw [senseOp_diag, MatOp.diag_get] at h
  classical
  rw [unit_apply] at h
  split at h
  · subst k; rfl
  · exact (h (mul_zero _)).elim

end

variable [JointAPI] [GalaxyAPI] [BrightSky] [SplitDeepAPI]

theorem dim (hx : BL x) (ha : Around x i) (hf : Valid x)
    (hd : Dim p x) (hp : bootP (mark i) ≲[faint] p) : Dim p (hub Q x) := by
  obtain ⟨hw, he⟩ := dim_parts.mp hd
  exact dim_parts.mpr ⟨(e.dim_rotor (bop_left.bl hx) (Tether.left.around hx ha)
    hf.wave hw hp).congr (filter_all _ => (¡(e.left hx)).symm),
    (preserve_twist (bop_right.bl hx) he ((boot_big (mark i)).bound.trans hp)).congr
      (filter_all _ => (¡(e.right hx)).symm)⟩

theorem high [RoughAPI] [BaseAPI]
    (hf : Chime faint f)
    (hx : BL x) (ha : Around x i) (hc : Ev (InCone 0.5 (wavePart x)))
    (hv : Valid (clockMul f x))
    (hl : Loud p x) (hp : bootP (mark i) ≺[faint] p) :
    Moot (hub Q (clockMul f x) - clockMul f (chirp x)) := by
  have hy := hf.coarsen.tether.bl hx
  have ay := hf.coarsen.tether.around hx ha
  have fl := hf.flank (I := RunIx) (boot_big (mark i))
  obtain ⟨lw, le⟩ := loud_parts.mp (fl.loud₀ hp hx hl)
  rw [moot_parts]
  constructor
  · -- wave: sign on the input
    have m := e.sense.moot (e.high_raw (bop_left.bl hy)
      (Tether.left.around hy ay) hv.wave lw hp)
    refine m.congr ?_

    filter_upwards [e.left hy, hf.left hx, hf.left (BOp.bl omb_chirp hx), hc] with _ l h k c
    rw [map_sub, map_sub, l, rotor, rowFin_senseOp.mul_ap, k, chirp_wave,
      ← sense_chirp (by norm_num) c]
    congr 1
    rw [h, clockMul, sense_scalar]
  · have m := high_twist (bop_right.bl hy) (Tether.right.around hy ay) le hp
    have n := (moot_parts.mp (fl.chirp_comm₀ hp hx hl)).2
    refine (m.sub n).congr ?_
    filter_upwards [e.right hy] with _ r
    rw [map_sub, chirp_ell, sub_sub_sub_cancel_right, map_sub, r]

end Engine

/-! ## Killing low bands -/

namespace Engine
variable [GoodSpan] [RatioAPI] [BandAPI] [RoughAPI] [GalaxyAPI] [BrightSky]
variable (e : Engine a Q) {i : HPane} {a' : Slide}

include e in
omit [GoodSpan] [RatioAPI] in
theorem low_wave [JointAPI] (hf : Chime faint f) (h : a' < a)
    {y : Hy Wave} (ha : Around y i) (hb : Fine none a' i y) :
    Moot (rotor Q (clockMul f y)) := by
  simp only [rotor, rowFin_senseOp.mul_ap]
  exact e.sense.moot (e.ok.kills h (hb.rough₁ hf.ofReal.rough_scalarOp)
    (hf.coarsen.tether.around hb.oball ha))

variable [DimAPI]

omit [Kit] in
theorem low_ell (hf : Chime faint f)
    {y : Hy EllField} (ha : Around y i) (hb : LeanBw a' i y) :
    Moot (twist (clockMul f y)) :=
  low_twist (BOp.bl hf.coarsen.omb hb.oball)
    (hf.coarsen.tether.around hb.oball ha)
    (.of_bw (hb.rough₁ hf.ofReal.rough_scalarOp)) (RatioAPI.wheel_lt_boot a' (mark i))

include e in
theorem low [JointAPI] [SplitAPI] [SplitDeepAPI] [BaseAPI]
    (hf : Chime faint f) (h : a' < a)
    {x : Hy RunField} (ha : Around x i) (hb : LeanBw a' i x)
    (hc : Ev (Aligned 0.2 x)) :
    Moot (hub Q (clockMul f x)) := by
  have hx := hb.oball
  have hy := BOp.bl hf.coarsen.omb hx
  refine moot_parts.mpr ⟨?_,?_⟩
  · have hw := e.low_wave hf h (Tether.left.around hx ha)
      ((bw_wave hb).full_cone (by norm_num) (hc.mono fun g => g.cone))
    refine hw.congr ?_
    filter_upwards [e.left hy, hf.left hx] with _ g k
    rw [g, k]
  · refine (low_ell hf (Tether.right.around hx ha) (bw_ell hb)).congr ?_
    filter_upwards [e.right hy, hf.right hx] with _ g k
    rw [g, k]

end Engine

/-! ## Turn around the hub -/

section
omit [Request] [Design] [Scene] [Pace] [Span] [Kit]

def roll {I : Type} [Swap I] (x : CField I) : CField I := cbar (Complex.I • x)

theorem roll_sub [Swap I] (x y : CField I) : roll (x-y) = roll x - roll y := by
  simp only [roll, smul_sub, map_sub]

theorem cbar_roll [Swap I] (x : CField I) : cbar (roll x) = Complex.I • x :=
  cbar_cbar _

theorem roll_real_smul [Swap I] (x : CField I) (c : ℝ) :
    roll ((c : ℂ) • x) = (c : ℂ) • roll x := by
  rw [roll, smul_comm Complex.I, cbar.map_smulₛₗ, Complex.conj_ofReal]; rfl

theorem roll_left (x) : wavePart (roll x) = roll (wavePart x) := by
  rw [roll, wavePart, sumLeft_cbar, map_smul]; rfl

theorem roll_right (x) : ellPart (roll x) = roll (ellPart x) := by
  rw [roll, ellPart, sumRight_cbar, map_smul]; rfl

end

section
omit [Scene] [Pace] [Span] [Kit]
variable [Moment] [Tempo] [Horizon]

def ride (Q : COp WaveIx WaveIx) (g f : ℝ → ℝ) (x : RunField) : RunField :=
  roll (clockMul g (hub Q (clockMul f x)))

theorem ride_sub (Q g f x y) :
    ride Q g f (x-y) = ride Q g f x - ride Q g f y := by
  simp [ride, roll_sub]
end

section
omit [Pace] [Span] [Kit]
variable {x y z : Hy (CField I)}

theorem moot_scale {c : Hy ℂ} (h : Moot x) (hc : ‖c‖ ≲[coarse] 1) : Moot (c • x) := by
  simpa only [mul_one] using h.smul hc

theorem moot_link (h : Moot (x-y)) (g : Moot (y-z)) : Moot (x-z) := by
  simpa only [sub_add_sub_cancel] using h.add g

variable [Swap I]

theorem roll_moot (h : Moot x) : Moot (roll x) :=
  moot_turn (moot_scale h (.const _))

theorem Vapor.substitute {c : Hy ℂ} (h : Vapor (cbra x z)) (hz : BL z)
    (hm : Moot (y - c • x)) (hc : ‖c‖ ≲[coarse] 1) : Vapor (cbra y z) := by
  have g := Vapor.cbra_moot hm hz
  simp only [cbra_sub_left, cbra_smul_left] at g
  exact g.of_sub (h.mul hc)

theorem Spindle.test {S T : Hy (COp I I)} (s : Spindle S) (t : Spindle T)
    (hx : BL x) (hy : BL y) (hm : Moot (S (T y))) :
    Vapor (cbra (roll (T (S x))) y) := by
  have hi : BL (roll x) := ball_turn (by
    simpa only [mul_one] using hx.smul (a := Complex.I) (.const _))
  refine (Vapor.cbra_moot' hi hm).congr ?_
  filter_upwards [s.law hx (t.bl hy), t.law (s.bl hx) hy] with _ a b
  rw [cbra, cbra, cbar_roll, cbar_roll, pair_smul_left, pair_smul_left, b, a]
end

namespace Engine
variable [RoughAPI] [BaseAPI] {x : Hy RunField} {i : HPane} (e : Engine a Q)
include e

theorem ride_left (hg : Chime coarse g) (hf : Chime coarse f) (hx : BL x) :
    Ev (wavePart (ride Q g f x) =
        roll (clockMul g (rotor Q (clockMul f (wavePart x))))) := by
  have hy := BOp.bl hf.omb hx
  filter_upwards [hg.left (e.tie.bl hy), e.left hy, hf.left hx] with _ p q r
  rw [ride, roll_left, p, q, r]

theorem ride_right (hg : Chime coarse g) (hf : Chime coarse f) (hx : BL x) :
    Ev (ellPart (ride Q g f x) =
        roll (clockMul g (twist (clockMul f (ellPart x))))) := by
  have hy := BOp.bl hf.omb hx
  filter_upwards [hg.right (e.tie.bl hy), e.right hy, hf.right hx] with _ p q r
  rw [ride, roll_right, p, q, r]

variable [JointAPI]

theorem ride_ticket [GraphAPI] [SymbolAPI] [KitBasic] [ConAPI] {k : Fare} {A : Hy ℝ}
    (hb : faint ≤ b) (hg : Chime b g) (hf : Chime b f) (hx : Ticket k b x A) :
    Ticket k b (ride Q g f x) A := by
  have h := (e.ticket hb (hx.tick hf)).tick hg
  simpa only [one_mul] using! (h.smul (c := Complex.I) (.const _)).bar

variable [BandAPI] [GalaxyAPI] [BrightSky]

theorem ride_wave (hg : Chime faint g) (hf : Chime coarse f) (hx : BL x)
    {y : Hy Wave} {a' : Slide} (h : a' < a) (ha : Around y i) (hb : Fine none a' i y) :
    Vapor (cbra (wavePart (ride Q g f x)) y) := by
  refine (e.wave.test hg.coarsen.spindle (BOp.bl hf.omb (bop_left.bl hx)) hb.oball
    (e.low_wave hg h ha hb)).congr ?_
  filter_upwards [e.ride_left hg.coarsen hf hx] with _ k
  rw [k]

variable [GoodSpan] [RatioAPI] [DimAPI]

omit [JointAPI] in
theorem ride_ell (hg : Chime faint g) (hf : Chime coarse f) (hx : BL x)
    {y : Hy EllField} {a' : Slide} (ha : Around y i) (hb : LeanBw a' i y) :
    Vapor (cbra (ellPart (ride Q g f x)) y) := by
  refine (e.ell.test hg.coarsen.spindle (BOp.bl hf.omb (bop_right.bl hx)) hb.oball
    (low_ell hg ha hb)).congr ?_
  filter_upwards [e.ride_right hg.coarsen hf hx] with _ k
  rw [k]

variable [SplitDeepAPI]

theorem ride_low [SplitAPI]
    (hg : Chime coarse g) (hf : Chime faint f) {a' : Slide} (h : a' < a)
    (ha : Around x i) (hb : LeanBw a' i x) (hc : Ev (Aligned 0.2 x)) :
    Moot (ride Q g f x) :=
  roll_moot (BOp.moot hg.omb (e.low hf h ha hb hc))

variable [ConAPI] [GraphAPI] [SymbolAPI] [SplitAPI] {p : Hy ℝ}

theorem ride_dim (hg : Chime faint g) (hf : Chime faint f)
    (hx : Beacon 0 x) (ha : Around x i) (hd : Dim p x) (hp : bootP (mark i) ≲[faint] p) :
    Dim p (ride Q g f x) := by
  have hy := hx.tick hf.coarsen
  have h := e.dim hy.ball (hf.coarsen.tether.around hx.ball ha)
    hy.ok ((hf.flank (boot_big (mark i))).dim₀ hp hx.ball hd) hp
  have k := (hg.flank (boot_big (mark i))).dim₀ hp (e.tie.bl hy.ball) h
  exact (k.smul (c := Complex.I) (.const _)).dim_cbar

/-- Chirped model of the turn on loud, real data in the cone. -/
theorem ride_high (hg : Chime faint g) (hf : Chime faint f)
    (hx : Beacon 0 x) (ha : Around x i)
    (hc : Ev (InCone 0.5 (wavePart x))) (hr : Ev (cbar x = x))
    (hl : Loud p x) (hp : bootP (mark i) ≺[faint] p) :
    Moot (ride Q g f x - Complex.I • clockMul (g*f) (chirp x)) := by
  have m := e.high hf hx.ball ha hc (hx.tick hf.coarsen).ok hl hp
  have b := BOp.bl omb_chirp hx.ball
  refine (roll_moot (BOp.moot hg.coarsen.omb m)).congr ?_
  filter_upwards [hr, hg.prod hf b, (hg.mul' hf).bar b] with _ r f k
  rw [map_sub, roll_sub, f, ride]
  congr 1
  rw [roll, cbar.map_smulₛₗ, ← k, cbar_chirp, r, map_neg, Complex.conj_I, neg_smul_neg]

end Engine

/-! ## The actual multiplier -/

variable [GoodSpan] [RatioAPI] [RoughAPI]

omit [Kit] in
theorem chimeW : Chime coarse W :=
  (RatioAPI.W_flow.coeff.mono_budget faint_le).mono (by price [coarse_m])

namespace Engine

variable [BaseAPI] (e : Engine a Q) {x : Hy RunField}
include e

omit [BaseAPI] in
theorem trem_map : Ev (MMaps 1 1 (tremor Q)) :=
  filter_all _ => ((¡(e.sense.maps)).mul ((¡(chimeW.omb.maps)).mul
    ((¡(e.spindle.bop.maps)).mul ¡(chimeW.omb.maps)))).smul _

theorem left_rock (hx : BL x) (hr : Ev (cbar x = x)) :
    Ev (wavePart (rock Q x) = cbar (tremor Q (wavePart x))) := by
  have me := e.trem_map.mono fun m => (m.self.cbarMat .one .one).maps
  simp only [rock]
  filter_upwards [diag_wave (cbarMat tremorEll) me hx.fits, hr, e.trem_map,
    (bop_left.bl hx).fits] with _ d r m h
  rw [d, ← cbarMat_ap_cbar (.of_mmaps m h), wavePart, ← sumLeft_cbar, r]

theorem cbar_rock (hx : BL x) (hr : Ev (cbar x = x)) :
    Ev (cbar (wavePart (rock Q x)) = tremor Q (wavePart x)) :=
  (e.left_rock hx hr).mono fun h => by rw [h, cbar_cbar]

theorem right_rock (hx : BL x) (hr : Ev (cbar x = x)) :
    Ev (ellPart (rock Q x) = roll (clockMul W (twist (clockMul W (ellPart x))))) := by
  have hm : Ev (MMaps 1 1 tremorEll) :=
    filter_all _ => ((¡(chimeW.omb.maps)).mul
      ((¡(e.ell.bop.maps)).mul ¡(chimeW.omb.maps))).smul _
  have me := hm.mono fun m => (m.self.cbarMat .one .one).maps
  simp only [rock]
  filter_upwards [diag_ell (cbarMat (tremor Q)) me hx.fits, hr, hm, (bop_right.bl hx).fits,
    (chimeW.omb (I := EllIx)).maps, e.ell.bop.maps] with _ d r m h c t
  have g := cbarMat_ap_cbar (.of_mmaps m h)
  rw [← sumRight_cbar, r] at g
  rw [d, ellPart, g, tremorEll, MatOp.smul_ap, c.mul_ap (t.mul c) h, t.mul_ap c h]
  rfl

theorem ride_real [JointAPI] (hx : BL x) (hr : Ev (cbar x = x)) :
    Ev (ride Q W W x = rock Q x) := by
  filter_upwards [e.ride_left chimeW chimeW hx, e.left_rock hx hr,
    e.ride_right chimeW chimeW hx, e.right_rock hx hr, (chimeW.omb (I := WaveIx)).maps,
    e.spindle.bop.maps, (bop_left.bl hx).fits] with _ l l' r r' c q h
  refine sum_ext (l.trans (Eq.trans ?_ l'.symm)) (r.trans r'.symm)
  rw [tremor, MatOp.smul_ap, rowFin_senseOp.mul_ap, c.mul_ap (q.mul c) h, q.mul_ap c h,
    sense_scalar, rotor, rowFin_senseOp.mul_ap]
  rfl

theorem still [GalaxyAPI] [SplitAPI] (hx : BL x) (hr : Ev (cbar x = x)) :
    Ev ((cbra (ellPart (rock Q x)) (ellFlip (ellPart x))).re = 0) := by
  have s : Spindle ellFlip := ⟨by
    rw [ellFlip]
    exact (bop_left.adj.compose bop_right).add (bop_right.adj.compose bop_left),
    .of_forall dag_ellFlip⟩
  have hy : BL (ellPart x) := bop_right.bl hx
  have hz := chimeW.spindle.bl hy
  have flip : Ev (clockMul W (ellFlip (ellPart x)) = ellFlip (clockMul W (ellPart x))) := by
    have hf := (s.bl hy).fits
    filter_upwards [clock_left chimeW hf, clock_right chimeW hf,
      clock_left chimeW hy.fits, clock_right chimeW hy.fits] with _ u v w k
    apply sum_ext
    · rw [u, ellFlip_ap, sumLeft_sumPair, ellFlip_ap, sumLeft_sumPair, k]
    · rw [v, ellFlip_ap, sumRight_sumPair, ellFlip_ap, sumRight_sumPair, w]
  filter_upwards [e.right_rock hx hr, flip, chimeW.spindle.law (e.ell.bl hz) (s.bl hy),
    e.ell.law hz (s.bl hz), s.law hz (e.ell.bl hz)] with _ rr f c u v
  rw [rr, cbra, cbar_roll, pair_smul_left, c, f, Complex.mul_re]
  simp only [Complex.conj_re, Complex.I_re, Complex.conj_im, Complex.I_im, zero_mul,
    neg_one_mul, zero_sub, neg_neg]
  rw [← Complex.conj_eq_iff_im, conj_pair, v, u, twist_flip]

theorem beacon_rock [JointAPI] [GraphAPI] [SymbolAPI] [KitBasic] [ConAPI] [SplitAPI]
    {k : ℕ} (hx : Beacon k x) (hr : Ev (cbar x = x)) : Beacon k (rock Q x) :=
  (e.ride_ticket faint_le chimeW chimeW hx).congr (e.ride_real hx.ball hr)

end Engine

/-! ## Reconnaissance on one pane -/

section
omit [Kit]

omit [RoughAPI] in
theorem chime_face (i : HPane) : Chime faint (rim W i) := RatioAPI.W_flow.rim_pos i

variable [GalaxyAPI]

omit [Pace] [Span] [GoodSpan] [RatioAPI] in
theorem chime_pane (i : HPane) : Chime faint (paneFn i) :=
  (coeff_paneFn faint i).re

theorem chime_outer (i : HPane) : Chime faint (paneFn i * rim W i) :=
  (chime_pane i).mul' (chime_face i)

omit [GalaxyAPI] [Pace] [Span] [GoodSpan] [RatioAPI] in
theorem Chime.roll [BaseAPI] [Swap I] [Fintype I]
    (hf : Chime b f) {x : Hy (CField I)} (hx : BL x) :
    Ev (clockMul f (Plateau.roll x) = Plateau.roll (clockMul f x)) := by
  have hi : BL (Complex.I • x) := by
    simpa only [mul_one] using hx.smul (a := Complex.I) (.const _)
  simpa only [map_smul, Plateau.roll] using hf.bar hi

end

namespace Engine
variable [BaseAPI] [JointAPI] [GalaxyAPI] [BrightSky] [Timing] (e : Engine a Q)
include e

/-- On an arbitrary pane, in the multiplier applied to x we may
* replace x by its wide version;
* replace W by its value at the mark times the face ratio.

Since W appears twice this last produces the scaling by W².
-/
theorem scout {x : Hy RunField} (hx : BL x) (hr : Ev (cbar x = x)) (i : HPane) :
    Moot (pane i (rock Q x) - (↑(W (mark i)^2) : ℂ) •
      ride Q (paneFn i * rim W i) (rim W i) (Wide i x)) := by
  have hy : BL (Wide i x) := pay_ap (RMB.of_mbd (.of_forall (Wide_narrow i).mbd)) hx
  have ay := around_Wide i hx
  have rm := (chime_face i).coarsen
  have wi : ‖(W (mark i) : ℂ)‖ ≲[coarse] 1 := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    aprice [W_lane i]
  have hw := chimeW.tether (I := RunIx)
  have hz := rm.tether.bl hy
  have gc := hw.agree hx hy (agree_Wide i hx).symm
  have ge := e.tie.agree (hw.bl hx) (hw.bl hy) gc
  have gd := hw.agree (e.tie.bl (hw.bl hx)) (e.tie.bl (hw.bl hy)) ge

  have m₁ := RatioAPI.rim_on RatioAPI.W_flow hy ay
  have m₂ := RatioAPI.rim_on RatioAPI.W_flow (e.tie.bl hz)
    (e.tie.around hz (rm.tether.around hy ay))
  have md := (hw.bop.moot (e.tie.bop.moot m₁)).add (moot_scale m₂ wi)
  simp only [map_sub, map_smul, smul_sub, sub_add_sub_cancel, smul_smul, ← sq,
    ← Complex.ofReal_pow] at md

  have m := (gd.trans (.of_moot md)).moot_pane
  simp only [map_sub, map_smul, pane] at m
  refine (roll_moot m).congr ?_
  filter_upwards [e.ride_real hx hr,
    (chime_pane i).roll (hw.bl (e.tie.bl (hw.bl hx))),
    (chime_pane i).prod (chime_face i) (e.tie.bl hz)] with _ r k p
  rw [← r, roll_sub, ← k, p, roll_real_smul]
  rfl

end Engine

end

open Ultra Micro RM Years Action Front

/-! ## Motion estimates -/

variable [Request] [Design]

section
variable [Moment] [Tempo] [Horizon]

def jab (Q : COp WaveIx WaveIx) (i : Pane) (x : RunField) : RunField :=
  pane i (rock Q x)

def coat (i : Pane) : ℝ → ℝ := paneFn i * rim W i * rim W i

def doublet (i : Pane) : ℂ := ↑(W (mark i)^2) * Complex.I

end

variable [Scene] [Pace] [Kit] [Span]

/-- Pane estimates for the multiplier work. `s` tests the work with
a sliced variation; `t` with a high variation. -/
structure Turn (i : HPane) (f r : Hy ℝ) (u a : Slide) (x w z t s : Hy RunField) : Prop where
  ready (a' : Slide) (hs : a' < a) : ProbeReady i a' u s
  prep : Prepared i u s
  beacon : Beacon 8 t
  near : Near t i
  high : Loud (seam u (mark i)) t
  cost_s (hi : Significant i) : Ticket .strong faint s (W (mark i) * r)
  cost_t (hi : Significant i) : Ticket (.sob 1) faint t (W (mark i)^2 * grub f i)
  gone (hi : ¬ Significant i) : Moot t ∧ Moot s
  close : Moot (t - doublet i • clockMul (coat i) (chirp (Wide i (x-w))))
  lump : ∃ y : Hy RunField,
    Motif 1 y ∧ Ticket .weak faint y (bill f i) ∧ Loud (red i) y ∧
    Dim (red i) (Wide i x - z - (Wide i (x-w) + y)) ∧
    Dim (red i) (s - doublet i • clockMul (coat i) (chirp y))

/-- Only needed at the pane where we analyze the work. -/
structure Echo (i : HPane) (w : Hy RunField) (r : Hy ℝ) : Prop where
  poly : r ≐[coarse] 1
  got (a : Slide) : ∃ y : Hy RunField, Ev (Aligned 0.2 y) ∧ Around y i ∧ LeanBw a i y ∧
    W (mark i) * DNorm (Wide i w - y) ≲[faint] r

variable {i : HPane}

omit [Kit] in
theorem doublet_norm : Ev (‖doublet i‖ = W (mark i)^2) :=
  .of_forall fun {_} => by
    simp [doublet]

variable [GoodSpan] [RatioAPI] [RoughAPI] [GalaxyAPI]

omit [Kit] in
theorem chime_coat : Chime faint (coat i) :=
  (chime_outer i).mul' (chime_face i)

namespace Engine
variable {u a : Slide} {f r : Hy ℝ} {Q : Hy (COp WaveIx WaveIx)}
  (e : Engine a Q)

variable [BrightSky] [FlashGate] [Timing] [BaseAPI] [GraphAPI] [JointAPI]
  [AlignedAPI] [KitBasic] [ConAPI] [SplitAPI] [SplitDeepAPI]
  [BandAPI] [DimAPI] [SymbolAPI] {x w z : Hy RunField}

include e

/-- Build both tests and all cost data. The wide fields `d` (high) and
`b` (sliced) provide the two tests locally via the same operation
`c • R`. Analyze its cost, what it kills, and its approximation
by chirp-clock on high frequencies. -/
theorem turn (h : Depot i f u x w z) (ht : Echo i w r) :
    Turn i f r u a x w z (jab Q i (x-w)) (jab Q i w) := by
  let d : Hy RunField := Wide i (x-w)
  let b : Hy RunField := Wide i w
  let s : Hy RunField := jab Q i w
  let t : Hy RunField := jab Q i (x-w)
  let c : Hy ℂ := ↑(W (mark i)^2)
  let R : Hy (RunField → RunField) := ride Q (paneFn i * rim W i) (rim W i)

  have axw := h.bx.sub h.bw
  have ci : Ev (‖c‖ = W (mark i)^2) := .of_forall fun {_} => by
    dsimp only [c]; simp
  have cc : ‖c‖ ≲[coarse] 1 := by aprice [ci, W_lane i]
  have cw : ‖c‖ ≲[faint] W (mark i)^2 := .of_ev_eq ci

  have bd : Beacon 27 d := axw.win_Wide i
  have bb : Beacon 27 b := h.bw.win_Wide i
  have ad : Around d i := around_Wide i axw.ball
  have ab : Around b i := around_Wide i h.bw.ball
  have al : Ev (Aligned 0.02 (x-w)) :=
    filter_all _ => ((¡(h.ax)).mono (by norm_num)).sub ¡(h.aw)
  have cd : Ev (Aligned 0.5 d) :=
    al.mono fun h => (h.aligned_Wide i).mono (by norm_num)

  have wt := al.mono fun h => h.real
  have ws := h.aw.mono fun h => h.real
  have mt : Moot (t - c • R d) := e.scout axw.ball wt i
  have ms : Moot (s - c • R b) := e.scout h.bw.ball ws i

  have fi := chime_face i
  have gi := chime_outer i
  have beacon {y : Hy RunField} (hy : Beacon 27 y) : Beacon 27 (R y) :=
    e.ride_ticket faint_le gi.coarsen fi.coarsen hy
  have cb {y : Hy RunField} (hy : Beacon 27 y) : Beacon 27 (c • R y) := by
    simpa only [mul_one] using (beacon hy).smul cc
  have ep {y : Hy RunField} (hy : Beacon 27 y) (ay : Around y i)
      (cy : Ev (InCone 0.5 (wavePart y))) (ry : Ev (cbar y = y))
      (ly : Loud (red i) y) :
      Moot (c • R y - doublet i • clockMul (coat i) (chirp y)) := by
    have m := e.ride_high gi fi (hy.lower (by decide)) ay cy ry ly
      (by aprice [boot_gray i, gray_red i])
    simpa only [smul_sub, smul_smul] using! moot_scale m cc
  have close := moot_link mt (ep bd ad (cd.mono fun h => h.cone) (cd.mono fun h => h.real)
    (h.loud_d.mono (red_seam i u).bound))

  have gt := e.beacon_rock axw wt
  have gs := e.beacon_rock h.bw ws
  have bt : Beacon 27 t := gt.win_pane i
  have bs : Beacon 27 s := gs.win_pane i

  have dimR {p : Hy ℝ} {y : Hy RunField} (hy : Beacon 27 y) (ay : Around y i)
      (dy : Dim p y) (hp : bootP (mark i) ≲[faint] p) :
      Dim p (c • R y) :=
    (e.ride_dim gi fi (hy.lower (by decide)) ay dy hp).smul cc

  have sep := RatioAPI.boot_lt_seam u (mark i)
  have prep : Prepared i u s := by
    have l := bs.lower (by decide : 8 ≤ 27)
    refine ⟨l.motif, l.ok.wave, ?_, near_pane i gs.ball,
      dim_transfer (dimR bb ab h.dim_w sep.bound) ?_⟩
    · simpa using l.wave
    · simpa only [neg_sub] using ms.neg
  refine ⟨?_, prep, bt.lower (by decide), near_pane i gt.ball, ?_, ?_, ?_, ?_, close, ?_⟩
  · intro a' ha
    obtain ⟨mw, me⟩ := moot_parts.mp ms
    simp only [map_sub, map_smul] at mw me
    exact ⟨prep, fun _ ar hb =>
      (e.ride_wave gi fi.coarsen bb.ball ha ar hb).substitute hb.oball mw cc,
      fun _ ar hb => (e.ride_ell gi fi.coarsen bb.ball ar hb).substitute hb.oball me cc⟩

  · have ld := h.loud_d.loud_op bd.ball omb_chirp (.of_forall (by
      classical
      intro _ j k h
      rw [chirp, MatOp.diag_get, unit_apply] at h
      split at h
      · subst k; rfl
      · exact (h (mul_zero _)).elim))
    have lt := (chime_coat (i := i)).flank (boot_big (mark i))
      |>.loud₀ sep (BOp.bl omb_chirp bd.ball) ld
    refine loud_transfer (lt.smul (c := doublet i)
      (by aprice [doublet_norm (i := i), W_lane i])) ?_
    simpa only [neg_sub] using close.neg

  · -- The memo bill for the low test
    intro hi
    have hp := W_poly i hi
    obtain ⟨a', ha⟩ := exists_lt a
    obtain ⟨y, al, ar, hb, cost⟩ := ht.got a'
    have hy : Beacon 27 y := Ticket.of_cone (by norm_num)
      (al.mono fun h => h.cone) (hb.motif _)
    have low := e.ride_low gi.coarsen fi ha ar hb al
    have mtiny : Moot (c • R (b-y) - s) := by
      refine ((ms.add (moot_scale low cc)).neg).congr (.of_forall ?_)
      intro
      dsimp only [R]
      rw [ride_sub, smul_sub]
      abel
    have ct : Ticket .strong faint (b-y) (r/W (mark i)) := by
      apply Ticket.of_dn (bb.sub hy).ok
      dsimp only [b]
      price [cost, hp]
    have k := (e.ride_ticket le_rfl gi fi ct).smul cw
    exact (k.mono (by aprice [hp])).transfer (cb (bb.sub hy)) bs mtiny (by aprice [hp, ht.poly])

  · intro hi
    have ct := h.good_d.lower (show 1 ≤ 6 by decide)
    have k := (e.ride_ticket le_rfl gi fi ct).smul cw
    exact k.transfer (cb bd) bt (by simpa only [neg_sub] using mt.neg)
      (by aprice [W_poly i hi, h.fee.grub_poly i])

  · intro hi
    have gone {z v : Hy RunField} (bz : Beacon 27 z) (m : Moot (v - c • R z)) : Moot v := by
      have k := (beacon bz).ball.smul (show ‖c‖ ≲[coarse] ‖c‖ from .rfl)
      obtain ⟨_,hk,g⟩ := k
      have k0 : Moot (c • R z) := ⟨_, hk,
        ((by aprice [g, ci, W_moot i hi] : _ ≺[coarse] 1)).little⟩
      simpa only [sub_add_cancel] using m.add k0
    exact ⟨gone bd mt, gone bb ms⟩

  · -- Remove the lower frequencies before testing skewness.
    -- The reference itself isn't necessarily killed by the motion;
    -- all we care is compatibility above red.
    let r₀ : Hy ℝ := red i
    let y : Hy RunField := (b-z) - lp r₀ (b-z)
    have az : Ev (Aligned 0.5 (b-z)) := filter_all _ =>
      (((¡(h.aw)).aligned_Wide i).mono (by norm_num)).sub
        ((¡(h.aligned)).mono (by norm_num))
    have bz := bb.sub h.bz
    have by' : Beacon 27 y := bz.sub (bz.low_sob r₀)
    have ar := ab.sub h.around
    have ay : Around y i := ar.sub
      ((tether_lp (red_large i)).around bz.ball ar)
    have ly : Loud (red i) y := loud_lp _

    have cy : Ev (InCone 0.5 (wavePart y)) := by
      filter_upwards [az] with _ g
      dsimp only [y]
      rw [map_sub]; exact g.cone.sub (lp_cone _ g.cone)
    have ry : Ev (cbar y = y) := by
      filter_upwards [az] with _ g
      dsimp only [y]
      have row : (lp (I := RunIx) r₀).RowFin := .diag _
      rw [map_sub, ← cbarMat_ap_cbar (.of_rowFin row), bar_lp, g.real]

    have lo : Dim (red i) (lp r₀ (b-z)) := dim_lp (.of_forall (red_pos _))
    have sep' : bootP (mark i) ≲[faint] red i := by aprice [boot_gray i, gray_red i]
    have db : Dim (red i) (b-y) := by
      refine (((Dim.of_bw h.broad).mono sep').add lo).congr (.of_forall ?_)
      intro
      dsimp only [y]; abel

    refine ⟨y, (by'.lower (by decide : 1 ≤ 27)).motif,
      h.weak_w.sub (h.weak_w.low_weak r₀), ly, ?_, ?_⟩
    · refine lo.congr (.of_forall ?_)
      intro
      dsimp only [y,b]
      simp only [map_sub]
      abel
    · refine ((dimR (bb.sub by') (ab.sub ay) db sep').add
        (.of_moot (ms.add (ep by' ay cy ry ly)))).congr (.of_forall ?_)
      intro
      dsimp only [R]
      rw [ride_sub, smul_sub]
      abel
end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau
