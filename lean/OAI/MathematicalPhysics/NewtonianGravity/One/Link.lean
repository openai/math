module

public import OAI.MathematicalPhysics.NewtonianGravity.One.LinkSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Window
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Heard
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special
import OAI.MathematicalPhysics.NewtonianGravity.NC.Discrete
import OAI.MathematicalPhysics.NewtonianGravity.One.ResetTame
import Mathlib.Algebra.Order.Floor.Semifield
import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Player
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.One.Jac
import OAI.MathematicalPhysics.NewtonianGravity.One.Replay

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link
open Problem Filter Set MeasureTheory
open scoped ENNReal FastNormed FastBox FastCoord FastBoxCLM

open NC (Late Cheap Free)
open scoped RealInnerProductSpace

variable {P : Problem}

/-! ### Ellipsoid operations -/

section
open NC (NCInner innerL)
variable {κ α : Type} {S : Late κ α}
  {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NC.Coord E] [NCInner E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NC.Coord F] [NCInner F] [CompleteSpace F]
  {f : α → E →L[ℝ] F}

theorem cheap_dag (h : Cheap S f) : Cheap S (fun i => dag (f i)) := by
  refine .clm fun y hy => ?_
  have hE : (innerL E).IsInvertible :=
    ⟨(InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv, rfl⟩
  refine ((Cheap.innerL (V := E)).clm_inverse_const.clm_apply
      ((Cheap.innerL.clm_apply hy).clm_comp h)).congr ?_
  exact .of_forall fun i => hE.inverse_apply_eq.mpr
    (ContinuousLinearMap.ext fun x => ((f i).adjoint_inner_left x (y i)).symm)

theorem cheap_gram (h : Cheap S f) : Cheap S (fun i => gram (f i)) :=
  h.clm_comp (cheap_dag h)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem cheap_section (h : Cheap S f)
    (hs : ∀ᶠ i in S.l, Function.Surjective (f i))
    (hm : Moderate S.l S.L (fun i => sectionMap (f i))) :
    Cheap S (fun i => sectionMap (f i)) :=
  (cheap_dag h).clm_comp ((cheap_gram h).clm_inverse
    (hs.mono fun _ => gram_invertible)
    (by growth [hm, hs.mono fun _ => norm_inverse_gram_le]))

theorem cheap_ell {a w : α → ℝ} {e : α → Ell E F}
    (h : Shaped S.l a w e) (hw : PowerWindow S a w)
    (hc : Cheap S (fun i => (e i).map)) :
    Cheap S (fun i => (e i).mid) ∧
    Cheap S (fun i => (e i).width) ∧
    Cheap S (fun i => (e i).factor) := by
  have x : Cheap S (fun i => (e i).shape) := Cheap.clm_fst.clm_comp hc
  have u : Cheap S (fun i => (e i).control) := Cheap.clm_snd.clm_comp hc
  have hs := h.surj.mono fun _ hi => Ell.surjective_shape hi
  have t := cheap_section x hs (by growth [h.sec, hw.safe, hw.subscale])
  have v := (cheap_dag u).clm_apply .one
  have wd : Cheap S (fun i => (e i).width) :=
    (v.sub (t.clm_apply (x.clm_apply v))).norm
  refine ⟨u.clm_comp t, wd, wd.mul ((cheap_gram x).det.sqrt.congr ?_)⟩
  refine h.surj.mono fun i hi => ?_
  dsimp only
  rw [← (det_identities hi).1, Real.sqrt_sq (Ell.shapeFactor_pos (Ell.surjective_shape hi)).le]

end

variable {α : Type} {S : Late P.Outer α} {q : α → P.Query}
local notation "A" => fun i => Query.a (q i)
local notation "L" => fun i => Query.L (q i)
local notation "W" => fun i => Query.w (q i)

/-- Prediction with basic readings available at this query. -/
structure Listener (S : Late P.Outer α) (q : α → P.Query) : Prop extends World S.l q where
  hear : Seen S q

namespace Listener

variable (h : Listener S q)
include h

theorem shift (j : ℤ) : Listener S (fun i => (q i).shift j) :=
  ⟨h.toWorld.shift j, h.hear.shift j⟩

theorem pier (s : Side) : Listener S (fun i => (q i).pier s) := by
  cases s
  · exact h
  · exact h.shift 1

theorem win : PowerWindow S A W := h.hear.window_w

theorem subscale : Subscale S.l A S.L := h.win.subscale

theorem subscaleL : Subscale S.l L S.L := h.hear.subscale_L

/-! #### Pulses -/

local notation "N" => (2 * P.period)

theorem run (j : ℕ) : Cheap S (fun i => runM (q i) j) :=
  h.straight.cheap (h.hear.shift j)

omit h in
theorem feed (j : ℕ) : Cheap S (fun _ => FIR.feed N j) := by
  unfold FIR.feed
  split
  · exact .clm fun _ z => z.ofLp_pi.apply _
  · exact .zero

theorem evolve (j : ℕ) : Cheap S (fun i => FIR.evolve N (runM (q i)) j) := by
  induction j with
  | zero => simp only [FIR.evolve]; exact .clm_fst
  | succ j ih =>
    simp only [FIR.evolve]
    exact Cheap.clm_fst.clm_comp ((h.run j).clm_comp
      (ih.clm_prod ((feed j).clm_comp .clm_snd)))

theorem bridge {x y : α → X P × ℝ →L[ℝ] X P} (hx : Cheap S x) (hy : Cheap S y)
    (j : ℕ) :
    Cheap S (fun i => FIR.bridge N (runM (q i)) (x i) (y i) j) := by
  have r : Cheap S (fun i => FIR.response N (runM (q i))) :=
    (h.evolve N).clm_comp .clm_inr
  have u : Cheap S (fun i => FIR.controls N (runM (q i)) (x i) (y i)) :=
    (cheap_section r h.response (h.mod_sec.scale h.subscale)).clm_comp
      (hy.sub ((h.evolve N).clm_comp (Cheap.clm_inl.clm_comp hx)))
  exact ((h.evolve j).clm_comp (hx.clm_prod u)).clm_prod ((feed j).clm_comp u)

theorem cheap_signal (j : ℕ) : Cheap S (fun i => signal (q i) j) := by
  simp only [signal_eq]
  split
  · exact h.bridge .zero .clm_fst _
  split
  · exact .clm_id
  · exact ((h.shift N).shift 1).bridge (Cheap.clm_fst.clm_comp (h.run N)) .zero _

theorem cheap_seed : Cheap S (fun i => seed (q i)) := by
  have r : Free S (fun i => FIR.slot N (q i).i) :=
    (h.hear.idx.intMod (.const _)).intToNat.finMk
  have c (j) : Cheap S (fun _ => (FIR.row j : H P →L[ℝ] X P × ℝ)) := by
    refine .clm fun z hz => ?_
    have w := hz.ofLp_pi
    exact (Cheap.pi (fun i => w.apply (j, some i))).toLp_pi.pair (w.apply (j, none))
  exact (h.hear.shift N).cheap_w.smul (Cheap.finite_bind r c)

theorem map (s : Side) : Cheap S (fun i => (ell (q i) s).map) := by
  have f : Cheap S (fun i => (ell (q i) .future).map) := by
    simp only [pulse_sum]
    refine .sum fun j _ => ?_
    have e := h.shift (-(j : ℤ))
    exact (e.cheap_signal j).clm_comp e.cheap_seed
  cases s
  · exact f
  · exact (h.straight.cheap h.hear).clm_comp f

theorem effects (s : Side) :
    Cheap S (fun i => (ell (q i) s).mid) ∧
    Cheap S (fun i => (ell (q i) s).width) ∧
    Cheap S (fun i => (ell (q i) s).factor) :=
  cheap_ell (h.shaped s) h.win (h.map s)

end Listener

/-! ### Scales -/

/-- Readily available positive scales with reciprocal. -/
structure Paid {κ : Type} (S : Late κ α) (x : α → ℝ) : Prop where
  cheap : Cheap S x
  safe : S.Safe x

namespace Paid

variable {κ : Type} {S : Late κ α} {x y : α → ℝ}

theorem norm (h : Paid S x) : S.Safe (fun i => ‖x i‖) := by growth [h.safe]

theorem mul (h : Paid S x) (g : Paid S y) : Paid S (fun i => x i * y i) :=
  ⟨h.cheap.mul g.cheap, h.safe.mul g.safe⟩

theorem inv (h : Paid S x) : Paid S (fun i => (x i)⁻¹) :=
  ⟨h.cheap.inv h.norm, h.cheap.moderate.safe_inv h.safe.pos⟩

theorem div (h : Paid S x) (g : Paid S y) : Paid S (fun i => x i / y i) := by
  simp only [div_eq_mul_inv]
  exact h.mul g.inv

theorem pow (h : Paid S x) (n : ℕ) : Paid S (fun i => x i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact ⟨.one, .const one_pos⟩
  | succ _ ih => simp only [pow_succ]; exact ih.mul h

theorem sqrt (h : Paid S x) : Paid S (fun i => Real.sqrt (x i)) :=
  ⟨h.cheap.sqrt, by growth [h.safe]⟩

theorem root (h : Paid S x) (n : ℕ) : Paid S (fun i => x i ^ ((n : ℝ)⁻¹)) := by
  let r : ℝ := (n : ℝ)⁻¹
  have c : Cheap S (fun _ => r) := .inv_const (.natCast (.const n) (.const _))
  refine ⟨h.cheap.rpow_const c h.safe, late_safe_iff.mpr ⟨h.safe.pos.mono
    (fun _ hi => Real.rpow_pos_of_pos hi r), ?_⟩⟩
  refine (late_moderate_iff.mp (h.cheap.moderate.rpow_const h.safe (-r))).congr ?_
  exact h.safe.pos.mono fun _ hi => Real.rpow_neg hi.le _

end Paid

namespace Listener
variable (h : Listener S q)
include h

omit h in
theorem rational_floor (r : ℚ) (hr : 0 < (r : ℝ)) :
    ∃ a b : ℕ, ∀ n : ℕ, ⌊(r : ℝ) * n⌋₊ = a * n / b := by
  have hn : 0 ≤ r.num := Rat.num_nonneg.mpr (by exact_mod_cast hr.le)
  refine ⟨r.num.toNat, r.den, fun n => ?_⟩
  rw [← Nat.floor_div_eq_div (K := ℝ), Nat.cast_mul, ← Int.cast_natCast r.num.toNat,
    Int.toNat_of_nonneg hn, Rat.cast_def, div_mul_eq_mul_div]

theorem free_stride : Free S (fun i => stride (q i)) := by
  obtain ⟨a, b, E⟩ := rational_floor P.Wq P.margin.pos
  simp only [stride, Problem.W, E]
  exact (Free.const _).pow (((Free.const a).mul h.hear.free_n).div (.const b))
    ((NC.Late.Poly.const a).mul h.hear.poly_n).div

theorem payL : Paid S L :=
  ⟨h.hear.cheap_L, by growth [fun i => (q i).one_le_L]⟩

theorem pay_pitch : Paid S (fun i => pitch (q i)) := by
  have u := fun i => stride_bounds (q i)
  have z : Paid S (fun i => (stride (q i) : ℝ)) :=
    ⟨.natCast h.free_stride (by growth [u, h.win.safe]), by growth [u, h.win.safe, h.tiny_w]⟩
  have two : Paid S (fun _ => 2) := ⟨.ofNat _, .const two_pos⟩
  exact (two.mul z).div h.payL

theorem pay_spin (s : Side) : Paid S (fun i => spin (q i) s) :=
  let x := (h.pier s).hear
  ⟨x.cheap_t, x.window_t.safe⟩

theorem pay_vol (s : Side) : Paid S (fun i => spinVol (q i) s) :=
  (h.pay_spin s).pow _

theorem pay_factor : Paid S (fun i => (q i).factor) :=
  let v : Paid S (fun i => (q i).V) :=
    ⟨h.hear.cheap_V, by growth [fun i => (q i).one_le_V]⟩
  ((h.payL.pow _).div (h.payL.pow _)).div (v.pow _)

theorem pay_ell (s : Side) : Paid S (fun i => (ell (q i) s).factor) := by
  let w : Paid S W := ⟨h.hear.cheap_w, h.win.safe⟩
  refine ⟨(h.effects s).2.2, ?_⟩
  growth [(h.shaped s).factor, (h.shaped s).factor_pos, h.subscale,
    (w.pow (Module.finrank ℝ (X P) + 1)).safe]

theorem cheap_wind : Cheap S (fun i => (q i).ω) := (h.legible h.hear).ω

end Listener

/-! ### Representative readings -/

/-- Prediction at seat, with processor readings available there. -/
structure Watch (S : Late P.Outer α) (q : α → P.Query) (s : Side) (c : α → C P) : Prop
    extends Listener S q, Site S.l q c where
  obs : Observed S (fun i => (q i).pier s) c

variable {s : Side} {j : α → ℤ} {c : α → C P} {k : α → K P}

-- Evaluate on site or on node
local notation:max f "ᵒˢ" => (fun i => f (q i) s (c i))
local notation:max f "ᵒⁿ" => (fun i => f (q i) s (j i) (c i))

theorem Site.watch (h : Site S.l q c)
    (o : Observed S (fun i => (q i).pier s) c) : Watch S q s c := by
  refine { h with hear := ?_, obs := o }
  cases s
  · exact o.seen
  · exact o.seen.prev.congr (.of_forall fun i => (q i).next_prev)

namespace Watch

variable (h : Watch S q s c)
include h

theorem more (u : α → ℕ) (hu) : Watch (S.more u hu) q s c :=
  let e := NC.Late.Ext.more hu
  Site.watch (S := S.more u hu) h.toSite
    ⟨h.obs.rep.lift e, h.obs.energy.lift e, h.obs.ang.lift e, h.obs.seen.lift e⟩

theorem pay_zeta : Paid S (fun i => (c i).gr.zeta) :=
  ⟨h.obs.rep.fst.fst.snd.snd, by growth [h.zeta, h.subscale, h.safe.mono fun _ => zeta_pos]⟩

theorem aware (u : Side) :
    Aware S (fun i => (q i).pier u) (fun i => ((q i).pier u).panel (c i).gr.zeta) :=
  h.screen.aware (h.pier u).hear h.pay_zeta.cheap
    (h.safe.mono fun _ hi => harbor_visible hi u)

theorem available : Bridge.Available (fun i => spanAt (q i) (c i)) S s c := by
  refine h.join.available h.range ⟨fun u => ?_, h.obs.rep, ?_, ?_⟩
  · simp only [span_pier]
    exact h.aware u
  · simp only [span_pier]
    exact h.obs.energy
  · simp only [span_pier]
    exact h.obs.ang

theorem cheap_centerWind : Cheap S (fun i => centerWind (q i) (c i)) :=
  h.pay_zeta.cheap.mul h.cheap_wind

theorem pay_ask : Paid S (fun i => ask ((q i).pier s) (c i)) := by
  constructor
  · simp only [ask_eq]
    exact (h.pier s).pay_factor.cheap.mul
      (h.input.paid (h.aware s) (h.visit s) h.obs.energy h.obs.ang h.obs.rep)
  · growth [h.ask_size s, h.ask_pos s, h.subscale, h.pay_factor.safe]

theorem pay_spacing : Paid S (fun i => spacing (q i) (c i).gr) :=
  h.pay_pitch.div h.pay_zeta

theorem pay_budget : Paid S budgetZᵒˢ :=
  h.pay_spacing.div ((h.pay_ask.mul (h.pay_vol s)).mul (h.pay_ell s))

theorem pay_thick : Paid S thickᵒˢ :=
  (h.pay_budget.mul (h.payL.pow _)).root _

theorem cheap_pole : Cheap S poleᵒˢ :=
  (h.cheap_wind.add ((h.effects s).1.clm_apply h.obs.rep.fst.snd)).div
    h.pay_spacing.cheap h.pay_spacing.norm

theorem cheap_room : Cheap S roomᵒˢ :=
  (h.effects s).2.1.div h.pay_spacing.cheap h.pay_spacing.norm

theorem cheap_winding (n : Node S.l q j c) (r : Free S j) :
    Cheap S (fun i => winding (q i) (j i)) := by
  refine (Cheap.intCast r ?_).mul h.pay_pitch.cheap
  have e := n.over
  unfold winding at e
  growth [e, h.pay_pitch.safe, h.tiny_w, h.subscale, h.center_unit]

theorem cheap_chart (b : Cargo S.l q j c k) (r : Free S j) (t : Cheap S k) :
    Cheap S (fun i => chartᵒⁿ i (k i)) :=
  h.available.z b.booked (r.intToNat.mul h.free_stride) t

end Watch

/-!
## Processor access; closing the link theorem

The seat readings give the frame and graph, hence the codec.
Given (additionally) just the thick coordinates and one thin coordinate,
the winding readout can be computed cheaply; its accuracy suffices for exact node
identification. Conversely at a supplied node the normalization
matrices can be computed cheaply, by also predicting derivatives
on a key window.

This completes the link construction. See `smash`.
-/

open Processor (Codec)
open scoped FastVolume

/-! ### Coordinate operations -/

theorem cheap_weave :
    Cheap S (fun _ => (weave P).toContinuousLinearMap) := by
  refine .clm fun z hz => Cheap.pi ?_
  rintro (i|i)
  · exact hz.snd.ofLp_pi.apply i
  · exact hz.fst.ofLp_pi.apply i

theorem cheap_pack :
    Cheap S (fun _ => (pack P).toContinuousLinearMap) :=
  .clm fun _ hz => Cheap.pi fun i => hz.coord ((packIndex P).symm i)

section
variable {κ : Type} {S : Late κ α}

theorem cheap_jac
    {E F : Type} [FastBox E] [FastBox F] [FastVolume E] [FastVolume F]
    [NC.Coord E] [NC.Coord F] {f : α → E →L[ℝ] F}
    (hf : Cheap S f) {g : E ≃L[ℝ] F}
    (cg : Cheap S (fun _ => g.toContinuousLinearMap))
    (jg : jac g.toContinuousLinearMap = 1) :
    Cheap S (fun i => jac (f i)) := by
  refine (hf.clm_comp (cg.cle_symm (.const _))).det.abs.congr (.of_forall fun i => ?_)
  dsimp only
  rw [← jac_eq_abs_det, jac_comp g.symm.toLinearEquiv.finrank_eq, jac_symm, jg, inv_one, mul_one]

theorem cheap_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : α → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hf : Cheap S f) (i j) : Cheap S (fun x => matrix (f x) i j) := by
  simp only [matrix_apply]
  exact (hf.clm_apply (Cheap.one.single j)).apply i

end

namespace Watch

variable (h : Watch S q s c)
include h

/-! ### Alignment -/

theorem cheap_star {x : α → ℝ} (r : Cheap S x)
    (d : ModLe S.l A (fun i => x i - centerWind (q i) (c i)) W) :
    Cheap S (fun i => starᵒˢ i (x i)) :=
  h.available.star r d

theorem cheap_aim : Cheap S aimᵒˢ :=
  (h.cheap_star h.cheap_centerWind
    (by simp only [sub_self]; exact ModLt.zero.le)).pair h.available.ticket.snd

theorem cheap_terminal {x : α → J P} (r : Cheap S x)
    (d : Tiny S.l A (fun i => x i - aimᵒˢ i)) :
    Cheap S (fun i => terminalᵒˢ i (x i)) :=
  h.available.terminal r (d.trans (h.win.tiny.of_modLe (h.aim_err s)))

theorem cheap_origin : Cheap S originᵒˢ :=
  h.cheap_terminal h.cheap_aim (by simp only [sub_self]; exact .zero)

theorem cheap_frame : Cheap S frameᵒˢ := by
  have f : Cheap S slopeᵒˢ :=
    (h.terminal_iso s).tame.cheap_fderiv h.win h.cheap_aim
      fun _ r d => h.cheap_terminal r (h.win.tiny.of_modLe d)
  have p : Paid S (fun i => jac (slopeᵒˢ i)) :=
    ⟨cheap_jac f cheap_weave (weave_jac P),
      by growth [(h.slope_iso s).jac, h.subscale, fun i => jac_nonneg (slopeᵒˢ i)]⟩
  exact (p.root _).inv.cheap.smul f

theorem cheap_P (u v) : Cheap S (fun i => (playerᵒˢ i).P u v) :=
  cheap_entry (h.cheap_frame.clm_comp (cheap_weave.cle_symm (.const _))) u v

theorem cheap_align {z : α → P.D.Z} (hz : Cheap S z) :
    Cheap S (fun i => alignᵒˢ i (z i)) :=
  let f := h.frame_iso s
  (h.cheap_frame.clm_inverse f.invertible
    (late_moderate_iff.mpr (f.moderate_inverse.scale h.subscale))).clm_apply
    (hz.sub h.cheap_origin)

/-! ### Graph and reader -/

theorem cheap_box {x : α → J P} (r : Cheap S x)
    (d : Tiny S.l A (fun i => x i - aimᵒˢ i)) :
    Cheap S (fun i => boxᵒˢ i (x i)) :=
  h.cheap_align (h.cheap_terminal r d)

theorem cheap_graph {x : α → J P} (r : Cheap S x)
    (d : ModLe S.l A (fun i => x i - focusᵒˢ i (aimᵒˢ i)) W) :
    Cheap S (fun i => graphᵒˢ i (x i)) := by
  have t := h.focus_iso s
  exact (h.cheap_box
    (t.cheap h.win h.cheap_aim (fun _ c e =>
      c.fst.pair (h.cheap_box c (h.win.tiny.of_modLe e)).snd) r d)
    (t.solve (h.win.tiny.of_modLe d)).1).fst

theorem cheap_sheet (n : Node S.l q j c) (f : Free S j)
    {y : α → V P.D.d} (r : Cheap S y) (d : ModLe S.l A y W) :
    Cheap S (fun i => sheetᵒⁿ i (y i)) :=
  h.cheap_graph ((h.cheap_star (h.cheap_winding n f) n.over).pair r) (n.ray_in s d)

theorem cheap_stamp {x : α → Needle P} (r : Cheap S x)
    (d : ModLe S.l A (fun i => x i - pivotᵒˢ i) W) :
    Cheap S (fun i => stampᵒˢ i (x i)) := by
  have w : ModLe S.l A (fun i => (x i).1 - centerWind (q i) (c i)) W := by
    change ModLe S.l A (fun i => (x i - pivotᵒˢ i).1) W
    growth [d]
  let y i : J P := (starᵒˢ i (x i).1, (x i).2)
  have e : Tiny S.l A (fun i => y i - aimᵒˢ i) :=
    ((h.star_tame s).tiny (h.win.tiny.of_modLe w)).prod (h.win.tiny.of_modLe d).snd
  have b := h.cheap_box ((h.cheap_star r.fst w).pair r.snd) e
  exact (b.fst.ofLp_pi.apply 0).pair b.snd

theorem cheap_readout {x : α → Needle P} (r : Cheap S x)
    (d : ModLe S.l A x W) :
    Cheap S (fun i => readoutᵒˢ i (x i)) := by
  have p : Cheap S pivotᵒˢ := h.cheap_centerWind.pair h.available.ticket.snd
  refine ((h.stamp_iso s).cheap h.win p (fun _ => h.cheap_stamp) r ?_).fst.div
    h.pay_pitch.cheap h.pay_pitch.norm
  simp only [stamp_pivot, sub_zero]
  exact d

theorem recover (n : Node S.l q j c) {Y : α → P.D.Z} (m : Moderate S.l A Y)
    (x : Cheap S (fun i => (playerᵒˢ i).q (j i) (Y i)))
    (u : Cheap S (fun i => (playerᵒˢ i).t (j i) (Y i) 0)) :
    Free S j := by
  have v := n.spinup_rapid s m
  refine (h.cheap_readout ?_ (v.sensor_bound s)).int_of_near ?_
  · exact (u.pair x.toLp_pi).congr (.of_forall fun _ => (reader_input ..).symm)
  · growth [(v.readout_err s).symm]

/-! ### Node normalization

Here we also have the node. To predict the normalization matrix and
translation, we predict on a key window and differentiate. All IFT and
differencing steps here (and for the graph and reader) may use the shape
width power window. -/

section
variable (n : Node S.l q j c) (f : Free S j)
include n f

theorem payD : Paid S (fun i => Dᵒⁿ i 0) := by
  constructor
  · have d := (n.empty.chart_tame s).cheap_fderiv h.win Cheap.zero
      fun y r e => h.cheap_chart ⟨n, by simpa only [sub_zero] using e⟩ f r
    exact cheap_jac d cheap_pack (pack_jac P)
  · growth [n.empty.D_size s, n.empty.D_pos s, h.subscale, (h.payL.inv.pow P.D.d).safe]

theorem cheap_expand : Cheap S expandᵒⁿ :=
  have c : Paid S capᵒⁿ :=
    (h.pay_budget.div ((h.payD n f).mul (h.pay_vol s.flip))).sqrt
  ((h.pay_spin s.flip).cheap.smul .clm_id).clm_prodMap (c.cheap.smul .clm_id)

theorem cheapU (r : Cheap S k) (d : ModLe S.l A k W) :
    Cheap S (fun i => Uᵒⁿ i (k i)) := by
  have b : Cargo S.l q j c k := ⟨n, d⟩
  have x : Cheap S (fun i => localizeᵒⁿ i (k i)) := h.cheap_align (h.cheap_chart b f r)
  have g := h.cheap_sheet n f x.snd (b.narrow_bound s)
  exact (h.payL.cheap.smul (x.fst.sub g)).pair x.snd

theorem cheap_normal : Cheap S normalᵒⁿ :=
  have d := (n.empty.U_tame s).cheap_fderiv h.win Cheap.zero
    fun _ r e => h.cheapU n f r (by simpa only [sub_zero] using e)
  h.pay_thick.inv.cheap.smul (d.clm_comp (h.cheap_expand n f))

theorem cheap_C (u v) : Cheap S (fun i => (playerᵒˢ i).C (j i) u v) :=
  cheap_entry (cheap_weave.clm_comp ((h.cheap_normal n f).clm_comp
    (cheap_pack.cle_symm (.const _)))) u v

theorem cheap_g {Y : α → P.D.Z} (m : Moderate S.l A Y)
    (r : Cheap S (fun i => (playerᵒˢ i).q (j i) (Y i))) :
    Cheap S (fun i => (playerᵒˢ i).g (j i) (Y i)) := by
  simp only [thick_coords] at r
  have g := h.cheap_sheet n f r.toLp_pi (n.spinup_rapid s m).narrow
  exact ((h.payL.inv.cheap.smul (h.cheapU n f .zero n.empty.key).fst).add g).ofLp_pi

end

/-! ### Good codecs -/

theorem access (n : Node S.l q j c) {Y : α → P.D.Z} (m : Moderate S.l A Y) :
    Codec.Access S playerᵒˢ j Y where
  recover := h.recover n m
  cheap_C f := h.cheap_C n f
  cheap_c f := (h.cheapU n f .zero n.empty.key).snd.ofLp_pi
  cheap_g f := h.cheap_g n f m

local notation "B₀" => fun i => Query.a (Query.pier (q i) s)

theorem goodAt {Y : α → P.D.Z} (hy : Codec.Bounded S playerᵒˢ j Y 2) :
    Codec.GoodAt S B₀ playerᵒˢ j Y := by
  unfold Codec.Bounded at hy
  have n : Node S.l q j c := h.of_std s (.of_bounded 2 (hy.mono fun _ a => a.1))
  have m : Moderate S.l A Y := .of_bounded 2 (hy.mono fun _ a => a.2)
  exact
    { det_C := n.det_C s
      moderate_C u v := (n.moderate_C s u v).scale (h.pier_scale s).2
      tiny_c := (n.tiny_c s).scale (h.pier_scale s).1
      tiny_g := (n.tiny_g s m).scale (h.pier_scale s).1
      access u hu := (h.more u hu).access n m }

variable (hn : ∀ᶠ i in S.l, S.n i = ((q i).pier s).n)
include hn

theorem cmp : ModBoth S.l A S.L L := by
  have e : S.L =ᶠ[S.l] fun i => ((q i).pier s).L :=
    hn.mono fun _ hi => congrArg (fun n : ℕ => (2 : ℝ) ^ n) hi
  growth [e, h.compare_pier P.L_regular s]

theorem good : Codec.Good S B₀ playerᵒˢ where
  pos_r := h.pos_r s
  tiny_p_div := by
    change Tiny S.l B₀ (fun i => poleᵒˢ i / S.L i)
    growth [h.pole_size s, h.spanP, h.cmp hn, h.pier_scale s]
  tiny_r_div := by
    change Tiny S.l B₀ (fun i => roomᵒˢ i / S.L i)
    growth [h.room_size s, h.spanP, h.tiny_w, h.cmp hn, h.pier_scale s]
  tiny_r_inv := by
    change Tiny S.l B₀ (fun i => (roomᵒˢ i)⁻¹)
    growth [h.room_size s, h.spanP, h.pier_scale s]
  cheap_p := h.cheap_pole
  cheap_r := h.cheap_room
  pos_h := h.pos_h s
  tiny_h := (h.tiny_h s).scale (h.pier_scale s).1
  tiny_last := by
    change Tiny S.l B₀ (fun i => thinᵒˢ i * S.L i)
    growth [h.thin_size s, h.spanT, h.tiny_w, h.cmp hn, h.pier_scale s]
  moderate_h_inv := (h.moderate_h_inv s).scale h.subscaleL
  cheap_h := by
    apply Cheap.pi
    rintro (i|i)
    · exact h.pay_thick.cheap
    · exact h.payL.inv.cheap.mul h.pay_thick.cheap
  small_center := h.center_headroom s h.obs.seen.toHere hn
  cheap_center := h.cheap_origin
  det_P := h.det_P s
  moderate_P u v := (h.moderate_P s u v).scale (h.pier_scale s).2
  cheap_P := h.cheap_P
  goodAt := h.goodAt

end Watch

/-! ### Link theorem -/

theorem sails {l : Filter α} {p : Layer} (r : Setup P)
    (hq : Tendsto q l P.queries) {x : α → Tile P.D}
    (hx : ∀ᶠ i in l, x i ∈ track (q i) p) :
    Sailing p l q (fun i => node (q i) (x i)) (fun i => (x i).1)
      (fun i => (route P).key (q i) (x i)) :=
  World.sail ⟨⟨hq⟩, r⟩ ((hx.and (hq.eventually (ready r))).mono fun _ h => h.2.entered h.1)

theorem routed (r : Setup P) (loc : P.Replicates) : (route P).Good where
  replay := route_replay r.terminals loc
  mass_pos := mass_pos (fair P)
  pad_pos {_} := pad_pos (fair P)
  local_properties := (ready r).mp (per_query (fair P) r.screen)
  booked {_ _ _ _} hq hx := (sails (p := .track) r hq hx).booked
  process {α S q y d} := by
    obtain ⟨b, rfl⟩ : ∃ b, q = (fun i => (b i : P.Query).next) :=
      ⟨(fun i => (q i).prev), funext fun _ => (Query.prev_next _).symm⟩
    simp only [Query.next_prev]
    intro hn hy dt o o'
    have a := o.seen.toHere
    have e : Here S b := by simpa only [Query.next_prev] using a.prev
    have h := sails (p := .core) r e.query hy
    have m : Meeting S.l b _ _ _ d := ⟨h, dt.scale e.subscale_L⟩
    exact m.paired_of_good a.subscale_L
      ((m.arrived.watch (s := .past) o).good hn)
      ((m.right.watch (s := .future) o').good hn)

public theorem smash :
    ∀ P : Problem, P.Layouts → P.Legible → P.Straight →
      P.ScreenOK → P.GoodInput → P.Terminals → P.GoodHalf → P.GoodJoin →
      P.Replicates →
      P.Linked :=
  fun P l a t s i e h j loc => select_spec ⟨route P, routed ⟨l, a, t, s, i, e, h, j⟩ loc⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Link
