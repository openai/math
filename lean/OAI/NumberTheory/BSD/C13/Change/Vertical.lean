module

public import OAI.NumberTheory.BSD.C13.Change.Move
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C06.Lex.Length
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Spec
public import OAI.NumberTheory.BSD.C13.Change.Mirrors
public import OAI.NumberTheory.BSD.C13.Change.Motion
import OAI.NumberTheory.BSD.C13.Light.CallMono
import OAI.NumberTheory.BSD.C13.Light.Blind
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.C13.Change.Berth
import OAI.NumberTheory.BSD.C13.Change.Drift
import OAI.NumberTheory.BSD.C04.Herm.Det
import OAI.NumberTheory.BSD.C13.Casting.Raw
import OAI.NumberTheory.BSD.C07.Pair.Mean.Slopes

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual Filter
open scoped Topology ComplexOrder

namespace OAI.NumberTheory.BSD.C13
open C07

variable {X : Case} {S : ArithSys} {d : ℕ}

/-! ## Raw slots, fees and reduction -/

namespace Route

variable (r : Route X d)

abbrev ax : Fin d → ℚ := fun _ => r.a
abbrev u : Herm (Fin d) ℚ := .diag r.ax

theorem ax_pos (i) : 0 < r.ax i := r.pos

theorem frame : PktMode.axial.Frame r.u Col.axis :=
  Casting.frame_diag r.ax_pos _

theorem span (i : Fin d) : (r.u.span ((Col.axis i).vec ℚ) : ℝ) = r.a :=
  congrArg ((↑) : ℚ → ℝ) (Casting.span_diag_axis r.ax_pos i)

variable [RFClosed] (D : PacketSys S X.E (Fin d))

abbrev R := D.R r.u
abbrev slot := (r.R D).slot

abbrev raw : PacketData (Fin d) (r.R D) := fun B w i => D.Y r.u B w (Col.axis i)

def arena (c : ℚ) : Arena S.A (goodPrimes X.E) d where
  P := ⟨r.R D, r.raw D⟩
  H := horizObj S.coord (fun _ : Fin d => c)
  tab i g := horizPkt S.coord X.E (fun _ => c) i g

theorem slopes [SlotAPI] (B : Box) : (r.slot D B B.m).SlopesGE 0 :=
  (D.pre r.u).slopesGE_slot le_rfl

variable {D} {K : ℝ} (h : D.Valid .axial 1 K)
include h

theorem rho_pos : 0 < (r.R D).rho := by
  rw [h.rho, one_mul, r.frame.pd.delta]
  exact Rat.cast_pos.mpr r.frame.pd.pd.det_pos

theorem law : PacketLaw (S.goodEnv X.E) (S.relabel X.E) (Fin d) (r.R D)
    (fun _ => r.a) (r.raw D) := by
  rw [← funext r.span]
  exact h.packets r.frame

theorem rules [BoardAPI] {c : ℚ} (hc : 0 < c) :
    (r.arena D c).Rules (S.goodEnv X.E) r.a c := by
  intro B w σ l e hl he hs P hp
  let T := D.board B w r.u (fun _ : Fin d => c)
  have ht : T.Valid .axial := ⟨⟨1, K, h⟩, r.frame.pd, fun _ => hc⟩
  have span' (i) : T.span (.axis i) = r.a := r.span i
  have small (i) : e ≤ T.crit (.axis i) i / 4 := by
    rw [Board.crit, span']
    exact hs.le
  constructor
  · exact ht.dspec_cone hp r.frame Function.injective_id σ hl fun i =>
      (small i).trans (div_le_self (ht.crit_pos (r.frame.column i) i).le (by norm_num))
  · rw [← funext span']
    exact ht.cone_rules hp r.frame Function.injective_id σ hl small
  · intro hd i
    have : Subsingleton (Fin d) := by rw [hd]; infer_instance
    rw [← span' i, Arena.coneAt, coneCut_eq_diagCut i]
    exact ht.diag_rules hp (r.frame.column i) i (σ i) hl (small i)

omit h
variable (D)

def rawFee (B : Box) (i : Fin d) (g : Dyad) (s : ℝ) :=
  (r.slot D B B.m).fee (r.raw D B B.m i g s)

def err (C : ℝ) (B : Box) :=
  (r.slot D B B.m).rank * (C * B.band.upper)

theorem err_tendsto (C : ℝ) (B : Box) :
    Tendsto (fun t => r.err D C (B.shift t)) atBot (𝓝 0) := by
  simpa only [err, slot, R, (D.full r.u).slot_rank, Box.shift_m,
    Box.shift_band, Band.shift_upper, mul_zero] using
    (((Real.tendsto_exp_atBot.const_mul B.band.upper).const_mul C).const_mul
      ((D.R r.u).rho * B.m))

def cap (B : Box) (i : Fin d) (g : Dyad) (s : ℝ) :=
  r.wide.rawFee D B i g s + r.wide.err D (2 * r.k) B + r.err D r.ε B

variable {D} [SlotAPI] [MeanAPI]
include h

theorem raw_tendsto (B : Box) (i : Fin d) (g : Dyad) (s : ℝ) :
    Tendsto (fun t => r.rawFee D (B.shift t) i g s) atBot (𝓝 0) := by
  obtain ⟨n, hn⟩ := g.exists_mem_grid
  have hz := (Dyad.grid_iff_smul _ _).mp hn
  refine squeeze_zero (fun t => (r.slopes D _).fee_nonneg (h.good ..))
    (fun t => h.pkt_fee r.frame.pd (r.frame.column i) (B.shift t) n hz s) ?_
  have h₀ := (Real.tendsto_exp_atBot.const_mul B.band.lower).const_mul
    (K * (n + 2))
  simpa only [PacketSys.slot, (D.full r.u).slot_rank, Box.shift_m, Box.shift_h,
    Box.shift_band, Band.shift_ell, Band.shift_lower, r.span, mul_zero, zero_mul]
    using (h₀.mul_const ((r.a : ℝ) + B.h / B.band.ell)).const_mul ((D.R r.u).rho * B.m)

theorem cap_tendsto (B : Box) (i : Fin d) (g : Dyad) (s : ℝ) :
    Tendsto (fun t => r.cap D (B.shift t) i g s) atBot (𝓝 0) := by
  simpa only [cap, add_zero] using
    (((r.wide.raw_tendsto h B i g s).add (r.wide.err_tendsto D (2 * r.k) B)).add
      (r.err_tendsto D r.ε B))

theorem sound [AC.BarePlace.EvalGap] [BoardAPI] [Mirrors]
    (hd : 0 < d) (F : BSD.Mixed.Bank X S) (dir : Fin X.a)
    {q : PacketData (Fin d) (r.R D)}
    (δ : Drift (S.goodEnv X.E) (r.R D) (r.raw D) q)
    (good : ∀ B w i g s, (r.slot D B w).DGood (q B w i g s))
    (fee : ∀ B i g s, (r.slot D B B.m).fee (q B B.m i g s) ≤ r.cap D B i g s) :
    Placement.Sound ⟨r.R D, q⟩ F dir r.t r.a K where
  d_pos := hd
  a_pos := r.pos
  full := D.full _
  degree := h.degree _
  rho_pos := r.rho_pos h
  packet := δ.law (by
    rintro p i x g g' ⟨_, _, _, v, rfl, _⟩
    exact S.branch v) (r.law h) good
  cheap B i g s := squeeze_zero
    (fun _ => (r.slopes D _).fee_nonneg (good ..))
    (fun _ => fee ..)
    (r.cap_tendsto h B i g s)
  rules z _ hc := by
    obtain ⟨e, he⟩ := Mirrors.raw F dir z r.t hc
    exact δ.rules e he (r.rules h hc)

end Route

/-! ## Individual fee estimate -/

namespace Berth

variable {A : AC} {F : BLex (widthChart X.E (vScope X d)) A}
  {B : A.Bundle} {ν : ℝ} (r : Route X d)
  (b : Berth r.wide F B ν)

theorem increment :
    (F.eval (r.wide.U + r.Δ)).mass =
      (F.eval r.wide.U).mass + (F.eval r.wide.U).rank * b.ℓ r.Δ := by
  have hm := b.w.mass_diag r.wide.positive GoodWidthIn.zero
  rw [add_zero, map_zero] at hm
  rw [r.wide.U_eq, b.w.mass_diag r.wide.positive r.Δ_good, hm, b.w.rank_diag r.wide.positive]
  ring

/-- Increase width to wide + Δ, where slopes are still nonnegative.
Fee only increases. Now bound via the mass increment over wide
(adding Δ can only increase degree of the primal cut). -/
theorem cost [LexLength] [MarkAPI]
    (x : F.RCut) {y : B.DCut}
    (h : b.e.fiber.hom.dmap y = toDual (x.eval r.wide.U))
    (hs : B.SlopesGE 0) :
    (F.eval r.V).fee (toDual (x.eval r.V)) ≤
      B.fee y + B.rank * (2 * r.k * ν) := by
  have hu := r.wide.U_pos.good
  have hw := (r.wide.U_pos.add_u r.Δ_good).good
  have huw : r.wide.U ≤ r.wide.U + r.Δ := le_add_of_nonneg_right r.Δ_step.nonneg
  have blind := F.gen.blind_of_good (vSplit X d) (fun _ hp => (b.w.good hp).gen)
  have mm : (vSplit X d).mm r.wide.U = (vSplit X d).mm (r.wide.U + r.Δ) := by
    rw [map_add, (vSplit X d).mm_of_u r.Δ_good.2, add_zero]
  have high := F.slopesGE_mono hu hw huw (blind hu hw mm) (b.e.slopesGE_iff.mpr hs)
  have low := x.degree_mono hu hw huw (x.toCut.len_eq_of_blind blind hu hw mm)
  rw [← b.e.rank_eq, ← b.e.fee_dmap y, h]
  refine (x.fee_mono r.V_pos.good hw r.widen high).trans ?_
  rw [b.increment r, add_sub_right_comm]
  exact add_le_add (sub_le_sub_left low _) (mul_le_mul_of_nonneg_left
    (r.Δ_charge b.rate) (AC.Bundle.rank_nonneg _))

end Berth

/-! ## Placement construction -/

namespace Joint

variable [RFClosed] {G : PhaseGroup} {D : Kit S X.E G (Fin d)}
    (J : Joint X D) (r : Route X d) (p : Passage r S.A)

def berth (B : Box) (w : ℝ) :
    Berth r (J.V B w) (r.slot D.pkt B w) B.band.upper where
  e := J.diag B w r.ax_pos
  ℓ := J.rate B w
  w := J.weighed B w
  rate := J.rate_le B w
  nonneg := B.band.upper_pos.le

abbrev cargo : PacketData (Fin d) (r.R D.pkt) :=
  fun B w i g s => (J.berth r B w).deliver p (J.packet B w i g s)

abbrev placement : Placement S.A (goodPrimes X.E) d :=
  ⟨r.R D.pkt, J.cargo r p⟩

variable [AC.BarePlace.EvalGap] [LexRedAPI]

def drift : Drift (S.goodEnv X.E) (r.R D.pkt) (r.raw D.pkt) (J.cargo r p) where
  wave B w := (J.berth r B w).wave p
  res h w := (J.berth r _ _).gen_sq _ p (J.res h w).gen
    ⟨congrArg AC.Bundle.Hom.fiber (J.diag_res h w r.ax_pos)⟩
  rad B l _ _ h := (J.berth r _ _).gen_sq _ p (J.srad B l h).gen
    ⟨congrArg AC.Bundle.Hom.fiber (J.diag_srad B l h r.ax_pos)⟩
  cross l _ _ ht _ _ h w n := by
    obtain ⟨f, hf⟩ := J.cross_lift l ht h.spec w
    refine (J.berth r _ _).red_sq _ p f ⟨?_⟩ n
    rw [← AC.Point.mapIso_symm, ← AC.Point.mapIso_symm]
    exact (hf r.ax_pos).symm
  pkt B w i g s := (J.berth r B w).follows p _ (J.diag_packet B w r.ax_pos i g s)

open scoped HeckeWeil.AR.DualLen in
/-- Slot cut is also a returned packet: use uniqueness of Echo matches. -/
theorem deliver_sub (B : Box) (w : ℝ) (C : Box) :
    (J.berth r B w).deliver p (J.sub B w C) =
      (r.R D.pkt).slotCut B w C := by
  let δ := J.drift r p
  apply (δ.echo B w).gen.unique
    ((J.berth r B w).follows p _ (J.diag_sub B w r.ax_pos C))
  by_cases h : C ≤ B
  · exact δ.es B w C h
  rw [BDiag.slotCut, dite_eq_right h]
  exact (δ.echo B w).gen.bot

theorem coupon : Coupon J (J.placement r p) r.t r.a r.ε := by
  intro B w
  let b := J.berth r B w
  exact ⟨b.ticket p, b.paid p, fun C => (b.ticket_dmap p _).trans (J.deliver_sub r p B w C),
    fun _ _ _ => b.ticket_dmap p _⟩

variable [LexLength] [MarkAPI] [SlotAPI] [BoardAPI] [MeanAPI] [Mirrors]

theorem sound (F : BSD.Mixed.Bank X S) (dir : Fin X.a) {K : ℝ} (hd : 0 < d)
    (h : D.pkt.Valid .axial 1 K) :
    (J.placement r p).Sound F dir r.t r.a K := by
  refine r.sound h hd F dir (J.drift r p) (fun B w _ _ _ => (J.berth r B w).good p _) ?_
  intro B i g s
  let x := J.packet B B.m i g s
  exact ((J.berth r B B.m).fee p x).trans (add_le_add_left
    ((J.berth r.wide B B.m).cost r x (J.diag_packet B B.m r.wide.ax_pos i g s)
      (r.wide.slopes D.pkt B)) _)

end Joint

variable [_root_.OAI.NumberTheory.BSD.SlotAPI] [_root_.OAI.NumberTheory.BSD.RFClosed]
  [_root_.OAI.NumberTheory.BSD.C07.BoardAPI] [_root_.OAI.NumberTheory.BSD.C07.MeanAPI]
  [_root_.OAI.NumberTheory.BSD.AC.BarePlace.EvalGap] [_root_.OAI.NumberTheory.BSD.LexRedAPI]
  [_root_.OAI.NumberTheory.BSD.LexLength] [_root_.OAI.NumberTheory.BSD.MarkAPI]
  [_root_.OAI.NumberTheory.BSD.C13.Mirrors] [_root_.OAI.NumberTheory.BSD.C13.Motion]

public theorem vertical : MoveAPI where
  place {X _ S _ _} J F dir t _ _ _ hd ha hε h := by
    let r : Route X _ := ⟨_, ha, t, _, hε⟩
    obtain ⟨p⟩ := r.passage S.A
    exact ⟨J.placement r p, J.sound r p F dir hd h, J.coupon r p⟩

end OAI.NumberTheory.BSD.C13
