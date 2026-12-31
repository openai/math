module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Session
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Logic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Macro
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Here
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Prescription
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Kick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Dyad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright.Ledger
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright.EchoKick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright.Primitive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Pair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Cal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.SolveLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Corrected linear solves

Finish [V] D11 analogue by the coercive multiplier method.

At a fixed iteration state:
* adjust the prescription (to `prescribe` in `Session`) and test
  symbol;
* `Tune.upright`: symbolic positivity of comparisons, via the
  analysis of the board;
* `row_form`: realize comparison as an admissible form;
* `Tune.compare`: why the comparison suffices (agreement up to
  terms harmless by mapping properties);
* `Tune.coercion`: apply form positivity result to comparison;
* then use the `Solve` Galerkin theory for `motion`: our linearized
  operator with kick applied to the new prescription.

Results for iteration:
* `Tune.solve`: existence with required bounds;
* `Duet.prior`: estimate for differences (states and sources may
  differ), losing one level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

open Solve
open scoped Matrix.Norms.Elementwise

/-! ## Symbolic comparison

At high frequencies we have assembled all the pieces to apply the board
positivity lemma. At low frequencies the patch is still positive, and
the other pieces of the comparison simply vanish.
-/

section
namespace Upright

open Solve.StaffForm

theorem unscale (t : ℝ) {r : ℝ} (hr : 0 ≤ r) (w : Loc) (S : Sheet)
    (h : Valid r (balance w (2*t+1) S)) :
    star S.a = -S.a ∧ ∀ v, -|r| * mass w ^ (2*t) * size v ≤ qeval v S.q := by
  constructor
  · apply smul_right_injective _ (Real.rpow_pos_of_pos (mass_pos w) (-(2*t+1))).ne'
    simpa [Sheet.a, balance, Sheet.weight, star_smul] using h.1
  · intro v
    have e := h.2 v
    rw [q_balance, map_smul, smul_eq_mul, Real.rpow_neg (mass_pos _).le,
      le_inv_mul_iff₀ (Real.rpow_pos_of_pos (mass_pos _) _)] at e
    rwa [abs_of_nonneg hr, mul_comm (-r), mul_assoc]

end Upright

open Upright

variable [Cut] [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)} {x : ℋ State}

/-- A correction to the scalar energy symbol from short averages. -/
theorem Tune.upright (h : Tune η s u j x)
    {t : ℝ} (ht : t ∈ Solve.levels) :
    ∃ fix : ℋ (Loc → ℂ),
      rapid.S (2*t) (powN (-100*η)) fix ∧
      Sharp rapid (2*t+slack) (powN (-100*η)) fix ∧
      Ev (DSS.realSym fix ∧ DSS.echoSym per fix) ∧
      Ev (Upright t (powN (-η/1000)) (scoreSheet η s u x t fix)) := by
  refine ⟨fix η t s u, fix_cost h ht, fix_sharp h ht, fix_real h ht,
    Ev.forall_imp.mpr fun w hx => ?_⟩
  have ns := slow_sheets h.here hx ht
  suffices board_ok : Ev (Valid (powN (-η/1000))
      (board w.1 (ASheet u w) (BSheet t u w) (PSheet u w) (KSheet s u x w)
        (scale (2*t) (fix η t s u) w) (raise η w))) by
    evt [board_ok]
    apply unscale t (powN_pos _).le w
    rwa [score_balance]
  by_cases hw : Hot w
  · have spot : Spot t u w := ⟨hw, h.here, ht⟩
    obtain ⟨_, hc⟩ := fix_corrects h spot
    have ok := hot_board h.tiny.1 spot.tuned ns (struck h spot) hc w.1
    evt [ok, hw.k] with ok hk
    rwa [raise_hot _ hk]
  · evt [Hot.off hx hw, pad_pos h.here ht hx, ns.exact_eq] with hw pos nm
    rw [K_off _ _ _ hw, fix_sheet_off _ _ _ _ hw]
    exact cold_board nm ((inv_pos.mpr bank_pos).le.trans pos) _ (raise_nn _ _) (powN_pos _).le

end

open DSS (realSym echoSym)

/-! ## The comparison

Subtract the old energy form. Up to lower-order terms controlled in norm,
we need two pairings:

1. the old test paired with the leading part of motion minus
   macro motion: `K.A + P.patch`;
2. the scalar correction paired with the leading part of motion:
   `(P + K).A`.

Here K is the kick operator (written as sum of two orders), P the
principal part of L, A the leading macro prescription `ia`.
The sum of the two pairings is a quadratic form covered by the subprincipal calculus;
its truncated symbol is precisely scoreSheet.
-/

variable [Cut]

section
variable [Trial]

abbrev K (s : Book) (u : X 4) (x : State) :=
  op (stiff s u x) + op (soft s u x)

abbrev A (u : X 4) : Met → Met := DSS.op (music u).ia

def rowB (η : ℝ) (s : Book) (u : X 4) (x : State) (f : Met) : Met :=
  K s u x (A u f) + op (unc u) (patch η u f)

def rowC (s : Book) (u : X 4) (x : State) (f : Met) : Met :=
  op (unc u) (A u f) + K s u x (A u f)

def rowQ (η : ℝ) (s : Book) (u : X 4) (x : State) (t : ℝ) (p : Loc → ℂ)
    (f : Met) : ℝ :=
  pair per ((music u).B t f) (rowB η s u x f) +
  pair per (DSS.op p f) (rowC s u x f)

end

variable [Run] {η j t : ℝ} {s : ℋ Book} {u : ℋ (X 4)} {x : ℋ State}
  {p : ℋ (Loc → ℂ)} {f : ℋ Met} {r : ℋ ℝ}

namespace Tune

theorem K_cal (h : Tune η s u j x) :
    Cal rapid per 1 (2+slack) (powN (-100*η)) (K s u x) (kickSheet s u x) := by
  obtain ⟨hf, r⟩ := h.stiff_symbol
  obtain ⟨hg, r'⟩ := h.soft_symbol
  exact (hf.cal_op r).add (cal_sub (hg.mono priced .refl) r')

/-- Cost and order of comparison form. Each pairing has one small factor:
kick or patch (at the slight order loss), respectively the correction. -/
theorem row_form (h : Tune η s u j x) (ht : t ∈ levels)
    (hp : Sharp rapid (2*t+slack) (powN (-100*η)) p)
    (hr : Ev (realSym p ∧ echoSym per p)) :
    Form rapid per (2*t+1+slack+slack) (powN (-η/1000))
      (rowQ η s u x t p) (scoreSheet η s u x t p) := by
  have hsl : 0 ≤ slack := by price only [beta_info]
  have ca := (Sharp.of_standard (r := rapid) h.here.ia_standard).cal h.here.ia_reality
  have cb := (Sharp.of_standard (r := rapid) (h.here.left_standard ht)).cal
    (h.here.left_reality ht)
  have cp := h.here.unc_sharp.cal_op h.here.unc_order.reality
  have patch := h.here.patch_mid h.tiny
  have cd := cal_sub patch.sym patch.reality
  have ck := h.K_cal
  have rb := (ck.comp ca).add ((cp.comp cd).mono le_rfl
    priced (by dominance only))
  have both := (cp.mono (n := 2+slack) le_rfl (by price) .refl).add
    (ck.mono le_rfl le_rfl (by dominance only [h.tiny, N_facts]))
  exact ((cb.form rb).mono (n := 2*t+1+slack+slack) (d := powN (-η/1000))
    (by price only [hsl]) (by dominance only [h.tiny, N_facts])).add
      (((hp.cal hr).form (both.comp ca)).mono (by price only [hsl])
        (by dominance only [h.tiny, N_facts]))

theorem K_eq (h : Tune η s u j x)
    (hf : Ev (Gear.Has per 30 f)) :
    Ev (kick s u x f = K s u x f) := by
  have a : MatOrder (2+slack) _ _ := ⟨h.stiff_symbol.1.sym, h.stiff_symbol.2⟩
  have b : MatOrder (1+slack) _ _ := ⟨h.soft_symbol.1, h.soft_symbol.2⟩
  exact a.add_op (b.weaken priced .refl)
    (by unfold DSS.Ready; price only [beta_info]) hf

end Tune

/-! ## Motion estimates -/

namespace Here

/-- Main and residual orders for D. -/
theorem stage (hu : Here u) {c : ℋ Cell}
    (hc : Ev (Ticket c)) (ht : t ∈ levels)
    (hg : H (t+1) c.g r) (hm : ∀ a, H a c.cmd r) :
    H t (D u c - op (unc u) c.g) r ∧ H (t-1) (D u c) r := by
  have low := hu.lower_level hc ht hg hm
  have reg : Ev (Gear.Has per 20 c.g) := hc.mono fun h => h.metric.2.lower priced
  constructor
  · exact (low.add (hu.L_sub reg hg)).congr (.all (sub_add_sub_cancel _ _ _))
  · exact ((low.lower priced).add
      (hu.L_bound reg (hg.lower priced))).congr (.all (sub_add_cancel _ _))

theorem old (hu : Here u)
    (ht : t ∈ levels) (hr : Ev (Has per 30 f)) (hf : H t f r) :
    H (t-1) (D u ((music u).M f)) r :=
  (hu.stage ((hu.seat.and hr).mono fun h => h.1.M h.2) ht
    (hu.M_g ht hr hf) (hu.M_cmd hr (hf.lower (by price only [levels_pos ht])))).2

end Here

namespace Tune

/-- Mapping property of motion (order one). -/
theorem bound (h : Tune η s u j x)
    (ht : t ∈ levels) (hr : Ev (Has per 30 f))
    (hf : H t f r) :
    H (t-1) (motion η s u x f) r := by
  have pg := h.here.prescribe_g h.tiny ht hr hf
  have ticket := h.here.prescribe_ticket η hr
  have reg : Ev (Gear.Has per 20 (prescribe η u f).g) :=
    ticket.mono fun c => c.metric.2.lower priced
  have d := h.here.stage ticket ht pg
    (h.here.M_cmd hr (hf.lower (by price only [levels_pos ht])))
  exact d.2.add ((h.kick_bound reg (pg.lower priced)).mono (by dominance only [N_facts]))

theorem reg_A (hu : Here u) (hr : Ev (Has per 30 f)) :
    Ev (Gear.Has per 30 (A u f)) := by
  evt [hu.seat, hr] with h hf
  have h₀ := (h.M hf).metric.2
  have h₁ := (h.plays.leads f _ levels_30 hf hf).1
  have := h₀.sub (h₁.lower priced)
  rw [sub_sub_cancel] at this
  exact this

/-- At one order better, these errors are cheap enough to pair with
respectively the macro test and the correction. -/
theorem compare (h : Tune η s u j x)
    (ht : t ∈ levels) (hr : Ev (Has per 30 f)) (hf : H t f r) :
    H t (motion η s u x f - D u ((music u).M f) - rowB η s u x f) (r*powN (-100*η)) ∧
    H t (motion η s u x f - rowC s u x f) (r*powN (8*η)) := by
  have hpos := h.tiny
  have tk := h.here.prescribe_ticket η hr
  have rg := tk.mono fun h => h.metric.2
  have ra := reg_A h.here hr
  have rd : Ev (Gear.Has per 20 ((prescribe η u f).g - A u f)) :=
    (rg.and ra).mono fun h => (h.1.sub h.2).lower priced
  -- Higher-order error in the prescription; loses N^(8η) due to the patch.
  have dg : H (t+2) ((prescribe η u f).g - A u f) (r * powN (8*η)) :=
    (((h.here.leads ht hr hf).mono (by dominance only [hpos, N_facts])).add
      (h.here.patch_far η (hr.mono fun h => h.2) hf)).congr (.all (sub_add_eq_add_sub ..))
  have ek : H t (kick s u x (prescribe η u f).g - K s u x (A u f)) (r*powN (-100*η)) := by
    apply ((h.kick_bound rd dg).mono (by dominance only [hpos, beta_info, N_facts])).congr
    evt [h.kick_order.op_sub ok2_30 rg ra, h.K_eq ra] with k e
    rw [← e]
    exact k
  constructor
  · -- motion − old − rowB = ek term + (D − principal) on patch
    have patch := (h.here.patch_has η hr).mono fun p => Ticket.pure p
    have pe := (h.here.stage patch ht
      (h.here.patch_near hpos (hr.mono fun h => h.2) hf)
      (fun _ => H.zero)).1
    apply (ek.add pe).congr
    evt [patch, hr, h.here.seat] with p hf seat
    have add := seat.D_add (seat.M hf) p
    have eq : (music u).M f + (Close.patch η u f, 0) = prescribe η u f :=
      Prod.ext rfl (add_zero _)
    rw [eq] at add
    rw [motion, mainOp, rowB, add, add_assoc, add_sub_cancel_left]
    rw [sub_add_sub_comm, add_comm (kick s u x _)]
  · -- motion − rowC = ek term + (D − principal) on new prescription
    -- plus principal applied to dg term.
    have est := h.here.stage tk ht
      (h.here.prescribe_g hpos ht hr hf)
      (h.here.M_cmd hr (hf.lower (by price only [levels_pos ht])))
    apply (((est.1.mono (by dominance only [hpos, N_facts])).add
      (h.here.unc_bound rd dg)).add
      (ek.mono (by dominance only [hpos, N_facts]))).congr
    evt [h.here.unc_order.op_sub ok2_30 rg ra] with e
    rw [e, sub_add_sub_cancel, sub_add_sub_comm]
    rfl

end Tune

/-! ## Comparing pairings -/

omit [Cut] [Run] in
theorem pair_add {k : ℕ} {a b : ℝ} {f g h : Met}
    (hf : Gear.Has k a f) (hg : Gear.Has k a g) (hh : Gear.Has k b h) :
    pair k (f+g) h = pair k f h + pair k g h := by
  rw [← pairLin_eq (hf.add hg) hh, ← pairLin_eq hf hh, ← pairLin_eq hg hh,
    map_add, LinearMap.add_apply]

omit [Cut] [Run] in
theorem pair_balance {k : ℕ} {a b : ℝ} {f g v w y z : Met}
    (hf : Gear.Has k a f) (hg : Gear.Has k a g)
    (hv : Gear.Has k b v) (hw : Gear.Has k b w)
    (he : Gear.Has k b (v-w-y)) (he' : Gear.Has k b (v-z)) :
    pair k (f+g) v - pair k f w - (pair k f y + pair k g z)
      = pair k f (v-w-y) + pair k g (v-z) := by
  have hy : Gear.Has k b y := by simpa only [sub_sub_cancel] using (hv.sub hw).sub he
  have hz : Gear.Has k b z := by simpa only [sub_sub_cancel] using hv.sub he'
  rw [← pairLin_eq (hf.add hg) hv, ← pairLin_eq hf hw,
    ← pairLin_eq hf hy, ← pairLin_eq hg hz,
    ← pairLin_eq hf he, ← pairLin_eq hg he',
    map_add, LinearMap.add_apply, map_sub, map_sub, map_sub]
  abel

omit [Cut] in
theorem H.pairing {g : ℋ Met} {r' : ℋ ℝ}
    (hf : H (-t) f r) (hg : H t g r') :
    N.g.Dom (Solve.pair per f g) (r*r') := by
  obtain ⟨C, _, h⟩ := pair_bound (-t)
  rw [neg_neg] at h
  apply ((hf.norm.const_mul C).mul hg.norm).mono_left
  evt [hf.has, hg.has] with hf hg
  exact (h hf hg).trans (le_abs_self _)

omit [Cut] in
theorem keep {lhs old q c : ℋ ℝ} {η : ℝ}
    (hp : 0 < η)
    (hc : N.g.Dom c (powN (-η/1000)))
    (hq : Ev (-c * r^2 ≤ q))
    (hb : Ev (1/bank * r^2 ≤ old))
    (h : N.g.Dom (lhs - old - q) (powN (-η) * r^2)) :
    Ev (1/(2*bank) * r^2 ≤ lhs) := by
  have pos : Ev (0 < bank) := .all bank_pos
  have hc' : Ev (c ≤ 1/(4*bank)) := by
    dominance only [N_bank, N_facts, pos, hp, hc]
  have hd : Ev (|lhs - old - q| ≤ 1/(4*bank)*r^2) := by
    dominance only [N_bank, N_facts, pos, hp, h]
  evt [hb, hc', hq, hd]
  price only [hb, hc', hq, hd, bank_pos]

omit [Cut] [Run] in
theorem ready_high (t : ℝ) : DSS.Ready 4 (2*t) (2*|t|+10) := by
  unfold DSS.Ready
  price

theorem scalar_bound {c : ℋ ℝ} {v : ℝ}
    (hp : rapid.S (2*t) c p) (hr : Ev (realSym p ∧ echoSym per p))
    (hf : Ev (Test per f)) (h : H (2*t-v) f r) :
    H (-v) (DSS.op p f) (c*r) := by
  obtain ⟨rh, re⟩ := Ev.and_iff.mp hr
  obtain ⟨reg, dom⟩ := hp.bound rh re (ready_high t)
    (hf.mono fun h => (h _).2.2) (h.has.mono fun h => h.2)
  rw [show 2*t-v - 2*t = -v by ring] at reg dom
  exact ⟨reg.mono (fun h => ⟨DSS.op_zero .., h⟩), dom.trans (h.norm.mul_left c)⟩

namespace Here

/-- Mapping properties and additivity for the test and its correction. -/
theorem left_bound (hu : Here u) (ht : t ∈ levels)
    (hp : rapid.S (2*t) (powN (-100*η)) p) (hr : Ev (realSym p ∧ echoSym per p))
    (hf : Ev (Test per f)) {v : ℝ} (h : H (2*t-v) f r) :
    H (-v) ((music u).B t f) r ∧ H (-v) (DSS.op p f) (powN (-100*η)*r) ∧
    Ev (DSS.op (leftSymbol t u + p) f = (music u).B t f + DSS.op p f) := by
  have b := (hu.left_standard ht).of_standard (r := rapid)
  refine ⟨(scalar_bound b (hu.left_reality ht) hf h).mono (by dominance only),
    scalar_bound hp hr hf h, ?_⟩
  obtain ⟨_, -, bt⟩ := b.temper
  obtain ⟨_, -, pt⟩ := hp.temper
  evt [bt, pt, hf]
  exact bt.add_op pt (ready_high t) (hf _).2.2

theorem sep (hu : Here u) (hη : Tiny η) (ht : t ∈ levels)
    (hp : rapid.S (2*t) (powN (-100*η)) p) (hr : Ev (realSym p ∧ echoSym per p)) :
    Ev (Solve.Sep per t (DSS.op (leftSymbol t u + p)) (music u).R (1/(2*bank))) := by
  unfold Solve.Sep
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro w hw
  have reg := (hu.plays.and hw).mono fun h => h.1.reg t ht _ h.2
  have f : H (t+1) ((music u).R w) (Mn per (t-1) w) := by
    refine ⟨reg.mono (fun h => (h.1 _).2), ?_⟩
    refine Gauge.Dom.mono_left (cost_mul N_bank.bd _) ?_
    evt [reg]
    rw [Real.norm_of_nonneg (Gear.norm_nonneg ..)]
    exact reg.2.trans (le_abs_self _)
  obtain ⟨b, g, eq⟩ := hu.left_bound ht hp hr (reg.mono fun h => h.1)
    (v := t-1) (f.lower priced)
  have old := (hu.plays.and hw).mono fun h => h.1.sep t ht _ h.2
  refine keep (q := 0) hη.1 Gauge.Dom.zero (.all (by simp)) old ?_
  have vh : H (t-1) w (Mn per (t-1) w) :=
    ⟨hw.mono (fun h => (h _).2), .refl⟩
  apply ((g.pairing vh).trans (by dominance only [hη, N_facts])).congr
  evt [b.has, g.has, vh.has, eq] with b g w eq
  rw [eq, pair_add b g w, add_sub_cancel_left, sub_zero]

end Here

/-- Energy and separation after correction.
We weaken constants by a factor of two. -/
theorem Tune.coercion (h : Tune η s u j x)
    {t : ℝ} (ht : t ∈ Solve.levels) :
    ∃ b : ℋ (Loc → ℂ),
      rapid.S (2*t) 1 b ∧
      Ev (DSS.realSym b ∧ DSS.echoSym per b) ∧
      Ev (Strong per t (DSS.op b) (motion η s u x) (1/(2*bank))) ∧
      Ev (Solve.Sep per t (DSS.op b) (music u).R (1/(2*bank))) := by
  obtain ⟨p, hp, sharp, hr, up⟩ := h.upright ht
  have hu := h.here
  have hη := h.tiny
  refine ⟨leftSymbol t u + p, ?_, ?_, ?_, hu.sep hη ht hp hr⟩
  · exact (hu.left_standard ht).of_standard.add
      (hp.mono le_rfl (by dominance only [hη, N_facts]))
  · evt [hu.left_reality ht, hr] with a b
    exact ⟨a.1.add b.1, a.2.add b.2⟩
  -- For Strong, start with the form lower bound on rowQ.
  obtain ⟨c, hc, pos⟩ := (h.row_form ht sharp hr).bound (.all per_pos) t
    (by dsimp [rapid]; price only [beta_info])
    (up.mono fun up z hz => (up z hz).1) (up.mono fun up z hz => (up z hz).2)
  unfold Strong
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro f hf
  refine keep hη.1 hc ((pos.and hf).mono fun h => h.1 _ h.2)
    ((hu.plays.and hf).mono fun h => h.1.coercive t ht _ h.2) ?_
  -- Remains: estimate new form − old form − rowQ. Use motion comparison.
  have reg := hf.mono fun h => h 30
  have n : H t f (Mn per t f) := ⟨hf.mono (fun h => (h _).2), .refl⟩
  obtain ⟨b, g, eq⟩ := hu.left_bound ht hp hr hf (v := t) (n.lower priced)
  obtain ⟨e, e'⟩ := h.compare ht reg n
  apply (Gauge.Dom.add ((b.pairing e).trans (by dominance only [hη, N_facts]))
    ((g.pairing e').trans (by dominance only [hη, N_facts]))).congr
  evt [eq, b.has, g.has, (h.bound ht reg n).has, (hu.old ht reg n).has, e.has, e'.has]
    with eq b g v w e e'
  rw [eq]
  exact (pair_balance b g v w (e.lower priced) (e'.lower priced)).symm

/-! ## Inversion -/

variable {g : ℋ Met} {d : ℋ ℝ} {z : ℋ (Bool → State)}

namespace Tune

theorem fd_D (hu : Here u) {c b : ℋ Cell}
    (hc : Ev (Ticket c)) (hb : Ev (Ticket b)) (d : ℋ ℝ) :
    Ev (D u (fd d c b) = fd d (D u c) (D u b)) := by
  evt [hu.seat, hc, hb] with h hc hb
  simpa only [fd, sub_eq_add_neg, smul_add, smul_neg, neg_smul] using h.D_lin hc hb d⁻¹ (-d⁻¹)

theorem motion_symm (h : Tune η s u j x)
    (hr : Ev (Has per 30 f)) :
    Ev ((motion η s u x f).Symm) := by
  have ticket := h.here.prescribe_ticket η hr
  evt [h.here.seat, ticket, h.kick_symm (ticket.mono fun c => c.metric.1)]
    with seat hc hk
  exact (seat.sym hc).add hk

theorem motion_sub (h : Tune η s u j x)
    (hf : Ev (Has per 30 f)) (hg : Ev (Has per 30 g)) :
    Ev (motion η s u x (f-g) = motion η s u x f - motion η s u x g) := by
  have p := h.here.prescribe_ticket η hf
  have q := h.here.prescribe_ticket η hg
  evt [h.here.prescribe_sub η hf hg,
    fd_D h.here p q 1,
    h.kick_order.op_sub ok2_30
      (p.mono fun c => c.metric.2) (q.mono fun c => c.metric.2)] with pm Dm km
  simp only [fd, inv_one, one_smul] at Dm
  unfold motion mainOp
  rw [pm, Dm]
  exact (congrArg (_ + ·) km).trans (sub_add_sub_comm ..)

theorem reg30 (hr : Ev (Has per m f)) : Ev (Has per 30 f) :=
  hr.mono fun hf => ⟨hf.1, hf.2.lower roomy⟩

/-- Difference bound; use N as a convenient internal Lipschitz constant. -/
theorem coarse (h : Tune η s u j x)
    (hf : Ev (Has per m f)) (hg : Ev (Has per m g))
    (ht : t ∈ levels) (hm : t ≤ m) {a : ℝ} (ha : a ≤ t-1) :
    Ev (Mn per a (motion η s u x f - motion η s u x g)
      ≤ powN 1 * Mn per t (f-g)) := by
  have hd : Ev (Has per m (f-g)) :=
    (hf.and hg).mono fun h => ⟨h.1.1.sub h.2.1, h.1.2.sub h.2.2⟩
  have h0 : H t (f-g) (Mn per t (f-g)) :=
    ⟨hd.mono (fun h => h.2.lower hm), .refl⟩
  evt [h.motion_sub (reg30 hf) (reg30 hg),
    ((h.bound ht (reg30 hd) h0).lower ha).test zero_lt_one] with e b
  rw [abs_of_nonneg (Gear.norm_nonneg ..)] at b
  rw [← e]
  exact b.2

theorem lip (h : Tune η s u j x) :
    Ev (FLip per m (motion η s u x)) := by
  apply Ev.and
  · simp only [Ev.forall_iff, Ev.imp_iff]
    intro f hf
    have hr := reg30 hf
    exact (h.motion_symm hr).and
      ((h.bound Level.top.mem hr ⟨hf.mono (fun hf => hf.2), .refl⟩).has)
  · apply Ev.exists_iff.mpr
    refine ⟨powN 1, ?_⟩
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro f g hf hg
    exact (h.coarse hf hg Level.top.mem le_rfl le_rfl).and
      (h.coarse hf hg Level.low.mem Level.low.le roomy)

theorem cost : rapid.g.Dom (2*bank) 1 := by dominance only [N_bank]

omit [Cut] in
theorem pos : Ev (0 < 2*bank) :=
  Ev.all (mul_pos (by norm_num) bank_pos)

theorem weak (h : Tune η s u j x)
    (hr : Ev (Has per m f))
    (ht : t ∈ levels) (hl : t ≤ m-1)
    (hy : H t (motion η s u x f) r) :
    H t f r := by
  obtain ⟨_, hb, hs, hc, -⟩ := h.coercion ht
  have hd := Solve.prior (.all per_pos) roomy h.lip
    hb hs cost pos hc hl f hr
  exact ⟨hr.mono (fun h => h.2.lower (by price only [hl])), hd.trans hy.norm⟩

theorem half (h : Tune η s u j x)
    (hr : Ev (Has per m f))
    (hy : H (0.505+0) (motion η s u x f) r) :
    H (0.505+0) f r := by
  rw [add_zero] at hy ⊢
  exact h.weak hr levels_half Level.low.half hy

/-- Recover X costs on the metric output of any solve, including at
the one-lower level used in differences. The equation controls L of
that output; apply the energy trace upgrade. -/
theorem output (h : Tune η s u j x)
    (ht : Level t) (hr : Ev (Has per m f))
    {e : ℝ} (hf : F t 0 f (powN e))
    (hy : F t 0 (motion η s u x f) (powN e)) :
    HX (bg u) t (prescribe η u f).g (powN e) := by
  have hr' := reg30 hr
  have pg := h.here.prescribe_F h.tiny ht hr' hf
  apply h.here.upgrade ht.huge pg
  have l := h.here.lower_F ht (h.here.prescribe_ticket η hr') pg
    (h.here.M_cmd hr' (hf.lo.lower priced))
  have k := h.kick_F (t := t-1) (by price only [ht.facts])
    (v := (prescribe η u f).g) (r := powN e) (by simpa only [sub_add_cancel] using pg)
  have h₀ : 0.505 ≤ t-1 := by price only [ht.facts]
  have h₁ : t-1 ≤ t := by price
  apply (((hy.lower h₀ h₁).sub k).sub (l.lower h₀ h₁)).congr
  evt []
  rw [motion, mainOp, lower, add_sub_cancel_right, sub_sub_cancel]

theorem prior (h : Tune η s u j x)
    (hr : Ev (Has per m f))
    (hy : F (m-1) 0 (motion η s u x f) r) :
    F (m-1) 0 f r := by
  refine ⟨h.half hr hy.lo, ?_⟩
  rw [add_zero]
  exact h.weak hr Level.low.mem le_rfl (hy.hi.lower priced)

/-- Solve with full two-level and X bounds. -/
public theorem solve (h : Tune η s u j x)
    {t : ℋ Met} (hs : Ev (t.Symm))
    {e : ℝ} (ht : F m 0 t (powN e)) :
    ∃ f : ℋ Met, Ev (motion η s u x f = t) ∧
      Ev (f.Symm) ∧ F m 0 f (powN e) ∧
      HX (bg u) m (prescribe η u f).g (powN e) := by
  have high := ht.hi
  rw [add_zero] at high
  obtain ⟨b, hb, hr, hc, he⟩ := h.coercion Level.top.mem
  have sep : Ev (∃ R, Solve.Sep per m (DSS.op b) R (1/(2*bank)) ∧
      Solve.Reg per m R (2*bank)) := by
    evt [he, h.here.plays] with he h
    refine ⟨_, he, fun w hw => ?_⟩
    obtain ⟨hw, hw'⟩ := h.reg _ Level.top.mem w hw
    exact ⟨hw, hw'.trans (mul_le_mul_of_nonneg_right
      (by price only [bank_pos]) (Gear.norm_nonneg ..))⟩
  -- Galerkin for the high level.
  obtain ⟨f, eqa, bd⟩ := Solve.solve (.all per_pos) roomy h.lip
    hb hr cost pos hc sep t (hs.and high.has)
  obtain ⟨hr, eq⟩ := Ev.and_iff.mp eqa
  have hy := ht.congr (eq.mono fun q => q.symm)
  have hf : F m 0 f (powN e) := by
    refine ⟨h.half hr hy.lo, ?_⟩
    rw [add_zero]
    exact ⟨hr.mono (fun h => h.2), bd.trans high.norm⟩
  exact ⟨f, eq, hr.mono (fun h => h.1), hf, h.output Level.top hr hf hy⟩

end Tune

/-- A priori estimate for differences, using one extra level on the left
solve to change operators. -/
public theorem Duet.prior (h : Duet η s u j d z)
    {f : ℋ (Bool → Met)}
    (hr : ∀ k : Bool, Ev (Solve.Has per m (f k)))
    {e : ℝ} (htop : F m 0 (f false) (powN e))
    (hslope : F (m-1) 0 (run d .slope (fun k => motion η s u (z k) (f k))) (powN e)) :
    F (m-1) 0 (run d .slope f) (powN e) ∧
    HX (bg u) (m-1) (run d .slope (fun k => (prescribe η u (f k)).g)) (powN e) := by
  have R (k) := Tune.reg30 (hr k)
  have tk (k) := h.here.prescribe_ticket η (R k)
  have eq := h.here.prescribe_fd η (R true) (R false) d
  -- Freeze operator on the secant (one order to spare to pay for the change).
  have hm : F (m-1) 0 (motion η s u (z true) (run d .slope f)) (powN e) := by
    have hv : Ev (Gear.Has per 20 (prescribe η u (f true)).g) :=
      (tk true).mono fun h => h.metric.2.lower priced
    have hw : F (m-1+1) 1 (prescribe η u (f false)).g (powN e) := by
      rw [sub_add_cancel]
      exact h.here.prescribe_F h.tiny Level.top (R false) htop
    apply (hslope.sub (h.change Level.low.huge hv hw)).congr
    evt [Tune.fd_D h.here (tk true) (tk false) d, eq] with eD eq
    simp only [motion, mainOp, run]
    simp only [fd] at eq eD ⊢
    rw [eq, eD, add_sub_add_comm, smul_add, add_sub_assoc, sub_sub_cancel]
    rfl
  have hdf : Ev (Has per m (run d .slope f)) := by
    evt [hr true, hr false] with a b
    exact ⟨(a.1.sub b.1).smul _, (a.2.sub b.2).smul _⟩
  have hf := (h.tune true).prior hdf hm
  refine ⟨hf, ?_⟩
  apply ((h.tune true).output Level.low hdf hf hm).congr
  exact eq.mono fun q => congrArg Prod.fst q

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
