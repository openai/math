module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Eval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Linear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Eval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BScoreRender

/-!
# Proof of the Score correctness, pricing, evaluation and rendering contracts

The certificates on the chain give overall solver legality:

* links compose to link arbitrary packet cuts;
* each cut has the full algebra needed in both solvers;
* line qualifications transport to the very fastest grammar.

Then we apply both solvers. In particular the effective fields that are
free up to a cut fit the grammar at that cut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score

set_option autoImplicit false

noncomputable section
open scoped RealArith

section

open Set ZoomCalc DSL

variable [Zoom] {t : Tune} {σ β ρ : Type}
variable {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}

namespace Hall.Chain

variable (h : H.Chain L G)
include h

/-! ## Linking -/

theorem linked {s v} (hs : IsLowerSet s) (hv : IsLowerSet v) (sub : s ⊆ v) :
    Link H.D (t.cut s) (t.cut v) (G s) (G v) := by
  induction v, hv using Clocks.cutInduction with
  | empty =>
    obtain rfl := sub.antisymm (empty_subset _)
    exact (h.stage hs).sound.link_refl
  | step p ih =>
    by_cases hp : p ∈ s
    · obtain rfl := sub.antisymm (fun _ h => hs h hp)
      exact (h.stage hs).sound.link_refl
    have hsub : s ⊆ Iio p := fun q hq =>
      lt_of_le_of_ne (sub hq) (fun e : q = p => hp (e ▸ hq))
    exact (ih hsub).trans (h.link p) p.lower_pre

theorem bottom {s} (hs : IsLowerSet s) :
    Link H.D ∅ (t.cut s) (G ∅) (G s) :=
  h.linked isLowerSet_empty hs (empty_subset _)

theorem top {s} (hs : IsLowerSet s) :
    Link H.D (t.cut s) univ (G s) (G univ) :=
  h.linked hs isLowerSet_univ (subset_univ _)

theorem master {s} (hs : IsLowerSet s) :
    Logic.Master H.D (G s).sliced H.w :=
  (h.stage hs).sound.master_of_link (fun _ _ => (h.stage hs).vigil.uniform) (h.top hs)

/-! ## Line qualifications -/

theorem ops (b a θ z) :
    ((L a).pilot b (Function.update θ a z)).ops = ((L a).pilot b θ).ops := by
  rw [h.pilot b a a le_rfl]

omit h in
theorem yok {a n y} :
    Logic.YOK (H.vac L (G ∅)) n a y ↔ (L a).YOK (G ∅) n y :=
  ⟨fun k => ⟨k.ok, k.only, k.sane⟩, fun k => ⟨k.ok, k.only, k.sane⟩⟩

variable [Finite ρ] [Lucid.LucidTheory]

theorem across (a) :
    (L a).Fit H (G ∅) (G univ) :=
  ((h.fit a.packet a.idx).lift (h.bottom (isLowerSet_Iio _)) h.ok.down
    (a.packet.pre_note _)).lower (h.top (isLowerSet_Iic _)) h.ok.down

theorem works :
    Logic.Works (H.vac L (G ∅)) (H.looms L) where
  master := h.master isLowerSet_empty
  lambda := (h.bottom isLowerSet_univ).lift h.ok.down.zero h.lambda
  lambda_price := h.ok.lambda
  gain_pos := h.ok.pos
  gain_le := h.ok.le_w
  sane {_ a _} hn hf k b := ((h.across a).closure.sane hn hf k b).1
  C {_ a _} hn hy := yok.mpr ((h.across a).closure.C hn (yok.mp hy))
  T {_ a _} hn hf k := yok.mpr ((h.across a).closure.T hn hf k)
  sane_lim {_ a _ _} hn hv := (h.across a).closure.lim hn (fun k => yok.mp (hv k))
  contracts b a :=
    Raw.Ops.contracts_act (h.ops b a) (fun θ => ((h.across a).ok b θ).contracts)

theorem guide : H.Guided L G where
  link := h.linked
  vac := h.master
  opt hs := (h.stage hs).master h.ok
  fit _ _ := h.across _
  works := h.works

end Hall.Chain

namespace Hall.Played

variable [Finite ρ] [Lucid.LucidTheory] {k : Inputs t σ β ρ}
variable (h : H.Played L G k)
include h

/-! ## Readiness -/

theorem ready :
    Logic.Ready (H.vac L (G ∅)) (H.looms L) k.meter k.seed where
  works := h.chain.works
  ground := by
    have bot := h.allowed.lift (h.chain.bottom isLowerSet_univ) h.chain.ok.down
    exact {
      fits := ⟨bot.bed, bot.head.det, bot.head.vol⟩
      slow := fun _ _ => Clocks.free_inert _
      bounded := fun hn => (bot.bound hn).imp fun _ p b z => p b z.2
      star := fun b z => bot.head.vac b z.2
      gw := fun b a θ => ((h.chain.across a).safe h.allowed.head (h.allowed.accepts a) b θ).gw
    }
  seed_ok := {
    zero := fun b a => (h.chain.across a).closure.seed_zero (h.allowed.takes a) b
    yok := fun hn a => Chain.yok.mpr ((h.chain.across a).closure.seed (h.allowed.takes a) _ hn)
    bounded := h.allowed.seed_bound
  }

/-! ## Vacuum correctness -/

variable {n : MI σ}

open Clocks

theorem symm (b a y) (hy : ((H.vac L (G ∅)).zone b a).saneY y) : Logic.Mirror y := by
  intro ⟨θ, x⟩
  have := ((h.chain.across a).ok b θ).symm (hy θ) (θ a, x)
  simpa only [focus, Function.update_eq_self] using this

theorem lower_before {s u f} (hs : IsLowerSet s) (hu : IsLowerSet u)
    (sub : t.cut s ⊆ u) (hn : n ∈ H.D) (hf : Logic.OK (G ∅).sliced n f) :
    Logic.OK (G s).sliced n (fun b => before u (f b)) :=
  (h.chain.bottom hs).ok_of_free hn
    (h.ready.works.master.ok_before hn hf hu)
    (fun _ => (free_before _ _).mono sub)

variable [Finite σ] [Logic.Theory]

theorem strict (hn : n ∈ H.D) (b a) :
    (L a).strict b (proj a ((H.score L b).dens (k b) n)) :=
  ((h.chain.across a).closure.sane hn
    (h.ready.works.master.ok_proj hn (h.ready.correct.dens_ok hn) a)
    (fun _ => only_proj _ _) b).2

theorem focus_fp (hn : n ∈ H.D) (b a θ) :
    let p := (L a).pilot b θ
    let y := focus a ((H.score L b).wave (k b) a n) θ
    let f := focus a (proj a ((H.score L b).dens (k b) n)) θ
    p.zone.saneY y ∧ p.zone.saneF f ∧
      y = focus a (k.seed b a n) θ + p.ops.C y - p.ops.T f := by
  dsimp only
  refine ⟨h.ready.sane_Y hn b a θ, h.ready.sane_F hn b a θ, ?_⟩
  rw [← Raw.Ops.focus_act_C (a := a) (u := fun z => ((L a).pilot b z).ops) (h.chain.ops b a),
      ← Raw.Ops.focus_act_T (a := a) (u := fun z => ((L a).pilot b z).ops) (h.chain.ops b a)]
  exact congrArg (fun f => focus a f θ) (h.ready.correct.raw_fp hn b a)

end Hall.Played

/-! ## Kicking off optical elimination -/

variable {k : Inputs t σ β ρ}

namespace Hall.Played

open Lucid

variable (h : H.Played L G k)
include h

variable [Finite σ]

theorem upper_head (b θ x) :
    Logic.upper ((H.score L b).fabric (k b)) 0 (θ, x) = ((k b).lead x)⁻¹ := by
  rw [Logic.upper_zero, fabric_zero]
  · rfl
  · rw [fabric_zero]
    exact (h.allowed.head.vac b x).det_ne

variable [Finite ρ] [LucidTheory]

omit [Finite σ] in
theorem armed :
    (H.opt (G ∅)).Armed (H.rigs L) (L.guards H) k.q where
  master := h.chain.guide.opt isLowerSet_empty
  axis a := (h.chain.across a).optical h.allowed.head (h.allowed.accepts a)

variable [Logic.Theory] [RawTheory]

theorem upper_bound {n} (hn : n ∈ H.D) :
    ∃ p, ∀ b, Price p (Logic.upper ((H.score L b).fabric (k b)) n) := by
  by_cases h0 : n = 0
  · subst n
    refine ⟨-(5 * H.w), ?_⟩
    intro b ⟨θ, x⟩
    rw [h.upper_head]
    exact price_inv h.chain.ok.w_pos.le (h.allowed.head.vac b x)
  obtain ⟨_, hn, hf⟩ := h.ready.exists_funds hn
  exact ⟨_, fun b => (h.ready.fabric_lit (hf b)).upper_paid (hf b).valid.modest hn h0⟩

theorem start_ok {n} (hn : n ∈ H.D) :
    (H.opt (G ∅)).G n (fun b => principal ((H.score L b).fabric (k b)) n) := by
  let u b := Logic.upper ((H.score L b).fabric (k b)) n
  have hu : Logic.OK (G ∅).sliced n u :=
    h.ready.works.master.ok_upper h.ready.fabric_fits hn
  obtain ⟨p, hp⟩ := h.upper_bound hn

  let term (i j : Fin 4) (b) : GO t.key := fun z =>
    (z.2.2 i : KC) * (z.2.2 j : KC) * u b (z.1, z.2.1) i j
  have e : (fun b => principal ((H.score L b).fabric (k b)) n) =
      ∑ i, ∑ j, term i j := by
    funext b z
    simp only [principal, form, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact (mul_assoc ..).trans (mul_comm ..)
  rw [e]

  have sum (f : Fin 4 → Cases β ρ → GO t.key) (hh : ∀ i, (H.opt (G ∅)).G n (f i)) :
      (H.opt (G ∅)).G n (∑ i, f i) :=
    Finset.sum_induction _ _ (fun _ _ => h.armed.master.add hn) (h.armed.master.zero hn)
      (fun i _ => hh i)
  refine sum _ fun i => sum _ fun j => ?_
  let c : Backdrop β ρ := Backdrop.momentum i * Backdrop.momentum j
  have fl := h.chain.ok.fluid
  have hc : H.ether c := fl.mul (fl.momentum i) (fl.momentum j)

  let g := Sheet.gather (fun b z => u b z i j)
  have hg : G ∅ n g := hu i j
  have hw : weave H.ether (G ∅ n) (Vista.gather (term i j)) := by
    obtain ⟨_, width⟩ := fl.width
    exact Lucid.simple hc hg (fun b => (width c hc b).lifts)
      (fun b => ((h.chain.stage isLowerSet_empty).vigil.uniform hn hg b).lifts)
  exact tint.of_weave hw fun b z hz =>
    have hm := h.chain.ok.momentum b z.2 hz
    ((hm i).ofK.mul (hm j).ofK).mul (hp b (z.1, z.2.1) i j)

theorem start :
    (H.opt (G ∅)).Start k.q (fun b => principal ((H.score L b).fabric (k b))) where
  ok _ hn := h.start_ok hn
  lead b z _ := congrArg (form · z.2.2) (h.upper_head b z.1 z.2.1)
  price b z hz := by
    change Price (-H.ow) _
    have hw := h.chain.ok.ow_pos
    exact (form_price
      (price_inv (by positivity) (h.allowed.head.opt b z.1 ⟨z, hz, rfl⟩))
      (h.chain.ok.momentum b z hz)).mono (by linarith only [hw])

/-! ## Combine solvers -/

variable [ArcTheory]

theorem correct_of_ham
    (opt : ∀ u, IsLowerSet u →
      (H.opt (G ∅)).Start k.q (fun b => (H.score L b).ham (k b) u)) :
    H.Correct L G k where
  ready := h.ready
  logic := h.ready.correct
  armed := h.armed
  start := h.start

  h hs hu sub hn := h.lower_before hs hu sub hn (h.ready.correct.fabric_ok hn)
  e hs hu sub hn := h.lower_before hs hu sub hn (h.ready.correct.dens_ok hn)
  ham hs hu sub := {
    ok := fun n hn => toSlower (h.chain.bottom hs) hn ((opt _ hu).ok n hn)
      (fun b => ((h.chain.stable b).ham_free (k b) hu n).mono sub)
    lead := (opt _ hu).lead
    price := (opt _ hu).price
  }
  corr hn := (h.chain.bottom isLowerSet_univ).ok_of_free hn (h.ready.correct.corr_ok hn)
    (fun _ => Logic.Loom.corr_free _ _ _ _)

  h_free _ _ _ := Clocks.free_before _ _
  e_free _ _ _ := Clocks.free_before _ _
  ham_free hu _ b := (h.chain.stable b).ham_free (k b) hu _
  h_univ hn b := h.ready.mean_fabric hn b
  h_step {n} hn b a := by
    have e : Clocks.proj a ((H.score L b).fabric (k b) n) = (H.score L b).wave (k b) a n :=
      h.ready.proj_fabric hn b a
    rw [← e]
    exact (Clocks.before_add_proj _ _).symm

  wave_symm hn b a := h.symm b a _ (h.ready.sane_Y hn b a)
  fabric_symm {b} hs _ hn := h.ready.fabric_symm (h.symm b) hn (fun z => hs hn z.2)
  dens_symm {b} hs _ hn := h.ready.density_symm (h.symm b) hn
    (fun _ hm z => hs (h.chain.ok.down.mem hn hm) z.2)
  corr_symm {b} hs _ hn := h.ready.corr_symm (h.symm b) hn
    (fun _ hm z => hs (h.chain.ok.down.mem hn hm.le) z.2)
  strict := h.strict
  focus := h.focus_fp

end Hall.Played

omit [Zoom] in
public theorem makeTheory [RawTheory] [Lucid.LucidTheory] [Logic.Theory]
    [ArcTheory] [Avg.SolverTheory] : Theory where
  guided h := h.guide
  correct h := h.correct_of_ham fun _ hu => (h.armed.average h.start).cut hu

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Score.makeTheory

public theorem Hall.Correct.averaged [Finite σ] [Avg.SolverTheory]
    (h : H.Correct L G k) :
    (H.opt (G ∅)).Averaged (H.rigs L) (L.guards H) k.q
      (fun b => principal ((H.score L b).fabric (k b))) :=
  h.armed.average h.start

/-! ## Proof of the price contract

We do pairs of solver runs. Use `PairPay`: a price estimate for the
results, and an estimate with extra gain on their difference.
-/

namespace Hall
open Logic (PairPay)

variable {k' : Inputs t σ β ρ} {b : Cases β ρ} {τ : Logic.Tariff σ} {d w : ℝ} {n : MI σ}

/-! ### Meeting the hypotheses of solver pricing -/

theorem PricePlan.valid (p : H.PricePlan τ w) (h : H.OK) :
    τ.Valid H.w :=
  ⟨p.balanced, h.w_pos, by rarith [h.w_pos, p.vac, p.reserve]⟩

structure Funded (H : Hall σ β ρ) (L : Lines t σ β ρ) (G : Cuts t σ β ρ)
    (b : Cases β ρ) (τ : Logic.Tariff σ) (w : ℝ) (k : Inputs t σ β ρ) : Prop where
  played : H.Played L G k
  plan : H.PricePlan τ w
  funds : (k b).Funds τ w

structure Twice (H : Hall σ β ρ) (L : Lines t σ β ρ) (G : Cuts t σ β ρ)
    (b : Cases β ρ) (τ : Logic.Tariff σ) (w d : ℝ) (k k' : Inputs t σ β ρ) : Prop where
  l : H.Funded L G b τ w k
  r : H.Funded L G b τ w k'
  close : (k b).Close (k' b) τ w d

theorem Funded.refl (f : H.Funded L G b τ w k) : H.Twice L G b τ w d k k :=
  ⟨f, f, by constructor <;> intros <;> rw [sub_self] <;> exact Price.zero⟩

theorem Funded.valid (f : H.Funded L G b τ w k) :
    τ.Valid H.w :=
  f.plan.valid f.played.chain.ok

theorem Twice.fare (f : H.Twice L G b τ w d k k') : H.w ≤ w := f.l.plan.vac

theorem Twice.pos (f : H.Twice L G b τ w d k k') : 0 < w :=
  f.l.valid.width.trans_le f.fare

variable [Finite σ] [Finite ρ] [Score.Theory]

namespace Funded
variable (f : H.Funded L G b τ w k)
include f

theorem money :
    Logic.Funds (H.vac L (G ∅)) b τ (k.meter b) (k.seed b) where
  valid := f.valid
  sub := f.plan.through
  paid := by
    intro n hn hn0
    rw [add_zero]
    exact fun z => f.funds.bed hn hn0 z.2
  weighed := by
    apply f.played.correct.ready.works.weighed
    intro a n hn hn0
    rw [zero_add]
    exact (f.funds.seed hn hn0 a).mono (add_le_add_right f.plan.vac _)

theorem bounds :
    Logic.Bound (H.vac L (G ∅)) b (H.looms L b) (k.meter b) (k.seed b) τ :=
  f.played.correct.logic.bound f.money

theorem lit [Logic.Theory] [RawTheory] :
    Logic.Lit τ H.w ((H.score L b).fabric (k b)) :=
  f.played.correct.ready.fabric_lit f.money

end Funded

namespace Twice
variable (f : H.Twice L G b τ w d k k')
include f

theorem lip :
    Logic.Delta (H.vac L (G ∅)) b (H.looms L b)
      (k.meter b) (k'.meter b) (k.seed b) (k'.seed b) τ d := by
  apply f.l.played.correct.logic.lip f.r.played.correct.ready f.l.money f.r.money
  · change Price (d + 1000*H.w) _
    exact fun z => (f.close.lead.apply z.2).mono (by rarith [f.fare, f.pos])
  · exact fun _ hn h0 z => f.close.bed hn h0 z.2
  · apply f.l.played.correct.ready.works.weighed
    intro a n hn hn0
    rw [← add_assoc]
    exact (f.close.seed hn hn0 a).mono (add_le_add_right f.fare _)

/-! ### Vacuum prices -/

section
variable (hn : n ∈ τ.D) (nh : n ≠ 0)
include hn nh

theorem wave (a) :
    PairPay d (τ.p n)
      ((H.score L b).wave (k b) a n) ((H.score L b).wave (k' b) a n) :=
  ⟨(f.l.bounds.solve a hn nh).mono (add_zero _).ge,
    (f.r.bounds.solve a hn nh).mono (add_zero _).ge, f.lip.solve a hn nh⟩

theorem fabric :
    PairPay d (τ.p n)
      ((H.score L b).fabric (k b) n) ((H.score L b).fabric (k' b) n) :=
  ⟨(f.l.bounds.fabric hn nh).mono (add_zero _).ge,
    (f.r.bounds.fabric hn nh).mono (add_zero _).ge, f.lip.fabric hn nh⟩

theorem corr :
    PairPay d (τ.p n + τ.reserve - 10^4*w)
      ((H.score L b).corr (k b) n) ((H.score L b).corr (k' b) n) := by
  suffices q : PairPay d (τ.p n + (τ.reserve - 500*H.w))
      ((H.score L b).corr (k b) n) ((H.score L b).corr (k' b) n) from
    q.mono (by rarith [f.fare, f.pos])
  refine ⟨f.l.bounds.corr hn nh, f.r.bounds.corr hn nh, ?_⟩
  rw [add_assoc]
  exact f.lip.corr hn nh

end

variable [Logic.Theory] [RawTheory]

theorem lit :
    Logic.Lit.Pair τ H.w d ((H.score L b).fabric (k b)) ((H.score L b).fabric (k' b)) where
  left := f.l.lit
  right := f.r.lit
  head := by
    rw [fabric_zero, fabric_zero]
    exact fun z => (f.close.lead.apply z.2).mono (by rarith [f.l.valid.width, f.pos])
  paid := f.lip.fabric

end Twice

theorem Funded.quad_uniform [RawTheory]
    (f : H.Funded L G b τ w k) (hn : n ∈ τ.D) :
    UniformZ H.w (Logic.quad (H.Λ b) ((H.score L b).fabric (k b)) n) := by
  have m := f.played.correct
  have v := m.ready.works
  have fits := m.ready.ground.fits.extend (fun _ => Logic.Loom.fabric_zero ..)
    (fun _ => m.logic.fabric_ok)
  exact v.master.ok_uniform (f.money.sub hn)
    (v.master.ok_quad (fun c => H.Λ c) v.lambda fits (f.money.sub hn)) b

section
variable [RawTheory]

omit [Finite σ] [Finite ρ] [Score.Theory] in
theorem pay_before {p} {x y : GM t.key} (h : PairPay d p x y)
    (hx : UniformZ w x) (hy : UniformZ w y) (u) :
    PairPay d p (Clocks.before u x) (Clocks.before u y) where
  left := hx.before_price h.left u
  right := hy.before_price h.right u
  diff := by rw [← Clocks.before_sub]; exact (hx.sub hy).before_price h.diff u

variable [Logic.Theory]

theorem Funded.reaction (f : H.Funded L G b τ w k) (hn : n ∈ τ.D) (nh : n ≠ 0) (u) :
    (H.score L b).reaction (k b) u n =
      Clocks.before u (Logic.quad (H.Λ b) ((H.score L b).fabric (k b)) n) := by
  change Clocks.before u (Logic.dens _ _ n) - Raw.lin _ _ (Clocks.before u _) = _
  rw [Logic.dens_eq f.lit.star (by rw [fabric_zero]; exact Clocks.free_inert _) nh,
    Clocks.before_add, (f.lit.uniform hn).before_lin, fabric_zero, freeze_inert, add_sub_cancel_right]
  rfl

namespace Twice

variable (f : H.Twice L G b τ w d k k') (hn : n ∈ τ.D) (nh : n ≠ 0)
include f hn nh

theorem h (u) :
    PairPay d (τ.p n)
      ((H.score L b).h (k b) u n) ((H.score L b).h (k' b) u n) :=
  pay_before (f.fabric hn nh) (f.l.lit.uniform hn) (f.r.lit.uniform hn) _

variable [ArcTheory]

theorem reaction (u) :
    PairPay d (τ.p n + τ.reserve - 10^4*w)
      ((H.score L b).reaction (k b) u n) ((H.score L b).reaction (k' b) u n) := by
  rw [f.l.reaction hn nh, f.r.reaction hn nh]
  have q := f.lit.quad f.l.valid.modest (f.l.played.chain.ok.lambda b) hn
  rw [τ.base_of_ne nh] at q
  exact pay_before (q.mono (by rarith [f.fare, f.pos]))
    (f.l.quad_uniform hn) (f.r.quad_uniform hn) _

theorem e (u) :
    PairPay d (τ.p n - 10^4*w)
      ((H.score L b).e (k b) u n) ((H.score L b).e (k' b) u n) := by
  have q := f.lit.dens f.l.valid.modest (f.l.played.chain.ok.lambda b) hn
  rw [τ.base_of_ne nh] at q
  exact pay_before (q.mono (by rarith [f.fare, f.pos]))
    (f.l.played.correct.ready.dens_uniform (f.l.money.sub hn) b)
    (f.r.played.correct.ready.dens_uniform (f.r.money.sub hn) b) u

end Twice

end

/-! ### The optical correction -/

section
omit [Finite σ] [Finite ρ] [Score.Theory]

def formMap (q : K4) : KM →ₗ[K] KC where
  toFun m := form m q
  map_add' := by
    intro x y
    simp only [form, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [form, Matrix.smul_apply, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum]

def dqMap (m : KM) (q : K4) : KM →ₗ[K] KC :=
  (formMap q).comp ((LinearMap.mulRight K m⁻¹).comp (LinearMap.mulLeft K (-m⁻¹)))

theorem mean_dq (a : t.Note) (g : MF) (f : GM t.key) :
    Clocks.mean a (dq g f) = dq g (Clocks.mean a f) := by
  funext ⟨θ, x⟩
  exact Clocks.mean_map_congr (f := f) (x := x.1) (dqMap (g x.1) x.2) (fun _ => rfl)

theorem form_pay {x y : KM} {p} {q : K4} (g : PairPay d p x y) (h : Price w q) :
    PairPay d (p+w+w) (form x q) (form y q) where
  left := form_price g.left h
  right := form_price g.right h
  diff := by
    rw [← form_sub, show p+w+w+d = p+d+w+w by rarith]
    exact form_price g.diff h

theorem pay_mean [RawTheory] {x y : GO t.key} {z} {p}
    (hx : Lifts (fun θ => x (θ, z))) (hy : Lifts (fun θ => y (θ, z)))
    (g : ∀ θ, PairPay d p (x (θ, z)) (y (θ, z))) (a θ) :
    PairPay d p (Clocks.mean a x (θ, z)) (Clocks.mean a y (θ, z)) := by
  rw [← Clocks.before_singleton, ← Clocks.before_singleton]
  refine ⟨Raw.before_price_at hx (fun θ => (g θ).left) _ θ,
    Raw.before_price_at hy (fun θ => (g θ).right) _ θ, ?_⟩
  rw [← Pi.sub_apply, ← Clocks.before_sub]
  exact Raw.before_price_at (f := x-y) (hx.sub hy) (fun θ => (g θ).diff) _ θ

end

section

omit [Finite ρ] [Score.Theory]

def excess (s : Score t) (i : Ink t σ) (a : t.Note) (n : MI σ) : GO t.key :=
  s.ham i (Iic a) n - Clocks.mean a (s.ham i (Iio a) n)

theorem trailing_step (s : Score t) (i : Ink t σ) (a : t.Note) :
    s.trailing i (Iic a) n = excess s i a n + Clocks.mean a (s.trailing i (Iio a) n) := by
  change _ - dq _ (Clocks.before _ _) = _ + Clocks.mean a (_ - dq _ _)
  rw [excess, Clocks.before_Iic, Clocks.mean_sub, mean_dq, sub_add_sub_cancel]
  rfl

end

namespace Funded

variable [Logic.Theory] [RawTheory] (f : H.Funded L G b τ w k) (hn : n ∈ τ.D)
include f

theorem trailing_empty (nh : n ≠ 0) (θ z) :
    (H.score L b).trailing (k b) ∅ n (θ, z) =
      form (Logic.remainder Logic.upper ((H.score L b).fabric (k b)) n (θ, z.1)) z.2 := by
  rw [trailing, ham_empty, h_empty]
  change form (Logic.upper _ _ _) z.2 - form (-((k b).lead z.1)⁻¹ * _ * _) z.2 = _
  rw [Logic.upper_eq (f.lit.star _).det_ne nh, fabric_zero,
    EE.linInv, EE.raise, neg_mul, neg_mul, ← form_sub]
  congr 1
  exact add_sub_cancel_right _ _

include hn

theorem lifts {u} (hu : IsLowerSet u) {z} (hz : z ∈ H.Ω b) :
    Lifts (fun θ => (H.score L b).trailing (k b) u n (θ, z)) := by
  have h := f.played.correct
  have hn' := f.money.sub hn
  have hs := h.ham isLowerSet_empty hu (empty_subset _)
  have hw := h.armed.master.well hn' (hs.ok _ hn') b
  have hh : UniformZ H.w ((H.score L b).h (k b) u n) :=
    (f.lit.uniform hn).before _
  exact (hw.lifts.comp (LiftsOn.id.pair (.const z)) (fun _ _ => hz)).sub
    ((hh.lifts.comp (LiftsOn.id.pair (.const z.1)) (fun _ _ => trivial)).linear
      (dqMap ((k b).lead z.1) z.2))

end Funded

/-- Price estimate for optics in a domain. -/
abbrev Total (Ω : Avg.Port) (d p : ℝ) (f g : GO t.key) :=
  ∀ z ∈ Avg.over Ω, PairPay d p (f z) (g z)

namespace Twice

variable (f : H.Twice L G b τ w d k k')
include f

omit [Finite σ] [Finite ρ] [Score.Theory] in
theorem momentum {z} (hz : z ∈ H.Ω b) : Price (-w) z.2 :=
  (f.l.played.chain.ok.momentum b _ hz).mono (by rarith [f.l.plan.opt, f.pos])

variable [Logic.Theory] [RawTheory] (hn : n ∈ τ.D) (nh : n ≠ 0)
include hn nh

theorem principal_pos :
    Total (H.Ω b) d (τ.p n - 50*w) (principal ((H.score L b).fabric (k b)) n)
      (principal ((H.score L b).fabric (k' b)) n) := by
  have q := f.lit.upper f.l.valid.modest hn
  rw [τ.base_of_ne nh] at q
  intro ⟨θ, z⟩ hz
  exact (form_pay ⟨q.left _, q.right _, q.diff (θ, z.1)⟩
    (f.momentum (z := z) hz)).mono (by rarith [f.fare, f.pos])

theorem trailing
    (hx : ∀ a, Total (H.Ω b) d (τ.p n + τ.reserve - 10^4*w)
      (excess (H.score L b) (k b) a n) (excess (H.score L b) (k' b) a n))
    {u} (hu : IsLowerSet u) :
    Total (H.Ω b) d (τ.p n + τ.reserve - 10^4*w)
      ((H.score L b).trailing (k b) u n) ((H.score L b).trailing (k' b) u n) := by
  induction u, hu using Clocks.cutInduction with
  | empty =>
    intro ⟨θ, z⟩ hz
    rw [f.l.trailing_empty nh, f.r.trailing_empty nh]
    have q := f.lit.upper_tail f.l.valid.modest hn
    rw [τ.base_of_ne nh] at q
    exact (form_pay ⟨q.left _, q.right _, q.diff (θ, z.1)⟩
      (f.momentum (z := z) hz)).mono (by rarith [f.fare, f.pos])
  | step a ih =>
    rw [trailing_step, trailing_step]
    intro ⟨θ, z⟩ hz
    exact (hx a _ hz).add
      (pay_mean (f.l.lifts hn (isLowerSet_Iio _) (z := z) hz)
        (f.r.lifts hn (isLowerSet_Iio _) hz) (fun _ => ih _ hz) a θ)

end Twice

omit [Finite σ] [Finite ρ] [Score.Theory] in
theorem Twice.q (f : H.Twice L G b τ w d k k') :
    Raw.PriceOn (H.Ω b) (d + 100*w) (k.q b - k'.q b) := by
  intro z hz
  -- Use the hall's vacuum width for background, with weakening to the larger width.
  exact (Q_price_sub (z := z) f.pos.le
    ((f.l.played.allowed.head.vac b _).mono f.fare)
    ((f.r.played.allowed.head.vac b _).mono f.fare)
    (f.momentum hz)
    (f.close.lead.apply z.1)).mono (by rarith [f.pos])

/-! ### Combining the prices -/

abbrev PairContrast (s : Score t) (i j : Ink t σ) (Ω : Avg.Port)
    (n : MI σ) (d p r w : ℝ) :=
  s.Contrast i j n (p - 10^4*w) p (p + r - 10^4*w) (PairPay d) (Total Ω d)

section
omit [Finite ρ] [Score.Theory]
variable {s : Score t} {i j : Ink t σ} {Ω : Avg.Port} {p r : ℝ}

theorem PairContrast.cost (h : PairContrast s i j Ω n d p r w) :
    s.Cost i Ω n (p - 10^4*w) p (p + r - 10^4*w) where
  wave a := (h.wave a).left
  h hu := (h.h hu).left
  e hu := (h.e hu).left
  ham hu := fun _ hz => (h.ham hu _ hz).left
  generator a ℓ := fun _ hz => (h.generator a ℓ _ hz).left
  reaction hu := (h.reaction hu).left
  trailing hu := fun _ hz => (h.trailing hu _ hz).left
  corr := h.corr.left
  flux a ℓ := fun _ hz => (h.flux a ℓ _ hz).left

theorem PairContrast.delta (h : PairContrast s i j Ω n d p r w) :
    s.Delta i j Ω n (p+d - 10^4*w) (p+d) (p+d + r - 10^4*w) := by
  rw [show p+d+r-10^4*w = p+r-10^4*w+d by rarith, show p+d-10^4*w = p-10^4*w+d by rarith]
  exact {
    wave := fun a => (h.wave a).diff
    h := fun hu => (h.h hu).diff
    e := fun hu => (h.e hu).diff
    ham := fun hu _ hz => (h.ham hu _ hz).diff
    generator := fun a ℓ _ hz => (h.generator a ℓ _ hz).diff
    reaction := fun hu => (h.reaction hu).diff
    trailing := fun hu _ hz => (h.trailing hu _ hz).diff
    corr := h.corr.diff
    flux := fun a ℓ _ hz => (h.flux a ℓ _ hz).diff
  }
end

section
omit [Finite σ] [Finite ρ] [Score.Theory]

/-- Pay scale for the optical solver. -/
@[expose] public def scale (τ : Logic.Tariff σ) (w : ℝ) : Avg.PayScale σ where
  degrees := τ.D
  fee n := τ.p n - 50*w
  reserve := τ.reserve - 50*w
  w := w

public theorem PricePlan.scale_fits (p : H.PricePlan τ w) (h : H.OK) :
    (scale τ w).Fits H.D H.ow where
  down := p.balanced.down
  subset := p.through
  cost := p.opt
  reserve := by simp only [scale]; rarith [p.vac, h.w_pos, p.reserve]
  split := by intro _ _ hn hm he; simp only [scale]; rarith [p.balanced.add he hn hm]

end

namespace Twice

variable (f : H.Twice L G b τ w d k k')
include f

variable [RawTheory] [Logic.Theory]

theorem scale_principal :
    (scale τ w).Delta (Avg.over (H.Ω b)) d
      (principal ((H.score L b).fabric (k b))) (principal ((H.score L b).fabric (k' b))) where
  left _ hn nh _ hz := (f.principal_pos hn nh _ hz).left
  right _ hn nh _ hz := (f.principal_pos hn nh _ hz).right
  pos _ hn nh _ hz := (f.principal_pos hn nh _ hz).diff
  head z hz := by
    rw [Pi.sub_apply, f.l.played.correct.start.lead b hz, f.r.played.correct.start.lead b hz]
    exact f.q z.2 hz

variable [Avg.SolverTheory]

theorem step (hn : n ∈ τ.D) (nh : n ≠ 0) (a θ z) (hz : z ∈ H.Ω b) :
    let s := H.score L b
    let x := (θ, z)
    (∀ ℓ, PairPay d (τ.p n - 10^4*w) (s.generator (k b) a ℓ n x) (s.generator (k' b) a ℓ n x)) ∧
    (∀ ℓ, PairPay d (τ.p n + τ.reserve - 10^4*w) (s.flux (k b) a ℓ n x) (s.flux (k' b) a ℓ n x)) ∧
    PairPay d (τ.p n + τ.reserve - 10^4*w) (excess s (k b) a n x) (excess s (k' b) a n x) := by
  dsimp only
  have al := f.l.played.correct.averaged
  have ar := f.r.played.correct.averaged
  have ht := f.l.plan.scale_fits f.l.played.chain.ok
  have l := al.pay b ht f.scale_principal.left a θ
  have r := ar.pay b ht f.scale_principal.right a θ
  have sub := al.lip ar b ht f.scale_principal a θ
  refine ⟨fun ℓ => ?_, fun ℓ => ?_, ?_⟩
  · exact PairPay.mono ⟨l.gen ℓ n hn nh (θ a, z) hz, r.gen ℓ n hn nh _ hz,
      sub.gen ℓ n hn nh _ hz⟩ (by simp only [scale]; rarith [f.pos])
  · exact PairPay.mono ⟨l.flux ℓ n hn nh z hz, r.flux ℓ n hn nh _ hz,
      sub.flux ℓ n hn nh _ hz⟩ (by simp only [scale]; rarith [f.pos])

  · simp only [excess, Pi.sub_apply, ham_Iic]
    exact PairPay.mono ⟨l.correction n hn nh z hz, r.correction n hn nh _ hz,
      sub.correction n hn nh _ hz⟩ (by simp only [scale]; rarith [f.pos])

theorem contrast [ArcTheory] (hn : n ∈ τ.D) (nh : n ≠ 0) :
    PairContrast (H.score L b) (k b) (k' b) (H.Ω b) n d (τ.p n) τ.reserve w where
  wave := f.wave hn nh
  h _ := f.h hn nh _
  e _ := f.e hn nh _
  reaction _ := f.reaction hn nh _
  corr := f.corr hn nh
  generator a ℓ z hz := (f.step hn nh a z.1 z.2 hz).1 ℓ
  flux a ℓ z hz := (f.step hn nh a z.1 z.2 hz).2.1 ℓ
  trailing := f.trailing hn nh (fun a z hz => (f.step hn nh a z.1 z.2 hz).2.2)
  ham hu z hz := by
    have h := f.l.played.correct.averaged.lip_cut f.r.played.correct.averaged b
      (f.l.plan.scale_fits f.l.played.chain.ok) f.scale_principal hu
    exact PairPay.mono ⟨h.left n hn nh z hz, h.right n hn nh z hz, h.pos n hn nh z hz⟩
      (by simp only [scale]; rarith [f.pos])

end Twice

end Hall

omit [Zoom] in
public theorem makePriceTheory [RawTheory] [ArcTheory] [Avg.SolverTheory]
    [Lucid.LucidTheory] [Logic.Theory] [Theory] : PriceTheory where
  cost h plan f _ hn nh :=
    (Hall.Twice.contrast (Hall.Funded.refl (d := 0) ⟨h, plan, f⟩) hn nh).cost
  delta h h' plan f f' close _ hn nh :=
    (Hall.Twice.contrast ⟨⟨h, plan, f⟩, ⟨h', plan, f'⟩, close⟩ hn nh).delta
  upper_cost h plan f _ hn nh :=
    ((Hall.Funded.lit ⟨h, plan, f⟩).upper_paid (plan.valid h.chain.ok).modest hn nh).mono
      (by rarith [plan.vac])
  upper_ok h _ hn :=
    h.correct.ready.works.master.ok_upper h.correct.ready.fabric_fits hn
  generator_ok h _ a _ hv sub hn ℓ :=
    Lucid.toSlower (h.chain.bottom hv) hn (h.correct.averaged.gen a ℓ _ hn)
      fun b => ((h.chain.stable b).generator_free _ a ℓ _).mono sub
  flux_ok h _ a _ hv sub hn ℓ :=
    Lucid.toSlower (h.chain.bottom hv) hn (h.correct.averaged.flux a ℓ _ hn)
      fun b => ((h.chain.stable b).flux_free _ a ℓ _).mono sub

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Score.makePriceTheory

end

/-!
# Auditing evaluated scores

Proof of `EvalTheory`. We treat the mixed case directly. The important
device is using possibly different widths on different discs in the
vacuum calculations. For optics we work on a single phase domain with
a single width. This relies on localizing the aperture.

Plan:
* Local vacuum and optical price lemmas.
* Specialization to per-tag weights.
* Evaluating. For each spacetime point price the vacuum truncation error
  on its disc, separately from pricing the waves. Show we have patches,
  a bare-layer certificate and robust metric safety.
* Verify each step of the bill at evaluation; for optics, invoke
  `SolverTheory`.
-/

section

open Set ZoomCalc Raw

variable [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ]
variable {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
variable {k : Inputs t σ β ρ} {b : Cases β ρ}

/-! ## Pricing in parts -/

variable {w : ℝ} {τ : Logic.Tariff σ}

section
variable {s : Score t} {i : Ink t σ} {n : MI σ} {p : ℝ}

theorem price_wave_sum (h : ∀ a, Price p (s.wave i a n)) :
    Price p (s.fabric i n - inert (i.bed n)) := by
  rw [fabric_eq, add_sub_cancel_left]
  exact Price.sum fun _ _ => h _

/-- Fabric pricing from bed and waves on a region. -/
structure Scope (s : Score t) (i : Ink t σ) (τ : Logic.Tariff σ)
    (w : ℝ) (U : Set K4) : Prop where
  width : 0 ≤ w
  head : ∀ x ∈ U, Logic.Background w (i.lead x)
  bed {n : MI σ} : n ∈ τ.D → n ≠ 0 → PriceOn U (τ.p n) (i.bed n)
  wave {n : MI σ} : n ∈ τ.D → n ≠ 0 → ∀ a, Price (τ.p n) (s.wave i a n)

variable {U : Set K4}

theorem Scope.fabric (h : Scope s i τ w U) (hn : n ∈ τ.D) :
    Above U (τ.base n + -w) (s.fabric i n) := by
  by_cases nh : n = 0
  · subst n
    rw [τ.base_zero, zero_add, fabric_zero]
    exact fun z hz => (h.head z.2 hz).price
  rw [τ.base_of_ne nh]
  apply PriceOn.mono (p := τ.p n) _ (by rarith [h.width])
  rw [← sub_add_cancel (s.fabric i n) (inert (i.bed n))]
  exact fun z hz => (price_wave_sum (h.wave hn nh) z).add (h.bed hn nh z.2 hz)

theorem Scope.board {x} (h : Scope s i τ w (disc w x)) (θ)
    (hol : ∀ n ∈ τ.D, Hol (freeze (s.fabric i n) θ) (disc w x)) :
    Logic.Board τ w (θ, x) (s.fabric i) where
  hol := hol _
  head := by rw [fabric_zero]; exact h.head _ mem_disc_self
  price hn _ hz := h.fabric hn _ hz

theorem Scope.upper (h : Scope s i τ w U) (ht : τ.Modest w) (hn : n ∈ τ.D) :
    Above U (τ.base n + -(30*w)) (Logic.upper (s.fabric i) n) := by
  intro z hz
  have f : Logic.AtPair τ 0 (-w) z (s.fabric i) (s.fabric i) :=
    fun _ hn => Logic.PairPay.refl (h.fabric hn z hz)
  have head : Logic.Background w (s.fabric i 0 z) := by rw [fabric_zero]; exact h.head z.2 hz
  exact ((f.inverse ht head head).1 hn).left

end

namespace Hall

/-- Pricing at the aperture projection. -/
structure Sight (H : Hall σ β ρ) (L : Lines t σ β ρ) (b : Cases β ρ)
    (i : Ink t σ) (τ : Logic.Tariff σ) (w : ℝ) : Prop where
  scope : Scope (H.score L b) i τ w (H.view b)
  ok : H.OK
  plan : H.PricePlan τ w

theorem Sight.pay {i} (h : H.Sight L b i τ w) :
    (scale τ w).Pays (Avg.over (H.Ω b)) (principal ((H.score L b).fabric i)) := by
  have ht : τ.Modest w := ⟨h.plan.balanced, h.scope.width,
    by rarith [h.scope.width, h.plan.reserve]⟩
  intro n hn nh z hz
  have p := h.scope.upper ht hn (z.1, z.2.1) ⟨z.2, hz, rfl⟩
  rw [τ.base_of_ne nh] at p
  change Price (τ.p n - 50*w) _
  exact (form_price p (h.ok.momentum b z.2 hz)).mono
    (by rarith [h.scope.width, h.plan.opt, h.ok.ow_pos])

theorem Sight.ham [Avg.SolverTheory] (h : H.Sight L b (k b) τ w) (sol : H.Correct L G k)
    {u} (hu : IsLowerSet u) {n} (hn : n ∈ τ.D) (nh : n ≠ 0) :
    Above (H.Ω b) (τ.p n - 50*w) ((H.score L b).ham (k b) u n) :=
  sol.averaged.pay_cut b (h.plan.scale_fits h.ok) h.pay hu n hn nh

/-! ### Widths of series coefficients -/

section

variable [RawTheory] [Logic.Theory] {n : MI σ}

theorem Correct.fabric_width (sol : H.Correct L G k) (hn : n ∈ H.D) (b) :
    UniformZ H.w ((H.score L b).fabric (k b) n) :=
  sol.ready.fabric_uniform hn b

theorem Correct.dens_width (sol : H.Correct L G k) (hn : n ∈ H.D) (b) :
    UniformZ H.w ((H.score L b).dens (k b) n) :=
  sol.ready.dens_uniform hn b

end

/-! ## Weight estimate at two widths -/

section Weights

variable {D : Set (MI σ)} {f : σ → ℝ}

theorem Weights.sight (g : H.Weights L b (k b) D f w) (h : H.Played L G k) :
    H.Sight L b (k b) (Logic.Tariff.weighted D f (10^9*w)) w where
  ok := h.chain.ok
  plan := ⟨Logic.Tariff.weighted_balanced g.down, g.through, g.vac, g.opt,
    by change _ ≤ 10^9*w; rarith [g.vac, h.chain.ok.w_pos]⟩
  scope := {
    width := h.chain.ok.w_pos.le.trans g.vac
    head := fun x _ => (h.allowed.head.vac b x).mono g.vac
    bed := g.view
    wave := g.wave
  }

variable [ArcTheory] {n : MI σ}

theorem Weights.density {i : Ink t σ} (g : H.Weights L b i D f w)
    (hn : n ∈ D) (nh : n ≠ 0) (z) :
    Price (MI.weight f n) ((H.score L b).fabric i n z) ∧
    Price (MI.weight f n) ((H.score L b).dens i n z) := by
  obtain ⟨v, hv, hvw, l, hg, hb, hol⟩ := g.disc z.2
  let t := Logic.Tariff.weighted D f (10^9*v)
  have scope : Scope (H.score L b) i t v (ZoomCalc.disc v z.2) := by
    refine ⟨hv.le, hg, hb _, ?_⟩
    intro m hm hm' a
    exact (g.wave hm hm' a).mono
      (by change MI.weight f m + 10^9*v ≤ _; rarith [hvw, g.vac])
  have ht : t.Modest v := ⟨Logic.Tariff.weighted_balanced g.down, hv.le,
    by change _ ≤ 10^9*v; rarith [hv]⟩
  have board := scope.board z.1 fun m hm => hol m hm z.1
  have he : t.base n = MI.weight f n + 10^9*v := t.base_of_ne nh
  exact ⟨(board.price hn _ mem_disc_self).mono (by rw [he]; rarith [hv]),
    ((board.refl (d := 0)).dens ht l hn).left.mono (by rw [he]; rarith [hv])⟩

variable [Avg.SolverTheory] [RawTheory] [Logic.Theory]

theorem Weights.bounds (g : H.Weights L b (k b) D f w)
    (h : H.Played L G k) (sol : H.Correct L G k)
    (hn : n ∈ D) (nh : n ≠ 0) {u} (hu : IsLowerSet u) :
    Price (MI.weight f n) ((H.score L b).h (k b) u n) ∧
    Price (MI.weight f n) ((H.score L b).e (k b) u n) ∧
    Above (H.Ω b) (MI.weight f n) ((H.score L b).ham (k b) u n) :=
  ⟨(sol.fabric_width (g.through hn) b).before_price (fun z => (g.density hn nh z).1) _,
   (sol.dens_width (g.through hn) b).before_price (fun z => (g.density hn nh z).2) _,
   ((g.sight h).ham sol hu hn nh).mono (by
     change _ ≤ MI.weight f n + 10^9*w - _
     rarith [g.vac, h.chain.ok.w_pos])⟩

end Weights

/-! ## Evaluation -/

structure Run (H : Hall σ β ρ) (L : Lines t σ β ρ) (G : Cuts t σ β ρ)
    (k : Inputs t σ β ρ) (b : Cases β ρ) (m : ℕ) (W : World) (c : ℝ) : Prop where
  played : H.Played L G k
  guided : H.Guided L G
  sol : H.Correct L G k
  cap (n : MI σ) : n.size ≤ m → n ∈ H.D
  sym : (k b).Symmetric H.D
  rep : W.Represents H b
  far : W.Far m c

/-- Wave hypothesis, disc-by-disc hypothesis. Like mixed but we verify
refreshed pilot safety separately. -/
structure Trial (H : Hall σ β ρ) (L : Lines t σ β ρ) (G : Cuts t σ β ρ)
    (k : Inputs t σ β ρ) (b : Cases β ρ) (m : ℕ) (W : World) (c : ℝ) : Prop
    extends H.Run L G k b m W c where
  wave {n : MI σ} : n.size ≤ m → n ≠ 0 → ∀ a,
    Price (c*n.size + W.r + 10^12*W.w) ((H.score L b).wave (k b) a n)

  local_width (x : K4) : ∃ v, 0 < v ∧ v ≤ H.w ∧ Price (-v) W.Λ ∧
    (∀ y ∈ disc v x, Logic.Background v ((k b).lead y)) ∧
    (∀ n : MI σ, n.size ≤ m → n ≠ 0 → PriceOn (disc v x) (c*n.size + 10^9*v) ((k b).bed n)) ∧
    (∀ n : MI σ, n.size ≤ m → ∀ θ, Hol (freeze ((H.score L b).fabric (k b) n) θ) (disc v x))
  view {n : MI σ} : n.size ≤ m → n ≠ 0 →
    PriceOn (H.view b) (c*n.size + W.r + 10^12*W.w) ((k b).bed n)

variable {m : ℕ} {W : World} {c : ℝ}

def reserve (W : World) : ℝ := W.r + 10^12 * W.w

namespace Run

variable (h : H.Run L G k b m W c)
include h

theorem ok : H.OK := h.played.chain.ok

theorem pos : 0 < W.w := h.rep.ok.pos

theorem r_bound : 10000*W.w ≤ W.r := by
  rarith [h.rep.ok.reserve, h.rep.ok.gain_pos]

theorem r_pos : 0 < W.r := by rarith [h.pos, h.r_bound]

theorem high : W.e + 10^12*W.w ≤ c*(m+1 : ℝ) := by
  rarith [h.far.bound, h.pos, h.r_pos, le_max_left W.r W.e, le_max_right W.r W.e]

theorem through {n : MI σ} (hn : n ∈ MI.cap m) : n ∈ H.D :=
  h.cap _ (MI.mem_cap.mp hn)

theorem plan :
    H.PricePlan (Logic.Tariff.cap m c (reserve W)) W.w :=
  ⟨Logic.Tariff.cap_balanced, fun _ => h.cap _, h.rep.vac, h.rep.opt,
    by change _ ≤ W.r + _; rarith [h.r_pos, h.pos]⟩

/-! ### Exact metric compatibility and widths -/

theorem fit (a) : (L a).Fit H (G ∅) (G univ) :=
  h.guided.fit a.packet a.idx

theorem terminal_eval :
    ((H.score L b).h (k b) univ).eval m = inert ((k b).base m) := by
  funext z
  simp only [Series.eval, inert, Ink.base, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ hn => congrFun (h.sol.h_univ (h.through hn) b) z

theorem terminal (θ) : (H.score L b).metric (k b) m univ θ = (k b).base m := by
  rw [metric, h.terminal_eval, freeze_inert]

theorem eval_step (a) :
    ((H.score L b).h (k b) (Iio a)).eval m =
    ((H.score L b).h (k b) (Iic a)).eval m + ((H.score L b).wave (k b) a).eval m := by
  simp only [Series.eval, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ hn => h.sol.h_step (h.through hn) b a

theorem metric_step (a θ z) :
    (H.score L b).metric (k b) m (Iio a) (Function.update θ a z) =
      (H.score L b).metric (k b) m (Iic a) θ + freeze ((H.score L b).response (k b) m a θ) z := by
  rw [metric, h.eval_step, eval_h, metric, eval_h]
  funext x
  exact add_left_inj _ |>.mpr (Clocks.free_before _ _ a (mem_Iic.mpr le_rfl) θ z x)

theorem fabric_symm : Logic.Mirror (((H.score L b).fabric (k b)).eval m) :=
  fun z => Logic.eval_isSymm fun n hn => h.sol.fabric_symm h.sym n (h.cap n hn) z

theorem dens_symm : Logic.Mirror (((H.score L b).dens (k b)).eval m) :=
  fun z => Logic.eval_isSymm fun n hn => h.sol.dens_symm h.sym n (h.cap n hn) z

theorem metric_symm (u θ x) :
    ((H.score L b).metric (k b) m u θ x).IsSymm := by
  rw [metric, eval_h]
  exact h.fabric_symm.before u (θ, x)

theorem eff_symm (u θ x) :
    ((H.score L b).eff (k b) m u θ x).IsSymm := by
  rw [eff, eval_e]
  exact h.dens_symm.before u (θ, x)

variable [RawTheory] [Logic.Theory]

theorem uniform_h (u) :
    UniformZ H.w (((H.score L b).h (k b) u).eval m) :=
  UniformZ.sum fun _ hn => (h.sol.fabric_width (h.through hn) b).before _

theorem uniform_e (u) :
    UniformZ H.w (((H.score L b).e (k b) u).eval m) :=
  UniformZ.sum fun _ hn => (h.sol.dens_width (h.through hn) b).before _

theorem uniform (u θ) : UniformZ H.w ((H.score L b).metric (k b) m u θ) :=
  (h.uniform_h u).freeze θ

end Run

/-! ### The two pricing mechanisms -/

namespace Trial

variable (h : H.Trial L G k b m W c)
include h

theorem paid_wave (a) :
    Logic.Paid (Logic.Tariff.cap m c (reserve W)) 0 ((H.score L b).wave (k b) a) := by
  intro n hn nh
  rw [add_zero]
  change Price (_ + (W.r + _)) _
  rw [← add_assoc]
  exact h.wave hn nh a

theorem wave_price (a) : Price (reserve W) (((H.score L b).wave (k b) a).eval m) :=
  ((h.paid_wave a).cap_eval h.far.slope (wave_zero ..)).mono (by rarith [h.far.slope])

theorem metric_price {u} (hu : IsLowerSet u) (θ) :
    Price (reserve W)
      ((H.score L b).metric (k b) m u θ - (H.score L b).metric (k b) m ∅ θ) := by
  induction u, hu using Clocks.cutInduction with
  | empty => rw [sub_self]; exact Price.zero
  | step a ih =>
    have p : Price (reserve W) (freeze (((H.score L b).wave (k b) a).eval m) θ) :=
      fun x => h.wave_price a (θ, x)
    rw [metric, h.eval_step, freeze_add, add_sub_right_comm] at ih
    simpa only [add_sub_cancel_right, metric] using ih.sub p

theorem base_price {u} (hu : IsLowerSet u) (θ) :
    Price (reserve W) ((H.score L b).metric (k b) m u θ - (k b).base m) := by
  rw [← h.terminal θ, ← sub_sub_sub_cancel_right _ _ ((H.score L b).metric (k b) m ∅ θ)]
  exact (h.metric_price hu θ).sub (h.metric_price isLowerSet_univ θ)

/-- At every spacetime point we can choose a width that works for the
full fabric on a disc. -/
theorem board (x) : ∃ v, Logic.Cutoff c (10^9*v) v ∧ v ≤ H.w ∧ Price (-v) (H.Λ b) ∧
    ∀ θ, Logic.Board (Logic.Tariff.cap m c (10^9*v)) v (θ, x)
      ((H.score L b).fabric (k b)) := by
  obtain ⟨v, hv, hvw, l, hg, hb, hol⟩ := h.local_width x
  have scope : Scope (H.score L b) (k b) (Logic.Tariff.cap m c (10^9*v)) v (disc v x) := by
    refine ⟨hv.le, hg, hb _, ?_⟩
    intro n hn nh a
    exact (h.wave hn nh a).mono (by
      change _ + 10^9*v ≤ _
      rarith [hvw, h.rep.vac, h.r_pos, h.pos])
  rw [h.rep.lambda] at l
  exact ⟨v, {slope := h.far.slope, width := hv.le, bound := by rarith [hv]}, hvw, l,
    fun θ => scope.board θ fun n hn => hol n hn θ⟩

theorem patch_empty (θ x) :
    Patch H.w ((H.score L b).metric (k b) m ∅ θ) x := by
  obtain ⟨_, hc, hv, _, board⟩ := h.board x
  rw [metric, h_empty]
  exact ((board θ).eval_patch hc (fun y _ => h.fabric_symm (θ, y))).mono hv

theorem patch [Logic.Theory] [RawTheory] {u} (hu : IsLowerSet u) (θ x) :
    Patch H.w ((H.score L b).metric (k b) m u θ) x := by
  rw [← add_sub_cancel ((H.score L b).metric (k b) m ∅ θ) ((H.score L b).metric (k b) m u θ)]
  exact patch_add (h.patch_empty θ x)
    (((h.uniform u θ).sub (h.uniform ∅ θ)).hol x)
    (fun y _ => (h.metric_symm _ _ _).sub (h.metric_symm _ _ _))
    (fun y _ => h.metric_price hu θ y) (by unfold reserve; rarith [h.rep.vac, h.pos, h.r_pos])

theorem error [ArcTheory] (θ) :
    Price (W.e + 10000*H.w)
      ((H.score L b).eff (k b) m ∅ θ - E W.Λ ((H.score L b).metric (k b) m ∅ θ)) := by
  rw [eff, e_empty, metric, h_empty, h.rep.lambda]
  intro x
  obtain ⟨_, hc, _, l, board⟩ := h.board x
  exact ((board θ).eval_dens hc l).mono (by rarith [hc.width, h.high, h.rep.vac, h.pos])

theorem bare_optic (θ) :
    PriceOn W.Ω W.e
      ((H.score L b).action (k b) m ∅ θ - Q ((H.score L b).metric (k b) m ∅ θ)) := by
  rw [action, metric, h_empty, ham_empty]
  let f := (H.score L b).fabric (k b)
  intro z hz
  have eq : (principal f).eval m (θ, z) = form ((Logic.upper f).eval m (θ, z.1)) z.2 := by
    rw [Series.eval, Series.eval, Finset.sum_apply, Finset.sum_apply]
    exact (map_sum (formMap z.2) _ _).symm
  rw [Pi.sub_apply, freeze, eq, Q, ← form_sub]
  obtain ⟨_, hc, _, _, board⟩ := h.board z.1
  exact (form_price ((board θ).eval_upper hc) (h.rep.ok.momentum z hz)).mono
    (by rarith [hc.width, h.high, h.pos])

variable [RawTheory] [Logic.Theory]

theorem bare_layer [ArcTheory] (θ) :
    bare W.Λ univ W.Ω Q W.e ((H.score L b).metric (k b) m ∅ θ)
      ((H.score L b).eff (k b) m ∅ θ) ((H.score L b).action (k b) m ∅ θ) :=
  bare_of_error (fun x _ => ⟨_, h.patch_empty θ x,
    ((h.uniform_e ∅).freeze θ).hol x, priceOn_of_price (h.error θ)⟩) (h.bare_optic θ)

theorem background {u} (hu : IsLowerSet u) (θ x) :
    Logic.Background H.w ((H.score L b).metric (k b) m u θ x) := by
  have p := h.patch hu θ x
  exact {
    symmetric := h.metric_symm _ _ _
    price := p.price x mem_disc_self
    negative := neg_pos.mp (by rw [← KC.neg_re]; exact p.pos)
    lower := by simpa only [KC.neg_re, neg_neg] using p.low.neg
  }

end Trial

section

omit [Zoom] in
theorem price_tail {A X : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    (g : Series σ (X → A)) (x : X) {p : ℝ}
    (h : ∀ n : MI σ, n.size ≤ m → n ≠ 0 → Price p (g n x)) :
    Price p (g.eval m x - g 0 x) := by
  classical
  have hz : (0 : MI σ) ∈ MI.cap m := by simp
  rw [Series.eval, Finset.sum_apply, ← Finset.sum_erase_add _ _ hz, add_sub_cancel_right]
  exact Price.sum fun n hn => h n (MI.mem_cap.mp (Finset.mem_erase.mp hn).2) (Finset.mem_erase.mp hn).1

end

/-! ### Ordinary implies mixed -/

theorem safe_shift {i : Type} {p : Pilot i} {g g' : MF} (h : p.Safe w g)
    (u : UniformZ w g') (b : ∀ x, Logic.Background w (g' x))
    (d : Price (10^12*w) (g' - g)) :
    p.Safe w g' where
  gw := h.robust u b d
  robust u b d' := h.robust u b (by rw [← sub_add_sub_cancel _ g' g]; exact d'.add d)

namespace Run

variable [RawTheory] [Logic.Theory] [PriceTheory] [Finite ρ]
variable (h : H.Run L G k b m W c) (ord : (k b).Ordinary W m c)
include h ord

theorem trial : H.Trial L G k b m W c where
  toRun := h
  wave := by
    have funds : (k b).Funds (Logic.Tariff.cap m c (reserve W)) W.w := {
      bed := fun hn nh => (ord.bed hn nh).mono
        (by change _ + (W.r + _) ≤ _; rarith [h.pos])
      seed := fun hn nh a => (ord.seed hn nh a).mono
        (by change _ + (W.r + _) + _ ≤ _; rarith [h.pos])
    }
    intro n hn nh a
    rw [add_assoc]
    exact (h.played.cost h.plan funds hn nh).wave a
  view hn nh := priceOn_of_price ((ord.bed hn nh).mono (by rarith [h.pos]))
  local_width x := by
    rw [h.rep.lambda]
    exact ⟨_, h.ok.w_pos, le_rfl, h.ok.lambda b, fun y _ => h.played.allowed.head.vac b y,
      fun _ hn nh => priceOn_of_price ((ord.bed hn nh).mono (by rarith [h.rep.vac, h.pos, h.r_pos])),
      fun n hn θ => ((h.sol.fabric_width (h.cap n hn) b).freeze θ).hol x⟩

theorem refresh (a θ) : ((L a).pilot b θ).Safe H.w ((k b).base m) := by
  let t := h.trial ord
  apply safe_shift ((h.fit a).safe h.played.allowed.head (h.played.allowed.accepts a) b θ)
  · rw [← h.terminal θ]; exact h.uniform _ _
  · rw [← h.terminal θ]; exact t.background isLowerSet_univ θ
  · intro x
    apply price_tail (k b).bed x
    intro n hn nh
    exact (ord.bed hn nh x).mono (by
      rarith [h.rep.vac, h.r_pos, h.pos, mul_nonneg h.far.slope (Nat.cast_nonneg n.size)])

theorem mixed : H.Mixed L b (k b) W m c :=
  ⟨(h.trial ord).wave, (h.trial ord).local_width, h.refresh ord, (h.trial ord).view⟩

end Run

/-! ### Optical rules -/

namespace Trial

variable (h : H.Trial L G k b m W c)
include h

theorem sight : H.Sight L b (k b) (Logic.Tariff.cap m c (reserve W)) W.w where
  ok := h.ok
  plan := h.plan
  scope := {
    width := h.pos.le
    head := fun x _ => (h.played.allowed.head.vac b x).mono h.rep.vac
    bed := fun hn nh => (h.view hn nh).mono (add_assoc ..).ge
    wave := fun hn nh a => (h.wave hn nh a).mono (add_assoc ..).ge
  }

theorem well {u} (hu : IsLowerSet u) :
    Avg.Well W.w (Avg.over W.Ω) (((H.score L b).ham (k b) u).eval m) := by
  rw [h.rep.aperture]
  unfold Series.eval
  refine Finset.sum_induction _ _ (fun _ _ hx hy =>
    ⟨hx.lifts.add hy.lifts, fun z hz => (hx.hol z hz).add (hy.hol z hz)⟩)
    ⟨.const _, fun _ _ => .const _⟩ ?_
  intro n hn
  have f := h.sol.ham isLowerSet_empty hu (empty_subset _) |>.ok n (h.through hn)
  exact (h.sol.armed.master.well (h.through hn) f b).restrict Subset.rfl h.rep.opt

theorem lead {u} (hu : IsLowerSet u) :
    EqOn ((H.score L b).ham (k b) u 0) (inert (k.q b)) (Avg.over W.Ω) := by
  rw [h.rep.aperture]
  exact (h.sol.ham isLowerSet_empty hu (empty_subset _)).lead b

theorem metric_lead {u} (hu : IsLowerSet u) (θ) :
    PriceOn (H.view b) (reserve W) ((H.score L b).metric (k b) m u θ - (k b).lead) := by
  rw [← sub_add_sub_cancel _ ((k b).base m)]
  refine (priceOn_of_price (h.base_price hu θ)).add ?_
  intro x hx
  apply price_tail (k b).bed x
  intro n hn nh
  exact (h.view hn nh x hx).mono (by
    unfold reserve
    rarith [mul_nonneg h.far.slope (Nat.cast_nonneg n.size)])

variable [Avg.SolverTheory]

theorem price_lead {u} (hu : IsLowerSet u) (θ) :
    PriceOn W.Ω W.r ((H.score L b).action (k b) m u θ - k.q b) := by
  intro z hz
  change Price _ (_ - inert (k.q b) (θ, z))
  rw [← h.lead hu (show (θ, z) ∈ Avg.over W.Ω from hz)]
  apply price_tail
  rw [h.rep.aperture] at hz
  intro n hn nh
  exact (h.sight.ham h.sol hu hn nh (θ, z) hz).mono (by
    change _ ≤ (_ + (W.r + _)) - 50*W.w
    rarith [h.pos, mul_nonneg h.far.slope (Nat.cast_nonneg n.size)])

section
variable [RawTheory] [Logic.Theory]

theorem price {u v} (hu : IsLowerSet u) (hv : IsLowerSet v) (θ θ') :
    PriceOn W.Ω W.r
      ((H.score L b).action (k b) m u θ - Q ((H.score L b).metric (k b) m v θ')) := by
  rw [← sub_add_sub_cancel _ (k.q b)]
  refine (h.price_lead hu θ).add ?_
  intro z hz
  have hz' : z ∈ H.Ω b := by rwa [← h.rep.aperture]
  exact (Q_price_sub h.pos.le
    ((h.played.allowed.head.vac b _).mono h.rep.vac)
    ((h.background hv θ' _).mono h.rep.vac)
    (h.rep.ok.momentum z hz)
    (h.metric_lead hv θ' z.1 ⟨z, hz', rfl⟩).sub_symm).mono (by unfold reserve; rarith [h.pos])

theorem price_mean (a θ) :
    PriceOn W.Ω W.r
      (Clock.mean ((H.score L b).focusedAction (k b) m a θ) -
       Q ((H.score L b).metric (k b) m (Iic a) θ)) := by
  let q := Q ((H.score L b).metric (k b) m (Iic a) θ)
  let j := ((H.score L b).ham (k b) (Iio a)).eval m
  intro z hz
  have lifts : Lifts (fun s => (j - inert q : GO t.key) (s, z)) :=
    ((h.well (isLowerSet_Iio a)).lifts.comp (LiftsOn.id.pair (.const z)) (fun _ _ => hz)).sub
      (.const (q z))
  have p := before_price_at (f := (j - inert q : GO t.key)) lifts
    (fun t => h.price (isLowerSet_Iio a) (isLowerSet_Iic a) t θ z hz) {a} θ
  rw [Clocks.before_sub, Clocks.before_inert, Clocks.before_singleton] at p
  exact p

end

omit [Avg.SolverTheory] in
theorem input_paid :
    (Avg.PayScale.linear m W.w W.r c).Pays (Avg.over (H.Ω b))
      (principal ((H.score L b).fabric (k b))) := by
  intro n hn nh
  exact (h.sight.pay n hn nh).mono (by
    change _ + W.r + 1000*W.w ≤ _ + (W.r + _) - 50*W.w
    rarith [h.pos])

theorem claim {r : Receipts t} (hr : r.Fit L b (k b) m W) (a θ) :
    (r a θ).Claim W ((H.score L b).passage (k b) m a θ)
      ((H.score L b).focusedAction (k b) m a θ)
      ((H.score L b).action (k b) m (Iic a) θ) := by
  have before : (H.score L b).focusedAction (k b) m a θ =
      ((H.score L b).focusedHam (k b) a θ).eval m := by
    funext x
    simp only [focusedAction, Clocks.focus, Series.eval, Finset.sum_apply]
    rfl
  have after : (H.score L b).action (k b) m (Iic a) θ =
      (((H.score L b).pipe a θ).device.turn ((H.score L b).focusedHam (k b) a θ)).eval m := by
    funext x
    simp only [action, freeze, Series.eval, Finset.sum_apply, ham_Iic]
  rw [before, after, Receipt.Claim, hr.pilot, h.rep.aperture]
  have er : 100*W.w ≤ W.r := by rarith [h.pos, h.r_bound]
  have claim := (h.sol.averaged.eval b h.cap h.rep.opt er h.far.slope h.input_paid a θ).claim
  exact claim.restrict Subset.rfl le_rfl le_rfl (by rarith [h.high, h.pos])

end Trial

/-! ### Vacuum rules -/

namespace Run

open Clocks
variable (h : H.Run L G k b m W c)

theorem osc (s : Score t) (i : Ink t σ) (m : ℕ) (a θ) :
    Clock.osc (s.focusedEff i m a θ) = focus a (proj a ((s.dens i).eval m)) θ := by
  rw [focusedEff, eval_e, focus_proj]

include h

theorem strict (a θ) :
    ((L a).pilot b θ).strict (Clock.osc ((H.score L b).focusedEff (k b) m a θ)) := by
  rw [osc, Series.eval, proj_sum]
  have ok := (h.fit a).ok b θ
  exact Finset.sum_induction _ (fun f => ((L a).pilot b θ).strict (focus a f θ))
    (fun _ _ hx hy => ok.strict_add hx hy) ok.strict_zero
    (fun _ hn => h.sol.strict (h.through hn) b a θ)

variable [Logic.Theory]

theorem response_eq (a θ) :
    (H.score L b).response (k b) m a θ =
      focus a (proj a (((H.score L b).fabric (k b)).eval m)) θ :=
  congrArg (fun f => focus a f θ) (h.sol.ready.proj_eval_fabric h.cap b a).symm

theorem fp (a θ) :
    (H.score L b).response (k b) m a θ =
      (k b).offer m a θ + ((L a).pilot b θ).ops.C ((H.score L b).response (k b) m a θ) -
      ((L a).pilot b θ).ops.T (Clock.osc ((H.score L b).focusedEff (k b) m a θ)) := by
  have ops (θ z) :
      ((L a).pilot b (Function.update θ a z)).ops = ((L a).pilot b θ).ops := by
    rw [h.played.chain.pilot b a a le_rfl]
  rw [response, osc, ← Raw.Ops.focus_act_C (u := fun t => ((L a).pilot b t).ops) ops,
      ← Raw.Ops.focus_act_T (u := fun t => ((L a).pilot b t).ops) ops]
  exact congrArg (fun f => focus a f θ) (h.sol.ready.eval_fp h.cap b a)

theorem bound [ArcTheory] [RawTheory] (a θ) :
    ∃ p, Price p (Clock.osc ((H.score L b).focusedEff (k b) m a θ)) := by
  have est : ∃ p, Price p (((H.score L b).dens (k b)).eval m) := by
    refine Finset.sum_induction _ (fun f => ∃ p, Price p f) (fun _ _ hx hy => ?_) ⟨0, Price.zero⟩
      (fun _ hn => (h.sol.ready.dens_bounded (h.through hn)).imp fun _ hp => hp b)
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨min p q, (hp.mono (min_le_left ..)).add (hq.mono (min_le_right ..))⟩
  rw [osc]
  exact est.imp fun _ hp z => (h.sol.ready.uniform_eval_dens h.cap b).proj_price hp a _

end Run

/-! ### Combined certificate -/

namespace Trial

variable [Logic.Theory] [RawTheory] [ArcTheory]
variable (h : H.Trial L G k b m W c)
    (safe : ∀ a θ, ((L a).pilot b θ).Safe H.w ((k b).base m))
variable {r : Receipts t} (hr : r.Fit L b (k b) m W)

include h safe hr

theorem vac (a θ) :
    (r a θ).Vac W ((H.score L b).metric (k b) m (Iic a) θ)
      ((H.score L b).response (k b) m a θ)
      (Clock.osc ((H.score L b).focusedEff (k b) m a θ)) where
  gw := by
    rw [hr.pilot]
    exact (safe a θ).robust (h.uniform _ _) (h.background (isLowerSet_Iic a) θ)
      ((h.base_price (isLowerSet_Iic a) θ).mono
        (by unfold reserve; rarith [h.rep.vac, h.r_pos]))
  saneY := by rw [hr.pilot]; exact h.sol.ready.sane_eval_Y h.cap b a θ
  saneF := by rw [hr.pilot, Run.osc]; exact h.sol.ready.sane_eval_F h.cap b a θ
  strict := by rw [hr.pilot]; exact h.strict a θ
  fp := ⟨_, hr.accepts a θ, by rw [hr.pilot]; exact h.fp a θ⟩
  patch x := (h.patch (isLowerSet_Iic a) θ x).mono h.rep.vac
  uniform := (h.uniform _ _).mono h.rep.vac
  uniform_Y := by
    rw [h.response_eq]
    exact (((h.sol.ready.uniform_eval_fabric h.cap b).proj a).focus a θ).mono h.rep.vac
  uniform_B := by
    rw [Run.osc]
    exact (((h.sol.ready.uniform_eval_dens h.cap b).proj a).focus a θ).mono h.rep.vac

  symm_Y z := by rw [h.response_eq]; exact h.fabric_symm.proj a _
  symm_B z := by rw [Run.osc]; exact h.dens_symm.proj a _
  mean_Y := by rw [h.response_eq, Clocks.focus_proj, Clock.mean_osc]
  mean_B := Clock.mean_osc _
  price := fun z => (h.wave_price a).mono (by unfold reserve; rarith [h.pos]) _
  bound := h.bound a θ

theorem audit [Avg.SolverTheory] :
    (H.score L b).Audit (k b) m r W where
  ok := h.rep.ok
  lambda := h.rep.lambda
  stable := h.played.chain.stable b
  pipe a θ := congrArg Pilot.toPipe (hr.pilot a θ)
  accepts := hr.accepts
  bare := h.bare_layer
  terminal := h.terminal
  patch hu θ x := (h.patch hu θ x).mono h.rep.vac
  uniform_h _ := (h.uniform_h _).mono h.rep.vac
  uniform_e _ := (h.uniform_e _).mono h.rep.vac
  symm _ := h.eff_symm _
  well := h.well
  price hu θ := h.price hu hu θ θ
  metric_step := h.metric_step
  vac := h.vac safe hr
  opt a θ := {
    claim := ⟨_, h.claim hr a θ⟩
    price_mean := h.price_mean a θ
    price := h.price (isLowerSet_Iic a) (isLowerSet_Iic a) θ θ
    shrinks := by rw [hr.pilot]; exact ((h.fit a).ok b θ).shrinks
  }
  fp := h.fp
  claim := h.claim hr

end Trial

end Hall

omit [Zoom] [Finite σ] in
public theorem makeEvalTheory [Theory] [PriceTheory] [Logic.Theory]
    [RawTheory] [ArcTheory] [Avg.SolverTheory] : EvalTheory where
  weights h p _ _ hn nh hu := p.bounds h h.correct hn nh hu
  mixed h cap sym rep far ord :=
    Hall.Run.mixed ⟨h, h.chain.guided, h.correct, cap, sym, rep, far⟩ ord
  audit_mixed h cap sym rep far mx _ hr :=
    Hall.Trial.audit
      ⟨⟨h, h.chain.guided, h.correct, cap, sym, rep, far⟩, mx.wave, mx.disc, mx.view⟩ mx.refresh hr

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Score.makeEvalTheory

end

/-! ## Rendering -/

open ZoomCalc Ultra

private theorem reads_form [Zoom] {m : KM} {p : K4} {x : Hy KMR} {y : Hy K4R}
    (hm : Reads m x) (hp : Reads p y) :
    Reads (form m p) (ScoreR.form x y) :=
  Reads.sum fun i _ => Reads.sum fun j _ =>
    ((hm i j).mul (hp i).ofK).mul (hp j).ofK

private theorem render_principal [Zoom]
    {t : Tune} {σ : Type} [Finite σ] {D : Set (MI σ)}
    {f : Logic.Meter σ t.key} {g : Hy (Logic.MeterR σ t.key)}
    (h : (Logic.upper f).Renders D (Logic.upperR g)) :
    (principal f).Renders D (ScoreR.principal g) :=
  fun _ hn _ _ _ hx => reads_form (h hn trivial (hx.fst.pair hx.snd.fst)) hx.snd.snd

private theorem render_before [Zoom] [RenderIntegrationTheory]
    {t : Tune} {σ : Type} {D : Set (MI σ)}
    {f : Logic.Meter σ t.key} {g : Hy (Logic.MeterR σ t.key)}
    (h : f.Renders D g) (u : Set t.Note) :
    Series.Renders D (f.map (Clocks.before u)) (g.map (Clocks.beforeR u)) :=
  fun _ hn => (h hn).allSnd.beforeR u

private theorem principal_bound [Zoom] [PriceTheory]
    {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ} {k : Inputs t σ β ρ}
    {b : Cases β ρ} {D : Set (MI σ)}
    (h : H.Played L G k)
    (down : MI.Down D) (sub : D ⊆ H.D)
    (bed : ∀ n ∈ D, n ≠ 0 → Price (-(10^8 * H.w)) ((k b).bed n))
    (seed : ∀ n ∈ D, n ≠ 0 → ∀ a, Price (-(10^8 * H.w)) ((k b).seed a n)) :
    ∀ n ∈ D, n ≠ 0 →
      Raw.Above (H.Ω b) (((10 : ℝ)^6 - n.size * 10^9) * max H.w H.ow)
        (principal ((H.score L b).fabric (k b)) n) := by
  let w := max H.w H.ow
  have le : H.w ≤ w := le_max_left ..
  have hw := h.chain.ok.w_pos.le.trans le
  let τ := Logic.Tariff.linear D (-(10^9*w)) (10^7*w)
  have plan : H.PricePlan τ w :=
    ⟨Logic.Tariff.linear_balanced down, sub, le, le_max_right ..,
      mul_le_mul_of_nonneg_right (by norm_num) hw⟩
  have cheap (n : MI σ) (hn : n ≠ 0) : τ.p n + w ≤ -(10^8 * H.w) := by
    have hn' : (1 : ℝ) ≤ n.size := by
      exact_mod_cast Nat.succ_le_of_lt (MI.size_pos.mpr hn)
    change -(10^9*w) * n.size + 10^7*w + w ≤ _
    rarith [le, hw, mul_le_mul_of_nonneg_left hn' hw]
  have fund : (k b).Funds τ w :=
    ⟨fun hn nh => (bed _ hn nh).mono ((le_add_of_nonneg_right hw).trans (cheap _ nh)),
      fun hn nh a => (seed _ hn nh a).mono (cheap _ nh)⟩
  intro n hn nh
  rw [← ham_empty]
  apply ((h.cost plan fund hn nh).ham isLowerSet_empty).mono
  change (10 ^ 6 - (n.size : ℝ)*10^9)*w ≤ -(10^9*w) * n.size + 10^7*w - _
  rarith [hw]

public theorem makeRenderTheory [Theory] [PriceTheory] [Logic.RenderTheory]
    [Avg.ReadTheory] [RenderIntegrationTheory] : RenderTheory where
  renders := by
    intro _ t σ β ρ _ _ H L G k b D r c l h play down sub clean ink bed seed
    have runsVac :
        Logic.Renderable (H.vac L (G ∅)) D b (H.looms L b) (k b).meter (k b).seed
          r.loom c l.meter l.seed :=
      { down := down
        sub := sub
        loom := {
          lambda := play.lambda
          ops a := Raw.Ops.Runs.act (a := a) (fun _ _ ht => (play.pilot a ht).ops)
        }
        meter := fun _ hn => (ink.bed hn).inert
        threads := ink.seed
        clean := clean.mono (le_max_left ..) le_rfl
        price := fun n hn nh _ => bed n hn nh _
        seed_price := seed }
    have runsOpt : (H.rigs L b).Runs (L.guards H b) (H.Ω b) r.rig :=
      fun a _ _ ht => (play.pilot a ht).device
    have vac : (H.score L b).loom.Rendered (k b).meter (k b).seed D
        r.loom c l.meter l.seed := h.correct.ready.render runsVac
    have principalR : (principal ((H.score L b).fabric (k b))).Renders D
        (ScoreR.principal (r.loom.fabric c l.meter l.seed)) :=
      render_principal vac.upper
    have fabricR : ((H.score L b).fabric (k b)).Renders D (r.fabric c l) := by
      unfold ScoreR.fabric; rw [ScoreR.fabricImpl.property]; exact vac.fabric
    have densR : ((H.score L b).dens (k b)).Renders D (r.dens c l) := by
      unfold ScoreR.dens; rw [ScoreR.densImpl.property]; exact vac.dens
    exact {
      h u := render_before fabricR u
      e u := render_before densR u
      ham _ hu := by
        unfold ScoreR.ham; rw [ScoreR.hamImpl.property]
        exact Avg.ReadTheory.renders_cut (b := b) h.correct.armed h.correct.start
          (le_max_right ..) clean runsOpt down sub
          (principal_bound h down sub bed seed)
          (principalR.subset (Set.subset_univ _)) hu
      dens := densR
      corr := by unfold ScoreR.corr; rw [ScoreR.corrImpl.property]; exact vac.corr
      wave := by unfold ScoreR.wave; rw [ScoreR.waveImpl.property]; exact vac.solve
      fabric := fabricR }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Score.makeRenderTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score
