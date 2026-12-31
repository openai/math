module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Wager
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Wager receipts and critical transactions

Here we match the local identities to the tests used in the compact solver.
For ticket launches into a single session/tag/point we can use the Taylor
formulas. We separately exploit identities of densities themselves: the Ward
cancellation must be exact, including on sampling.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We often have function spaces with many curried arguments.

set_option synthInstance.maxSize 2048

@[expose] public section
noncomputable section

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet Classical

open Engine Engine.Kiln Taylor
open Function

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Place.Socket]
variable {b : Book}
variable (o : Office b) (n : Node b.page) (U : Set (Session o.a))

open Wage Symbol Taylor.Oven Engine.Kiln.Ore Tensor Engine.Kiln.Trade
variable [FrameTheory] [Boards]
variable (t : Ticket)

/-- Piloting data for receipts. -/
structure Purse : Prop extends Station o n t U 0 where
  mine : Mine o n
  badge : ScopeGlass.Prints o.a n
  job {s} : s ∈ U → o.a.works s.cell n.job
  ticket : ∃ C, Suitable Rung.freq t C ∧ C ≤ c 16
  DM_scale {p} : p ∈ till U → ∀ {d}, ready n p d → ∀ i (z : KC),
    DM o 0 n p.1 p.2 i (z • d) = z • DM o 0 n p.1 p.2 i d
  KS_scale {p} : p ∈ till U → ∀ {d f}, ready n p d → Tender b n.date.val f →
    ∀ i (z : KC), KS o 0 n p.1 p.2 i (z • d) f = z • KS o 0 n p.1 p.2 i d f

abbrev wager (p : PS o.a) (tv : TV) : Wager o n :=
  ⟨p.1, p.2, tv⟩

abbrev lines {k} (p : PS o.a) (m : Strip n.kind k) (i) := line n p (m.leg i)

abbrev die {k} (p : PS o.a) (m : Strip n.kind k) :=
  Taylor.stamp Rung.freq (stage n p) (lines o n p m)

omit [FrameTheory] [Socket] in
theorem intc {k} (p : PS o.a) (m : Strip n.kind k) :
    (die o n p m).intercept = fun i => (lines o n p m i).Y (stage n p) := by
  funext i
  have e : (die o n p m).s.cost i = (lines o n p m i).cost := by
    rw [Symbol.Sample.cost, show (EE.half : K) = 2⁻¹ by simp [EE.half], mul_comm]
    rw [Rail.cost, div_eq_mul_inv]
    rfl
  unfold Stencil.Stamp.intercept Stencil.Stamp.drift
  rw [e]
  rfl

omit [FrameTheory] [Socket] in
theorem intercept {k} (p : PS o.a) (m : Strip n.kind k) (i X) :
    ((die o n p m).intercept i X.1, X.2) = score n p (m.leg i) X := by rw [intc]; rfl

variable {o n U t}

theorem Purse.chest (h : Purse o n U t) {p} (hp : p ∈ till U) (tv : TV) :
    ∃ Y, (wager o n p tv).Success Y :=
  h.mine.chest _ (h.basket.eligible hp)

variable {p : PS o.a} {tv : TV}

section
omit [FrameTheory] [Boards]
variable (t) {Y : (wager o n p tv).Chest} (hy : (wager o n p tv).Success Y)
include hy

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem primary {i f} (hf : FitsY n i p f) (pf : Price 0 f) (α) :
    let y := Y.pill i (issue t n p i α f)
    (stage n p).Primary (stage n p).w (line n p i).p y ∧
      Lit Rung.freq t (stage n p) (line n p i) α (atTV f tv) y :=
  let hb := hy.primary i (tender t hf α)
  ⟨hb.primary, Ward.lit hf pf hb.lab⟩

variable {k} {m : Strip n.kind k} (hm : m.Proper)

omit hy [Socket] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem phase (hm : m.Proper) (e) :
    (wager o n p tv).freq ∘ dims.hit (m.edge e) =
      phases (lines o n p m) e := by
  funext i
  rw [comp_apply, hm.hit]
  rfl

include hm

theorem filed {e f} (hf : Fits (layout o.a n) p (m.edge e) f) (pf : Price 0 f) (α) :
    let g := flash t n p (m.edge e) α f
    Y.Wedge (m.edge e) g ∧
    ∀ d, Opened Rung.freq t (stage n p) (lines o n p m) e α (fun i => atTV (f i) tv) d
      (Y.weave (m.edge e) g) := by
  intro g
  have h := hy.wedge (hm.not_feature e) (tenders t hf α)
  refine ⟨h, fun d => ⟨?_, fun j _ => ?_⟩⟩
  · rw [← phase (tv := tv) hm]
    exact h.aperture d
  · rw [h.single]
    unfold lines
    rw [← hm.hit]
    exact (primary t hy (hf j) (pf.apply _) (α j)).2

omit hm [ArcTheory] [TransferTheory] [FilterTheory] in
theorem open_debt (i) {g} (hg : FitsX n p g) (pg : Price 0 g) (β) :
    Y.Reverse i (chit β g) ∧
    Owes (stage n p) (line n p i) β (atTV g tv) (Y.fane i (chit β g)) :=
  let h := hy.reverse i (hg.chit_ready β)
  ⟨h, Metric.wet hg pg _, h.debt, h.lab⟩

end

/-! ## Local Taylor tests -/

variable [ArcTheory] [TransferTheory] [FilterTheory]

namespace Purse

variable (h : Purse o n U t) {k} {H : ℕ} {m : Strip n.kind k} {T : Tailor k}
include h

theorem netTest (hm : m.Proper) (hp : p ∈ till U) {X} (ha : area o.a n p X)
    (hs : Shows Rung.freq H t T (stage n p) (lines o n p m)) :
    (net o n t 0).Test m T (die o n p m) p X (H * b.d) := by
  obtain ⟨Y, hy⟩ := h.chest hp X.2
  constructor
  · intro e α d c f hf pf
    obtain ⟨hw, ho⟩ := filed t hy hm hf pf α
    let g := flash t n p (m.edge e) α f
    have eq := (hw.peak d).formula X.1 ha
    rw [Patch.test, hw.peak_eq _ _ ha, phase hm, hm.hit] at eq
    change WM o 0 n p.1 p.2 (m.edge e) g d X = _ at eq
    simp only [net, Stencil.Stamp.hit, intc]
    rw [eq]
    exact hs.mendW e _ _ d c _ (ho d) X.1 ha
  · intro i α β c g hg pg
    obtain ⟨hr, ho⟩ := open_debt hy (m.leg i) hg pg β
    have eq := hr.peak.formula X.1 ha
    rw [Patch.test, hr.peak_eq _ ha] at eq
    change DM o 0 n p.1 p.2 (m.leg i) (chit β g) X = _ at eq
    simp only [net, debit]
    rw [h.DM_scale hp (hg.chit_ready β), Pi.smul_apply, eq, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc _ (ink o.a)⁻¹, sq, mul_inv_cancel_right₀ h.scale.ne_zero]
    exact hs.mendK i α β c _ _ ho X.1 ha

theorem receiptTest (hm : m.Proper) (d : Deposits o n U t)
    (hp : p ∈ till U) {X} (ha : area o.a n p X)
    (hs : Shows Rung.freq H t T (stage n p) (lines o n p m)) (μ ν) :
    (revenue o n t 0).Test m T (die o n p m) p X (H * b.d)
      (base o n p.1) ((window o n).see p X μ ν) μ ν := by
  obtain ⟨Y, hy⟩ := h.chest hp X.2
  refine ⟨(d.toCache.probe hp .density X μ ν).scale _,
    d.coversW hp, d.coversK hp, ?_, ?_⟩
  · intro e α f hf pf
    obtain ⟨hw, ho⟩ := filed t hy hm hf pf α
    have eq := hw.soft X.1 ha
    rw [phase hm] at eq
    change sheet o n p.1 ((revenue o n t 0).wedge (m.edge e) α p f) X = _ at eq
    simp only [window, Stencil.Stamp.hit, intc, eq]
    exact hs.payW e _ _ _ μ ν ho X.1 ha
  · intro i α β f g hf hg pf pg
    have g' := hg.chit_ready β
    have f' := tender t hf α
    have eq := (hy.pairing (m.leg i) g' f').soft X.1 ha
    change sheet o n p.1 (KS o 0 n p.1 p.2 (m.leg i) (chit β g)
      (issue t n p (m.leg i) α f)) X = _ at eq
    simp only [window, revenue, debit, intc]
    unfold sheet at eq ⊢
    rw [h.KS_scale hp g' f', (linear_read ..).map_smul, Pi.smul_apply, eq, Matrix.smul_apply,
      smul_eq_mul, ← mul_assoc _ (ink o.a)⁻¹, pow_succ _ 2, mul_inv_cancel_right₀ h.scale.ne_zero]
    obtain ⟨_, ow⟩ := open_debt hy (m.leg i) hg pg β
    obtain ⟨pk, lit⟩ := primary t hy hf pf α
    exact hs.payK i α β _ _ _ _ μ ν pk lit ow X.1 ha

variable {s : Stall b k (Dept U)}
    (hm : m.Proper)
    (stamp_eq : ∀ q, s.stamp q = die o n (file q) m)
    (shows : ∀ q : Dept U,
      Shows Rung.freq H t T (stage n (file q)) (lines o n (file q) m))
include hm stamp_eq shows

theorem mTest : MTest n U H m s T (net o n t 0) := by
  intro q X ha
  rw [stamp_eq]
  exact h.netTest hm q.1.property ha (shows q)

theorem sTest (d : Counter o n U t) :
    STest n U H m s T (window o n) (revenue o n t 0) where
  table q X μ ν ha := by
    rw [stamp_eq]
    exact ⟨_, h.receiptTest hm d.toDeposits q.1.property ha (shows q) μ ν⟩
  metric q X μ ν ha _ _ hf pf := by
    simp only [window, page]
    rw [stamp_eq, d.due hf q.1.property ha]
    exact Metric.test (shows q) ha hf pf μ ν

end Purse

/-! ## Feature pennon -/

section
omit [Request] [Design] [Forecast] [E.Size] [Socket] [FrameTheory] [Boards]
    [ArcTheory] [TransferTheory] [FilterTheory]

variable {I : Type}

theorem prod_near {f g : I → KC} {r}
    (hf : Price 0 f) (hg : Price 0 g) (h : Price r (f - g)) (S : Finset I) :
    Price r ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, sub_self]
    exact .zero
  | insert i s hi ih =>
    have pf : Price 0 (∏ j ∈ s, f j) := by
      simpa using (Price.prod (s := s) (P := fun _ => 0) (fun j _ => hf.apply j))
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ← sub_add_sub_cancel _ (g i * ∏ j ∈ s, f j), ← sub_mul, ← mul_sub]
    exact (((h.apply i).mul pf).mono (by simp)).add (((hg.apply i).mul ih).mono (by simp))

variable [Fintype I] [DecidableEq I]

theorem pennon_near (flag : (I → Fin 2) → Fin 2 → KC)
    (L : I → Fin 2 → KC) (f : I → KC) {r s}
    (pf : Price 0 f) (pg : Price s flag)
    (pl : Price 0 L)
    (err : ∀ i α, Price r (L i α - if 0 = α then f i else 0)) :
    Price (r + s) ((∑ u, (∏ i, L i (u i)) • flag u) - (∏ i, f i) • flag 0) := by
  let G (u : I → Fin 2) (i) := if 0 = u i then f i else 0
  have e : ∑ u, (∏ i, G u i) • flag u = (∏ i, f i) • flag 0 := by
    rw [Finset.sum_eq_single (0 : I → Fin 2)]
    · simp only [G, Pi.zero_apply, ite_true]
    · intro u _ hu
      have : ∃ i, 0 ≠ u i := by
        by_contra! h
        exact hu (funext fun i => (h i).symm)
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_smul]
    · simp
  rw [← e, ← Finset.sum_sub_distrib]
  refine Price.sum fun u _ => ?_
  rw [← sub_smul]
  have gg : Price 0 (G u) := by
    intro i
    unfold G
    split <;> [exact pf.apply i; exact .zero]
  exact (prod_near (fun i => (pl.apply i).apply (u i)) gg
    (fun i => err i (u i)) _).smul (pg.apply u)

end

namespace Purse
variable (h : Purse o n U t)
include h

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem badge_price {s} (hs : s ∈ U) {e : Edge n.kind} (he : dims.Feature e) :
    Price (-(2 * b.i 10)) (fun u => KC.ofK ∘ o.a.badge s.cell n none e u) := by
  obtain ⟨hk, d, rfl⟩ := (dims.feature_iff_corner e).mp he
  have v := h.badge.verified (x := none) (h.job hs) trivial (.inr hk)
  exact fun u i => ((v.badge d u).apply i).ofK

theorem flag (hp : p ∈ till U) {X} (ha : area o.a n p X) {e : Edge n.kind}
    (he : dims.Feature e) {r arm} (hr : n.prev? = some (r, arm))
    {f} (hf : Fits (layout o.a n) p e f) (pf : Price 0 f) :
    Price (b.i 11) (KC.ofK (p.1.normer n) • WRow o n p.1 p.2 r e (flash t n p e 0 f) X -
      (∏ i, f i (score n p (dims.hit e i) X)) • (KC.ofK ∘ o.a.badge p.1.cell n none e 0)) := by
  obtain ⟨Y, hy⟩ := h.chest hp X.2
  have pf' := h.toTune.price_flash hp hf pf 0
  rw [← sub_add_sub_cancel _ ((wager o n p X.2).pennon e (flash t n p e 0 f) X.1)]
  refine ((hy.leading he hr (q := fun _ => 0)
    (tenders t hf 0) (fun i => pf'.apply i) _ ha).mono (by simp)).add ?_
  refine (pennon_near _
    (fun i => flash t n p e 0 f i (atRay n p (dims.hit e i) X))
    (fun i => f i (score n p (dims.hit e i) X))
    (r := 0 + 0.1 * b.d) (fun i => (pf.apply i).apply _)
    (h.badge_price hp he) (fun i => (pf'.apply i).apply _) ?_).mono ?_
  · intro i α
    rw [flash, issue_ray]
    exact (h.quote p hp _).error (hf i) (pf.apply i) _ _ _
  · have a : b.i 11 ≤ 0.01 * b.d := by eprice [fpos b]
    have b' : b.i 10 ≤ 0.01 * b.d := by eprice [fpos b]
    linarith only [a, b', spare b]

end Purse
/-! ## Ward on a sampled transaction -/

section
omit [FrameTheory] [Boards] [TransferTheory] [FilterTheory] [ArcTheory]

theorem sheet_hot (c : Cache o n U) (hp : p ∈ till U) {f} (hf : base o n p.1 f) (tv) :
    Ward.Hot (stage n p).toPatch (b.i 50) (fun x => sheet o n p.1 f (x, tv)) := by
  have hr := (c.case_file hp .density).open_pack hf
  have h (μ ν x) := ((ready_iff (p := p)).mp (hr.entry μ ν)).hol tv x
  intro x _
  exact fun _ ha hmap μ ν => h μ ν x ha hmap

theorem sheet_lift (c : Cache o n U) (hp : p ∈ till U)
    {I R : Type} [Reps I R] [Tabular I] {f : I → Packet b.page}
    (hf : ∀ i, base o n p.1 (f i)) (lf : LiftsPacket f) (X) :
    Lifts (fun i => sheet o n p.1 (f i) X) :=
  pull ((c.loop (fun _ => hp) (.const _)).read_lift hf lf .density)
    (.pair .id (.const _))

variable {J : Tablet}

def account (Y : (wager o n p tv).Chest) (aw : Award o.a n J) :
    Ward.Bank (Leg n.kind) J :=
  ⟨(stage n p).toPatch, b.i 50, (stage n p).offset, fun i => (line n p i).p,
    fun i j => Y.pill i (aw.L i p j)⟩

structure Audit (o : Office b) (n : Node b.page) (U : Set (Session o.a))
    {p : PS o.a} {tv : TV} (Y : (wager o n p tv).Chest) (aw : Award o.a n J) : Prop
    extends Cache o n U, Lineup o n aw p where
  loom : n.kind = .loom
  hp : p ∈ till U
  wide : Ward.Wide (stage n p).toPatch (b.i 50)
  pl : Price 0 aw.L
  pd : ∃ q, Price q aw.D
  money : Funds o n p
  prize : (wager o n p tv).Success Y

omit [Socket] in
theorem peak_law {i d F} (hp : (wager o n p tv).Peak i d F) :
    Ward.Law (stage n p).toPatch (line n p i).p (stage n p).offset (b.i 50) F where
  hol := hp.hol _
  symm := hp.symm _
  rest := hp.four
  div := hp.div _

namespace Audit
variable {Y : (wager o n p tv).Chest} {aw : Award o.a n J}
    (h : Audit o n U Y aw)
include h
theorem valid : (account Y aw).Valid where
  wide := h.wide
  hot i j := (h.prize.primary i (h.fitL i j)).primary.hol
  lift i x hx :=
    (h.prize.joint.lifts_pill i (h.fitL i)
      ⟨_, (h.pl.apply i).apply p⟩ (h.liftL i)).comp (.pair .id (.const x)) (fun _ _ => hx)

theorem no_feature (e : Edge n.kind) : ¬dims.Feature e := by
  intro he
  have k := ((dims.feature_iff_corner e).mp he).1
  rw [h.loom] at k
  cases k

theorem wlot (e : Edge n.kind) : (account Y aw).WLot e
    (fun v x => WSoft o n p.1 p.2 e (aw.line e p v) (x, tv))
    (fun v d x => WM o 0 n p.1 p.2 e (aw.line e p v) d (x, tv))
    (fun v => Y.peakW e (aw.line e p v)) := by
  have w v := h.prize.wedge (h.no_feature e) (h.toLineup.line e v)
  refine ⟨fun v => sheet_hot h.toCache h.hp (h.toLineup.packW h.money e v) tv,
    fun v d => peak_law ((w v).peak d),
    fun x _ => sheet_lift h.toCache h.hp
      (h.toLineup.packW h.money e) (h.toLineup.liftW h.money e) (x, tv),
    ?_, fun v d x hx => ((w v).peak d |>.formula x hx).symm, fun v => (w v).div⟩
  have pr : Price 0 (aw.line e p) :=
    fun _ _ => ((h.pl.apply _).apply _).apply _
  exact fun d x hx => (h.prize.joint.lifts_peakW (h.no_feature e) (h.toLineup.line e)
    ⟨_, pr⟩ (h.toLineup.line_lift e) d).comp (.pair .id (.const x)) (fun _ _ => hx)

theorem klot (i : Leg n.kind) : (account Y aw).KLot i
    (fun j x => KSoft o n p.1 p.2 i (aw.D i p j) (aw.L i p j) (x, tv))
    (fun j x => DM o 0 n p.1 p.2 i (aw.D i p j) (x, tv))
    (fun j => Y.peakD i (aw.D i p j)) := by
  have w j := (h.prize.reverse i (h.fitD i j)).peak
  obtain ⟨_, pr⟩ := h.pd
  exact ⟨fun j => sheet_hot h.toCache h.hp (h.toLineup.packK h.money i j) tv,
    fun j => peak_law (w j),
    fun x _ => sheet_lift h.toCache h.hp
      (h.toLineup.packK h.money i) (h.toLineup.liftK h.money i) (x, tv),
    fun x hx => (h.prize.joint.lifts_peakD i (h.fitD i) ⟨_, (pr.apply i).apply p⟩
      (h.liftD i)).comp (.pair .id (.const x)) (fun _ _ => hx),
    fun j x hx => ((w j).formula x hx).symm,
    fun j => (h.prize.pairing i (h.fitD i j) (h.fitL i j)).div⟩

variable [GenericTheory] [IntegrationTheory]

theorem book [ArcTheory] {d : Desk o n} {x} (r : Redeems d U x aw 0) :
    (account Y aw).Just
      (fun z => sheet o n p.1 (d.pay 0 x p) (z, tv))
      (fun i j z => check o n 0 aw p i j (z, tv)) := by
  convert Ward.Bank.book h.valid h.wlot h.klot (c := fun e => aw.W e p) h.rate using 1
  · funext z
    rw [h.toLineup.sheet_pay h.money h.toCache h.hp r,
      Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    rfl
  · funext i j z
    rw [check, Pi.add_apply, Finset.sum_apply]

end Audit

end

namespace Purse
variable (h : Purse o n U t) (d : Deposits o n U t)
    (loom : n.kind = .loom)
variable [GenericTheory] [IntegrationTheory] [Tensor.Theory]
variable {x : Pairing o.a n} {q : ℝ} {s : Roll o.a n} (hp : p ∈ till U)
include h d loom hp

theorem balance (hx : OK n U x) (px : Price q x)
    (div : divNom o.rig ((revenue o n t 0).pay x p) = 0)
    (m : Match s x) (tv) :
    ∃ y S, Ward.Balanced s p ((net o n t 0).miss x) tv y S := by
  obtain ⟨Y, hy⟩ := h.chest hp tv
  let aw := award o n t U s x
  have pa : Prize (desk o n t) U x aw := h.toTune.prize s x hx m
  have r : Redeems (desk o n t) U x aw 0 := h.toStation.redeem hx m
  have wide := (h.quote p hp (Symbol.pin dims n.kind 0)).read.sound.wide
  have g : Audit o n U Y aw :=
    ⟨d.toCache, pa.lineup p, loom, hp, wide, pa.priceL, ⟨_, pa.priceD px.snd⟩,
      d.funds hp, hy⟩
  have book := g.book r
  let S := fun z => sheet o n p.1 ((desk o n t).pay 0 x p) (z, tv)
  have near i (j : Band s) z (hz : z ∈ (stage n p).area) :
      Price 0 ((account Y aw).y i j z) ∧
      Price (0.04 * b.d) ((account Y aw).y i j z -
        Ward.weight s p (z, tv) i j • ((stage n p).bench (line n p i).p z).h j.1) := by
    have pr := primary t hy (s.fit i p j.2) (s.price i p j.2) j.1
    simp only [account, aw, lamps hp]
    obtain ⟨_, tk, hc⟩ := h.ticket
    exact Ward.primary tk hc (h.quote p hp i).read (s.price i p j.2) pr.1 pr.2 hz
  refine ⟨(account Y aw).y, (ink o.a) ^ 2 • S, ⟨g.valid, ?_, ?_, ?_, ?_⟩⟩
  · exact fun i j z hz => (near i j z hz).1
  · exact fun i j z hz => (near i j z hz).2
  · have E : Ward.sampled s p ((net o n t 0).miss x) tv =
        (ink o.a) ^ 2 • (fun i j z => check o n 0 aw p i j (z, tv)) := by
      funext i j z c
      exact h.toStation.sampled hx m hp i j (z, tv) c
    rw [E]
    exact book.cmul _
  · intro z hz
    have hot : Ward.Hot (stage n p).toPatch (b.i 50) S := book.1
    have zero : (stage n p).div (stage n p).offset S z = 0 :=
      hy.div (d.banked hx hp) div z hz
    rw [Ward.div_cmul _ hz hot, zero, smul_zero]

omit hp

/-- The Ward clearance step for a loom: for any clearing candidate
whose missing response is pinned and whose pay has no divergence,
that missing response is zero. -/
theorem restored [SW.Theory] [Wicket] : Restored o n U t := by
  intro x q hx px pin div
  have hr := h.clean.clings.ok hx
  funext i α β p
  by_cases hp : p.1 ∈ U
  · obtain ⟨s, m, w⟩ := Ward.two h.setup hx hr p
    have e := (pin p hp).clear hr loom h.badge (h.job hp)
      (fun j => (h.quote p hp j).read) w m.band_card (h.balance d loom hp hx px (div p hp) m)
    exact congrFun (congrFun (congrFun e i) α) β
  · exact hr.2 i α β p hp

end Purse

/-! ## Guarantees -/

/-- The local strip data: canonical die, Taylor tickets and existence
solver under price-comparison hypotheses. -/
def Scheme (o : Office b) (n : Node b.page) (U : Set (Session o.a))
    (t : Ticket) (H : ℕ) : Prop :=
  ∀ (k) (m : Strip n.kind k), m.Proper →
  ∃ s T, Recipe n U H m s T ∧
    (∀ q : Dept U, s.stamp q = die o n (file q) m) ∧
    (∀ q : Dept U, Shows Rung.freq H t T (stage n (file q)) (lines o n (file q) m))

variable (o n U t) (H : ℕ)

/-- We collect all the remaining data and elementary response laws
needed by the argument. -/
structure Store : Prop extends Purse o n U t where
  kind : n.kind = .loom ∨ n.kind = .pair
  pilot : Incumbent o n.date.val 0
  limit : H ≤ c 16
  size : 0 ≤ handle o ∧ handle o ≤ b.tiny
  scheme : Scheme o n U t H
  station {u} : Incumbent o n.date.val u → Station o n t U u
  fast {u} : Incumbent o n.date.val u → (net o n t u).Fast U (-b.tiny)
  lip {u u' r} : Incumbent o n.date.val u → Incumbent o n.date.val u' →
    Price r (u - u') → (net o n t u).Close (net o n t u') U (r - b.tiny)
  pair : n.kind = .pair → ∃ r, Note o n U t r
  loom : n.kind = .loom → Counter o n U t

variable {o n U t H}

section
omit [FrameTheory] [Boards] [ArcTheory] [TransferTheory] [FilterTheory] [Socket]

omit [E.Size]

theorem tiny_fee (b : Book) : 8 * b.tiny ≤ fee b := by eprice [fpos b]
theorem tiny_host (b : Book) : 8 * b.tiny ≤ b.hostFloor := by eprice [fpos b]
theorem tiny_i (b : Book) : b.i 11 ≤ b.tiny := by eprice [fpos b]
theorem h_tiny (b : Book) (l : H ≤ c 16) : H * b.d ≤ b.tiny :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (dpos b).le).trans (by eprice [fpos b])

end

variable (j : Store o n U t H)
include j

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Store.money : loss b H + 2 * handle o ≤ fee b := by
  unfold loss
  linarith only [h_tiny b j.limit, tiny_fee b, j.size.1, j.size.2]

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Store.near {u} (hu : Incumbent o n.date.val u) :
    (net o n t u).Close (net o n t 0) U (H * b.d) :=
  let d := j.lip hu j.pilot (by rw [sub_zero]; exact hu.price)
  have e : H * b.d ≤ b.hostFloor - b.tiny := by
    linarith only [h_tiny b j.limit, tiny_host b, j.size.1, j.size.2]
  ⟨fun hp hf pf α i c X => (d.w hp hf pf α i c X).mono e,
    fun hp hg pg i β c X => (d.k hp hg pg i β c X).mono (by gcongr)⟩

variable [SW.Theory] [Wicket] [GenericTheory] [IntegrationTheory] [RailTheory] [Tensor.Theory]

theorem Store.law : Law (desk o n t) U where
  pay_lift hu hx := (j.station hu).returns.pay_lifts hx
  pay_add hu hx hy := (j.station hu).returns.pay_add hx hy
  miss_add hu hx hy := (j.station hu).clean.clings.add hx hy
  miss_shape hu hx := (j.station hu).clean.clings.ok hx
  miss_price hu hx px := ((j.station hu).clean.price hx px (j.fast hu)).mono
    (by linarith only [tiny_fee b, tiny_i b, spare b])
  miss_lip hu hu' hx px pr :=
    ((j.station hu).clean.diff (j.station hu').clean hx px (j.lip hu hu' pr)).mono
      (by linarith only [tiny_fee b, tiny_i b, spare b])
  miss_vanish hu hw wh hz := (j.station hu).clean.vanish hw wh (by
    intro p hp e he f hf d c X
    simp only [net, hz p.1 hp p.2 e he _ (tenders t hf 0), Pi.zero_apply, mul_zero])
  solve hu ho po := by
    obtain ⟨x, hx, fill, px, e⟩ := mend (H := H) (j.station hu).clean (by
      intro k m hm
      obtain ⟨s, T, r, se, w⟩ := j.scheme _ _ hm
      exact ⟨s, T, r, (j.toPurse.mTest hm se w).congr (j.near hu)⟩) j.kind ho po
    exact ⟨x, hx, fill, px.mono (by linarith only [j.money, j.size.1]), e⟩
  solve_loom loom := by
    obtain ⟨m, full⟩ := Full.obtain loom
    obtain ⟨s, T, r, se, w⟩ := j.scheme _ _ full.proper
    have d := j.loom loom
    exact d.payout (j.toPurse.restored d.toDeposits loom) full r
      (j.toPurse.mTest full.proper se w)
      (j.toPurse.sTest full.proper se w d) j.money j.size.1
  bite_add k hw _ hw' _ := (j.pair k).choose_spec.bite_add hw hw'
  bite_petal k := (j.pair k).choose_spec.bite_petal
  bite_roll k hw wh _ hp _ _ hr := (j.pair k).choose_spec.bite_roll hw wh hp hr
  bite_near k hw wh pw s hs z hz := by
    obtain ⟨r, c⟩ := j.pair k
    obtain ⟨arm, hr⟩ := c.prev
    exact c.bite_near hw wh pw hs z (fun _ he _ hf pf =>
      j.toPurse.flag (p := (s, 0)) hs hz he hr hf pf)

omit j

theorem assurance (h : ∀ U, Basket o.g n U → Store o n U t H) :
    ∃ d : Desk o n, Coupons d ∧ ∀ U, Basket o.g n U → Law d U :=
  ⟨desk o n t, coupons (fun _ b => (h _ b).toTune) (fun _ b _ => (h _ b).station),
    fun _ b => (h _ b).law⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac
