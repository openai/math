module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live.Letterpress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.BoothBilling
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Paying for the final fan

Here the return analysis (`Live.Reed`) and launch/tuning
(`Live.Letterpress`) are applied with the axial solution quote.
The inputs required from an actual fan construction are packaged
in `Booth.Billing`; as a result we have `Paid`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped XPay

open ZoomCalc
open scoped Matrix

/-! ## Full-page rebate

For any plan and any step of it, harvested under squarefree sale
laws plus the axial quotes, prove the decisive price rebate of
the repair ladder. Uses squarefree echo analysis (`Reed`),
launch synthesis (`Letterpress`), and bridges the difference between
the local stress and the old receipt: the mean on the second clock,
the two slots, the slit-support gain and η-rate, and integration
along the old exit line.
-/

section

open T.Glide E.Place Finset
open SetUp Press Mend Reed

variable [Zoom] [Request] [Design] [Forecast]
variable {p : SetUp}

theorem launched [ElemTheory] [IntegrationTheory] [FourierTheory]
    (ok : p.OK) {a : Plan p} (u : Good p a) (d : p.Deg) :
    p.Launched (fire a d) where
  bounded := ⟨_, fire_price ok u⟩
  lifts := fire_lifts ok u
  support := fire_support ok u
  refrain := fire_deck u
  mark := fire_key ok u
  hol t i y := by
    have r (z) : p.remove t i z = (flag t i z)⁻¹ := by
      rw [remove, Press.flag]; split <;> simp [KC.wave_neg]
    simp only [r]
    exact fire_hol ok u t i y

theorem quiet (ok : p.OK) {a : Plan p} (u : Good p a) {d c}
    (h : Stage.Letter.ink c ∉ p.badge d) : p.Quiet (fire a d) c :=
  fun _ _ _ w g => by_contra fun f => h (fire_badge ok u f g w)

theorem scopes {ax : p.Ax} (g : ax.Good) (s : Reed p) : s.Scope := by
  intro x c j A k
  have d (z) : p.ells c (s.key x) z = s.key x + p.clock (s.port z) := by
    rw [ells, pane, j.ray]
  have m : p.Grounded c (s.key x) x.z := by
    rw [Grounded, d, Reed.key, sub_add_cancel]; exact j.site
  obtain ⟨a, b⟩ := g.locate m k x.v
  simp only [Grounded, d] at a
  refine ⟨fun _ e => ⟨j.ray, a _ e⟩, ?_⟩
  simp only [Function.comp_def, listenAt, d, SetUp.air, pane, j.ray] at b
  exact b

/-- One batch: squarefree ledger at a step. -/
structure Batch (p : SetUp) where
  k : p.Step
  a : Plan p
  supply : Finset Leg → Braid
  Y : Finset Leg → Braid
  S : Finset Leg → p.Seal
  ok : p.OK
  lib : p.Library
  scope (s : Reed p) : s.Scope
  good : Good p a
  ticket : Ticket k Y supply
  sing (i) : supply {i} = 0
  sale {I : Finset Leg} : I.Nonempty →
    p.Sale (supply I) (fire a (p.page k I)) (Y I) (S I)

namespace Batch
open scoped ZoomCalc.ZMove

variable (b : Batch p) (s : Reed p) {I : Finset Leg}

abbrev plan := b.a b.k

/-- Price used in slot approximation. -/
abbrev coarse (p : SetUp) : ℝ := 0.2 * tilt p.t.y

section

private theorem out (e : I.Nonempty) (w) :
    s.outlay b.k b.supply I w = clip b.k I • p.due (b.supply I) (s.cl I) w := by
  rw [outlay, due, Ω, SetUp.vol, stagePlate, (s.which e).ray]
  rfl

private theorem funded (e : I.Nonempty)
    (g : ∀ w, Price 0 (s.outlay b.k b.supply I w)) :
    Price (wage b.k I) (p.due (b.supply I) (s.cl I)) :=
  fun w => earn (out b s e w ▸ g w)

private theorem ratio (i) :
    (p.ratio (s.cl (coat i)) s.t i : KC) = s.rho := by
  rw [SetUp.ratio, rho, Ω, (s.which (pos i)).ray, Theater.energy, Theater.phase, ← s.phase_coat i]
  rfl

private theorem counter [SW.Theory] (m : Middle I) (f) :
    p.counter s.t (p.S.key (s.cl I)) f = s.off I f := by
  have v : Pi.single 0 ((s.Q I) 0)⁻¹ = s.V I := by
    funext i; fin_cases i <;> simp <;> rfl
  rw [SetUp.counter, s.chord m.pos m.short]
  simp only [v]
  rw [off, Tree.sq, Tree.dot, inv_g]
  rfl

private theorem bright (i) {w} (a : p.OnAir (s.cl univ) w) :
    p.Bright (s.cl {i}) w := by
  rw [Bright, pane, (s.which (singleton_nonempty _)).ray, ← (s.which all).ray]
  exact ⟨a.1, a.2.1, by simpa using (a.2.2.old s.paid.1).away 0 (by norm_num)⟩

variable [ElemTheory] [FourierTheory]

private theorem solo (w i) :
    ∃ v, Beat p.bonus (s.receive b.k b.Y {i} w) (s.direct i v) ∧
      (p.OnAir (s.cl univ) w →
        Beat (coarse p) v (lane (glyph b.plan s.t i (p.startRow s.t i w)))) := by
  obtain ⟨-, z, r, t, e⟩ := (b.sale (singleton_nonempty i)).pure (s.pure i)
    (by rw [b.sing, codeF, (b.lib.law .source).zero]; rfl)
    (fire_award b.ok b.good rfl) w
  refine ⟨_, Beat.by_right (Reed.positive p).le (s.rent_direct i (pay r)) ?_, fun g => ?_⟩
  · rw [direct_smul, receive, clip, wage, sum_singleton]
    exact pay_gap t
  apply Beat.symm
  apply Beat.by_right (by xpay p.t.y.pos []) (pay r)
  have l := (pay_gap (e (bright s i g))).sub_symm
  rwa [firing rfl, coin_neg, inv_smul_smul₀ (coin_ne _), ← coin_neg] at l

variable [SW.Theory]

private theorem play :
    ∃ v, s.Rehearsal b.k b.Y b.supply v ∧
      ∀ w i, p.OnAir (s.cl univ) w →
        Beat (coarse p) (v w i) (lane (glyph b.plan s.t i (p.startRow s.t i w))) := by
  choose v a e using solo b s
  refine ⟨v, ⟨fun i w => a w i, ?_, ?_⟩, e⟩
  · intro A m g w
    apply Beat.by_right (Reed.positive p).le (s.rent_off m (g w))
    have t := ((b.sale m.pos).mixed (s.mixed m) ((s.which m.pos).new m.short).1
      (funded b s m.pos g) w).2
    rw [out b s m.pos, off_smul, ← counter s m]
    exact pay_gap t
  · intro i g w
    apply Beat.by_right (Reed.positive p).le (s.rent_almost i (g w))
    have t := ((b.sale (pos i)).aligned (s.along i) (s.not_pure i)
      (funded b s (pos i) g) w).2
    rw [ratio] at t
    rw [receive, smul_comm s.rho, out b s (pos i), almost_smul]
    exact pay_gap t

end

/-! ### Projected return -/

abbrev src := b.supply univ

abbrev penny := coin (-p.goal b.k)

variable (c : p.S.Clause) (z : Verso)

/-- Fully paid source stress. -/
def take (w) :=
  b.penny • (↑(p.t.energy c / p.Ω c) : KC) • p.due b.src c w

def projection (l : Fin 2) : KM →ₗ[KC] KC where
  toFun x := EE.pair (Pane.cm (Stage.screen p.C (p.S.ray c) l)) x / p.S.payRow (p.S.ray c) l
  map_add' _ _ := by rw [EE.pair_add, add_div]
  map_smul' _ _ := by rw [EE.pair_smul, mul_div_assoc]; rfl

def share (t : p.S.Tx) (l : Fin 2) : KC :=
  -(↑(p.S.action t) * ↑(p.S.column t l))

def echo (t : p.S.Tx) (l : Fin 2) (w) :=
  impression b.plan t w * share t l

variable {c z} {w : Air}

private theorem active (n : b.take c w ≠ 0) : p.codeF b.src c w ≠ 0 :=
  fun v => n (by simp [take, due, v])

private theorem pack : p.Packed (p.codeF b.src) :=
  (b.lib.law .source).packed (b.ticket.hard all)

private theorem live (n : b.take c w ≠ 0) : p.OnAir c w :=
  b.pack.support _ _ (b.active n)

private theorem take_out :
    b.take (s.cl univ) w = s.rho • s.outlay b.k b.supply univ w := by
  rw [out b s all, take, clip, wage, p.sum_award, Ω, (s.which all).ray, smul_comm s.rho]
  rfl

section

variable [Pane.Factory] [Cal.ZoomTheory] [EE.Theory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [FourierTheory]
variable [ElemTheory] [Tree.Theory] [SW.Theory]

/-- Comparison on slots that are on old air. -/
private theorem slot (h : p.OnAir (s.cl univ) w) (e : s.slot (w 3)) :
    Price 0 (b.take (s.cl univ) w) ∧
    ∀ l, Price (coarse p) (projection (s.cl univ) l (b.take (s.cl univ) w) - b.echo s.t l w) := by
  obtain ⟨v, r, lane⟩ := play b s
  have f := song_return b.lib (b.scope _) b.ticket r h e
  rw [b.take_out]
  refine ⟨f.left, fun l => ?_⟩
  have g := s.approximate _ l (h := fun i => lane _ i h) (b := f) (by xpay p.t.y.pos [])
  simp only [projection, LinearMap.coe_mk, AddHom.coe_mk, (s.which all).ray]
  rw [echo, share, mul_neg, sub_neg_eq_add, ← mul_assoc]
  exact g

end

/-! ### η-integrals as functions of the line parameter x -/

variable (c z) (l : Fin 2) (t : p.S.Tx)

def inside (x η : K) := b.take c (p.redeem c z x η)

/-- Rate + paid wind. -/
def mean (x) := (rate p : KC) • integralZ unitZ (b.inside c z x)

def part (x η) := b.echo t l (point p (p.S.onRay t) z x η)

def total (x : K) := loaded b.plan t z x * share t l

private theorem wind_eq (x) :
    b.penny • p.wind b.src c z x = b.mean c z x := by
  unfold wind mean inside take
  simp only [KC.ofK_mul, mul_smul, integralZ_csmul]
  exact smul_comm ..

private theorem inside_lifts : Lifts (Function.uncurry (b.inside c z)) := by
  have h : Lifts (Function.uncurry (p.redeem c z)) := by
    unfold Function.uncurry redeem Theater.oldX
    zmove
  exact (LiftsOn.const _).smul ((LiftsOn.const _).smul (h.post ((b.sale all).due_lifts c)))

private theorem mean_lifts [IntegrationTheory] : Lifts (b.mean c z) :=
  (LiftsOn.const _).smul
    (liftsOn_boxZ (.const _) (.const _) ((b.inside_lifts c z).mono (Set.subset_univ _)))

private theorem projected_lifts [IntegrationTheory] :
    Lifts (fun x => projection c l (b.mean c z x)) :=
  (b.mean_lifts c z).linear ((projection c l).restrictScalars K)

private theorem total_eq (x) :
    b.total z l t x = (rate p : KC) * integralZ volumeZ (b.part z l t x) := by
  rw [total, loaded, mul_assoc, ← integralZ_mul_const_c]
  rfl

private theorem commute :
    b.penny * p.returns (p.S.ray c) (p.wind b.src c z) l =
      KC.I / 4 * (∫ᶻ x, projection c l (b.mean c z x) ∂volumeZ) := by
  simp only [← b.wind_eq, map_smul, smul_eq_mul, projection,
    LinearMap.coe_mk, AddHom.coe_mk, returns, div_eq_mul_inv]
  rw [integralZ_const_mul_c, integralZ_mul_const_c, mul_inv]
  ac_rfl

variable {c} {x η : K}

private theorem deck (h : p.S.atTx c = none) : PeriodicZ (b.inside c z x) := by
  intro η i n
  let w := p.redeem c z x η
  have r : p.redeem c z x (η+i) = w + Pi.single 3 i := by
    ext j; fin_cases j <;> simp [w, redeem]
  have f : stub (w + Pi.single 3 i) = stub w := by simp [stub]
  rw [inside, r, take, due, SetUp.vol, f, b.pack.period h w (cartInt_k.mp n)]
  rfl

private theorem shortMean (g : ¬Price 0 x) : b.mean c z x = 0 := by
  have e : b.inside c z x = fun _ => 0 := funext fun _ => by_contra fun n => g (b.live n).1.2
  simp [mean, e, integralZ_zero]

variable [FourierTheory]

private theorem part_lifts : Lifts (b.part z l t x) :=
  (impression_lifts t z x b.ok (b.good _).1).mul (.const _)

variable [ElemTheory]

variable {pair : p.S.Pair} {j : Fin 2}

private theorem meet (d : To p pair c) (n : b.part z l (pair, j) x η ≠ 0) :
    Pouch.Lip p pair j η ∧ p.OnAir c (p.redeem c z x η) := by
  obtain ⟨a, e⟩ := event b.ok (b.good _).1 (mul_ne_zero_iff.mp n).1
  rw [redeem, d.ray j]
  exact ⟨a, e c d.1 (d.ray j)⟩

private theorem shortTotal (d : To p pair c) (g : ¬Price 0 x) :
    b.total z l (pair, j) x = 0 := by
  have e : b.part z l (pair, j) x = fun _ => 0 :=
    funext fun _ => by_contra fun n => g (b.meet z l d n).2.1.2
  rw [total_eq, e, integralZ_zero, mul_zero]

variable [IntegrationTheory]

private theorem total_lifts : Lifts (b.total z l t) :=
  (wet_lifts b.ok (b.good _).1).mul (.const _)

private theorem total_paid :
    integralZ volumeZ (b.total z l t) = b.plan t z * share t l := by
  unfold total
  rw [integralZ_mul_const_c, Press.paid b.ok (b.good _).1]

variable [ArcTheory] [TransferTheory] [FilterTheory]
variable [Pane.Factory] [Cal.ZoomTheory] [EE.Theory]

open Pouch

omit [ElemTheory] in
private theorem stowed (d : To p pair c) (x) : Stowed p pair (b.inside c z x) where
  lifts := ((LiftsOn.const x).pair .id).post (b.inside_lifts _ z)
  deck := b.deck z d.1
  slots _ n := by
    let s := perch pair 0 b.ok
    have e : c = s.cl univ := d.eq b.ok
    subst c
    exact s.slots b.lib b.ticket b.scope (b.active n)

omit [ElemTheory] in
private theorem stowed_project (d : To p pair c) (x) :
    Stowed p pair (fun η => projection c l (b.inside c z x η)) := by
  have h := b.stowed z d x
  exact ⟨h.lifts.linear ((projection c l).restrictScalars K),
    fun _ _ n => by rw [h.deck _ _ n],
    fun _ n => h.slots _ (fun e => n (by rw [e, map_zero]))⟩

variable [Tree.Theory] [SW.Theory]

private theorem slit_rate (d : To p pair c) (e : Lip p pair j η) (x) :
    Price 0 (b.inside c z x η) ∧
    ∀ l, Price (coarse p)
      (projection c l (b.inside c z x η) - b.part z l (pair, j) x η) := by
  by_cases h : p.OnAir c (p.redeem c z x η)
  · let s := perch pair j b.ok
    have eq : c = s.cl univ := (d.eq b.ok).trans (target b.ok j).symm
    have w : point p (p.S.onRay (pair, j)) z x η = p.redeem c z x η := by
      rw [redeem, d.ray j]; rfl
    subst c
    simp only [part, w]
    exact b.slot s h e
  have f : b.inside c z x η = 0 := by_contra fun n => h (b.live n)
  have g (l) : b.part z l (pair, j) x η = 0 := by_contra fun n => h (b.meet z l d n).2
  simp [f, g]

private theorem rent (d : To p pair c) (x) : Price (-extra p.t.y) (b.mean c z x) := by
  have f := stowed_rent b.ok (b.stowed z d x) (fun _ _ e => (b.slit_rate z d e x).1)
  exact ((Price.mon _).ofK.smul f).mono (by rw [zero_add, sub_add_cancel])

private theorem fund (d : To p pair c) :
    Price (p.goal b.k + -extra p.t.y) (p.wind b.src c) :=
  fun z x => earn_more (by rw [← penny, b.wind_eq]; exact b.rent z d x)

private theorem near (d : To p pair c) (x) :
    Price p.raise (projection c l (b.mean c z x) - ∑ j, b.total z l (pair, j) x) := by
  have f := stowed_approx b.ok (b.stowed_project z l d x)
    (fun j => b.part_lifts z l (pair, j)) (fun _ _ n => (b.meet z l d n).1)
    (fun _ _ e => (b.slit_rate z d e x).2 l)
  simp only [total_eq]
  rw [mean, map_smul, map_integralZ_c, smul_eq_mul, ← mul_sum, ← mul_sub]
  exact ((Price.mon _).ofK.mul f).mono (by xpay p.t.y.pos [])

private theorem line (d : To p pair c) :
    Price p.raise ((∫ᶻ x, projection c l (b.mean c z x) ∂volumeZ) -
      ∑ j, b.plan (pair, j) z * share (pair, j) l) := by
  simp only [← b.total_paid z l]
  rw [← integralZ_sum, ← integralZ_sub]
  have g (x) (h : ¬Price 0 x) :
      projection c l (b.mean c z x) - ∑ j, b.total z l (pair, j) x = 0 := by
    simp [b.shortMean z h, b.shortTotal z l d h]
  simpa using price_volumeZ
    ((b.projected_lifts c z l).sub (LiftsOn.sum fun j _ => b.total_lifts z l (pair, j)))
    (b.near z l d) (fun x n => by_contra fun h => n (g x h))

private theorem check (d : To p pair c) :
    Price p.raise (b.penny * p.returns (p.S.ray c) (p.wind b.src c z) l +
      credit b.plan pair z l) := by
  have f := b.line z l d
  simp only [share, mul_neg, sum_neg_distrib, sub_neg_eq_add] at f
  rw [b.commute, credit, ← mul_add]
  simp only [mul_assoc]
  simpa only [zero_add] using (show Price 0 (KC.I / 4) by zprice []).mul f

variable {z l}

/-- Full-page rebate. -/
theorem rebate (d : To p pair c) (z l) :
    Price p.raise (coin (-p.goal b.k) * b.S univ c z l + credit b.plan pair z l) := by
  have a := ((b.sale all).receipt d.1 (b.fund d) z).apply l
  rw [Pi.sub_apply, add_assoc] at a
  have e := (pay_gap a).mono (show p.raise ≤ _ from by xpay p.t.y.pos [])
  simpa only [← add_assoc, penny, src, smul_eq_mul, sub_add_cancel] using e.add (b.check z l d)

end Batch
end

/-! ## Cash out

Given a seller (`Sales`), running our plans gives a valid rebate office:
the price schedule is met and the sales ensure the hypotheses for
the rebate on every full page. Thus simply tune.
-/

section

open SetUp Mend Reed
open T.Glide E.Place

variable [Zoom] [Request] [Design] [Forecast]
variable {p : SetUp} (ok : p.OK)
variable [ElemTheory] [FourierTheory] [IntegrationTheory]

include ok in
private theorem well {a : Plan p} (u : Good p a) : p.Well (fire a) where
  launched _ := launched ok u _
  badge _ := quiet ok u
  price _ := (fire_price ok u).mono (by
    rw [rateAt, add_le_add_iff_left]; xpay p.t.y.pos [ok.charge])
  flip _ := fire_flip ok
  null _ := unused

variable (x : p.Ax) (s : p.Supply)

private def got (a : Plan p) (d : p.Deg) : Receipt p :=
  x.seal (s (fire a) d) (fire a d)

private def solved (a : Plan p) (d : p.Deg) :=
  x.solve (s (fire a) d) (fire a d)

variable {x s} (g : x.Good) (w : p.Sales x s) (lib : p.Library)
variable {a : Plan p} (u : Good p a) {d : p.Deg}

include ok g w

section
include u

private theorem sold (e : d.size ≤ p.s.cap) :
    p.Sale (s (fire a) d) (fire a d) (solved x s a d) (got x s a d) :=
  g.sale (w.hard (well ok u) e) (launched ok u d)

private theorem absent (e : d.size ≤ p.s.cap) {c} (n : Stage.Letter.ink c ∉ p.badge d) :
    p.codeY (solved x s a d) c = 0 ∧ got x s a d c = 0 :=
  (sold ok g w u e).quiet (by_contra fun f => n (w.badge (well ok u) e c f)) (quiet ok u n)

include lib

private theorem ticket (k : p.Step) :
    Ticket k (fun I => solved x s a (p.page k I)) (fun I => s (fire a) (p.page k I)) where
  hard _ := w.hard (well ok u) (ok.cap_page ..)
  lane {I} _ _ := by
    have e := ok.cap_page k I
    have l := (sold ok g w u e).hard
    refine ⟨l, ((lib.law .metric).targets l).mp ?_⟩
    exact fun _ f => by_contra fun n => f (absent ok g w u e n).1
  sale f := by
    obtain ⟨F, h, j, l, v, r⟩ := w.sale (well ok u) k f
    exact ⟨F, h, j, fun b i => l _ i b, v, fun a _ b c _ => (r a b c _ _ _).symm⟩

end

include lib

variable [ArcTheory] [FilterTheory] [TransferTheory]
variable [Pane.Factory] [Cal.ZoomTheory] [EE.Theory] [Tree.Theory] [SW.Theory]

private theorem valid : Office (got x s) where
  proper u e := by
    have r := (sold ok g w u e).sealed
    exact ⟨r.lifts, r.refrain, r.hol, r.support⟩
  badge u e _ f := by_contra fun n => f (absent ok g w u e n).2
  rent u e := ((sold ok g w u e).price
    (w.price (well ok u) e) ((well ok u).price e)).2.mono (by
      rw [rateAt, le_sub_iff_add_le, add_le_add_iff_left]; xpay p.t.y.pos [ok.charge])

  pair {a d} u e := by
    have r := well ok u
    have c : (p.s.flip d).size ≤ p.s.cap := by rwa [ok.mint.size_flip]
    rw [got, got, r.flip e]
    exact (g.pair (w.hard r e) (w.hard r c) (r.launched e) (w.pair r e)).2
  causal u v f e b := by
    have h := w.causal (well ok u) (well ok v) e fun _ l =>
      fire_causal f fun i r => Nat.eq_zero_of_le_zero ((l.le _).trans (b i r).le)
    rw [got, got, h, fire_causal f b]
  rebate {a _ _} u t k := by
    let b : Batch p :=
      ⟨k, a, _, _, fun I => got x s a (p.page k I),
        ok, lib, scopes g, u, ticket ok g w lib u k, w.single (well ok u) k,
        fun _ => sold ok g w u (ok.cap_page ..)⟩
    exact b.rebate t

end

open Mend in
theorem paid [Request] [Design] [Forecast] [Block] [CodecTheory]
    [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory] [FilterTheory] [TransferTheory]
    [Pane.Factory] [Cal.ZoomTheory] [EE.Theory] [Tree.Theory] [SW.Theory] :
    Paid where
  pay ok g w := by
    obtain ⟨a, u, h⟩ := tune ok (valid ok g w (CodecTheory.book ok))
    exact ⟨fire a, well ok u, h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Fan.Live.paid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Live
