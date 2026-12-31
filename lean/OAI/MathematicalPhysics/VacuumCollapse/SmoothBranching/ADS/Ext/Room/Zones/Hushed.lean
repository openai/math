module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Quiet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Spoke
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# Motion tests for stationary openings

For the slide argument in ADS `rell`. We extend a motion over
a full disc. In the radial chamber it is enough to slide back
to correct radius. In the quiet chamber we use pocket coordinates
and a linear relative-depth correction. A smaller disc then gives
the motion estimate with no loss.

The pocket portals here are also used for the echo through rulings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped D.Geo.Shore ZoomCalc.ZMove

open Ultra ZoomCalc

open Set T.Glide

variable [Zoom]

/-! ## Pocket portal -/

namespace Portal

variable {b : Ann K} {w r : ℝ} {x y u v : KV 4}

theorem maxcoord (hx : High r (x - y)) :
    ∃ d : K, High r d ∧ ∀ i, |x i - y i| ≤ d := by
  obtain ⟨j, -, m⟩ := Finset.exists_max_image Finset.univ (fun i => |x i - y i|)
    Finset.univ_nonempty
  exact ⟨_, (hx.apply j).abs, fun i => m i (Finset.mem_univ _)⟩

theorem low {t : K} (h : Pos w t) : Low w t := by
  zprice [h.pos, h.inv]

theorem high_coord (hu : High r (u - v)) (i) : High r (u i - v i) :=
  hu.apply _

variable (h : b.Regular w)
include h

theorem pa : Price 0 b.a := by
  zprice +sign [h.a.pos, h.a_le]

theorem high_level (hx : High r (x - y)) : High (r - w) (b.level x - b.level y) := by
  obtain ⟨d, pd, c⟩ := maxcoord hx
  have pitch : High (r - w) (b.pitch x - b.pitch y) := by
    zprice +sign [low h.len, pd, h.pitch_lip x y d c]
  rw [Ann.level, Ann.level, Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right]
  zprice [pa h, pitch]

theorem wide {d : K} (hd : High w d) : b.Wide (b.atDepth d) := by
  have l : |d / b.a| < b.wide / 2 := by
    zprice +sign [hd, low h.a, low h.wide, h.wide.pos]
  rw [Spine.Wide, Ann.atDepth]
  kshore [l, h.pdag, h.quiet_small, h.near_small, h.wide.pos]

theorem band (hu : High w (u 2)) : u ∈ b.pocketBand := wide h hu

theorem tube (hx : High w (b.level x)) : x ∈ b.tube := by
  have g := wide h hx
  rw [Ann.level, b.atDepth_x h.a.pos.ne'] at g
  exact g

theorem level (hu : u ∈ b.pocketBand) :
    b.level (b.pocketChart u) = u 2 := by
  have g : b.pocket u ∈ b.band := hu
  rw [Ann.level, Ann.pocketChart, Function.comp_apply, h.pitch_chart g]
  exact b.x_atDepth h.a.pos.ne' _

theorem toBand {q} (hq : q ∈ b.band) : b.unpocket q ∈ b.pocketBand := by
  change b.Wide (b.atDepth (b.x _))
  rwa [b.atDepth_x h.a.pos.ne']

theorem find (hx : High w (b.level x)) :
    ∃ u, High w (u 2) ∧ b.pocketChart u = x := by
  obtain ⟨q, hq, rfl⟩ := h.onto (tube h hx)
  have e : b.pocketChart (b.unpocket q) = b.chart q := by
    rw [Ann.pocketChart, Function.comp_apply, h.pocket_unpocket]
  exact ⟨_, by rwa [← level h (toBand h hq), e], e⟩

theorem unit_price : Price (-w) b.pocketUnit := by
  have c : Price 0 b.len := by zprice +sign [h.len.pos, h.len_small]
  unfold Spine.pocketUnit
  zprice [c, low h.a]

theorem unit_low : Low w b.pocketUnit := by
  unfold Spine.pocketUnit
  zprice [pa h, h.a.pos, low h.len]

theorem red : ExactPrice 0 b.red := by
  rw [h.red]
  zprice +sign []

theorem pocket (d : High r (u - v)) :
    High (r - w) (b.pocket u - b.pocket v) := by
  apply high_pi_iff.mpr
  intro i; rw [Pi.sub_apply]
  fin_cases i <;> simp [Ann.pocket, Ann.atDepth, ← sub_mul, ← sub_div]
  · zprice [high_coord d 0, unit_price h, red h]
  · zprice [high_coord d 1, unit_price h]
  · zprice [high_coord d 2, low h.a]
  · zprice [high_coord d 3, low h.a]

theorem unpocket (d : High r (u - v)) :
    High (r - w) (b.unpocket u - b.unpocket v) := by
  apply high_pi_iff.mpr
  intro i; rw [Pi.sub_apply]
  fin_cases i <;> simp [Ann.unpocket, Ann.x, ← mul_sub, ← sub_mul, ← sub_div]
  · zprice [high_coord d 0, unit_low h, red h]
  · zprice [high_coord d 1, unit_low h]
  · zprice [high_coord d 2, pa h, h.width]
  · zprice [high_coord d 3, pa h, h.width]

theorem chart (hu : u ∈ b.pocketBand) (hv : v ∈ b.pocketBand) (d : High r (u - v)) :
    High (r - w) (b.pocketChart u - b.pocketChart v) := by
  obtain ⟨c, pc, l⟩ := maxcoord (pocket h d)
  have g := h.chart_lip c (q := b.pocket u) (r := b.pocket v) hu hv l
  apply high_pi_iff.mpr
  intro i; simp only [Pi.sub_apply, Ann.pocketChart, Function.comp_apply]
  zprice +sign [pc, g i]

theorem hol (hu : u ∈ b.pocketBand) :
    Hol b.pocketChart (disc (2 * w) u) := by
  intro a ha hm
  have ha' : Arc (fun t => b.pocket (a t)) := by
    unfold Ann.pocket Ann.atDepth
    zmove [ha]
  exact h.chart_reg.hol (b.pocket u) hu ha' fun _ ht =>
    (pocket h (hm ht)).mono (by linarith)

/-- Inverse disc through a specified lift. -/
structure Door (b : Ann K) (w : ℝ) (x u : KV 4) (F : KV 4 → KV 4) : Prop where
  center : F x = u
  hol : Hol F (disc (3 * w) x)
  band : MapsTo F (disc (3 * w) x) b.pocketBand
  chart : LeftInvOn b.pocketChart F (disc (3 * w) x)
  inv : LeftInvOn F b.pocketChart (disc (3 * w) u)
  high : ∀ {y y' r}, y ∈ disc (3 * w) x → y' ∈ disc (3 * w) x →
    High r (y - y') → High (r - 2 * w) (F y - F y')

theorem lift (hq : u ∈ b.band) (hy : y ∈ b.tube)
    (d : y ∈ disc w (b.chart u)) :
    ∃ v ∈ b.band, b.chart v = y ∧ High 0 (v - u) := by
  obtain ⟨c, pc, l⟩ := maxcoord d
  obtain ⟨v, hv, e, g⟩ := h.branch_near c hq hy l
    (by zprice +sign [pc, h.len.pos, low h.len])
  refine ⟨v, hv, e, high_pi_iff.mpr fun i => ?_⟩
  rw [Pi.sub_apply]
  zprice +sign [g i, pc, low h.len]

theorem branch (hv : v ∈ b.band) (d : High 0 (v - u)) :
    b.unchart (u 1, u 3) (b.chart v) = v := by
  apply h.unchart_chart hv
  · dsimp; zprice +sign [high_coord d 1]
  · dsimp; zprice +sign [high_coord d 3]

theorem back_high [ArcTheory] {c : K × K} (hc : b.Branch c x)
    {y y'} (hy : y ∈ disc w x) (hy' : y' ∈ disc w x)
    (d : High r (y - y')) :
    High (r - w) (b.unchart c y - b.unchart c y') := by
  have m {z} (hz : z ∈ disc w x) : (c, z) ∈ disc w (c, x) := by
    rw [mem_disc, Prod.mk_sub_mk, sub_self]; zprice [hz]
  have g : Hol (fun z => b.unchart c z - b.unchart c x) (disc w x) :=
    fun _ a e => (h.unchart_reg.hol (c, x) hc ((Arc.const c).pair a)
      (fun _ ht => m (e ht))).sub (.const _)
  simpa using g.high_sub_disc
    (fun _ hz => (h.unchart_reg.diff (c, x) hc _ (m hz)).price) hy hy' d

theorem door [ArcTheory] (hu : High w (u 2)) (e : b.pocketChart u = x) :
    ∃ F, Door b w x u F := by
  let q := b.pocket u
  have hq : q ∈ b.band := (band h hu : _)
  let c := (q 1, q 3)
  have hc : b.Branch c x :=
    ⟨q, hq, by norm_num [c], by norm_num [c], e⟩
  have sub : disc (3 * w) x ⊆ disc w x := disc_anti (by linarith [h.width])
  let F y := b.unpocket (b.unchart c y)
  have hx : High w (b.level x) := by rwa [← e, level h (band h hu)]
  have maps y (hy : y ∈ disc (3 * w) x) : F y ∈ b.pocketBand ∧ b.pocketChart (F y) = y := by
    obtain ⟨v, hv, rfl, d⟩ := lift h hq
      (tube h (by zprice [high_level h hy, hx, h.width]))
      (show y ∈ disc w (b.pocketChart u) from e.symm ▸ sub hy)
    dsimp only [F, c]
    rw [branch h hv d]
    exact ⟨toBand h hv, by rw [Ann.pocketChart, Function.comp_apply, h.pocket_unpocket]⟩
  have inv v (hv : v ∈ disc (3 * w) u) : F (b.pocketChart v) = v := by
    have g : b.pocket v ∈ b.band :=
      (band h (by zprice [high_coord hv 2, hu, h.width]) : v ∈ b.pocketBand)
    dsimp only [F, c, Ann.pocketChart, Function.comp_apply]
    rw [branch h g ((pocket h hv).mono (by linarith [h.width])), h.unpocket_pocket]
  refine ⟨F, by rw [← e]; exact inv u mem_disc_self,
    ?_, fun _ hy => (maps _ hy).1, fun _ hy => (maps _ hy).2, fun _ => inv _, ?_⟩
  · intro a ha hm
    have g : Arc (fun t => b.unchart c (a t)) := by
      refine (h.unchart_reg.hol (c, x) hc ((Arc.const c).pair ha) (fun t ht => ?_) : _)
      rw [mem_disc, Prod.mk_sub_mk, sub_self]; zprice [sub (hm ht)]
    unfold F Ann.unpocket Ann.x
    zmove [g]
  · intro y y' r hy hy' d
    exact (unpocket h (back_high h hc (sub hy) (sub hy') d)).mono (by linarith)

end Portal

/-! ## Relative motion -/

def Close (W : K) (p : ℝ) (x y : K) : Prop :=
  High p ((y - x) / (W + |x|))

namespace Close

variable {W x y z : K} {p q r : ℝ}

theorem mono (h : Close W p x y) (le : q ≤ p) : Close W q x y :=
  High.mono h le

theorem pos (h : 0 < W) (x : K) : 0 < W + |x| := by positivity

theorem of_high (d : High r (y - x)) (l : Low q (W + |x|)) (le : p ≤ r - q) :
    Close W p x y := by unfold Close; zprice [d, l, le]

theorem low (h : 0 < W) (l : Low q W) (x : K) : Low q (W + |x|) := by
  zprice +sign [h, l]

theorem low_x (h : 0 < W) (l : Low q x) : Low q (W + |x|) := by
  zprice +sign [h, l]

theorem exact (h : Close W p x y) (hw : 0 < W) (hp : 0 ≤ p) :
    ExactPrice 0 ((W + |y|) / (W + |x|)) := by
  unfold Close at h
  have a : |(W + |y|) - (W + |x|)| ≤ |y - x| := by
    rw [add_sub_add_left_eq_sub]
    exact abs_abs_sub_abs_le_abs_sub y x
  zprice +sign [h, hp, pos hw x, a]

theorem symm (h : Close W p x y) (hw : 0 < W) (hp : 0 ≤ p) :
    Close W p y x := by
  have g := h.exact hw hp
  unfold Close at *
  zprice [h, g, pos hw x]

theorem trans (h : Close W p x y) (g : Close W p y z) (hw : 0 < W) (hp : 0 ≤ p) :
    Close W p x z := by
  have e := h.exact hw hp
  unfold Close at *
  zprice [h, g, e, pos hw x, sub_add_sub_cancel z y x]

end Close

namespace Hush.Clear

open Portal

variable {z : Hush} {p r : ℝ} (c : z.Clear p)
include c

theorem high {x y : KV 4} (d : High r (y - x)) :
    High (r - z.edge) (z.level y - z.level x) := by
  obtain ⟨b, h, l⟩ := c.ann
  rw [l]; exact high_level h d

theorem near_iff {x y : KV 4} (d : y ∈ disc (p / 2) x) :
    z.near y ↔ z.near x := by
  unfold Hush.near
  zprice [c.high d, c.edge, c.room]

variable {a : K → Pin} {t : K}

theorem stays (ha : a ∈ z.quiet p) (ht : t ∈ delta) :
    (a t).2 ∈ z.away :=
  c.stable _ ha.2.1 ((ha.2.2.1 t ht).snd.mono (by linarith [c.nonneg]))

theorem close (ha : a ∈ z.quiet p) (ht : t ∈ delta) :
    Close z.width (p - 2 * z.edge) (z.level (a 0).2) (z.level (a t).2) := by
  by_cases n : z.near (a 0).2
  · exact (ha.2.2.2 n t ht).mono (by linarith [c.edge])
  exact Close.of_high (c.high (ha.2.2.1 t ht).snd) (Close.low_x c.width n)
    (by linarith)

theorem test : Test (z.quiet p) where
  arc _ ha := ha.1
  fat a ha := by
    obtain ⟨q, l⟩ := exists_low c.width.ne'
    let r := max p (p + z.edge + q)
    have rp : p / 2 ≤ r := by unfold r; linarith [c.nonneg, le_max_left p (p + z.edge + q)]
    have le : p ≤ r - z.edge - q := by unfold r; linarith [le_max_right p (p + z.edge + q)]
    refine ⟨r, fun b hb => ?_⟩
    have d t : High r ((a t + b).2 - (a t).2) := by
      simpa only [Prod.snd_add, add_sub_cancel_left] using hb.snd
    have g t := Close.of_high (c.high (d t)) (Close.low c.width l _) le
    refine ⟨ha.1.add (.const _), c.stable _ ha.2.1 ((d 0).mono rp), ?_, ?_⟩
    · intro t ht; simpa using ha.2.2.1 t ht
    · intro n t ht
      have n' := (c.near_iff ((d 0).mono rp)).mp n
      exact ((g 0).symm c.width c.nonneg).trans
        (Close.trans (ha.2.2.2 n' t ht) (g t) c.width c.nonneg) c.width c.nonneg

end Hush.Clear

/-! ## Extending the motion in quiet chambers -/

namespace Hush

open Portal

/-- Motion of all neighbors. -/
structure Drift (z : Hush) (p : ℝ) (a : K → Pin) (G : K → KV 4 → KV 4) : Prop where
  hol : Hol (Function.uncurry G) (delta ×ˢ disc (p / 2) (a 0).2)
  center : ∀ t ∈ delta, G t (a 0).2 = (a t).2
  zero : ∀ y ∈ disc (p / 2) (a 0).2, G 0 y = y
  high : ∀ t ∈ delta, ∀ y ∈ disc (p / 2) (a 0).2, High p (G t y - y)
  close : z.near (a 0).2 →
    ∀ t ∈ delta, ∀ y ∈ disc (p / 2) (a 0).2, Close z.width p (z.level y) (z.level (G t y))

variable [ArcTheory]

theorem sharpen {p w : ℝ} (hw : 0 ≤ w) (hp : 1000 * w ≤ p)
    {x : KV 4} {f : KV 4 → KV 4} (hf : Hol f (disc (10 * w) x))
    (g : ∀ y ∈ disc (10 * w) x, High (p - 3 * w) (f y - y))
    (h : High p (f x - x)) {y} (hy : y ∈ disc (p / 2) x) :
    High p (f y - y) := by
  have k : Hol (fun y => f y - y) (disc (10 * w) x) :=
    fun _ a m => (hf a m).sub a
  have d := k.high_sub_disc (fun _ hz => (g _ hz).price)
    (disc_anti (by linarith) hy) mem_disc_self hy
  zprice [d, h, hw, hp]

theorem linear {W : K} (hw : 0 < W) {p r : ℝ} (le : r ≤ p)
    {u : K → KV 4} (hu : Arc u)
    (hi : ∀ t ∈ delta, High r (u t - u 0))
    (cl : ∀ t ∈ delta, Close W p (u 0 2) (u t 2)) :
    ∃ J : K → KV 4 → KV 4,
      Hol (Function.uncurry J) (delta ×ˢ univ) ∧ (∀ v, J 0 v = v) ∧
      (∀ t, J t (u 0) = u t) ∧
      ∀ t ∈ delta, ∀ v ∈ disc 0 (u 0), High r (J t v - v) ∧ Close W p (v 2) (J t v 2) := by
  obtain ⟨s, ps, es⟩ : ∃ s : K, Price 0 s ∧ s * u 0 2 = |u 0 2| := by
    rcases le_total 0 (u 0 2) with h | h
    · exact ⟨1, .one, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Price.one.neg, by rw [abs_of_nonpos h, neg_one_mul]⟩
  let d t := (u t 2 - u 0 2) / (W + |u 0 2|)
  let e : KV 4 := Pi.single 2 1
  let J t v := v + (u t - u 0 + (d t * (s * (v 2 - u 0 2))) • e)
  refine ⟨J, ?_, by simp [J, d], by simp [J], ?_⟩
  · intro a ha hm
    have g := hu.comp ha.fst (fun _ ht => (hm ht).1)
    simp only [Function.uncurry, J, d]
    zmove [g, ha]
  intro t ht v hv
  have c : High p (d t) := cl t ht
  constructor
  · rw [show J t v - v = _ from add_sub_cancel_left _ _]
    zprice [c, le, ps, high_coord hv 2, hi t ht, show Price 0 e from price_e 2]
  unfold Close
  have a : d t * (W + |u 0 2|) = u t 2 - u 0 2 :=
    div_mul_cancel₀ _ (Close.pos hw _).ne'
  have eq : J t v 2 - v 2 = d t * (W + s * v 2) := by
    simp only [J, e, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, add_sub_cancel_left, ← a, ← es]
    ring
  rw [eq]
  zprice +sign [c, ps, hw]

variable {z : Hush} {p : ℝ} {a : K → Pin}

theorem drift (c : z.Clear p) (ha : a ∈ z.quiet p) : ∃ G, Drift z p a G := by
  have high t (ht : t ∈ delta) : High p ((a t).2 - (a 0).2) := (ha.2.2.1 t ht).snd
  by_cases n : z.near (a 0).2
  swap
  · exact ⟨fun t y => y + ((a t).2 - (a 0).2),
      fun _ g m => g.snd.add
        ((ha.1.snd.comp g.fst (fun _ ht => (m ht).1)).sub (.const _)),
      by simp, by simp, fun t ht _ _ => by simpa using high t ht, fun h => (n h).elim⟩
  obtain ⟨b, h, l⟩ := c.ann
  obtain ⟨v, hv, e⟩ := find h (show High z.edge (b.level (a 0).2) by rw [← l]; exact n)
  obtain ⟨F, d⟩ := door h hv e
  let U := disc (10 * z.edge) (a 0).2
  have small : disc (p / 2) (a 0).2 ⊆ U := disc_anti (by linarith [c.room, c.edge])
  have sub : U ⊆ disc (3 * z.edge) (a 0).2 := disc_anti (by linarith [c.edge])
  have m : MapsTo (fun t => (a t).2) delta (disc (3 * z.edge) (a 0).2) :=
    fun _ ht => (high _ ht).mono (by linarith [c.room, c.edge])
  have depth y (hy : y ∈ disc (3 * z.edge) (a 0).2) : z.level y = F y 2 := by
    simpa only [l, d.chart hy] using Portal.level h (d.band hy)
  obtain ⟨J, hj, zero, center, hj'⟩ := linear c.width
    (show p - 2 * z.edge ≤ p by linarith [c.edge]) (d.hol ha.1.snd m)
    (fun t ht => d.high (m ht) mem_disc_self (high t ht))
    (fun t ht => by
      rw [← depth _ (m ht), ← depth _ mem_disc_self]; exact ha.2.2.2 n t ht)
  let G t y := b.pocketChart (J t (F y))
  have specs t (ht : t ∈ delta) y (hy : y ∈ U) :
      J t (F y) ∈ disc (2 * z.edge) v ∧ High (p - 3 * z.edge) (G t y - y) ∧
        Close z.width p (z.level y) (z.level (G t y)) := by
    have k := d.high (sub hy) mem_disc_self hy
    obtain ⟨j, cl⟩ := hj' t ht _ (k.mono (by linarith [c.edge]))
    rw [d.center] at k
    have g : J t (F y) ∈ disc (2 * z.edge) v :=
      high_follow (k.mono (by linarith [c.edge]))
        (j.mono (by linarith [c.edge, c.room]))
    have B := band h (u := J t (F y)) (by zprice [hv, high_coord g 2, c.edge])
    refine ⟨g, ?_, ?_⟩
    · have h' := chart h B (d.band (sub hy)) j
      rw [d.chart (sub hy)] at h'
      exact h'.mono (by linarith)
    · rw [depth _ (sub hy), l, show b.level (G t y) = _ from Portal.level h B]
      exact cl
  have hg : Hol (Function.uncurry G) (delta ×ˢ U) :=
    fun _ f mf => hol h (band h hv)
      (hj (f.fst.pair (d.hol f.snd (fun _ ht => sub (mf ht).2)))
        (fun _ ht => ⟨(mf ht).1, trivial⟩))
      (fun _ ht => (specs _ (mf ht).1 _ (mf ht).2).1)
  have eq t (ht : t ∈ delta) : G t (a 0).2 = (a t).2 := by
    simpa only [G, center] using d.chart (m ht)
  refine ⟨G, hg.mono (prod_mono (Subset.refl _) small), eq, ?_, ?_,
    fun _ t ht y hy => (specs t ht y (small hy)).2.2⟩
  · intro y hy; simpa only [G, zero] using d.chart (sub (small hy))
  · exact fun t ht _ hy => sharpen (f := G t) c.edge c.room
      (fun _ f mf => (hg ((Arc.const t).pair f) (fun _ hu => ⟨ht, mf hu⟩) : _))
      (fun y h => (specs t ht y h).2.1) (by rw [eq t ht]; exact high t ht) hy

theorem extension {w : K} (h : z.OK w p) (ha : a ∈ z.quiet p) :
    ∃ V, Station.Extension w (z.quiet p) a (p / 2) V ∧
      ∀ t ∈ delta, ∀ y ∈ disc (p / 2) (a 0).2, Price p (V t y) := by
  obtain ⟨G, d⟩ := drift h.toClear ha
  have hp := h.nonneg
  refine ⟨fun t y => G t y - y, {
    hol := fun _ f m => (d.hol f m).sub f.snd
    zero := fun y hy => sub_eq_zero.mpr (d.zero y hy)
    price := fun _ ht _ hy => (d.high _ ht _ hy).price.mono (by linarith)
    nonneg := by linarith
    patch := fun _ => .inl (h.low.mono (by linarith))
    center := fun t ht => by rw [d.center t ht, add_sub_cancel]
    extend := ?_ }, fun _ ht _ hy => (d.high _ ht _ hy).price⟩
  intro y hy
  refine ⟨fun t => (0, G t y), ⟨(Arc.const _).pair
    (d.hol (Arc.id.pair (.const y)) (fun _ ht => ⟨ht, hy⟩)), ?_⟩, by simp⟩
  dsimp
  rw [d.zero y hy]
  exact ⟨h.stable _ ha.2.1 hy, fun t ht => high_pin (d.high t ht y hy) _,
    fun n t ht => d.close ((h.near_iff hy).mp n) t ht y hy⟩

end Hush

/-! ## Extending the motion in radial chambers -/

open AxK

variable [AxK.Theory]

omit [AxK.Theory] in
theorem shell_price {x : KV 4} (h : |radius x - 3| ≤ 0.5) : ExactPrice 0 (srad x) := by
  change |srad x - 3| ≤ 0.5 at h
  exact round_bounds (by kshore [h]) (by kshore [h])

namespace Chamber.OK

variable {c : Chamber} {w : K} (h : c.OK w)
include h

theorem test : Test c.probes := by
  obtain ⟨p, l⟩ := exists_low h.sigma
  apply Pack.test (w := c.frame.T + max 0 p)
  exact ⟨fun hx d => h.stable _ hx d.1.snd,
    fun _ d => d.symm, fun _ d => d.trans,
    fun _ => Frame.pace.fine (le_max_left ..) (l.mono (le_max_right ..)) le_rfl⟩

theorem extension [ArcTheory] {a} (ha : a ∈ c.probes) :
    ∃ V, Station.Extension w c.probes a c.frame.T V := by
  let U := disc c.frame.T (a 0).2
  have low := (shell_price (h.shell _ ha.2.1)).low
  have sub : U ⊆ disc 0 (a 0).2 := disc_anti h.nonneg
  have mv : MapsTo (fun t => (a t).2) delta U :=
    fun _ ht => (ha.2.2 _ ht).1.snd
  let f t y := y + ((a t).2 - (a 0).2)
  let D t y := srad (a t).2 - srad (a 0).2 - (srad (f t y) - srad y)
  let G t y := slid (f t y) (D t y)
  have hf t (ht : t ∈ delta) y : High c.frame.T (f t y - y) := by
    rw [show f t y - y = _ from add_sub_cancel_left _ _]
    exact mv ht
  have mf t (ht : t ∈ delta) y (hy : y ∈ U) : f t y ∈ U := high_follow hy (hf _ ht _)
  have hg : Hol (Function.uncurry G) (delta ×ˢ U) := by
    intro b hb m
    have aa := ha.1.snd.comp hb.fst (fun _ ht => (m ht).1)
    have af : Arc (fun t => f (b t).1 (b t).2) := hb.snd.add (aa.sub (.const _))
    have k := hol_srad low
    have g t (ht : t ∈ delta) := sub (mf _ (m ht).1 _ (m ht).2)
    exact af.add ((((k aa (fun _ ht => sub (mv (m ht).1))).sub (.const _)).sub
      ((k af g).sub (k hb.snd (fun _ ht => sub (m ht).2)))).smul (hol_ray low af g))
  have zero y : G 0 y = y := by simp [G, D, f, slid_zero]
  have pace t (ht : t ∈ delta) y (hy : y ∈ U) : c.frame.pace (0, y) (0, G t y) := by
    have pd : High c.frame.T (D t y) := (rad_high (mv ht)).sub (rad_high (hf _ ht _))
    have step := step_small
      (shell_price (h.shell _ (h.stable _ ha.2.1 (mf t ht y hy)))).low
      (pd.mono h.nonneg)
    apply Frame.pace.pin
    · unfold G slid
      rw [add_sub_right_comm]; zprice [hf t ht y, pd, price_ray (f t y)]
    · rw [show srad (G t y) - srad y = srad (a t).2 - srad (a 0).2 by
            unfold G; rw [step.rad]; unfold D; abel]
      exact (ha.2.2 t ht).2
  refine ⟨fun t y => G t y - y, {
    hol := fun _ b m => (hg b m).sub b.snd
    zero := fun y _ => sub_eq_zero.mpr (zero y)
    price := fun _ ht _ hy => (pace _ ht _ hy).1.snd.price
    nonneg := h.nonneg
    patch := fun _ => h.patch _ ha.2.1
    center := by simp [G, D, f, slid_zero]
    extend := ?_ }⟩
  intro y hy
  have ag := hg (Arc.id.pair (.const y)) (fun _ ht => ⟨ht, hy⟩)
  refine ⟨fun t => (0, G t y), ⟨(Arc.const _).pair ag, ?_⟩, by simp⟩
  dsimp only; rw [zero]
  exact ⟨h.stable _ ha.2.1 hy, fun _ ht => pace _ ht y hy⟩

end Chamber.OK

/-! ## The polar contraction -/

variable {u : K}

omit [AxK.Theory] in
theorem coeff (h : u ∈ spanZ) : 0 ≤ 1 - u^2 := by
  nlinarith [h.1, h.2]

theorem radius_contract (h : u ∈ spanZ) (x : KV 4) :
    srad (Station.contract u x) = srad x := by
  have sz := K.sq_sqrt (add_nonneg (sq_nonneg (x 3))
    (mul_nonneg (coeff h) (add_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2)))))
  rw [← sq_eq_sq₀ (srad_nonneg _) (srad_nonneg _), srad_sq, srad_sq]
  simp [Station.contract, sz]; ring

variable [ElemTheory]

theorem contract_hol {x : KV 4} (h : u ∈ spanZ)
    (r : ExactPrice 0 (srad x)) (l : Low 0 (x 3)) :
    Hol (Station.contract u) (disc 0 x) := by
  intro a ha m
  let z t := (a t 3)^2 + (1 - u^2) * ((a t 1)^2 + (a t 2)^2)
  have az : Arc z := by unfold z; zmove [ha]
  have p t (ht : t ∈ delta) : ExactPrice 0 (z t) := by
    have e := price_srad_iff.mp (round_disc r (m ht)).price
    have p1 : Price 0 (a t 1) := e.apply 0
    have p2 : Price 0 (a t 2) := e.apply 1
    have p3 : Price 0 (a t 3) := e.apply 2
    have e3 : Low 0 (a t 3) := by zprice [Portal.high_coord (m ht) 3, l]
    unfold z; zprice +sign [p1, p2, p3, e3, coeff h, span_price h]
  have s := az.sqrt (p _ High.zero).low
    (fun _ ht => (p _ ht).price.sub (p _ High.zero).price)
  have g : Arc (fun t => ![a t 0, u * a t 1, u * a t 2,
      if x 3 < 0 then -(z t).sqrt else (z t).sqrt]) := by
    zmove [ha, s]
  apply g.congr
  intro t ht
  have i : a t 3 < 0 ↔ x 3 < 0 := by zprice +sign [Portal.high_coord (m ht) 3, l]
  simp only [Station.contract, i, z]

theorem contract_arc [ArcTheory] {a : K → Pin} {p : ℝ}
    (ha : Arc a) (h : u ∈ spanZ) (hp : 0 ≤ p) (d : ∀ t ∈ delta, High p (a t - a 0))
    (e : ∃ t ∈ delta, |radius (a t).2 - 3| ≤ 0.5 ∧ 2 ≤ |(a t).2 3|) :
    Arc (contractPath u a) ∧ ∀ t ∈ delta,
      radius (contractPath u a t).2 = radius (a t).2 ∧
      High p (contractPath u a t - contractPath u a 0) := by
  obtain ⟨t, ht, sh, l⟩ := e
  have m : MapsTo (fun s => (a s).2) delta (disc 0 (a t).2) :=
    fun _ hs => (high_follow (high_rev (d _ ht)) (d _ hs)).snd.mono hp
  have r := shell_price sh
  have k := contract_hol h r (by zprice +sign [l])
  refine ⟨ha.fst.pair (k ha.snd m), fun s hs => ⟨radius_contract h _, ?_⟩⟩
  have k' : Hol (fun y => ksp (Station.contract u y)) (disc 0 (a t).2) :=
    fun _ f g => (k f g).ksp
  have v := k'.high_sub_disc
    (fun y hy => price_srad_iff.mp (by
      rw [radius_contract h]; exact (round_disc r hy).price))
    (m hs) (m High.zero) (d s hs).snd
  rw [zero_add, sub_zero] at v
  unfold contractPath
  rw [Prod.mk_sub_mk, high_prod_iff]
  refine ⟨(d s hs).fst, high_pi_iff.mpr ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact (d s hs).snd.apply 0
  | succ i => exact v.apply i

end

/-!
# Earning quiet widths

See ADS `rell`, `rattach`. Follow motion through transport moves.

We show how to boost in pocket coordinates on the quiet annulus.
A pose around the root transfers the motion probe to pocket
coordinates; depth may have additional small pricing. We choose the
profile for each of two ping scenarios, and inherit it through the
edge.

We also give a coarse way of boosting, when all the prices on
the supports are broad (but we might not use pocket coordinates).
Here it matters that one can follow any number of moves even when
the coordinate changes aren't cheap.
-/

section

open Ultra ZoomCalc

open DSL D.Geo T.Glide Portal Set

variable [Zoom]

namespace Hush

/-- Flag: a boost with some extra depth width. -/
structure Flag (W : K) (k q s : ℝ) (u : K → K4) : Prop where
  arc : Arc u
  high : ∀ t ∈ delta, High k (u t - u 0)
  y : ∀ t ∈ delta, High (k + q) (u t 3 - u 0 3)
  x : ∀ t ∈ delta, Close W (k + s) (u 0 2) (u t 2)

theorem flag_zero {W k q u} : Flag W k q 0 u ↔ Echo.Boost W k q u := by
  constructor
  · exact fun h => ⟨h.arc, h.high, h.y, by simpa only [add_zero, Close] using h.x⟩
  · exact fun h => ⟨h.arc, h.high, h.y, by simpa only [add_zero, Close] using h.x⟩

/-- Pocket seat over a probe, everywhere hitting the collar. -/
structure Seat (z : Hush) (b : Ann K) (ξ k q s : ℝ)
    (a : K → Pin) (u : K → K4) : Prop extends Flag z.width k q s u where
  chart : ∀ t ∈ delta, (a t).2 = b.pocketChart (u t)
  depth : ∀ t ∈ delta, High ξ (u t 2)

/-- If in the collar, require a seat. -/
def boarded (z : Hush) (b : Ann K) (p ξ α q s : ℝ) : Roger :=
  {a | a ∈ z.quiet p ∧ (High ξ (z.level (a 0).2) → ∃ u, z.Seat b ξ (p + α) q s a u)}

namespace Plumb

variable {z : Hush} {b : Ann K} {p ξ α k q s t : ℝ} (h : z.Plumb b p ξ α)
include h

theorem rates : 0 ≤ ξ ∧ 1000 * ξ ≤ α ∧ 1000 * z.edge ≤ α ∧ 1000 * α ≤ p :=
  ⟨h.ann.width, le_trans (by gcongr; exact h.edge) h.small, h.small, h.margin⟩

theorem mono (le : p ≤ t) : z.Plumb b t ξ α :=
  { h with margin := h.margin.trans le, stable := (h.clear.mono le).stable }

theorem level_eq {x : K4} (hx : High ξ (x 2)) :
    z.level (b.pocketChart x) = x 2 := by
  rw [h.level, Portal.level h.ann (band h.ann hx)]

theorem hit_iff {x y : K4} (hy : High p (y - x)) :
    High ξ (z.level y) ↔ High ξ (z.level x) := by
  zprice [h.clear.high hy, h.rates]

theorem basis {x : K4} (hx : High ξ (x 2)) (a : b.pocketChart x ∈ z.away) :
    ∃ d, z.Basis b ξ α x d := by
  obtain ⟨d, pd⟩ := exists_exact (Close.pos h.width (x 2)).ne'
  have dn : 0 ≤ d := by zprice [pd, hx, h.price, h.ann.width]
  refine ⟨_, band h.ann hx, a, hx, pd, dn, ?_, ?_, ?_⟩
  · intro w l; zprice +sign [pd, l, h.width]
  · intro y hy; apply band h.ann
    have r : High (10 * α + d) (y 2 - x 2) := hy.1
    zprice [r, dn, hx, h.rates]
  · intro w c ζ pw hc hz
    dsimp [stool]; zprice [hc, hz, h.pos, pw, pd]

variable {a : K → Pin} {u : K → K4} {v : K}

theorem seat_depth (e : z.Seat b ξ k q s a u) (hv : v ∈ delta) :
    z.level (a v).2 = u v 2 := by
  rw [e.chart v hv, h.level_eq (e.depth _ hv)]

theorem read (ha : a ∈ z.quiet p) (e : z.Seat b ξ k q s a u)
    (hk : p - α ≤ k) (hs : 0 ≤ s) (hv : v ∈ delta) :
    ∃ d, z.Pose b p ξ α a v u d := by
  obtain ⟨d, i⟩ := h.basis (e.depth v hv)
    (by rw [← e.chart v hv]; exact h.clear.stays ha hv)
  have pk : p / 2 ≤ k := by zprice [hk, h.rates]
  have ks : p / 2 ≤ k + s := by linarith
  refine ⟨d, {
    arc := e.arc
    chart := e.chart
    depth := fun _ => h.seat_depth e
    band := fun _ ht => band h.ann (e.depth _ ht)
    high := fun t ht => (e.high t ht).mono pk
    relative := fun t ht => (e.x t ht).mono ks
    relative_max := ?_
    angle := ?_
    basis := i
    rows := ?_ }⟩
  · intro t ht
    have r := (e.x t ht).mono ks
    unfold Close at r
    rcases le_total |u 0 2| z.width with le | le
    · rw [max_eq_right le]; zprice +sign [le, r, h.width]
    · rw [max_eq_left le]; zprice +sign [le, r, h.width]
  · intro t ht
    rw [← sub_div, ← sub_mul]
    zprice [high_coord (e.high t ht) 1, unit_price h.ann, hk, h.rates]
  · intro t ht
    have le : 0 ≤ k + s := by zprice [ks, h.rates]
    have r := ((e.x v hv).symm h.width le).trans (e.x t ht) h.width le
    unfold Close at r
    have g := high_coord (high_follow (high_rev (e.high v hv)) (e.high t ht)) 3
    rw [Echo.Stool.mem_rows]
    dsimp only [stool]
    zprice [i.price, r, g, ks, pk, h.rates]

theorem seat [ArcTheory] (ha : a ∈ z.quiet p) (hit : High ξ (z.level (a 0).2))
    (hk : k ≤ p - α) (hq : k + q ≤ p - α) (hs : k + s ≤ p - α) :
    ∃ u, z.Seat b ξ k q s a u := by
  rw [h.level] at hit
  obtain ⟨x, hx, e⟩ := find h.ann hit
  obtain ⟨F, d⟩ := door h.ann hx e
  let u t := F (a t).2
  have r t (ht : t ∈ delta) : High p ((a t).2 - (a 0).2) := (ha.2.2.1 t ht).snd
  have m t (ht : t ∈ delta) : (a t).2 ∈ disc (3 * ξ) (a 0).2 :=
    (r t ht).mono (by zprice [h.rates])
  have g t (ht : t ∈ delta) : High (p - α) (u t - u 0) :=
    (d.high (m t ht) mem_disc_self (r t ht)).mono (by zprice [h.rates])
  have l t (ht : t ∈ delta) : z.level (a t).2 = u t 2 := by
    simpa only [h.level, d.chart (m t ht)] using Portal.level h.ann (d.band (m t ht))
  refine ⟨u, {
    arc := d.hol ha.1.snd (fun _ ht => m _ ht)
    high := fun t ht => (g t ht).mono hk
    y := fun t ht => (high_coord (g t ht) 3).mono hq
    x := ?_
    chart := fun t ht => (d.chart (m t ht)).symm
    depth := ?_ }⟩
  · intro t ht; rw [← l t ht, ← l _ High.zero]
    exact (h.clear.close ha ht).mono (by zprice [h.rates, hs])
  · intro t ht; rwa [← l t ht, h.hit_iff (r t ht), h.level]

theorem pose [ArcTheory] (ha : a ∈ z.quiet p) (hv : v ∈ delta)
    (hit : High ξ (z.level (a v).2)) :
    ∃ u d, z.Pose b p ξ α a v u d := by
  have g := (h.hit_iff (show High p ((a v).2 - (a 0).2) from (ha.2.2.1 v hv).snd)).mp hit
  obtain ⟨u, e⟩ := h.seat (q := 0) (s := 0) ha g le_rfl (by simp) (by simp)
  exact ⟨u, h.read ha e le_rfl le_rfl hv⟩

/-! ## Boarding and leaving with a flag -/

theorem board [ArcTheory] (hq : q ≤ α) (hs : s ≤ α) (ht : p + 3 * α ≤ t) :
    z.quiet t ⊆ z.boarded b p ξ α q s := by
  have pt : p ≤ t := by linarith [h.pos]
  intro a ha
  exact ⟨z.quiet_anti pt ha, fun hit =>
    (h.mono pt).seat ha hit (by linarith [h.pos]) (by linarith) (by linarith)⟩

theorem leave (ha : a ∈ z.quiet p) (hs : 0 ≤ s)
    (f : Flag z.width (p + α) q s u)
    (hit : ∃ t ∈ delta, High ξ (u t 2) ∧ b.pocketChart (u t) ∈ z.away) :
    (fun t => ((a t).1, b.pocketChart (u t))) ∈ z.boarded b p ξ α q s := by
  obtain ⟨v, hv, hit, away⟩ := hit
  have dep t (ht : t ∈ delta) : High ξ (u t 2) := by
    zprice [hit, high_coord (high_follow (high_rev (f.high v hv)) (f.high t ht)) 2,
      h.rates]
  have bd t ht := band h.ann (dep t ht)
  have bd0 := bd _ High.zero
  have c t (ht : t ∈ delta) : High p (b.pocketChart (u t) - b.pocketChart (u 0)) :=
    (chart h.ann (bd t ht) bd0 (f.high t ht)).mono (by zprice [h.rates])
  have g := hol h.ann bd0 f.arc (fun _ ht => (f.high _ ht).mono (by zprice [h.rates]))
  refine ⟨⟨ha.1.fst.pair g, h.stable _ away
      ((high_rev (c v hv)).mono (by zprice [h.rates])), ?_, ?_⟩,
    fun _ => ⟨u, f, fun _ _ => rfl, dep⟩⟩
  · intro t ht
    rw [Prod.mk_sub_mk, high_prod_iff]
    exact ⟨(ha.2.2.1 t ht).fst, c t ht⟩
  · intro _ t ht; dsimp only
    rw [h.level_eq (dep t ht), h.level_eq (dep _ High.zero)]
    exact (f.x t ht).mono (by linarith [h.pos])

theorem test [ArcTheory] (hq : q ≤ α) (hs : s ≤ α) (sp : 0 ≤ s) :
    Test (z.boarded b p ξ α q s) where
  arc _ ha := ha.1.1
  fat a ha := by
    obtain ⟨d, hd⟩ := h.clear.test.fat _ ha.1
    obtain ⟨w, pw⟩ := exists_exact h.width.ne'
    have w0 : 0 ≤ w := by zprice [pw, h.price]
    let r := p + 4 * α + w
    have rp : p ≤ r := by unfold r; linarith [h.pos]
    refine ⟨max d r, fun i hi => ?_⟩
    let g t := a t + i
    have hg : g ∈ z.quiet p := hd _ (hi.mono (le_max_left ..))
    have m t : High r ((g t).2 - (a t).2) := by
      simpa only [g, Prod.snd_add, add_sub_cancel_left] using (hi.mono (le_max_right ..)).snd
    refine ⟨hg, fun hit => ?_⟩
    obtain ⟨u, e⟩ := ha.2 ((h.hit_iff ((m 0).mono rp)).mp hit)
    obtain ⟨F, D⟩ := door h.ann (e.depth _ High.zero) (e.chart _ High.zero).symm
    have sub : 3 * ξ ≤ p := by zprice [h.rates]
    have x t (ht : t ∈ delta) : (a t).2 ∈ disc (3 * ξ) (a 0).2 :=
      (ha.1.2.2.1 t ht).snd.mono sub
    have y t (ht : t ∈ delta) : (g t).2 ∈ disc (3 * ξ) (a 0).2 :=
      high_follow (x t ht) ((m t).mono (sub.trans rp))
    let U t := F (g t).2
    have c t (ht : t ∈ delta) : High (p + 2 * α + w) (U t - u t) := by
      rw [← D.inv ((e.high t ht).mono (by linarith [h.pos])), ← e.chart t ht]
      exact (D.high (y t ht) (x t ht) (m t)).mono (by unfold r; zprice [h.rates])
    refine ⟨U, {
      arc := D.hol hg.1.snd (fun _ ht => y _ ht)
      high := ?_
      y := ?_
      x := ?_
      chart := fun t ht => (D.chart (y t ht)).symm
      depth := fun t ht => by zprice [high_coord (c t ht) 2, e.depth t ht, h.rates, w0] }⟩
    · have l : p + α ≤ p + 2 * α + w := by linarith [h.pos]
      intro t ht
      exact high_follow (high_rev ((c _ High.zero).mono l))
        (high_follow (e.high t ht) ((c t ht).mono l))
    · have l : p + α + q ≤ p + 2 * α + w := by linarith
      intro t ht
      exact high_follow (high_rev ((high_coord (c _ High.zero) 3).mono l))
        (high_follow (e.y t ht) ((high_coord (c t ht) 3).mono l))
    · have l : 0 ≤ p + α + s := by zprice [h.rates, sp]
      have j t (ht : t ∈ delta) : Close z.width (p + α + s) (u t 2) (U t 2) :=
        Close.of_high (high_coord (c t ht) 2) (Close.low h.width pw.low _) (by linarith)
      intro t ht
      exact ((j _ High.zero).symm h.width l).trans
        ((e.x t ht).trans (j t ht) h.width l) h.width l

variable {r : K → Ruling} {step H : ℝ}

/-- Induction for a booster, not necessarily using seats. -/
theorem via (hstep : 1000 * α ≤ step)
    (one : ∀ p, z.Plumb b p ξ α → ∃ Q, Test Q ∧ z.quiet (p + step) ⊆ Q ∧
      Q ⊆ z.quiet p ∧ Works H r Q) : Boost (z.series p step) H r := by
  have g : 0 ≤ step := by linarith [h.pos]
  intro i
  dsimp only [series]
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
  exact one _ (h.mono (le_add_of_nonneg_right (by positivity)))

theorem works (hs : 0 ≤ s) (loc : z.localized r H ξ)
    (run : ∀ x d, z.Basis b ξ α x d → (∃ v, warm r H v (b.pocketChart x)) →
      ∀ u, Flag z.width (p + α) q s u → MapsTo u delta (stool x α d).rows →
      (∀ t ∈ delta, b.pocketChart (u t) ∈ z.away) →
      (∀ t ∈ delta, High ξ (u t 2)) →
      ∀ i : K → K, Transport H (fun t => r (i t)) (fun t => b.pocketChart (u t))
        {a | ∃ v, Flag z.width (p + α) q s v ∧
          (∃ t ∈ delta, High ξ (v t 2) ∧ b.pocketChart (v t) ∈ z.away) ∧
          a = fun t => b.pocketChart (v t)}) :
    Works H r (z.boarded b p ξ α q s) := by
  intro a ha m legal f lifts G
  by_cases cold : ∀ t ∈ delta, m.op (r (a t).1) (f t) (a t).2 = 0
  · exact (Arc.const 0).congr fun _ ht => (cold _ ht).symm
  push Not at cold
  obtain ⟨v, hv, nz⟩ := cold
  have w : warm r H (a v).1 (a v).2 := ⟨m, legal, _, lifts v hv, nz⟩
  have hit := loc _ _ (h.clear.stays ha.1 hv) w
  obtain ⟨u, e⟩ := ha.2 ((h.hit_iff (y := (a v).2) (ha.1.2.2.1 v hv).snd).mp hit)
  obtain ⟨d, i⟩ := h.read ha.1 e (by linarith [h.pos]) hs hv
  refine (run _ _ i.basis ⟨(a v).1, by rwa [← e.chart v hv]⟩
    u e.toFlag i.rows
    (fun t ht => by rw [← e.chart t ht]; exact h.clear.stays ha.1 ht)
    e.depth (fun t => (a t).1) m legal f lifts ?_).congr ?_
  · rintro _ ⟨_, g, hit, rfl⟩
    exact G _ (h.leave ha.1 hs g hit)
  · intro t ht; dsimp only; rw [← e.chart t ht]

variable [ArcTheory] [Echo.FlowTheory]

theorem boost_short (hst : 1000 * α ≤ step) (hq : q ≤ α) (loc : z.localized r H ξ)
    (g : z.short b ξ α H q r) : Boost (z.series p step) H r := by
  refine h.via hst fun p h => ⟨_, h.test hq h.pos.le le_rfl,
    h.board hq h.pos.le (by linarith [h.pos]), fun _ ha => ha.1, h.works le_rfl loc ?_⟩
  intro x d basis w u flag m away dep i M legal f lifts G
  obtain ⟨ζ, B, ℓ, D, leg, check, k, z0, zℓ, qℓ, D0, pD, pos, go⟩ := g x d basis w M legal
  have rates : Echo.Rates (stool x α d) ζ ℓ :=
    ⟨z0, zℓ, by dsimp [stool]; linarith [basis.nonneg], by dsimp [stool]; linarith⟩
  refine (k.boost i rates D0 pD h.width ?_ qℓ pos (flag_zero.mp flag) m lifts ?_ : _)
  · zprice [zℓ, qℓ, hq, h.rates]
  · rintro v hv ⟨t, ht, e⟩
    exact G _ ⟨v, flag_zero.mpr hv, ⟨t, ht, go _ (m ht) (away _ ht) _ e⟩, rfl⟩

theorem boost_long (hst : 1000 * α ≤ step) (loc : z.localized r H ξ)
    (g : z.long b ξ α H r) : Boost (z.series p step) H r := by
  refine h.via hst fun p h => ⟨_, h.test le_rfl le_rfl h.pos.le,
    h.board le_rfl le_rfl (by linarith [h.pos]), fun _ ha => ha.1, h.works h.pos.le loc ?_⟩
  intro x d basis w u flag m away dep i M legal f lifts G
  obtain ⟨ζ, B, leg, check, ⟨P, k⟩, hz, go⟩ := g x d basis w M legal
  refine ((Echo.FlowTheory.mobile k.toSpec).arc i flag.arc m lifts ?_ : _)
  rintro c ⟨v, hv, e⟩
  let U t := P.child (u t) c
  have n : P.Near _ ζ B c := Echo.Ping.near (m hv) e
  have x t (ht : t ∈ delta) : U t 2 = u t 2 := k.x (m ht) n
  have y t (ht : t ∈ delta) : U t 3 = u t 3 + c := k.y (m ht) n
  refine (G _ ⟨U, ?_, ⟨v, hv, by rw [x _ hv]; exact dep v hv,
    go _ (m hv) (away _ hv) _ (k.legal (m hv) e)⟩, rfl⟩ : _)
  have pw : Price 0 (z.width + |u 0 2|) := by
    zprice [h.price, dep _ High.zero, h.ann.width]
  refine ⟨(k.child_hol n (flag.arc.pair (.const c))
    (fun _ ht => ⟨m ht, mem_disc_self⟩) : _), ?_, ?_, ?_⟩
  · intro t ht
    have dx : High (p + α + α) (u t 2 - u 0 2) := by
      have c := flag.x t ht
      unfold Close at c
      zprice [c, pw, Close.pos h.width (u 0 2)]
    have l : High (p + α) ((U t - u t) - (U 0 - u 0)) :=
      (k.variation (m High.zero) (m ht) n dx (flag.y t ht)).mono (by linarith)
    rw [sub_sub_sub_comm] at l
    zprice [l, flag.high t ht]
  · intro t ht
    rw [y _ ht, y _ High.zero, add_sub_add_right_eq_sub]
    exact flag.y t ht
  · intro t ht; rw [x _ ht, x _ High.zero]
    exact flag.x t ht

end Plumb
end Hush

namespace Cheap

/-! ## Following a cheap rule

Here we have some rate to spare, but mustn't consume any of
it on a run of the same ruling (there's no useful bound on the
length of the run). We'll test what happens for **every** shift to
a visible point of the same ruling. The test then perpetuates
itself because shifts just add.
-/

open ChirpPair

abbrev Tag := Unit → K
abbrev X := Tag × K4
abbrev Y := Tag × Coord K
abbrev Rule := Tag → Ruling

def promote (x : Pin) : X := (fun _ => x.1, x.2)

def ride (g : K) (u : Y) : Y := (u.1, u.2.1, u.2.2 + g)

variable (r : Rule)

abbrev C (v) := (r v).chart
abbrev W (v) := (r v).warp
abbrev R (v : K) := r (fun _ => v)
abbrev unbend : Y → Y := Warp.unbendAt (W r)
abbrev bend : Y → Y := Warp.bendAt (W r)
abbrev pad (x : X) := (C r x.1).pad x.2
abbrev share (j : Branch) (x : X) := (C r x.1).share j x.2
abbrev back (j) := Chart.land (C r) j
abbrev fore := Chart.embark (C r)
abbrev point (u) := fore r (unbend r u)
abbrev bulb (u : Y) := (C r u.1).light u.2
abbrev lamp (u) := bulb r (unbend r u)
abbrev clock (u : Y) := (W r u.1).g u.2

def Sees (u : Y) (x : X) : Prop := Visible (lamp r u) ∧ point r u = x

def Follow (g : K) (x y : X) : Prop :=
  ∃ u, Sees r u x ∧ Sees r (ride g u) y

variable {r} {w η fee α p H : ℝ}

structure Fair (r : Rule) (w η fee α : ℝ) : Prop where
  rates : 0 ≤ w ∧ w ≤ α ∧ 0 ≤ η ∧ η ≤ α ∧ 0 ≤ fee
  c : Chart.Quality w η (C r)
  k : Warp.Quality w fee (C r) (W r)

theorem promote_high {x y} (d : High p (y - x)) :
    High p (promote y - promote x) := by
  rw [promote, promote, Prod.mk_sub_mk, high_prod_iff]
  exact ⟨high_pi_iff.mpr fun _ => d.fst, d.snd⟩

theorem promote_arc {a : K → Pin} (ha : Arc a) : Arc (fun t => promote (a t)) := by
  exact (arc_pi_iff.mpr (fun _ => ha.fst)).pair ha.snd

theorem ride_high {u v} (d : High p (v - u)) (g) : High p (ride g v - ride g u) := by
  have e : ride g v - ride g u = v - u :=
    Prod.ext rfl (Prod.ext rfl (by simp [ride]))
  rwa [e]

theorem ride_arc {a : K → Y} (ha : Arc a) (g) : Arc (fun t => ride g (a t)) :=
  ha.fst.pair (ha.snd.fst.pair (ha.snd.snd.add (.const _)))

variable [ChartTheory] {g : K} {x y : X} {u : Y}

theorem visible_high {s t : K} (h : Visible s) (d : High 0 (t - s)) : Visible t := by
  obtain ⟨c, hc, l⟩ := visible_iff.mp h
  have c' : 0 < c / 2 := by positivity
  refine visible_iff.mpr ⟨c / 2, c', ?_⟩
  have a := d.abs_lt (ExactPrice.real c'.ne').low
  have b : 0 < K.real (c / 2) := by simpa using K.real_strictMono c'
  rw [abs_of_pos b] at a
  rw [map_div₀, map_ofNat] at a ⊢
  linarith [(abs_lt.mp a).1]

namespace Fair

variable (h : Fair r w η fee α)
include h

theorem pad_sees (e : Sees r u x) : Visible (Cheap.pad r x) := by
  obtain ⟨v, rfl⟩ := e
  have l : Cheap.pad r (point r u) = lamp r u :=
    (h.c.legal _).pad_at v.pos
  rwa [l]

theorem sees_deck (f : Follow r g x y) (e : Sees r u x) : Sees r (ride g u) y := by
  obtain ⟨v, ⟨vl, rfl⟩, sl, rfl⟩ := f
  obtain ⟨ul, vp⟩ := e
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  have ij : i = j := congrArg Prod.fst vp
  subst j
  let A := (W r i).unbend a
  let B := (W r i).unbend b
  have same : (C r i).Same A B := ⟨ul.pos, vl.pos, congrArg Prod.snd vp⟩
  have c := h.c.legal i
  have k := h.k.legal i
  have s : a.2 = b.2 :=
    (k.slope_aff a.1 a.2).symm.trans ((k.deck_slope same).trans (k.slope_aff _ _))
  let t := (W r i).aff (b.1, b.2 + g)
  have l : Visible ((C r i).light (A.1, t)) := by rw [c.deck_light same]; exact sl
  have d : (C r i).Same (a.1, t) (b.1, t) := ⟨l.pos, sl.pos, c.deck_pos same l.pos⟩
  have m : a.2 + g = (W r i).slope (a.1, t) := by
    rw [s, k.deck_slope d]; exact (k.slope_aff _ _).symm
  have eq : (W r i).unbend (a.1, a.2 + g) = (a.1, t) := by
    rw [m]; exact k.unbend_bend (a.1, t)
  constructor
  · change Visible ((C r i).light ((W r i).unbend (a.1, a.2 + g)))
    rw [eq]; exact l
  · refine Prod.ext rfl ?_
    change (C r i).pos ((W r i).unbend (a.1, a.2 + g)) = _
    rw [eq]; exact d.pos

theorem unique {y'} (f : Follow r g x y) (k : Follow r g x y') : y = y' := by
  obtain ⟨_, e, s⟩ := f
  exact s.2.symm.trans (h.sees_deck k e).2

theorem trans {z j} (f : Follow r g x y) (k : Follow r j y z) : Follow r (g + j) x z := by
  obtain ⟨v, e, s⟩ := f
  exact ⟨v, e, by simpa only [ride, add_assoc] using h.sees_deck k s⟩

theorem cv : Chart.Vision w η (C r) :=
  h.c.chartVision h.rates.1 h.rates.2.2.1

theorem kv : Warp.Vision w fee (C r) (W r) :=
  h.k.warpVision h.rates.1 h.rates.2.2.2.2

theorem share_some (d : Visible (pad r x)) : ∃ j, Visible (share r j x) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => (C r x.1).share j x.2) Finset.univ_nonempty
  refine ⟨j, visible_iff.mpr ⟨1 / 16, by norm_num, ?_⟩⟩
  have a : (1 : K) ≤ ∑ _ : Branch, (C r x.1).share j x.2 := by
    rw [← (h.c.legal _).sum_share d.pos]
    exact Finset.sum_le_sum hj
  rw [map_div₀, map_one, map_ofNat, div_le_iff₀' (by norm_num)]
  simpa [share] using a

variable [ArcTheory]

omit h in
theorem marked {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {m n : A} {f : A → K} (hf : Hol f (disc w m)) (s : ∀ x, f x ∈ spanZ)
    (d : n ∈ disc w m) (v : Visible (f m)) : Visible (f n) :=
  visible_high v ((hf.high_sub_disc (fun _ _ => span_price (s _)) d mem_disc_self d).mono
    (by linarith))

theorem enter (px : Visible (pad r x)) (hp : α ≤ p) :
    let S := disc (p + 2 * α) x
    ∃ f, Hol f S ∧ MapsTo f S (disc p (f x)) ∧ ∀ y ∈ S, Sees r (f y) y := by
  intro S
  obtain ⟨j, sx⟩ := h.share_some px
  have sub : S ⊆ disc w x := disc_anti (by zprice [hp, h.rates])
  have m : MapsTo (back r j) S (disc (p + w) (back r j x)) :=
    fun _ hy => h.cv.maps_land (by zprice [hp, h.rates]) px sx
      (disc_anti (by zprice [h.rates]) hy)
  refine ⟨bend r ∘ back r j,
    (h.kv.bend.hol _).comp (((h.cv.land j).hol x).mono sub)
      (m.mono_right (disc_anti (by zprice [hp, h.rates]))),
    (h.kv.maps_bend (by zprice [hp, h.rates]) _).comp m, ?_⟩
  intro y hy
  have py := marked (h.c.pad.hol x) (fun _ => (h.c.legal _).pad _) (sub hy) px
  have sy := marked ((h.c.share j).hol x) (fun _ => (h.c.legal _).share _ _) (sub hy) sx
  have eq : unbend r ((bend r ∘ back r j) y) = back r j y :=
    Prod.ext rfl ((h.k.legal _).unbend_bend _)
  unfold Sees lamp point
  rw [eq]
  have l : bulb r (back r j y) = pad r y := (h.c.legal _).light_back py.pos sy.pos
  rw [l]; exact ⟨py, Prod.ext rfl ((h.c.legal _).pos_back py.pos sy.pos)⟩

theorem leave (vu : Visible (lamp r u)) (hp : α ≤ p) :
    let S := disc (p + 2 * α) u
    Hol (point r) S ∧ Hol (lamp r) S ∧
    MapsTo (point r) S (disc p (point r u)) ∧ ∀ v ∈ S, Visible (lamp r v) := by
  intro S
  have f := (h.kv.unbend.hol u).mono
    (show S ⊆ disc w u from disc_anti (by zprice [hp, h.rates]))
  have m : MapsTo (unbend r) S (disc (p + η) (unbend r u)) :=
    fun _ hd => h.kv.maps_unbend (by zprice [hp, h.rates]) _
      (disc_anti (by zprice [h.rates]) hd)
  have m' := m.mono_right (disc_anti (show w ≤ p + η by zprice [hp, h.rates]))
  exact ⟨(h.cv.embark.hol _).comp f m', (h.c.light.hol _).comp f m',
    (h.cv.maps_embark (by zprice [hp, h.rates]) vu).comp m,
    fun _ hv => marked (f := bulb r) (h.c.light.hol _) (fun _ => (h.c.legal _).light _) (m' hv) vu⟩

theorem hop {x'} (xy : Follow r g x y) (hp : α ≤ p) (dx : x' ∈ disc (p + 4 * α) x) :
    ∃ y' ∈ disc p y, Follow r g x' y' := by
  have px : Visible (pad r x) := by
    obtain ⟨_, e, _⟩ := xy
    exact h.pad_sees e
  obtain ⟨f, _, m, s⟩ := h.enter px (show α ≤ p + 2 * α by zprice [hp, h.rates])
  rw [show p + 2 * α + 2 * α = p + 4 * α by ring] at m s
  obtain ⟨l, rfl⟩ := h.sees_deck xy (s _ mem_disc_self)
  obtain ⟨_, _, mp, v⟩ := h.leave l hp
  have d := ride_high (m dx) g
  exact ⟨_, mp d, f x', s _ dx, v _ d, rfl⟩

end Fair

/-! ## Booster -/

def test (z : Hush) (r : Rule) (p α : ℝ) : Roger :=
  {a | a ∈ z.quiet p ∧
    ∀ t ∈ delta, ∀ g y y', Follow r g (promote (a 0)) y →
      Follow r g (promote (a t)) y' → High (p + 2 * α) (y' - y)}

namespace Fair
variable {z : Hush} {a : K → Pin}
variable (h : Fair r w η fee α)
include h

theorem inherit_probe (ha : a ∈ test z r p α)
    (c : z.Clear p) (he : z.edge ≤ α)
    (coarse : z.coarse α (R r))
    {a' : K → K4} (ha' : Arc a')
    (m : ∀ t ∈ delta, Follow r g (promote (a t)) (promote ((a t).1, a' t))) :
    (fun t => ((a t).1, a' t)) ∈ test z r p α := by
  have d t (ht : t ∈ delta) : High (p + 2 * α) (a' t - a' 0) :=
    (ha.2 t ht g _ _ (m 0 High.zero) (m t ht)).snd
  obtain ⟨_, _, s⟩ := m 0 High.zero
  obtain ⟨away, low⟩ := coarse (a 0).1 (a' 0) (h.pad_sees s : _)
  refine ⟨⟨ha.1.1.fst.pair ha', away, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [Prod.mk_sub_mk, high_prod_iff]
    exact ⟨(ha.1.2.2.1 t ht).fst, (d t ht).mono (by zprice [h.rates])⟩
  · intro n t ht
    exact Close.of_high (c.high (d t ht)) (low n) (by linarith)
  · intro t ht _ _ _ f k
    exact ha.2 t ht _ _ _ (h.trans (m 0 High.zero) f) (h.trans (m t ht) k)

variable [ArcTheory]

theorem fat (c : z.Clear p) : Test (test z r p α) where
  arc _ ha := ha.1.1
  fat a ha := by
    obtain ⟨t, d⟩ := c.test.fat _ ha.1
    refine ⟨max t (p + 2 * α + 4 * α), fun i hi => ⟨d _ (hi.mono (le_max_left ..)), ?_⟩⟩
    have m v : High (p + 2 * α + 4 * α) (promote (a v) - promote (a v + i)) := by
      apply promote_high
      rw [sub_add_eq_sub_sub, sub_self, zero_sub]
      exact hi.neg.mono (le_max_right ..)
    have le : α ≤ p + 2 * α := by zprice [c.nonneg, h.rates]
    intro v hv g _ _ f k
    obtain ⟨_, d₁, f'⟩ := h.hop f le (m 0)
    obtain ⟨_, d₂, k'⟩ := h.hop k le (m v)
    exact high_follow d₁ (high_follow (ha.2 v hv g _ _ f' k') (high_rev d₂))

theorem subset {q : ℝ} (hp : 0 ≤ p) (le : p + 6 * α ≤ q) :
    z.quiet q ⊆ test z r p α := by
  intro a ha
  refine ⟨z.quiet_anti (by zprice [le, h.rates]) ha, ?_⟩
  intro t ht g _ _ f k
  obtain ⟨_, d, m⟩ := h.hop f (show α ≤ p + 2 * α by zprice [hp, h.rates])
    ((promote_high (ha.2.2.1 t ht)).mono (by linarith))
  exact h.unique m k ▸ d

/-! ## Tracing a cheap rule -/

theorem start (ha : a ∈ test z r p α) (hp : 5 * α ≤ p)
    {v} (hv : v ∈ delta) (px : Visible (pad r (promote (a v)))) :
    ∃ j : K → Coord K, let u t := ((promote (a t)).1, j t)
      Arc u ∧ (∀ t ∈ delta, Sees r (u t) (promote (a t))) ∧
      ∀ t ∈ delta, ∀ s ∈ delta, High (α + 2 * α) (u t - u s) := by
  obtain ⟨f, k, m, c⟩ := h.enter px (show α ≤ α + 2 * α by zprice [h.rates])
  have sub t (ht : t ∈ delta) : promote (a t) ∈ disc (α + 2 * α + 2 * α) (promote (a v)) :=
    (promote_high (high_follow (high_rev (ha.1.2.2.1 _ hv))
      (ha.1.2.2.1 _ ht))).mono (by linarith)
  refine ⟨fun t => (f (promote (a t))).2, ?_⟩
  intro u
  have eq t (ht : t ∈ delta) : u t = f (promote (a t)) :=
    Prod.ext (congrArg Prod.fst (c _ (sub _ ht)).2).symm rfl
  refine ⟨(k (promote_arc ha.1.1) (fun _ ht => sub _ ht)).congr (fun _ ht => (eq _ ht).symm),
    fun t ht => by rw [eq _ ht]; exact c _ (sub _ ht), ?_⟩
  intro t ht s hs; rw [eq _ ht, eq _ hs]
  exact high_follow (high_rev (m (sub _ hs))) (m (sub _ ht))

omit [ArcTheory] [ChartTheory] in
theorem guard (s : Side) : UniformZ w (fun y : Y => (W r y.1).limit s y.2) := by
  cases s
  · exact h.k.plus
  · exact h.k.minus

omit [ChartTheory] in
theorem gap {T : K → Y} (a : Arc T)
    (d : MapsTo T delta (disc (α + 2 * α) (T 0)))
    (le : H ≤ α) {e : K} (pg : Price 0 g) :
    let f t := (clock r (ride (e * g) (T t)) - clock r (T t)) / e
    Arc f ∧ ∀ t ∈ delta, High H (f t - f 0) := by
  intro f
  let F y := (clock r (ride (e * g) y) - clock r y) / e
  have m : MapsTo T delta (disc w (T 0)) :=
    d.mono_right (disc_anti (by zprice [h.rates]))
  have hol : Hol F (disc w (T 0)) := by
    intro b hb mb
    have k (y) : Hol (clock r) (disc w y) := h.k.g.hol _
    have s := k _ (ride_arc hb (e * g)) (fun _ ht => ride_high (mb ht) _)
    simp only [F, div_eq_mul_inv]
    exact (s.sub (k _ hb mb)).mul (.const _)
  have b (u : Y) : Price 0 (F u) := by
    have p : Price 0 ((clock r (ride (e * g) u) - clock r u) / (e * g)) := by
      simpa only [add_sub_cancel_left] using!
        h.k.sec_g u.1 u.2.1 (u.2.2 + e * g) u.2.2
    by_cases z : g = 0
    · have eq : ride (e * g) u = u := by simp [ride, z]
      simp only [F, eq, sub_self, zero_div]; exact Price.zero
    unfold F; zprice [p, z, pg]
  exact ⟨(hol a m : _), fun _ ht =>
    ((hol.high_sub_disc (fun _ _ => b _) (m ht) mem_disc_self (d ht)).mono
      (by zprice [le, h.rates]) : _)⟩

theorem trace (ha : a ∈ test z r p α) (hp : 5 * α ≤ p)
    (le : H ≤ α) (c : z.Clear p) (he : z.edge ≤ α)
    (coarse : z.coarse α (R r)) :
    Trace H (fun t => R r (a t).1) (fun t => (a t).2)
      {y | (fun t => ((a t).1, y t)) ∈ test z r p α} := by
  rintro ⟨v, hv, l⟩
  obtain ⟨j, k⟩ := h.start ha hp hv l
  let u t := ((promote (a t)).1, j t)
  obtain ⟨au, s, d⟩ := k
  have dm : MapsTo u delta (disc (α + 2 * α) (u v)) :=
    fun _ ht => d _ ht v hv
  have al := (h.leave (s _ hv).1 le_rfl).2.1 au dm
  refine ⟨j, ⟨fun t ht => (s t ht).1,
    fun t ht => congrArg Prod.snd (s t ht).2, al⟩, ?_⟩
  intro side e _ k _
  refine ⟨1, fun _ => 0, by norm_num, .const _, fun _ _ => High.zero, ?_⟩
  rintro g pg ⟨t, ht, ll, -⟩
  have cost : Price 0 (g + 0) := by zprice +sign [pg]
  let G := e * (g + 0)
  let y t := ride G (u t)
  obtain ⟨pt, lt, _, vis⟩ := h.leave (show Visible (lamp r (y t)) from ll) le_rfl
  have ay : Arc y := ride_arc au G
  have m : MapsTo y delta (disc (α + 2 * α) (y t)) :=
    fun _ hv => ride_high (d _ hv _ ht) _
  have l := lt ay m
  have p := pt ay m
  have a := (h.guard side).hol _ ay (m.mono_right (disc_anti (by zprice [h.rates])))
  have child := h.inherit_probe ha c he coarse p.snd (g := G)
    (fun v hv => ⟨u v, s v hv, vis _ (m hv), rfl⟩)
  have gp := h.gap au (fun _ ht => d _ ht _ High.zero) le (e := e) cost
  exact ⟨l, a, ⟨_, child, fun _ _ => rfl⟩, gp.1, gp.2⟩

theorem boost [MotionTheory] (hz : 0 ≤ H) (le : H ≤ α)
    {b ξ step} (c : z.Plumb b p ξ α) (st : 1000 * α ≤ step)
    (coarse : z.coarse α (R r)) :
    Boost (z.series p step) H (R r) := by
  refine c.via st fun p c => ⟨_, h.fat c.clear, h.subset c.clear.nonneg
    (by zprice [st, h.rates]), fun _ ha => ha.1, ?_⟩
  intro a ha
  exact MotionTheory.transport (h.trace ha (by zprice [c.rates]) le c.clear
    (by zprice [c.rates]) coarse) hz (fun _ _ => MotionTheory.usable h.c h.k _)

end Fair
end Cheap

end

public section

section

open ZoomCalc D.Geo DSL

theorem slideTheory [ArcTheory] [ElemTheory] [AxK.Theory] : SlideTheory where
  contract_arc := contract_arc
  chamber := Chamber.OK.test
  extend := fun h _ => h.extension
  hush := Hush.Clear.test
  quiet := fun h _ => Hush.extension h

theorem quietTheory [ArcTheory] [ChartTheory] [Echo.FlowTheory] [MotionTheory] :
    QuietTheory where
  pose := fun h _ ha _ => h.pose ha
  boostLong := fun h st => h.boost_long st
  boostShort := fun h st _ => h.boost_short st
  boostCheap := fun c st hz le w w' η η' fee a b =>
    Cheap.Fair.boost ⟨⟨w, w', η, η', fee⟩, a, b⟩ hz le c st

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Zones.slideTheory
  SmoothBranching.ADS.Ext.Room.Zones.quietTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
