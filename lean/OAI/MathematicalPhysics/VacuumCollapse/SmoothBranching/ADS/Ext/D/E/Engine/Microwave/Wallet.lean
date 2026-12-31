module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Reserve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinString
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Mosaic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Collecting the optical payout (F D7)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Place Aurora Latch

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
  {d : Date b.page}

namespace Reserve
variable (r : Reserve a d) (F : AXJet b.page)
  (c : a.Cell) (p : Pixel b.page) (v : K) (u : KV 4)

abbrev Opens (x) := ∀ i, r.strike c p F x i ≠ 0

def wave (x : Chit b.page K) (ξ : K) (i : Part) :=
  KC.phase (a.note c (ray d p i) (lid d p i x) ξ u) *
    r.strike c p F x i (mark a c (ray d p i) ξ u v) 0

def fire (x) (ξ : K) := ∏ i, r.wave F c p v u x ξ i

def flash (k : Tones) (ξ : K) :=
  KC.phase (a.bar c (node d p).job (k.1*b.mz) ξ u) *
    ∏ i, r.light c p F k i (mark a c (ray d p i) ξ u v)

def glow (k : Tones) := ∫ᶻ ξ, r.flash F c p v u k ξ ∂unitZ

abbrev tray := r.stencil.tray Tag
abbrev charge (a : Atlas b) (t : Setts) := Stencil.charge a.charge t
abbrev field (t) := Display.field a c d p (r.beta c) (charge a t)
abbrev shade (t) := Display.shade a c d p (r.beta c) (charge a t)
abbrev rate := Display.response a c d p r.stencil (r.beta c)

def purse := ∏ i, r.base i

end Reserve
open Reserve

structure Wallet (r : Reserve a d) where
  pane : Pane a
  view : a.View
  phase (c p) : a.purpose c = .star d → ∀ t k ξ u,
    (∑ i, a.note c (ray d p i) (lid d p i (pack d t k)) ξ u) =
      a.bar c (node d p).job (k.1*b.mz) ξ u
  cash : r.purse ≠ 0
  e : Age
  valid : e.Valid b
  le : e.j ≤ d.val
  F : AXJet b.page
  ready : F.Ready a d e.t
  q : ℝ
  price : Price q F
  v : K
  u : KV 4
  shut : F v u ≠ 0 → b.Shutter u
  z : Slot b.page
  /-- Twice the positive-head contribution at this measurement. -/
  due : a.Cell → Pixel b.page → Chit b.page K → KC
  lift (p) : LiftsOn (fun x : a.Cell × Chit b.page K => due x.1 p x.2) {x | CartInt x.2}
  awake {c p x} : CartInt x → due c p x ≠ 0 →
    (node d p).Dated x ∧ sign d x = 1 ∧ r.Opens F c p x
  pole {c p t k} : t ∈ r.tray.set → CartInt k → r.Opens F c p (pack d t k) →
    (due c p (pack d t k) ≠ 0 → b.Shutter u ∧ a.Close c u) ∧
    (b.Shutter u → a.Close c u → ∃ pool : K → K → KC,
      due c p (pack d t k) = (Ark.grid b.yr).jet _ pool z ∧
      ∀ s l : K, Price (Ark.step b.yr) s → Price (Ark.step b.yr) l →
        Price (q + 0.5*b.i 10)
          (pool s l - (r.field c p t s l / r.purse) •
            integralZ unitZ (r.fire F c p v (a.pull c u) (pack d t k))))

namespace Wallet

variable {r : Reserve a d} (w : Wallet r)
  (c : a.Cell) (p : Pixel b.page)

def pay := ∑ p, ∫ᶻ c, integralZ gridZ (w.due c p) ∂tabZ _

lemma gentle : Gentle b (Widths.day b w.e.t) :=
  ⟨(w.valid.width_x w.pane.pos).1,(w.valid.width_x w.pane.pos).2,
    (w.valid.width_time w.pane.pos).2⟩

lemma early : w.e.t < endDay d :=
  w.valid.hi.trans_lt (add_lt_add_of_le_of_lt (Nat.cast_le.mpr w.le) (by norm_num))

lemma purpose {x} (h : r.Opens w.F c p x) : a.purpose c = .star d := by
  have n := h dims.mark
  rw [strike_lamp] at n
  exact (r.enabled n).purpose

omit [Request] [Design] [Forecast] in
lemma phase_sum {I : Type} (f : I → K) (s : Finset I) :
    KC.phase (∑ i ∈ s, f i) = ∏ i ∈ s, KC.phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,KC.phase_add,ih,Finset.prod_insert hi]

section Glow
variable [BlinkLaw] [MosaicLaw]

variable (ok : a.purpose c = .star d)
include ok

lemma trim {k} (ik : CartInt k) (ne : r.light c p w.F k dims.mark ≠ 0) :
    (∀ i, r.scale c i k = r.base i) ∧ Price (-b.i 2) k := by
  obtain ⟨-,x,y⟩ := r.marker c p w.ready.toValid w.pane w.gentle ok ik ne
  have e := x.high (neg_lt_neg <| dayT_strict w.pane.pos w.early)
  have f := y.high (neg_lt_neg <| dayX_strict w.pane.pos w.early)
  obtain ⟨v,u,near,h⟩ := r.mark_near c p w.pane k ne
  have g : Price b.d (a.y c - u 3) := by simpa using (w.pane.mosaic.window near).2.neg
  refine ⟨fun i => ?_,tones_price w.pane e.price f.price⟩
  rw [scale,r.apron_one ((w.ready.ap h).perturb w.pane.pos g),skirt,
    patch_one e, patch_one f,mul_one,mul_one,mul_one]

def ξlight (k ξ) (i) :=
  r.light c p w.F k i (mark a c (ray d p i) ξ (a.pull c w.u) w.v)

abbrev beam (k) := r.flash w.F c p w.v (a.pull c w.u) k

abbrev print (k) := r.glow w.F c p w.v (a.pull c w.u) k

omit ok [BlinkLaw] [MosaicLaw] in
lemma beam_mark {k ξ} (ne : w.beam c p k ξ ≠ 0) :
    r.light c p w.F k dims.mark ≠ 0 := by
  have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ne) dims.mark (Finset.mem_univ _)
  exact fun z => h (congrFun z _)

lemma fire_eq {t} (ht : t ∈ r.tray.set) {k} (ik : CartInt k) (ξ) :
    r.fire w.F c p w.v (a.pull c w.u) (pack d t k) ξ =
    r.purse • r.stencil.tensor t • w.beam c p k ξ := by
  simp only [fire,wave,strike_lamp,r.lamp_first _ _ _ _ _ _ ok,pair_lid,pack_pair]
  rw [Finset.prod_mul_distrib, ← phase_sum, w.phase c p ok,
    Finset.prod_smul, Finset.prod_mul_distrib, pack_button _ _ _ _ _ ht ik,mul_smul_comm]
  change _ • w.beam c p k ξ = _
  by_cases z : w.beam c p k ξ = 0
  · simp [z]
  rw [smul_smul,mul_comm r.purse]
  simp only [(w.trim c p ok ik (w.beam_mark _ _ z)).1,purse]

lemma beam_support (k) (ik : CartInt k) (ξ) (ne : w.beam c p k ξ ≠ 0) :
    Price (-b.i 2) k :=
  (w.trim c p ok ik (w.beam_mark c p ne)).2

lemma print_support (k) (ik : CartInt k) (ne : w.print c p k ≠ 0) :
    Price (-b.i 2) k := by
  by_contra hp
  exact ne ((integralZ_congr (g := fun _ => 0)
    (fun ξ _ => by_contra fun n => hp (w.beam_support c p ok k ik ξ n))).trans
      (integralZ_zero _))

lemma beam_lift (nu : a.Close c w.u) :
    Lifts (Function.uncurry (w.beam c p)) := by
  have leg (r' : Ray b.page) :
      Lifts (fun x : Tones × K => mark a c r' x.2 (a.pull c w.u) w.v) := by
    let g (x : Tones × K) := (c,r'.node.job,x.2,a.pull c w.u)
    have hg : Lifts g := .pair (.const _) (.pair (.const _) (.pair LiftsOn.id.snd (.const _)))
    have y i := (w.view.unroll.comp hg (fun _ _ => nu)).apply i
    refine .pi fun i => ?_
    fin_cases i
    · exact ((y _).sub ((LiftsOn.const _).mul (y _))).sub (.const _)
    · exact ((y _).sub ((LiftsOn.const _).mul (y _))).sub ((LiftsOn.const _).mul (y _))
    · exact hg.post w.view.time
    · exact .const _
  have lights (s : Finset Part) :
      Lifts (fun x : Tones × K => ∏ i ∈ s, w.ξlight c p x.1 x.2 i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .const _
    | insert i _ hi ih =>
      simp only [Finset.prod_insert hi]
      exact .mul (r.light_lift p w.ready.toValid w.pane (.const c)
        (fun _ _ => ok) LiftsOn.id.fst (leg _) _) ih
  have bx : Lifts (fun x : Tones × K =>
      (c,(node d p).job,x.1.1*b.mz,x.2,a.pull c w.u)) :=
    .pair (.const _) (.pair (.const _) (.pair (LiftsOn.id.fst.fst.mul (.const _))
      (.pair LiftsOn.id.snd (.const _))))
  exact .mul ((w.view.bar.comp bx (fun _ _ => nu)).phase) (lights _)

end Glow

variable [IntegrationTheory]

omit [Request] [Design] [Forecast] in
lemma grid_support
    {α A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {s : Set α} {f : α → A → KC} (q : ℝ)
    (h : ∀ x ∈ s, ∀ y, CartInt y → f x y ≠ 0 → Price q y) :
    SupportFamilyZ f s gridZ.set := by
  let g : A := Cart.coord.symm (fun _ => mon (q-1))
  refine ⟨_,(gridBoxZ (-g) g).compact_set,
    fun y hy => (mem_gridBoxZ_set.mp hy).1,fun x hx y iy ne =>
    mem_gridBoxZ_set.mpr ⟨iy,?_⟩⟩
  have k i := abs_le.mp (((Cart.price_iff.mp (h x hx y iy ne) i).high (sub_one_lt q)).abs_lt_mon.le)
  simp only [Cart.LE,g,map_neg,LinearEquiv.apply_symm_apply]
  exact ⟨fun i => (k i).1,fun i => (k i).2⟩

variable [GenericTheory]

omit [Request] [Design] [Forecast] in
lemma price_unit {f : K → KC} {q : ℝ} (hl : LiftsOn f unitZ.set)
    (hp : ∀ ξ ∈ unitZ.set, Price q (f ξ)) : Price q (integralZ unitZ f) :=
  zero_add q ▸ price_integralZ_finite (by rw [unitZ_mass]; exact .one) hl hp

section Print
variable [BlinkLaw] [MosaicLaw]
variable (ok : a.purpose c = .star d)
variable (nu : a.Close c w.u)
include ok nu

lemma print_lift : Lifts (w.print c p) :=
  ((w.beam_lift c p ok nu).mono (Set.subset_univ _)).integralZ_finite

lemma print_price (k) : Price (w.q - loss b) (w.print c p k) := by
  refine price_unit (((LiftsOn.const k).pair LiftsOn.id).post (w.beam_lift c p ok nu)) ?_
  intro ξ _
  refine ((Price.phase _).mul (Price.prod (P := share b w.q) fun i _ =>
    r.light_price c p w.ready.toValid w.pane w.gentle w.price i k ok _)).mono ?_
  simp [share]

def text := r.order c p w.F w.v (a.pull c w.u)

lemma print_read :
    Price ((-(3*b.i 9)+w.q) + 0.1*b.d)
      (integralZ gridZ (w.print c p) - w.text c p) := by
  have l : LiftsOn (Function.uncurry (Function.swap (w.beam c p)))
      (unitZ.set ×ˢ gridZ.set) :=
    (LiftsOn.id.snd.pair LiftsOn.id.fst).post (w.beam_lift c p ok nu)
  have s : SupportFamilyZ (Function.swap (w.beam c p)) unitZ.set gridZ.set :=
    grid_support _ (fun _ _ k ik => w.beam_support c p ok k ik _)
  have swap : integralZ gridZ (w.print c p) =
      ∫ᶻ ξ, (integralZ gridZ (Function.swap (w.beam c p) ξ)) ∂unitZ :=
    (integralZ_swap l (s.uncurry_of_compact unitZ.compact_set)).symm
  let f ξ := stamp a c (ask d p) ξ (a.pull c w.u)
  have fl : LiftsOn f unitZ.set :=
    ((LiftsOn.const c).pair ((LiftsOn.const _).pair (LiftsOn.id.pair
      (.const _)))).post w.pane.blink.stamp_lift
  have uf : integralZ unitZ f = 1 :=
    w.pane.blink.stamp_unit (Reserve.visit _ _ w.pane ok) nu
  rw [swap, ← one_smul K (w.text c p), ← uf, ← integralZ_smul_const, ← integralZ_sub]
  refine price_unit ((l.integralZ s).sub (fl.smul (.const _))) fun ξ hx =>
    (r.delivery c p w.ready.toValid w.pane w.gentle ok).delivered
      (r.order_price c p w.F w.pane.mosaic ok w.price) hx w.v nu

end Print

end Wallet

namespace Reserve
variable (r : Reserve a d)

lemma exact_charge (pan : Pane a) {t} (ht : t ∈ r.tray.set) : ExactPrice 0 (charge a t) where
  price := .add .one (.sum fun i _ =>
    ((r.stencil.point (r.stencil.tray_set.mp ht i)).mul
      (pan.venue.hush.pow _)).mono (by simp))
  low := ExactPrice.one.low.of_abs_le (by
    rw [abs_one]
    exact (r.stencil.charge_ge (Display.heavy r.stencil) ht).trans (le_abs_self _))

lemma tensor {t} (ht : t ∈ r.tray.set) : Price 0 (r.stencil.tensor t) := by
  simpa only [Stencil.tensor, Finset.sum_const_zero] using
    Price.prod (s := Finset.univ) fun i _ => r.stencil.wt_price (r.stencil.tray_set.mp ht i).1

lemma mass [IntegrationTheory] : Price 0 r.tray.mass := by
  let := Fintype.ofFinite (Cart.Index (Tag → K))
  have n : 0 ≤ r.tray.mass := gridBoxZ_mass_nonneg ..
  exact ((r.stencil.cheap.pow _).of_abs_le
    ((abs_of_nonneg n).le.trans (r.stencil.mass_bound.trans (le_abs_self _)))).mono (by simp)

lemma shade_lift (pan : Pane a) (c p z) :
    LiftsOn (fun t => r.shade c p t z) r.tray.set := by
  have l : LiftsOn (charge a) r.tray.set :=
    (LiftsOn.const 1).add (.sum fun i _ => (LiftsOn.id.apply i).mul (.const _))
  exact (LiftsOn.const _).div (l.pow _) fun _ ht =>
    pow_ne_zero _ (r.exact_charge pan ht).low.ne_zero

end Reserve

namespace Wallet

variable {r : Reserve a d} (w : Wallet r)
  (c : a.Cell) (p : Pixel b.page)

abbrev coin (t k) := w.due c p (pack d t k)
abbrev pocket (t) := integralZ gridZ (w.coin c p t)
abbrev gross := integralZ gridZ (w.due c p)

structure Claim (x : Chit b.page K) : Prop where
  pack : pack d (foil d x) (pair d x) = x
  tray : foil d x ∈ r.tray.set
  tones : Price (-b.i 2) (pair d x)
  price : Price (-b.i 2) x
  near : a.Close c w.u
  shut : b.Shutter w.u
  ok : a.purpose c = .star d

lemma claim (x) (ix : CartInt x) (ne : w.due c p x ≠ 0) : w.Claim c x := by
  obtain ⟨dst,hs,h⟩ := w.awake ix ne
  have e i := r.enabled (show r.lamp c p w.F i (lid d p i x) ≠ 0 by
    rw [←strike_lamp]; exact h i)
  obtain ⟨px,t⟩ := coherent _ _ _ dst hs fun i => (e i).permit
  have pt : Price (-b.i 2) (pair d x) := by
    rw [← pair_lid d p dims.mark x]
    have b := digit_price w.pane (e dims.mark)
    exact ⟨b _,b _⟩
  have ik : CartInt (pair d x) :=
    cartInt_prod.mpr ⟨cartInt_pi.mp ix _,cartInt_pi.mp ix _⟩
  have g := w.pole (p := p) (c := c) t ik
  rw [px] at g
  obtain ⟨sh,nu⟩ := (g h).1 ne
  refine ⟨px,t,pt,?_,nu,sh,(e dims.mark).purpose⟩
  have n : -b.i 2 ≤ 0 := by eprice [w.pane.pos]
  rw [← px]
  intro j
  unfold pack
  split
  · cases j.2
    · exact Price.one.mono n
    · exact pt.1
    · exact .zero
    · exact .zero
    · exact pt.2
    · exact (r.stencil.point (r.stencil.tray_set.mp t _)).mono n
  · exact .zero

lemma gross_ne (ne : w.gross c p ≠ 0) :
    a.Close c w.u ∧ b.Shutter w.u ∧ a.purpose c = .star d := by
  obtain ⟨x,ix,h⟩ : ∃ x, CartInt x ∧ w.due c p x ≠ 0 := by
    by_contra! e
    exact ne ((integralZ_congr (μ := gridZ) (g := fun _ => 0) (fun x ix => e x ix)).trans (integralZ_zero _))
  have s := w.claim c p _ ix h
  exact ⟨s.near,s.shut,s.ok⟩

lemma lift_coin :
    LiftsOn (Function.uncurry (w.coin c p)) (r.tray.set ×ˢ gridZ.set) :=
  (w.lift p).comp ((LiftsOn.const c).pair (LiftsOn.id.post (pack_lift _)))
    fun _ hi => pack_int _ _ _ (mem_gridBoxZ_set.mp hi.1).1 hi.2

lemma coin_support {t} (ht : t ∈ r.tray.set) (k) (ik : CartInt k)
    (ne : w.coin c p t k ≠ 0) : Price (-b.i 2) k := by
  have h := w.claim c p _ (pack_int _ _ _ (mem_gridBoxZ_set.mp ht).1 ik) ne
  simpa only [pack_pair] using h.tones

variable [IntegrationTheory] [GenericTheory]

lemma lift_gross : Lifts (fun c => w.gross c p) :=
  ((w.lift p).mono (fun _ h => h.2)).integralZ
    (grid_support _ (fun c _ x ix ne => (w.claim c p x ix ne).price))

lemma lift_pocket : LiftsOn (w.pocket c p) r.tray.set :=
  (w.lift_coin c p).integralZ (grid_support _ (fun _ ht => w.coin_support c p ht))

lemma unpack : w.gross c p = integralZ r.tray (w.pocket c p) :=
  Latch.unpack r.stencil d
    (integrableZ_gridZ.mpr
      ⟨(w.lift p).comp ((LiftsOn.const c).pair LiftsOn.id) (fun _ ix => ix),
        _,fun x ix ne => (w.claim c p x ix ne).price⟩)
    (fun x ix ne => ⟨(w.claim c p x ix ne).pack,(w.claim c p x ix ne).tray⟩)

omit [IntegrationTheory] [GenericTheory] in
lemma pool {t} (ht : t ∈ r.tray.set) (k) (ik : CartInt k)
    (sh : b.Shutter w.u) (nu : a.Close c w.u) :
    ∃ pool : K → K → KC,
      w.coin c p t k = (Ark.grid b.yr).jet _ pool w.z ∧
      ∀ s l : K, Price (Ark.step b.yr) s → Price (Ark.step b.yr) l →
        Price (w.q + 0.5*b.i 10)
          (pool s l - (r.field c p t s l / r.purse) •
            integralZ unitZ (r.fire w.F c p w.v (a.pull c w.u) (pack d t k))) := by
  by_cases h : r.Opens w.F c p (pack d t k)
  · exact (w.pole ht ik h).2 sh nu
  have it := pack_int d t k (mem_gridBoxZ_set.mp ht).1 ik
  have e : w.coin c p t k = 0 := by_contra fun ne => h (w.awake it ne).2.2
  unfold Opens at h
  push Not at h
  obtain ⟨i,h⟩ := h
  have g : r.fire w.F c p w.v (a.pull c w.u) (pack d t k) = fun _ => 0 := by
    refine funext fun ξ => Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [wave,h]
  refine ⟨fun _ _ => 0, ?_,fun s l _ _ => ?_⟩
  · simp [e,Ark.Grid.jet, Ark.Grid.double, Ark.Grid.sample]
  · rw [g,integralZ_zero,smul_zero,sub_zero]
    exact .zero

variable [Ark.RootTheorem] [MosaicLaw] [BlinkLaw]
omit [Request] [Design] [Forecast] [IntegrationTheory] [GenericTheory]
    [Ark.RootTheorem] [MosaicLaw] [BlinkLaw] in
lemma chain {x y z : KC} {p q s : ℝ} (h : Price p (x-y)) (g : Price q (y-z))
    (hp : s ≤ p) (hq : s ≤ q) : Price s (x-z) :=
  sub_add_sub_cancel x y z ▸ (h.mono hp).add (g.mono hq)

section
variable (ok : a.purpose c = .star d) (sh : b.Shutter w.u) (nu : a.Close c w.u)
include ok sh nu

def twine (t) := r.shade c p t w.z * r.stencil.tensor t

lemma single {t} (ht : t ∈ r.tray.set) (k) (ik : CartInt k) :
    Price (w.q + 0.4*b.i 10)
      (w.coin c p t k - w.twine c p t • w.print c p k) := by
  have fg :
      integralZ unitZ (r.fire w.F c p w.v (a.pull c w.u) (pack d t k)) =
        r.purse • r.stencil.tensor t • w.print c p k := by
    rw [funext (w.fire_eq c p ok ht ik), integralZ_smul, integralZ_smul]; rfl
  obtain ⟨pool,e,h⟩ := w.pool c p ht k ik sh nu
  simp only [fg,smul_smul (_ / r.purse) r.purse,div_mul_cancel₀ _ w.cash] at h
  have u := (Ark.grid_valid b.yr).law
  have f := u.price_jet (f := fun s l => pool s l -
    r.field c p t s l • r.stencil.tensor t • w.print c p k) (fun i j => h _ _ (u.price_node i) (u.price_node j)) _ w.z
  rw [Ark.Grid.jet_sub,Pi.sub_apply,←e] at f
  have g := (r.ready ok).sample p r.rates u (Ark.step_pos _)
    (show _ < b.yr.page.v 241.01 by eprice []) (r.beta_exact c) (r.exact_charge w.pane ht)
    ((r.tensor ht).smul (w.print_price c p ok nu k)) w.z
  rw [twine,mul_smul]

  refine chain f g ?_ ?_
  · eprice [w.pane.pos]
  · dsimp only [Ark.grid, loss]
    have h₁ : 2*b.i 10 ≤ b.page.v 241.01 * Ark.step b.yr := by eprice [w.pane.pos]
    have h₂ : G.Spice.optic b.page * Ark.step b.yr ≤ 0.5*b.i 10 := by eprice [w.pane.pos]
    have h₃ : 5*b.i 9+4*b.pulse ≤ b.i 10 := by eprice [w.pane.pos]
    have h₄ : 0 ≤ b.i 10 := by eprice [w.pane.pos]
    linarith only [h₁,h₂,h₃,h₄]

lemma counted {t} (ht : t ∈ r.tray.set) :
    Price (w.q + 0.3*b.i 10) (w.pocket c p t - w.twine c p t • w.text c p) := by
  have lc : LiftsOn (w.coin c p t) gridZ.set :=
    (w.lift_coin c p).comp ((LiftsOn.const t).pair LiftsOn.id) (fun _ ik => ⟨ht,ik⟩)
  have support k (ik : CartInt k) (ne : w.coin c p t k - w.twine c p t • w.print c p k ≠ 0) :
      Price (-b.i 2) k := by
    by_cases e : w.coin c p t k = 0
    · exact w.print_support c p ok k ik (fun h => ne (by rw [h,e,smul_zero,sub_zero]))
    exact w.coin_support c p ht k ik e
  have v := price_gridZ (lc.sub ((LiftsOn.const (w.twine c p t)).smul
      ((w.print_lift c p ok nu).mono (Set.subset_univ _))))
    (w.single c p ok sh nu ht) support
  rw [integralZ_sub,integralZ_smul,min_eq_left (by eprice [w.pane.pos])] at v
  have tw : Price (-(b.i 9+b.i 9)+0) (w.twine c p t) :=
    ((r.ready ok).shade_price p r.rates (r.beta_exact c) (r.exact_charge w.pane ht) _).mul
      (r.tensor ht)
  have l := tw.smul (w.print_read c p ok nu)
  rw [smul_sub] at l
  refine chain v l ?_ ?_
  · rw [show Nat.card (Cart.Index Tones) = 2 from
      show Nat.card (Unit ⊕ Unit) = 2 by simp]
    eprice [w.pane.pos]
  · have h : 5*b.i 9 + 0.3*b.i 10 ≤ 0.1*b.d := by eprice [w.pane.pos]
    linarith only [h]

lemma collected :
    Price (w.q + 0.3*b.i 10) (w.gross c p - r.rate c p w.z • w.text c p) := by
  have l : LiftsOn (w.twine c p) r.tray.set :=
    (r.shade_lift w.pane _ _ _).mul r.stencil.tensor_lift
  have e : integralZ r.tray (w.twine c p) = r.rate c p w.z :=
    Display.collect ..
  have v := price_integralZ_finite r.mass
    ((w.lift_pocket c p).sub (l.smul (.const (w.text c p)))) (fun _ => w.counted c p ok sh nu)
  rwa [integralZ_sub,integralZ_smul_const,e,zero_add,← w.unpack] at v

end

def display := if a.purpose c = .star d then tile a c (a.pull c w.u) else 0
def center := ∑ p, w.gross c p

omit [IntegrationTheory] [GenericTheory] [Ark.RootTheorem] [BlinkLaw] in
lemma display_lift : Lifts w.display :=
  (w.pane.venue.read.purpose.eq (.const _)).if_then_else
    ((LiftsOn.id.pair (.const w.u)).post w.pane.mosaic.liftPull) (.const _)

section
omit [Ark.RootTheorem] [BlinkLaw]

omit [GenericTheory] [IntegrationTheory] [MosaicLaw] in
lemma text_pull : w.text c p =
    tile a c (a.pull c w.u) • ∑ z, r.mask c p z • w.F w.v w.u z := by
  suffices e : w.F w.v (a.pull c w.u) = w.F w.v w.u by rw [text,order,e]
  unfold Atlas.pull
  dsimp only
  generalize (_ + 1/2 : K) = x
  rw [mul_left_comm (K.floor _)]
  apply w.ready.period
  unfold T.Glide.Turn
  by_cases h : 2*K.pi = 0
  · rw [h,div_zero]; exact .zero
  · rw [mul_div_cancel_right₀ _ h]
    exact .floor _

omit [GenericTheory] [MosaicLaw] in
lemma shine (ok : a.purpose c = .star d) :
    ∑ p, r.rate c p w.z • w.text c p = w.display c • w.F w.v w.u w.z := by
  have e i j : ∑ p, r.rate c p i * r.mask c p j = if i = j then 1 else 0 :=
    (r.ready ok).display r.rates _ (r.beta_exact c) i j
  simp only [display,ite_eq_left ok,w.text_pull,smul_comm _ (tile a c (a.pull c w.u)),
    ← Finset.smul_sum]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul,e,ite_smul]

omit [GenericTheory] [IntegrationTheory] in
lemma active (ne : w.center c - w.display c • w.F w.v w.u w.z ≠ 0) :
    a.Close c w.u ∧ b.Shutter w.u ∧ a.purpose c = .star d := by
  by_cases e : ∃ p, w.gross c p ≠ 0
  · obtain ⟨p,h⟩ := e
    exact w.gross_ne c p h
  push Not at e
  simp only [center,e,Finset.sum_const_zero,display] at ne
  split at ne
  · exact ⟨w.pane.mosaic.window (w.pane.mosaic.focus (fun eq => ne (by simp [eq]))),
      w.shut (fun eq => ne (by simp [eq])),‹_›⟩
  · exact (ne (by simp)).elim

end

lemma center_price :
    Price (w.q + 0.3*b.i 10) (w.center c - w.display c • w.F w.v w.u w.z) := by
  by_cases e : w.center c - w.display c • w.F w.v w.u w.z = 0
  · rw [e]; exact .zero
  obtain ⟨nu,sh,ok⟩ := w.active c e
  rw [← w.shine c ok,center,←Finset.sum_sub_distrib]
  exact Price.sum fun p _ => w.collected c p ok sh nu

theorem pay_price : Price (w.q + b.i 8) (w.pay - w.F w.v w.u w.z) := by
  have lc : Lifts w.center := .sum fun p _ => w.lift_gross p
  have v := w.pane.mosaic.near
    (lc.sub (w.display_lift.smul (.const _))) (fun c => w.center_price c) w.u
    (fun c ne => (w.active c ne).1)
  have c : integralZ (tabZ _) w.center = w.pay := integralZ_sum ..
  have e : integralZ (tabZ _) w.display • w.F w.v w.u w.z = w.F w.v w.u w.z := by
    by_cases z : w.F w.v w.u = 0
    · simp [z]
    obtain ⟨h,g⟩ := w.ready.band z
    have u : integralZ (tabZ _) w.display = 1 := w.pane.mosaic.cover h g
    rw [u,one_smul]
  rw [integralZ_sub,c,integralZ_smul_const,e] at v
  have s : b.i 8 + b.postage ≤ 0.3*b.i 10 := by eprice [w.pane.pos]
  exact v.mono (by linarith only [s])

end Wallet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
