module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.WireLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.DioramaSpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraShift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Changing tags, and socket factors

For scans of launches and the EH response. We collect:

* the elementary algebra for socket factors;
* stability of various branch conditions through a wage shear
  (fuse or probe), including the resonance condition;
* polynomial approximation of pixel entries through a shear,
  and some similar estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {m : Menu}

open G.Head Anchor
open scoped ComplexConjugate ArrayFast

set_option linter.unusedSectionVars false -- common setting for estimates on the backdrop

/-! ## Sockets -/

namespace Backdrop
variable (a : Backdrop j)

/-- Scalar socket factor. -/
def sip (c : j.a.Cell) (l : Ticket b.page) : KC :=
  juice j (a.lens.α c) (echoG l)

variable {g g' : G.Head.Score b.page K}

theorem keys {g : G.Head.Score m K} (hg : CartInt g) : g.Keys := by
  rintro ⟨h, (⟨⟩ | ⟨p, i⟩ | ⟨p, i⟩)⟩
  · exact hg ⟨h, .inr ()⟩
  · exact hg ⟨h, .inl (.inl ⟨p, i, ()⟩)⟩
  · exact hg ⟨h, .inl (.inr ⟨p, i, ()⟩)⟩

theorem juice_neg (α g) : juice j α (-g) = conj (juice j α g) := by
  have neg (x) : IntK (-x) ↔ IntK x := ⟨fun h => neg_neg x ▸ h.neg, IntK.neg⟩
  simp only [juice, Score.pegs_neg, Score.play_neg, Score.anchor_neg, Score.mask_neg, neg,
    rayFreq, Roll.listen_neg]
  split_ifs <;> simp

theorem sip_mirror [Wire] (φ : Rotate.Map) (c l) :
    a.sip c (mirror φ l) = φ.scalar (a.sip c l) := by
  simp only [sip, mirror, Rotate.Map.scalar_apply]
  cases φ.star
  · rfl
  · rw [Bool.cond_true, echoG_neg, juice_neg]
    rfl

theorem juice_hard (α) (t : g.Thread g') (n : g.pegs ≠ ∅) :
    juice j α g = juice j α g' := by
  rw [juice, juice, ← t.pegs, ite_eq_right n, ite_eq_right n, rayFreq, rayFreq,
      Roll.listen_congr _ t ((not_congr Score.soft_iff).mpr n)]

theorem juice_glaze (j : Jar b) (α) (g : G.Head.Score b.page K) :
    ∃ i z, (i = none ∨ (g.pegs = ∅ ∧ i = some g.anchor)) ∧
      ∀ g', CartInt g' → Same g g' → juice j α g' = (mden i g')⁻¹ * z := by
  by_cases n : g.pegs = ∅
  · refine ⟨_, (KC.I * ((α * j.g.listenMask g.anchor 0 : K) : KC))⁻¹,
      .inr ⟨n, rfl⟩, fun g' i t => ?_⟩
    have n' : g'.pegs = ∅ := (Score.Thread.pegs t.thread).symm.trans n
    rw [t.anchor n, juice, ite_eq_left n', ite_eq_left ⟨t.play, (keys i).mask _⟩, rayFreq,
        Roll.listen_soft _ (Score.soft_iff.mpr n')]
    change _ = ((g'.mask _ : KC))⁻¹ * _
    simp only [KC.ofK_mul, mul_inv_rev]
    ring
  · refine ⟨_, juice j α g, .inl rfl, fun g' _ t => ?_⟩
    rw [juice_hard _ (j:=j) t.thread n]
    change _ = 1⁻¹ * _
    simp

namespace Good
variable [Size] [Socket] {a} (h : a.Good)
include h

open Ultra

theorem lift_juice : LiftsOn (fun z : j.a.Cell × G.Head.Score b.page K =>
    juice j (a.lens.α z.1) z.2) {z | CartInt z.2} := by
  obtain ⟨r, hr⟩ := h.copy
  let U := {z : j.a.Cell × G.Head.Score b.page K | CartInt z.2}
  have speed : LiftsOn (fun z => j.g.listen z.2 0) U :=
    ⟨fun z => r.listen (Score.snapKeys z.2) 0, fun _ i _ rd =>
     hr.listen (Score.Keys.snap (keys i) rd.2) (Set.mem_univ _) Reads.zero⟩
  have soft : LiftsOn (fun z => z.2.pegs = ∅) U :=
    ⟨fun z => (Score.snapKeys z.2).pegs = ∅, fun _ i _ rd =>
     (Score.Keys.snap (keys i) rd.2).pegs.mono fun e => by dsimp only; rw [e]⟩
  have play : LiftsOn (fun z => z.2.play = true) U :=
    ⟨fun z => (Score.snapKeys z.2).play = true, fun _ i _ rd =>
     (Score.Keys.snap (keys i) rd.2).play.mono fun e => by dsimp only; rw [e]⟩
  have w : LiftsOn (fun z => KC.I * rayFreq j (a.lens.α z.1) z.2) U :=
    (LiftsOn.const _).mul (((LiftsOn.id.fst.post h.optics.west).mul speed).ofK)
  have d := soft.if_then_else (play.if_then_else w (.const 1)) ((LiftsOn.const 1).add w)
  refine (d.inv ?_).congr ?_
  · intro z _
    split
    · rename_i ez
      split
      · rename_i tz
        apply mul_ne_zero KC.I_ne_zero
        simp only [rayFreq, Roll.listen_soft _ (Score.soft_iff.mpr ez)]
        refine (map_ne_zero (algebraMap K KC)).mpr ?_
        rw [mul_left_comm]
        exact mul_ne_zero (Score.mem_masks.mp <|
          Score.anchor_mask (Score.soft_iff.mpr ez) tz) (h.optics.soft _ _)
      · exact one_ne_zero
    · intro eq
      have e := congrArg KC.re eq
      simp [KC.mul_re] at e
  · intro z hz
    simp only [juice, (keys hz).mask, and_true]
    split_ifs <;> simp

end Good

section
variable [Wire]

theorem copy_int {e : Code m K} (i : CartInt e) : CartInt (Slate.copy (receipt e)) := by
  apply Wire.law.int_copy
  rw [receipt]
  split
  · refine (Wire.law.int_slate _).mpr fun r t => ?_
    rw [Ray.put_apply]
    split
    · rw [Ray.cap_at]
      split
      · exact (Wire.law.int_phrase i) ⟨t, ()⟩
      · exact .zero
    · exact .zero
  · exact (cartInt_prod.mp i).1

theorem lift_receipt : LiftsOn receipt {e : Code m K | CartInt e} :=
  Wire.law.lifts_single.if_then_else (WireLift.put Wire.law.lifts_point Wire.law.lifts_phrase)
    LiftsOn.id.fst

theorem lift_copy : LiftsOn (fun l => Slate.copy (receipt l.1)) {l : Ticket m | CartInt l} :=
  (lift_receipt.comp LiftsOn.id.fst (fun _ i => (cartInt_prod.mp i).1)).linear _

theorem lift_onRail : LiftsOn OnRail {l : Ticket m | CartInt l} :=
  (Wire.law.lifts_single.comp LiftsOn.id.fst (fun _ i => (cartInt_prod.mp i).1)).and
    (LiftsOn.id.snd.eq_cartInt lift_copy (fun _ i => (cartInt_prod.mp i).2)
      (fun _ i => copy_int (cartInt_prod.mp i).1))

variable [Size] [Socket] {A R : Type} [Reps A R] {U : Set A}
  {l : A → Ticket b.page} {c : A → j.a.Cell}

theorem Good.lift_sip {a : Backdrop j} (h : a.Good) (hc : LiftsOn c U) (hl : LiftsOn l U)
    (i : ∀ x ∈ U, CartInt (l x)) :
    LiftsOn (fun x => a.sip (c x) (l x)) U := by
  have e : LiftsOn (fun x => echoG (l x)) U := hl.snd.sub (lift_copy.comp hl fun x => i x)
  have hh := h.lift_juice.comp (hc.pair e) fun x hx =>
    (cartInt_prod.mp (i x hx)).2.sub (copy_int (cartInt_prod.mp (i x hx)).1)
  refine hh.congr ?_
  intro x _
  simp only [sip]

end
end Backdrop

/-! ## Wage tag shear -/

/-- Handle either probes or fuses. -/
inductive Wand (m : Menu)
| probe (q : Shear m)
| fuse (f : Fuse m)

namespace Wand
variable (w : Wand b.page)

def wash (j : Jar b) : Wash :=
  match w with
  | .probe q => .rate (j.toll q.hue q.tag)
  | .fuse f => .car f.rail

def Zone (s : Show j) (d : SeatPoint) : Prop :=
  match w with
  | .probe _ => s.Open d.2.2
  | .fuse f => f.Ready s

def turn (w : Wand m) (t : K) : Ticket m → Ticket m :=
  match w with
  | .probe q => q.slide t
  | .fuse f => f.shift t

def dye (s : Show j) (d : SeatPoint) : K → Ticket b.page → KC :=
  match w with
  | .probe q => (s.probe q d).dye
  | .fuse f => (f.scan s d).dye

def scan (s : Show j) (d : SeatPoint) : Scan b.page where
  wash := w.wash j
  turn := w.turn
  path _ := d
  dye := w.dye s d

theorem dye_rule (s : Show j) (t l) : ∃ z, ∀ d,
    w.dye s d t l = z * s.dye d (w.turn t l) := by
  cases w with
  | probe q => exact ⟨_, fun _ => rfl⟩
  | fuse _ => exact ⟨1, fun _ => (one_mul _).symm⟩

section
variable (w : Wand m)

def date : Date m := match w with | .probe _ => 0 | .fuse f => f.date
def src : Dot := match w with | .probe _ => .knot | .fuse _ => .head
def bump := match w with | .probe q => q.bump | .fuse f => f.bump

theorem fst (t l) :
    (w.turn t l).1 = Code.shift w.date w.src (w.bump t) l.1 := by
  cases w <;> rfl

variable [Wire]

theorem wiring : Wiring.Shift w.date w.src := by
  cases w with
  | probe _ => exact Shear.knotShift
  | fuse f => exact f.wiring

theorem add (t u l) : w.turn (t+u) l = w.turn t (w.turn u l) := by
  cases w with
  | probe q => exact q.slide_add ..
  | fuse f => exact f.shift_add ..

theorem sub (t u l) : w.turn (t-u) (w.turn u l) = w.turn t l := by
  rw [← add, sub_add_cancel]

theorem single (t l) : (w.turn t l).1.Single ↔ l.1.Single := by rw [fst, w.wiring.single]
theorem point (t l) : (w.turn t l).1.point = l.1.point := by rw [fst, w.wiring.point]

end

variable [Wire]

theorem int {d : SeatPoint} {s : Show j} (hw : w.Zone s d)
    {t} (ht : t ∈ (w.wash j).set) {l} (hi : CartInt l) : CartInt (w.turn t l) := by
  cases w with
  | probe q => exact q.int_slide ht.1 hi
  | fuse f => exact f.int_shift ((show f.Ready s from hw).int ht) hi

private theorem stamp_shift {d : Date b.page} {s : Dot} (z : Wiring.Shift d s)
    {e c} (u : j.Stamp e c) (g) : j.Stamp (Code.shift d s g e) c := by
  let e' := Code.shift d s g e
  let f : Slate b.page K →ₗ[K] Slate b.page K :=
    LinearMap.id + rect.comp (Slate.shift d s g - LinearMap.id)
  have lane : e'.2 = j.a.lane c e.job • e'.1 := by
    change f e.2 = _ • f e.1
    rw [u.lane, map_smul]
  have ne : e'.1 ≠ 0 := by
    intro hz
    have hz' : e' = 0 := Prod.ext hz (by rw [lane, hz, smul_zero]; rfl)
    have v := z.code_add (-g) g e
    dsimp only [e'] at hz'
    rw [neg_add_cancel, z.code_zero, hz', map_zero] at v
    exact u.ne (v ▸ rfl)
  refine ⟨ne, ?_, z.job g e ▸ lane, z.job g e ▸ u.works⟩
  rw [z.job]
  have o : (Slate.shift d s g e.1 - e.1).Owned e.job := by
    intro r nr
    apply u.owned
    intro hr
    rw [Pi.sub_apply, Slate.shift_apply, hr, map_zero, sub_zero] at nr
    exact nr rfl
  intro r nr
  rw [Code.shift_apply] at nr
  by_cases hr : e.1 r = 0
  · apply Wire.law.owned_rect o
    exact fun eq => nr (by simp only [Pi.add_apply]; rw [eq, hr, zero_add])
  · exact u.owned _ hr

theorem stamp {l c} (u : j.Stamp l.1 c) (t) : j.Stamp (w.turn t l).1 c := by
  rw [fst]
  exact stamp_shift w.wiring u _

end Wand

namespace Wand
variable (w : Wand b.page) {c : j.a.Cell} [Wire]

def change (t : K) (k : Stem j.a) :=
  match w with
  | .probe q => k.shift q t
  | .fuse f => f.stem t k

theorem ticket (c : j.a.Cell) (t l) :
    ticketStem j c (w.turn t l).1 = w.change t (ticketStem j c l.1) := by
  rw [w.fst, ticketStem, w.wiring.point, w.wiring.phrase]
  cases w <;> rfl

theorem add_ticket (t l l') : w.turn t (l+l') = w.turn t l + w.turn t l' := by
  cases w with
  | probe q => exact map_add (q.slide t) _ _
  | fuse f => exact Prod.ext (map_add (Code.shift _ _ _) _ _) rfl

theorem extra (g : G.Head.Score b.page K) (t) :
    g.Thread (w.turn t (0, g)).2 ∧ (g.pegs = ∅ → (w.turn t (0, g)).2 = g) := by
  cases w with
  | fuse _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | probe q =>
    refine ⟨fun i => congrArg _ (q.hard_slide t (0, g) i).symm, fun n => ?_⟩
    have hk : (g.hard q.hue).knot = 0 := by
      by_contra ne
      have h := Score.mem_pegs.mpr (Hard.play_iff.mpr ne)
      rw [n] at h; contradiction
    have k : q.knot g = 0 := by
      change (g.hard q.hue).knot _ _ = 0
      rw [hk]; rfl
    rw [turn, q.slide_G, k, mul_zero, map_zero, add_zero]

end Wand

theorem ticket_page (c : j.a.Cell) {e} (s : e.Single) :
    (ticketStem j c e).page = receipt e := by rw [receipt, ite_eq_left s]; rfl

theorem onRail_iff {l : Ticket m} (s : l.1.Single) :
    OnRail l ↔ echoG l = 0 := by simp only [OnRail, s, true_and, echoG, sub_eq_zero]

namespace Backdrop.Good
variable [Size] [Socket] [Wire] {a : Backdrop j} (h : a.Good)
    {s : Show j} {w : Wand b.page} {d : SeatPoint} (hs : s.Sound) (hw : w.Zone s d)
    {c : j.a.Cell} {l : Ticket b.page} {job : Job b.page} {y : Slate b.page K}
include h hs

theorem spoken (u : s.Entry d c job l.1 y) (hr : OnRail l) :
    s.Speaks d (ticketStem j c l.1) ∧ (ticketStem j c l.1).word = l :=
  ⟨(h.decoded hs u hr.1).1, Prod.ext (h.decoded hs u hr.1).2 <|
    (congrArg Slate.copy (ticket_page _ hr.1)).trans hr.2.symm⟩

include hw

theorem word {k} (u : s.Speaks d k) (t) : (w.change t k).word = w.turn t k.word := by
  cases w with
  | probe q => exact (h.fan.presence hs).slip q u hw t
  | fuse f => exact (h.fan.presence hs).shift f hw u t

theorem branches (u : s.Entry d c job l.1 y) (t) :
    (OnRail (w.turn t l) ↔ OnRail l) ∧
    (l.1.Single → a.sip c (w.turn t l) = a.sip c l) := by
  by_cases n : l.1.Single
  swap
  · simp [OnRail, w.single, n]
  have n' := (w.single t l).mpr n
  obtain ⟨sp, slot⟩ := h.decoded hs u n
  have e : (ticketStem j c l.1).word + (0, echoG l) = l := by
    rw [Stem.word, ticket_page _ n, slot, echoG, Prod.mk_add_mk, add_zero, add_sub_cancel]
  have v := w.add_ticket t (ticketStem j c l.1).word (0, echoG l)
  rw [e, ← h.word hs hw sp, ← w.ticket, Stem.word, ticket_page _ n'] at v
  have eq : echoG (w.turn t l) = (w.turn t (0, echoG l)).2 :=
    sub_eq_iff_eq_add'.mpr (congrArg Prod.snd v)
  rw [onRail_iff n', onRail_iff n, sip, sip, eq]
  obtain ⟨p, z⟩ := w.extra (echoG l) t
  by_cases he : (echoG l).pegs = ∅
  · rw [z he]; exact ⟨Iff.rfl, fun _ => rfl⟩
  have blank : (0 : G.Head.Score b.page K).pegs = ∅ := (Score.mute_iff.mp Score.play_zero).1
  exact ⟨iff_of_false
    (fun hz => he (p.pegs.trans ((congrArg Score.pegs hz).trans blank)))
    (fun hz => he ((congrArg Score.pegs hz).trans blank)),
    fun _ => (juice_hard _ p he).symm⟩

end Backdrop.Good

/-! ## Analytic estimates -/

section
variable [ArcTheory] [RailTheory]

/-- Polynomial approximation through either of the wash tests.
Use the series on a larger disc after rescaling. -/
theorem ok_of_disc {w : Wash} {f : K → KC} {y : K → K} {p : ℝ}
    (h : Hol f (disc p 0))
    (hy : w.ok fun t => ↑(y t)) (d : ∀ t ∈ w.set, High p (y t)) :
    w.ok fun t => f (y t) := by
  let g := fun t => f (t * mon p)
  let z := fun t => y t * mon (-p)
  have hg : Arc g := by
    simpa only [smul_eq_mul, zero_add] using h.line (Price.mon p)
  have hz : w.ok (fun t => ↑(z t)) := by
    simp only [z, KC.ofK_mul]
    exact hy.mul (.const _)
  have pow (i : ℕ) : w.ok (fun t => (z t : KC)^i) := by
    induction i with
    | zero => simp only [pow_zero]; exact .const _
    | succ i hi => simp only [pow_succ]; exact hi.mul hz
  have sums (n : ℕ) : w.ok (fun t => ∑ i ∈ Finset.range n, z t ^ i • coeffZ g i) := by
    refine Wash.ok.sum fun i _ => ?_
    simp only [Algebra.smul_def, map_pow]
    exact (pow i).mul (.const _)
  refine Wash.ok.lim sums fun t ht => ?_
  have dz : z t ∈ delta := by
    rw [mem_delta]
    simpa only [add_neg_cancel, z] using (d t ht).mul_price (Price.mon (-p))
  rw [show f (y t) = g (z t) by simp [g, z, mul_assoc, ← mon_add]]
  exact hg.convs_sum_range dz

namespace Backdrop.Good

variable [Size] [Socket] {a : Backdrop j} (h : a.Good)
    {s : Show j} {w : Wand b.page} {d : SeatPoint}
    (hs : s.Sound) (hw : w.Zone s d)
    {c : j.a.Cell} {l : Ticket b.page} {job : Job b.page} {y : Slate b.page K}
    {r : K} (hr : r ∈ (w.wash j).set)
include h hw

theorem wand_bound {t} (ht : t ∈ (w.wash j).set) : High (-b.i 3) t := by
  have lt : b.i 2 < b.i 3 := by eprice [b.yr.pos]
  cases w with
  | probe q => exact ht.2.mono (neg_le_neg ((h.toll q.hue q.tag).trans lt.le))
  | fuse f => exact (f.rail.bound ht).high (neg_lt_neg ((show f.Ready s from hw).wage.trans_lt lt))

include hr hs

theorem wand_pixel (u : s.Entry d c job l.1 y) (ne : l.1 ≠ 0) {q} (hq : q ∈ Glass.patch) :
    Pixelwise (fun t => a.lens.pixel c (w.turn (t-r) l).1 q) (w.wash j).ok := by
  have p := h.optics.turn hs u ne
  have hol : Pixelwise (fun t => a.lens.pixel c (w.turn t l).1 q)
      (fun g => Hol g (disc (-b.i 3) (0 : K))) := by
    cases w with
    | probe e => exact (p.probe hw e).1 hq
    | fuse f => exact p.fuse f hw hq
  refine Pixelwise.of_entry fun e pe => ?_
  have hy : (w.wash j).ok fun t => (t : KC) := by
    cases w
    · exact Slow.id
    · exact Trolley.coord
  exact ok_of_disc (y:=fun t => t-r) (hol.entry pe)
    (by simp only [KC.ofK_sub]; exact hy.sub (.const _))
    (fun _ ht => (h.wand_bound hw ht).sub (h.wand_bound hw hr))

variable [Wire]

theorem wand_frame {k} (u : s.Speaks d k) :
    ∃ p, Pixelwise p (w.wash j).ok ∧
      ∀ t, s.Speaks d (w.change (t-r) k) →
        a.vignette.view d.2.2 (w.change (t-r) k).code = p t := by
  obtain ⟨q, pq⟩ := h.active_point u.active
  refine ⟨_, h.wand_pixel hs hw hr (l:=k.word) u.entry (h.read hs u).ne pq.stalls.1, fun t v => ?_⟩
  have e : (w.change (t-r) k).c = k.c := by cases w <;> rfl
  rw [h.frame hs v (show j.Point _ _ q from by rw [e]; exact pq)]
  rw [e, ← h.word hs hw u]
  rfl

omit hr hw in
theorem scan : a.vignette.Scan s where
  pose _ _ wm wb _ _ := h.pose hs wm wb
  probe d k q u hu := by
    obtain ⟨p, hp, e⟩ := h.wand_frame hs (w:=.probe q) hu Slow.zero_mem_domain u
    exact ⟨p, hp, fun t _ => by simpa only [sub_zero, Wand.change] using e t⟩
  lit f hf := {
    fee := (h.fan.purse hs).head f hf
    view d k := by
      by_cases ex : ∃ t ∈ f.rail.set, s.Speaks d (f.stem t k)
      · obtain ⟨r, hr, u⟩ := ex
        obtain ⟨p, hp, e⟩ := h.wand_frame hs (w:=.fuse f) hf hr u
        exact ⟨p, hp, fun t _ => by
          simpa only [Wand.change, ← f.stem_add, sub_add_cancel] using e t⟩
      · exact ⟨fun _ => black, Pixelwise.of_entry fun _ _ => Trolley.const _,
          fun t ht v => (ex ⟨_, ht, v⟩).elim⟩
  }

omit h hw hr hs [ArcTheory] [RailTheory] in
private theorem slow_sub {ℓ x f} (hf : Slow ℓ f) (hx : x ∈ Slow.domain ℓ) :
    Slow ℓ (fun t => f (t-x)) := by
  obtain ⟨g, hg, e⟩ := hf
  refine ⟨fun t => g (t-x), hg.comp (Hol.id.sub (.const _)) ?_,
    fun _ ht => e ⟨ht.1.sub hx.1, ht.2.sub hx.2⟩⟩
  intro y hy
  simp only [mem_disc, sub_zero] at *
  exact hy.sub hx.2

/-- The fee ratio, computed at a speaking slot, can be swept through either scan. -/
theorem wand_fee {k d'} (hw' : w.Zone s d') (u : s.Speaks d k) (u' : s.Speaks d' k) :
    ∃ f, (w.wash j).ok f ∧ ∀ t ∈ (w.wash j).set,
      let k' := w.change (t-r) k
      s.Speaks d k' → s.Speaks d' k' → s.fee d k' * conj (s.fee d' k') = f t := by
  cases w with
  | fuse z =>
    refine ⟨fun _ => s.fee d k * conj (s.fee d' k), Wash.ok.const _, ?_⟩
    intro t _
    simp only [Wand.change]
    intro v v'
    rw [(h.fan.purse hs).head z hw u v, (h.fan.purse hs).head z hw' u' v']
  | probe q =>
    obtain ⟨z, hz, e⟩ := (h.fan.purse hs).ruler d k q u hw
    obtain ⟨z', hz', e'⟩ := (h.fan.purse hs).ruler d' k q u' hw'
    refine ⟨_, slow_sub (hz.mul hz'.«conj») hr, ?_⟩
    intro t ht
    simp only [Wand.change]
    intro v v'
    have hx : t-r ∈ Slow.domain (j.toll q.hue q.tag) := ⟨ht.1.sub hr.1, ht.2.sub hr.2⟩
    rw [e _ hx v, e' _ hx v', map_mul, mul_mul_mul_comm (KC.wave _), KC.conj_wave,
        ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_mul]

end Backdrop.Good
end

/-! ## Criteria for a hop -/

namespace Backdrop
variable (s : Show j) (r : Ret) (p : Hop b.page)

structure Active (d l) : Prop where
  nz : p.mul d l ≠ 0
  admits : s.Admits (p.back d l) l

structure Plays : Prop where
  carry ⦃d l⦄ : CartInt l → Active s p d l →
    s.Admits d l ∧ (d = p.back d l ∨ ∃ k, l = k.word ∧ Ride s r d (p.back d l) k)
  mixed : s.program.stage = .idle → Mixed s p
  pose ⦃w : Widths⦄ : w.Moderate b s.x → b.blank ≤ w.x → b.blank ≤ w.time →
    ∀ ⦃d l t⦄, s.ZoomPose (w.scope b) d → CartInt l → t ∈ delta → Active s p (d t) l →
    ∃ d' z, s.ZoomPose (w.scope b) d' ∧ Arc z ∧ ∀ t ∈ delta,
      p.back (d t) l = d' t ∧
      (s.Admits (d' t) l → p.mul (d t) l * s.dye (d t) l = z t * s.dye (d' t) l)

def Turns (w : Wand b.page) : Prop :=
  ∀ ⦃d l t⦄, w.Zone s d → CartInt l → t ∈ (w.wash j).set → Active s p d (w.turn t l) →
    ∃ d' z, w.Zone s d' ∧ (w.wash j).ok z ∧ ∀ t ∈ (w.wash j).set,
      let l' := w.turn t l
      p.back d l' = d' ∧ (s.Admits d' l' → p.mul d l' * s.dye d l' = z t * s.dye d' l')

namespace Plays
variable {s r p} [Wire] {σ : Set (Scan b.page)}

private theorem test {i} (hi : i ∈ σ)
    (turn : ∀ t ∈ i.wash.set, ∀ l, CartInt l → CartInt (i.turn t l))
    (h : ∀ ⦃l t⦄, CartInt l → t ∈ i.wash.set → Active s p (i.path t) (i.turn t l) →
      ∃ i' ∈ σ, i'.wash = i.wash ∧ i'.turn = i.turn ∧ ∃ z, i.wash.ok z ∧
        ∀ t ∈ i.wash.set, p.back (i.path t) (i.turn t l) = i'.path t ∧
          (s.Admits (i'.path t) (i.turn t l) →
            p.mul (i.path t) (i.turn t l) * i.dye t l = z t * i'.dye t l)) :
    p.Safe s.Admits i σ := by
  intro l il
  by_cases e : ∃ t ∈ i.wash.set, Active s p (i.path t) (i.turn t l)
  · obtain ⟨r, hr, u⟩ := e
    obtain ⟨i', hi', w, y, z, hz, g⟩ := h il hr u
    refine ⟨i', hi', w, z, hz, fun t ht f hf => ?_⟩
    rw [Hop.run, y, (g t ht).1, ← mul_assoc, ← mul_assoc, mul_comm (i.dye ..)]
    by_cases nf : f (i'.path t) (i.turn t l) = 0
    · simp [nf]
    rw [(g t ht).2 (hf _ _ (turn t ht _ il) nf)]
  refine ⟨i, hi, rfl, fun _ => 0, .const _, fun t ht f hf => ?_⟩
  rw [Hop.run, zero_mul]
  by_contra nz
  obtain ⟨_, nm, nf⟩ := (show _ ∧ _ ∧ _ from by simpa only [mul_ne_zero_iff] using nz)
  exact e ⟨_, ht, nm, hf _ _ (turn t ht _ il) nf⟩

theorem safe_wand {w} (h : Turns s p w)
    (mem : ∀ d, w.Zone s d → w.scan s d ∈ σ)
    {d} (hw : w.Zone s d) : p.Safe s.Admits (w.scan s d) σ := by
  refine test (mem d hw) (fun _ ht _ => w.int hw ht) ?_
  intro l t il ht u
  obtain ⟨d', z, hd', hz, e⟩ := h hw il ht u
  refine ⟨_, mem d' hd', rfl, rfl, z, hz, fun t ht => ⟨(e t ht).1, fun v => ?_⟩⟩
  obtain ⟨_, g⟩ := w.dye_rule s t l
  simp only [Wand.scan, g]
  rw [mul_left_comm, (e t ht).2 v, mul_left_comm]

variable (h : Plays s r p)
include h

theorem acts_pose {w : Widths} (hw : w.Moderate b s.x) (x : b.blank ≤ w.x)
    (t : b.blank ≤ w.time) (mem : s.motions {w.scope b} ⊆ σ)
    {i} (hi : i ∈ s.motions {w.scope b}) : p.Safe s.Admits i σ := by
  refine test (mem hi) ?_ ?_
  · obtain ⟨_, _, rfl⟩ := hi
    exact fun _ _ _ h => h
  obtain ⟨d, ⟨_, rfl, v⟩, rfl⟩ := hi
  intro l _ il ht u
  obtain ⟨d', z, hd', hz, e⟩ := h.pose hw x t v il ht u
  exact ⟨_, mem ⟨d', ⟨_, rfl, hd'⟩, rfl⟩, rfl, rfl, z, hz, e⟩

theorem role (hs : s.Sound) (t : ∀ q, Turns s p (.probe q)) : Role s r p where
  carries il n v := h.carry il ⟨n, v⟩
  mixed := h.mixed
  broad _ hw x t := h.acts_pose hw x t .rfl
  safe hi := by
    rcases hi with v|⟨k, q, d, hd, rfl⟩
    · have x : b.blank ≤ s.widths.x := le_trans (by eprice [b.yr.pos]) hs.x.1
      exact h.acts_pose (day_moderate hs) x (day_blank hs) (fun _ => Or.inl) v
    · exact safe_wand (t q) (σ:=s.canvas.scans) (fun d hd => .inr ⟨k, q, d, hd, rfl⟩)
        (d:=d) hd

theorem actor (hs : s.Sound) (t : ∀ w, Turns s p w) : Actor s r p where
  toRole := h.role hs (fun _ => t _)
  party f hf := by
    rintro _ ⟨d, rfl⟩
    exact safe_wand (t (.fuse f)) (σ:=(f.party s).scans) (fun d _ => ⟨d, rfl⟩) (d:=d) hf

end Plays

variable {s}

/-! ## Hush multipliers -/

open Weather Vignette

private theorem bell_add (c : j.a.Cell) (y z q) :
    j.a.bell c (y+z) q = j.a.bell c y q + j.a.bell c z q := by
  simp only [Atlas.bell, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have e (x y z x' y' z' : K) :
      ![x+x', 0, y+y', z+z'] = ![x, 0, y, z] + ![x', 0, y', z'] := by simp
  simp only [Pi.add_apply, Atlas.graver, Atlas.weight, add_dotProduct, e,
    mul_add, add_smul]
  rw [smul_add _ (![_ , 0, _, _]) _, add_add_add_comm]

private theorem bell_scale (c : j.a.Cell) (t : K) (y q) :
    j.a.bell c (t • y) q = t • j.a.bell c y q := by
  simp only [Atlas.bell, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have e (x y z : K) : ![t • x, 0, t • y, t • z] = t • ![x, 0, y, z] := by simp
  simp only [Pi.smul_apply, Atlas.graver, Atlas.weight, smul_dotProduct, e]
  rw [smul_add t, mul_smul_comm, smul_assoc t, smul_comm _ t]

theorem probe_tilt (c : j.a.Cell) (q) (r : Shear b.page) (l t) :
    strand j c (r.slide t l).1 q = strand j c l.1 q +
      t • (strand j c (r.slide 1 l).1 q - strand j c l.1 q) := by
  rw [r.slide_affine t]
  simp only [strand, pitch, Prod.fst_add, Prod.smul_fst, sub_eq_add_neg,
    bell_add, bell_neg, bell_scale, Prod.fst_neg, Matrix.mulVec_add,
    Matrix.mulVec_neg, Matrix.mulVec_smul]
  rw [smul_add, smul_comm _ t, smul_add, smul_neg]

theorem glaze_const (X : KV 4) (c : KC) : b.Glaze X (fun _ => c) :=
  ⟨.const _, fun _ _ _ _ _ _ => .const _⟩

namespace Good
variable [Size] [Socket] [Wire] [Pane.Factory] {a : Backdrop j} (h : a.Good) (hs : s.Sound)
  {F} (z : Hush j.a a.vignette.lightbox F)
  {e : Code b.page K}

include z
private theorem hush_arc {p} (hp : Arc p) (shut : ∀ t ∈ delta, b.Shutter (p t))
    (mp : Set.MapsTo p delta (ZoomCalc.box (frost b b.blank) (p 0)))
    (v : ∀ t ∈ delta, a.vignette.lightbox.vue (b.ann.pocketChart (p t)) e)
    (u : K → KV 3) : Arc (fun t => F (u t) (b.ann.pocketChart (p t)) e) :=
  let w _t (ht:_t ∈ delta) := z.clear _ _ (shut _ ht) (v _ ht)
  ((w _ zero_mem_delta).box 0 hp mp).congr fun _ ht => ((w _ ht).sky _).symm

include h hs

private theorem hush_plays : Plays s (.mac none) (hushHop F) where
  carry _ _ _ u := ⟨u.admits, .inl rfl⟩
  mixed _ := {
    local' := fun _ _ _ _ => rfl
    glaze := by
      intro d l il _ _ ad
      by_cases n : l.1 = 0
      · exact ⟨_, _, glaze_const _ 0, .inl rfl,
          fun _ _ _ _ _ _ _ => by simp [hushHop, n]⟩
      obtain ⟨_, _, _, t⟩ := ad.entry n
      refine ⟨_, fun y => F y.1 y.2 l.1, ⟨?_, ?_⟩, .inl rfl,
        fun _ _ _ _ _ _ _ => by simp [hushHop, n, mden]⟩
      · exact z.lifts.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.pair (.const l.1)))
          fun _ _ => (cartInt_prod.mp il).1
      · intro _ sc v p hp hb
        obtain ⟨_, _, _, e⟩ := h.warm_entry hs t sc hp hb
        obtain ⟨x, hx, bx⟩ := hb
        obtain ⟨shut, mp⟩ := h.prelude.frost.warm sc hp ⟨_, hx, h.prelude.lens.boxlet bx⟩
        exact hush_arc z hp.arc shut mp (fun _ ht => (e _ ht).2 ▸ vue a hs (e _ ht).1 n) v
  }
  pose w wm x time d l t v _ ht u := by
    refine ⟨d, fun t => (hushHop (b:=b) F).mul (d t) l, v, ?_, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
    have n : l.1 ≠ 0 := fun e => u.nz (by simp [hushHop, e])
    obtain ⟨_, _, _, en⟩ := (show s.Admits (d t) l from u.admits).entry n
    obtain ⟨_, _, p, hp, _, _, eq⟩ := id v
    have li : b.Lit (b.ann.pocketChart (p t)) := (eq t ht).2.1 ▸ en.lit
    obtain ⟨sh, mp⟩ := h.prelude.frost.chill x time hp ⟨t, ht, li⟩
    have vu _t (h' : _t ∈ delta) :=
      vue a hs ((h.prelude.awake hs).posed wm v ht h' en) n
    exact (hush_arc z hp.arc sh mp (fun _t h' => (eq _t h').2.1 ▸ vu _t h') (fun x => (d x).1)).congr
      fun _t h' => by simp [hushHop, n, (eq _t h').2.1]

private theorem hush_slow (r : Shear b.page) {d l} (o : s.Open d.2.2)
    (ad : s.Admits d l) (ne : l.1 ≠ 0) :
    ∃ f, Slow (j.toll r.hue r.tag) f ∧ ∀ t ∈ Slow.domain (j.toll r.hue r.tag),
      s.Admits d (r.slide t l) → (hushHop (b:=b) F).mul d (r.slide t l) = f t := by
  obtain ⟨c, _, _, u⟩ := ad.entry ne
  obtain ⟨q, pq⟩ := h.active_point u.toActive
  have st := h.stamp (anchor hs u ne)
  let k := strand j c (r.slide 1 l).1 q - strand j c l.1 q
  obtain ⟨x, tilt⟩ := ((h.optics.turn hs u ne).probe o r).2 pq
  have gr : a.vignette.lightbox.grad d.2.2 l.1 = strand j c l.1 q := h.raw hs u ne pq
  have le : j.toll r.hue r.tag + Weather.hush b ≤ b.i 3 :=
    (add_le_add_left (h.toll ..) _).trans (by eprice [b.yr.pos])
  obtain ⟨f, hf, cf⟩ := z.hush d.1 _ _ k x _ _ (vue a hs u ne)
    (by rw [gr]; exact tilt) le
  refine ⟨f, .of_hol hf, fun t ht v => ?_⟩
  have st' : j.Stamp (r.slide t l).1 c := (Wand.probe r).stamp (l:=l) st t
  have ne' : (r.slide t l).1 ≠ 0 := fun eq => st'.ne (eq ▸ rfl)
  obtain ⟨_, _, _, u'⟩ := v.entry ne'
  obtain ⟨rfl, _⟩ := h.forced hs u' ne' (clue pq st')
  simp only [hushHop, ite_eq_right ne']
  apply cf _ (mem_disc.mpr (by rw [sub_zero]; exact ht.2)) _ (vue a hs u' ne')
  rw [gr]
  exact (h.raw hs u' ne' pq).trans (probe_tilt c q r l t)

theorem hush : Role s (.mac none) (hushHop F) := by
  refine (h.hush_plays hs z).role hs fun r d l x o _ hx u => ?_
  change Active _ _ _ (r.slide x l) at u
  obtain ⟨f, hf, e⟩ := h.hush_slow hs z r o (show s.Admits d (r.slide x l) from u.admits)
    (fun n => u.nz (by simp [hushHop, n]))
  refine ⟨_, _, o, slow_sub hf hx, fun t ht => ⟨rfl, fun ad => ?_⟩⟩
  have v := e (t-x) ⟨ht.1.sub hx.1, ht.2.sub hx.2⟩
  rw [← r.slide_add, sub_add_cancel] at v
  exact congrArg (· * _) (v ad)

end Good
end Backdrop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
