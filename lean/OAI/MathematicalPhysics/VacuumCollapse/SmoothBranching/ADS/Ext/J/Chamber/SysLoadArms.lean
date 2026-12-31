module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadVein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadLoader
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.TapeTheory

/-!
# Tape operations at a junction

Using the width tests (ADS jbelt and dstations): inheritance,
armor tapes, and support of changes.

* `ice`: freeze and recognize the inherited fragments of tape.
* `Batch.grain`: for running at individual inks. Among other
  things, the fresh part of a product has wake widths because
  *both channels* of the operands have them; inherited terms
  have already passed a test.
* `Batch.sash_sound`: the extra tape for an angular aperture.
* `chest`: multichannel tape with ink budget for as many
  uses as needed, charging more whenever necessary.
* `Batch.exit_voucher`: after charging a suitable factor
  per degree we can even give a pass for future calculations.
* `Batch.cargo_diff`: charging the full change in
  the surrogate residual.
* Depth cutoffs, and their use in `Batch.cargo_stub`:
  residual fragments used near the rear are on tape, too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false

-- Throughout this internal implementation, work with a common set
-- of hypotheses or theories even when a lemma uses just a few.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped XPay KArith

open ZoomCalc D Hull

variable [Request] [Design] [Forecast] [Zoom]

/-- Working at a particular tier, through any count up to capacity.
The incoming pass and clearance are included, so in particular
this suffices to meet the stock hypotheses. -/
structure Batch (c : Chamber) (s : Stage) (d : Slip) (G : Rest)
    {b : Book} (v : Speed b) (r l : ℝ) : Prop extends c.Stock s d G v l where
  ingress : ∃ w j, c.Ticket s G w j
  visa : c.LoaderTicket s
  lower : 0.34 * s.w ≤ r
  upper : r ≤ 0.4 * s.w

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest} {b : Book} {v : Speed b}
variable {r l : ℝ} (A : c.Batch s d G v r l)
variable {m n : Ink b.Wave} {k k' : ℕ} {σ : K} {f g : SkyField} {u : K4}

theorem batch_of {w j} (t : c.Ticket s G w j) (p : c.LoaderTicket s)
    (hb : b.Valid s) (hv : v.Valid s l) (hr : s.Tier k r l) :
    ∃ d, c.Batch s d G v r l := by
  obtain ⟨d,h⟩ := p.setup
  have q : c.Quay s d G := ⟨h,t.currency,t.proper⟩
  exact ⟨d,stock_of q hb hv hr,⟨w,j,t⟩,p,hr.lower,hr.upper⟩

namespace Batch
include A

theorem tier (h : k ≤ s.armCap) : s.Tier k r l :=
  ⟨h,A.lower,A.upper,A.first,A.last⟩

theorem mint : c.full.Mint c.z 0 ∅ := by
  obtain ⟨_,_,t⟩ := A.ingress; exact t.full

theorem clear {β : Type} :
    c.full.air.Clear (still ∘ Prod.snd : β × Sky → Sky) := A.mint.clear mild_still

theorem one_arm : 1 ≤ s.armCap := by
  rw [← Nat.cast_le (α := ℝ)]
  xpay []

theorem cap_year : c.z.depth ≤ s.armCap := by
  rw [← Nat.cast_le (α := ℝ)]
  xpay [A.advance]

theorem cap_full : c.full.cap ≤ s.armCap := A.mint.cap.trans_le A.cap_year

theorem cap_silent : c.silent.cap ≤ s.armCap := by
  obtain ⟨_,_,t⟩ := A.ingress
  exact t.blank.cap.trans_le A.cap_year

theorem gauge_above : s.fy 20 ≤ c.gauge := by
  unfold gauge
  rw [A.future]
  xpay s.weight_pos []

end Batch

namespace Quay
open T.Glide
variable [RoomTheory] (a : c.Quay s d G)
include a

theorem trail_wake {φ : K} (hφ : 0 ≤ φ) {X} (hx : X ∈ c.Trail s φ) :
    c.Wake s (c.ann.level X) := by
  refine ⟨fun ε he => le_trans ?_ (hx.2.nonneg hφ),hx.1.mono (by xpay s.weight_pos [])⟩
  exact mul_nonpos_of_nonpos_of_nonneg
    ((K.real_strictMono (by linarith : -0.00095 - ε < 0)).le.trans (map_zero _).le)
    a.lip_pos.le

theorem depth_down (hu : u ∈ s.U) :
    c.depth s u = c.ann.x (c.downChart s u 2) := by
  have h := a.proper.regular.pitch_chart (a.proper.kit.Q_band (a.down_mem hu))
  rw [depth,Ann.level,← down_pos,h]

theorem cradle_wake {φ : K} (hφ : 0 ≤ φ) (hu : u ∈ c.Cradle s φ) :
    c.Wake s (c.ann.x (c.downChart s u 2)) := by
  rw [← a.depth_down hu.1]
  exact a.trail_wake hφ hu.2

theorem cradle_wake₀ (hu : u ∈ c.Cradle s (0.70 * s.front)) :
    c.Wake s (c.ann.x (c.downChart s u 2)) :=
  a.cradle_wake (mul_nonneg (by norm_num) (mon_pos _).le) hu

end Quay

/-! ## Inheritance

`Legacy` is exactly the tapeful fields after freezing. It is defined
to allow monotonicity unconditionally; here we get the sharper rules
in range.
-/

/-- Frozen tape. -/
def ice (c : Chamber) : Ledger :=
  Tape.pull c.ledger id (fun _ => still)

abbrev leaf (f : SkyField) : Strip Unit (Fin 3) := fun _ => f

namespace Batch
variable [HullTheory]
include A

theorem ice_sound :
    c.full.air.Sound (still ∘ Prod.snd) {t | t.size ≤ s.armCap} c.ice :=
  A.visa.voucher.sound.pull id (fun _ => lifts_still) A.clear

theorem ice_iff (hk : k ≤ s.armCap) :
    c.ice (tick k) (leaf f) ↔ c.Legacy k f := by
  constructor
  · intro h
    exact Hull.mono h (fun _ ⟨g,hg,e⟩ => ⟨k,le_rfl,g,hg,e⟩)
  · intro h
    exact Hull.mono h (fun _ ⟨_,hj,g,hg,e⟩ => ⟨g,A.visa.voucher.raise hj hk hg,e⟩)

theorem legacy (hk : k ≤ s.armCap) {f} (h : c.ledger (tick k) f) :
    c.Legacy k (becalm (f ())) :=
  (A.ice_iff hk).mp (A.visa.voucher.sound.mem_pull id (fun _ => lifts_still)
    ((tick_size k).trans_le hk) h)

theorem legacy_one : c.Legacy 0 1 :=
  (A.ice_iff (Nat.zero_le _)).mp A.ice_sound.one

theorem legacy_mul (hk : k + k' ≤ s.armCap)
    (hf : c.Legacy k f) (hg : c.Legacy k' g) :
    c.Legacy (k+k') (f*g) :=
  (A.ice_iff hk).mp (A.ice_sound.mul ((tick_size _).trans_le hk)
    ((A.ice_iff ((Nat.le_add_right ..).trans hk)).mpr hf)
    ((A.ice_iff ((Nat.le_add_left ..).trans hk)).mpr hg))

theorem legacy_bounce (hk : k ≤ s.armCap) (hf : c.Legacy k f)
    {E} (he : E ∈ c.full.air.move) : c.Legacy k (bounced E f) :=
  (A.ice_iff hk).mp (A.ice_sound.echo he ((tick_size k).trans_le hk) ((A.ice_iff hk).mpr hf))

theorem legacy_cue {g} (hg : g ∈ c.full.air.cue) :
    c.Legacy 0 (fun z => g (still z.1) z.2) :=
  (A.ice_iff (Nat.zero_le _)).mp (A.ice_sound.signal hg)

theorem legacy_met (i j) :
    c.Legacy 1 (fun z => c.lead.metric (still z.1) z.2 i j) := by
  refine A.legacy (f := fun _ z => c.lead.metric z.1 z.2 i j) A.one_arm ?_
  rw [tick_one]
  exact A.visa.voucher.met i j

theorem legacy_pro (i) :
    c.Legacy 1 (fun z => c.lead.program (still z.1) i z.2) := by
  refine A.legacy (f := fun _ z => c.lead.program z.1 i z.2) A.one_arm ?_
  rw [tick_one]
  exact A.visa.voucher.pro i

end Batch

/-- A good translation vector for all of our tapes. -/
structure Sliding (c : Chamber) (s : Stage) (t : K4) : Prop where
  high : High (s.fy 20) t
  legacy {k : ℕ} {f : SkyField} : k ≤ s.armCap → c.Legacy k f → c.Legacy k (fun z => f (z.1,z.2+t))

theorem Sliding.disc {t} (h : Sliding c s t) (x : K4) :
    x ∈ disc (s.fy 20) (x+t) :=
  mem_disc.mpr <| (show High _ ((x+t)-x) by rw [add_sub_cancel_left]; exact h.high).sub_symm

theorem Batch.slide [HullTheory] (A : c.Batch s d G v r l) :
    ∃ w, ∀ t, Price w t → Sliding c s t := by
  obtain ⟨w,p⟩ := A.ice_sound.translate
  refine ⟨max w (s.fy 21),fun t ht =>
    ⟨ht.high (lt_of_lt_of_le (by xpay s.weight_pos []) (le_max_right ..)), fun hk hf =>
      (A.ice_iff hk).mp (p ((tick_size _).trans_le hk) ((A.ice_iff hk).mpr hf) t
        (ht.mono (le_max_left ..)))⟩⟩

section

/-! ## Single-channel tape -/

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]
variable [IntegrationTheory] [HullTheory] [RindTheory]
variable {F H : Strip Bool (Fin 3)}

namespace Batch
include A

theorem rind_neg (hf : c.Rind s v l m f) : c.Rind s v l m (-f) := by
  refine A.rind fun _ _ w =>
    (A.stamp_scale (.const (-1)) (hf.stamp w)).congr fun _ _ _ => ?_
  simp only [bast,Pi.neg_apply,mul_neg,neg_one_mul]

theorem plank_mul (hk : k + k' ≤ s.armCap)
    (hf : c.Plank s v k r l m F) (hg : c.Plank s v k' r l n H) :
    c.Plank s v (k+k') r l (m+n) (F*H) := by
  by_cases e : F*H = 0
  · rw [e]; exact (A.plank_stable ..).zero
  have hc : (m+n).card ≤ k+k' := by
    rw [Multiset.card_add]
    exact Nat.add_le_add (hf.count (left_ne_zero_of_mul e)) (hg.count (right_ne_zero_of_mul e))
  refine ⟨fun t => (hf.good t).mul (hg.good t),fun _ => hc,A.legacy_mul hk hf.base hg.base,
    fun h => ?_,fun a x hx => ?_,?_⟩
  · rw [Pi.mul_apply]
    by_cases hm : m = 0
    · subst m; rw [zero_add] at h; rw [hg.blank h,mul_zero]
    · rw [hf.blank hm,zero_mul]
  · simp only [Pi.mul_apply,hf.rear a x hx,hg.rear a x hx]
  · have p := A.plank_rind A.visa hf ((Nat.le_add_right ..).trans hk)
    have q := A.plank_rind A.visa hg ((Nat.le_add_left ..).trans hk)
    have u := hc.trans (hk.trans (arm_shelves s))
    rw [sub_eq_add_neg]
    exact A.rind_add (A.rind_mul u (p true) (q true)) (A.rind_neg
      (A.rind_mul u (p false) (q false)))

variable {E : Sky → (K4 → KC) → K4 → KC}

theorem bounce_zero (he : E ∈ c.full.air.move) : bounced E 0 = 0 :=
  congrFun ((A.clear.2 E he).map_zero stable_good.zero) ()

theorem bounce_diff (he : E ∈ c.full.air.move) (hf : Lifts f) (hg : Lifts g) :
    bounced E f - bounced E g = bounced E (f-g) := by
  rw [sub_eq_iff_eq_add]
  have e : leaf (f-g) + leaf g = leaf f := funext fun _ => sub_add_cancel _ _
  have h := (A.clear.2 E he).map_add (f := leaf (f-g)) (g := leaf g)
    (fun _ => hf.sub hg) (fun _ => hg) (by rw [e]; exact fun _ => hf)
  rw [e] at h
  exact congrFun h ()

theorem plank_move (hk : k ≤ s.armCap) (he : E ∈ c.full.air.move)
    (hf : c.Plank s v k r l m F) :
    c.Plank s v k r l m (Track.echo (still ∘ Prod.snd) E F) := by
  by_cases e : F = 0
  · rw [e,(A.clear.2 E he).map_zero stable_good.zero]
    exact (A.plank_stable ..).zero
  have hc := hf.count e
  refine plank ((A.clear.2 E he).good hf.good) (fun _ => hc)
    (A.legacy_bounce hk hf.base he) (fun hn => ?_) ?_
  · change bounced E (F false) = _
    rw [hf.blank hn,A.bounce_zero he]
  · change c.Sprig _ _ _ _ _ (bounced E (F true) - bounced E (F false))
    rw [A.bounce_diff he (hf.good true) (hf.good false)]
    exact (RindTheory.bounce A.toQuay A.book A.speed (A.tier (hc.trans hk))
      ((hf.good true).sub (hf.good false)) hf.sprig he).1

theorem plank_shift {t} (ht : Sliding c s t) (hk : k ≤ s.armCap)
    (hf : c.Plank s v k r l m F) : c.Plank s v k r l m (Strip.shift t F) := by
  by_cases e : F = 0
  · rw [e]; exact (A.plank_stable ..).zero
  refine ⟨(Strip.normal_shift t).good hf.good, fun _ => hf.count e, ht.legacy hk hf.base,
    fun hn => ?_,fun a x hx => ?_,
    A.rind_shift ((hf.count e).trans hk) hf.fresh ht.high⟩
  · funext z
    rw [Strip.shift,hf.blank hn]; rfl
  · exact hf.rear _ _ (fun h => hx (A.forest_disc A.lower A.upper h (ht.disc x)))

theorem grain : c.Grain s v r l where
  cap_full := A.cap_full
  cap_silent := A.cap_silent
  stable k m := A.plank_stable k r m
  one := A.plank_old A.legacy_one r
  mul := A.plank_mul
  cue h := A.plank_old (A.legacy_cue h) r
  move := A.plank_move
  translate := by
    obtain ⟨w,h⟩ := A.slide
    exact ⟨w,fun hk hf t ht => A.plank_shift (h t ht) hk hf⟩
  spin hk hf u hu t a z :=
    (A.plank_rind A.visa hf hk t).spin (A.cradle_wake₀ hu) a (z := ![0,z,0]) rfl
  active hk hf u hu t a hn :=
    (A.live_down ((hf.count (fun e => hn (by rw [e]; rfl))).trans hk) hu.1).mp
      ((A.plank_rind A.visa hf hk t).active (A.cradle_wake₀ hu) hn)

end Batch

/-! ## Aperture -/

namespace Batch
include A

theorem sash_wide [RawTheory] (hk : k ≤ s.armCap) (hf : c.Sash s v k l σ f) :
    UniformZ c.gauge f :=
  (A.sash_rough hf hk).mono A.gauge_above

theorem sash_support (hf : c.Sash s v k l σ f) (a x) (hn : f (a,x) ≠ 0) :
    x ∈ c.tussock s σ ∧ 0.99 * c.xJ ≤ c.ann.level x :=
  ⟨hf.tasselled a x hn, (A.tussock (hf.tasselled a x hn)).2.1⟩

theorem sash_mul (hk : k ≤ s.armCap) (hf : c.Sash s v k l σ f) (hg : c.Legacy 0 g) :
    c.Sash s v k l σ (g*f) := by
  refine Hull.map hf (normal_mul (g := leaf g) (Hull.good hg)) ?_
  rintro F ⟨⟨m,hc,hq,hr⟩,ht⟩ lf
  refine sash_atom hc hq ?_ ((Hull.lifts hg ()).mul (lf ()))
    (fun _ _ hn => ht _ _ (right_ne_zero_of_mul hn))
  have hc' : (0+m).card ≤ s.shelves := by
    rw [zero_add]; exact hc.trans (hk.trans (arm_shelves s))
  have h := A.rind_mul hc' (A.legacy_rind A.visa hg (Nat.zero_le _)) hr
  rw [zero_add] at h
  exact h

theorem sash_bounce (hk : k ≤ s.armCap) (hs : c.AllowsTassel s σ)
    {E} (he : E ∈ c.full.air.move) (hf : c.Sash s v k l σ f) :
    c.Sash s v k l σ (bounced E f) := by
  refine Hull.map hf (A.clear.2 E he) ?_
  rintro F ⟨⟨m,hc,hq,hr⟩,ht⟩ lf
  obtain ⟨h,t⟩ := RindTheory.bounce A.toQuay A.book A.speed (A.tier (hc.trans hk))
    (lf ()) (A.sprig_of_tasselled A.lower A.upper hr ht) he
  exact sash_atom hc hq h.1 ((A.clear.2 E he).good lf ()) (t σ hs hq ht)

theorem sash_shift (hk : k ≤ s.armCap)
    {t} (hs : Sliding c s t) (hf : c.Sash s v k l σ f) :
    c.Sash s v k l σ (fun z => f (z.1,z.2+t)) := by
  refine Hull.map hf (Strip.normal_shift t) ?_
  rintro F ⟨⟨m,hc,hq,hr⟩,ht⟩ lf
  exact sash_atom hc hq (A.rind_shift (hc.trans hk) hr hs.high)
    ((Strip.normal_shift t).good lf ())
    (fun a x hn => A.tussock_disc (ht _ _ hn) (hs.disc x))

theorem sash_tape_stable (k : ℕ) (σ : K) (t) :
    Stable (c.sashTape s v k l σ t) := by
  unfold sashTape
  rcases t.size with _ | (_ | _)
  · exact Hull.stable
  · exact stable_sash
  · exact stable_good

theorem sash_sound (hk : k ≤ s.armCap) (hs : c.AllowsTassel s σ) :
    c.full.air.Sound (still ∘ Prod.snd) Set.univ (c.sashTape s v k l σ) where
  down := ⟨trivial,fun _ _ => trivial⟩
  stable _ := A.sash_tape_stable _ _ _
  one := by rw [sashTape,MI.size_zero]; exact A.legacy_one
  signal h := by rw [sashTape,MI.size_zero]; exact A.legacy_cue h
  echo {_ t _} h _ := by
    unfold sashTape
    rcases t.size with _ | (_ | _)
    · exact fun hf => A.legacy_bounce (Nat.zero_le _) hf h
    · exact A.sash_bounce hk hs h
    · exact (A.clear.2 _ h).good
  translate := by
    obtain ⟨w,h⟩ := A.slide
    refine ⟨w,?_⟩
    intro t f _ hf u hu
    unfold sashTape at *
    generalize t.size = i at *
    rcases i with _ | (_ | _)
    · exact (h u hu).legacy (Nat.zero_le _) hf
    · exact A.sash_shift hk (h u hu) hf
    · exact (Strip.normal_shift u).good hf
  mul {i j f g} _ hf hg := by
    rw [sashTape,MI.size_add]
    split
    · rename_i h
      rw [sashTape,show i.size = 0 by omega] at hf
      rw [sashTape,show j.size = 0 by omega] at hg
      exact A.legacy_mul (k:=0) (k':=0) (Nat.zero_le _) hf hg
    · rename_i h
      rcases show i.size = 0 ∧ j.size = 1 ∨ i.size = 1 ∧ j.size = 0 by omega with
        ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> rw [sashTape,hi] at hf <;> rw [sashTape,hj] at hg
      · exact A.sash_mul hk hg hf
      · rw [mul_comm]; exact A.sash_mul hk hf hg
    · exact fun _ => ((A.sash_tape_stable ..).good hf _).mul
        ((A.sash_tape_stable ..).good hg _)

end Batch

/-! ## Multi-channel tape -/

/-- Record pre-change (false) and actual (true) fields together.
Each degree burns `k` units of the armor budget. -/
def chest (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (r l : ℝ) (k : ℕ) :
    Tape Unit Bool (Fin 3) :=
  fun t => c.Armor s v (k * t.size) r l

/-- True side, after taking the hull. -/
def trunk (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (r l : ℝ) (k : ℕ) :
    Ledger :=
  (c.chest s v r l k).pull (fun _ => true) (fun _ x => x)

namespace Batch
include A

variable {N : ℕ}

theorem chest_bank (hk : k*N ≤ s.armCap) :
    c.full.air.Bank (still ∘ Prod.snd) N (c.chest s v r l k) where
  mono h _ _ hf := Armor.mono hf (Nat.mul_le_mul_left _ (MI.size_mono h)) le_rfl le_rfl
  sound := by
    have g := A.grain
    let G : Tape Unit Bool (Fin 3) :=
      fun t f => ∃ m, c.Plank s v (k * t.size) r l m f
    have ok (t : MI Unit) (ht : t.size ≤ N) : k * t.size ≤ s.armCap :=
      (Nat.mul_le_mul_left _ ht).trans hk
    refine Track.sound_close (G := G) A.clear (MI.down_size N) ?_ ?_ ?_ ?_ ?_
    · change c.Armor s v (k * _) _ _ _
      rw [MI.size_zero,mul_zero]
      exact g.one.armor
    · rintro i j f u h ⟨m,hf⟩ - ⟨n,hu⟩ -
      change c.Armor s v (k * _) _ _ _
      have p := ok _ h
      rw [MI.size_add,mul_add] at p ⊢
      exact (g.mul p hf hu).armor
    · intro f hf
      change c.Armor s v (k * _) _ _ _
      rw [MI.size_zero,mul_zero]
      exact (g.cue hf).armor
    · rintro _ _ _ he ht ⟨m,hf⟩ -
      exact (g.move (ok _ ht) he hf).armor
    · obtain ⟨w,p⟩ := g.translate
      exact ⟨w,fun ht ⟨_,hf⟩ _ u hu => (p (ok _ ht) hf u hu).armor⟩

theorem trunk_bank (hk : k*N ≤ s.armCap) :
    c.full.air.Bank (still ∘ Prod.snd) N (c.trunk s v r l k) where
  sound := (A.chest_bank hk).sound.pull (fun _ => true) (fun _ => .id) A.clear
  mono h h' _ hf := Hull.mono hf fun _ ⟨f,hf,e⟩ => ⟨f,(A.chest_bank hk).mono h h' hf,e⟩

theorem trunk_mem {t} (hf : c.chest s v r l k t F) :
    c.trunk s v r l k t (leaf (F true)) :=
  Hull.mem ⟨F,hf,rfl⟩ (fun _ => Hull.lifts hf true)

theorem trunk_line {t} (hk : k*N ≤ s.armCap) (ht : t.size ≤ N)
    {f} (hf : c.trunk s v r l k t f) :
    (c.egress s).Line c.ann c.dial.a (f ()) :=
  (c.egress s).line_hull A.chart_exit () hf
    (by rintro _ ⟨F,hF,rfl⟩ -
        exact A.armor_line A.visa hF ((Nat.mul_le_mul_left _ ht).trans hk) true)

end Batch

/-- Pair of winds. -/
def winds (c : Chamber) (w : Wind c.full) (t : Bool) :=
  if t then w else c.lead

/-- Their scene at frozen spectator. -/
def performance (c : Chamber) (w : Wind c.full) : c.full.Scene Unit Bool (Fin 3) :=
  ⟨fun z => (c.winds w z.1).take (still z.2)⟩

variable {w : Wind c.full}

namespace Batch
include A

theorem chest_met (hk : 1 ≤ k) (hw : c.Fort s v k r l w) (i j) :
    c.chest s v r l k (MI.basis ()) (fun t z => (c.winds w t).metric (still z.1) z.2 i j) := by
  rw [chest,MI.size_basis,mul_one]
  refine A.armor ((A.legacy_met i j).mono hk) ?_
  have h := hw.metric i j
  simp only [turn_sub_field] at h
  exact h

theorem chest_pro (hk : 1 ≤ k) (hw : c.Fort s v k r l w) (i) :
    c.chest s v r l k (MI.basis ()) (fun t z => (c.winds w t).program (still z.1) i z.2) := by
  rw [chest,MI.size_basis,mul_one]
  exact A.armor ((A.legacy_pro i).mono hk) (hw.program i)

theorem voucher (hk : 1 ≤ k) (hc : k * (c.egress s).stop ≤ s.armCap)
    (hw : c.Fort s v k r l w) :
    (c.egress s).Voucher c.ann c.dial.a still w (c.trunk s v r l k) where
  toBank := A.trunk_bank hc
  met i j := A.trunk_mem (A.chest_met hk hw i j)
  pro i := A.trunk_mem (A.chest_pro hk hw i)
  line hd hf := A.trunk_line hc hd hf

theorem exit_voucher (hk : k ≤ s.m.v 241.33) (hw : c.Fort s v k r l w) :
    ∃ lg, (c.egress s).Voucher c.ann c.dial.a still w lg := by
  refine ⟨_,A.voucher ?_ ?_ (hw.mono hk le_rfl le_rfl)⟩
  · rw [← Nat.cast_le (α := ℝ)]
    xpay []
  · change _ * s.m.v 241.30 ≤ _
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul]
    xpay []

end Batch

/-! ## Changes in the surrogate

By pairing old and new at every degree, the evaluation with at
most one marker presents no problem: at an evaluated term's
degree it is enough to have both data sets qualified and on tape.
-/

theorem performance_run (c : Chamber) (w : Wind c.full) (z) :
    c.performance w z = (c.winds w z.1).take (still z.2) := rfl

theorem performance_fine (h : (c.lead.scene still).Fine)
    (h' : (w.scene still).Fine) : (c.performance w).Fine where
  head z := by
    rcases z with ⟨(_|_),a⟩
    · exact h.head ((),a)
    · exact h'.head ((),a)
  g_uniform hd t := by
    cases t
    · exact h.g_uniform hd ()
    · exact h'.g_uniform hd ()
  f_uniform i t := by
    cases t
    · exact h.f_uniform i ()
    · exact h'.f_uniform i ()
  g_bounded hd := by
    obtain ⟨p,g⟩ := h.g_bounded hd
    obtain ⟨q,g'⟩ := h'.g_bounded hd
    refine ⟨min p q, ?_⟩
    rintro ⟨(_|_),a⟩
    · exact (g ((),a)).mono (min_le_left ..)
    · exact (g' ((),a)).mono (min_le_right ..)
  f_bounded i := by
    obtain ⟨p,g⟩ := h.f_bounded i
    obtain ⟨q,g'⟩ := h'.f_bounded i
    refine ⟨min p q, ?_⟩
    rintro ⟨(_|_),a⟩
    · exact (g ((),a)).mono (min_le_left ..)
    · exact (g' ((),a)).mono (min_le_right ..)

namespace Batch
variable [RawTheory]
variable (hk : 1 ≤ k) (hc : k * c.full.cap ≤ s.armCap)
  (hw : c.Fort s v k r l w) (fine : (c.performance w).Fine)
include A hk hc hw fine

theorem script :
    (c.performance w).Script (still ∘ Prod.snd) (c.chest s v r l k).page where
  fine := fine
  sky _ := rfl
  g {t} ht i j := by
    have b := A.chest_bank hc
    have le : (tick t.size).size ≤ c.full.cap := by rwa [tick_size]
    have venue := b.mono (show 0 ≤ _ from fun _ => Nat.zero_le _) le
      (b.sound.signal (A.mint.venue_cue i j))
    simp only [performance_run, Wind.take, Tape.page]
    by_cases ht0 : t = 0
    · subst t; simp only [Studio.single_head]; exact venue
    by_cases ht1 : t = MI.basis (.inl ())
    · subst t; simp only [Studio.single_entry]
      refine (b.sound.stable le).sub ?_ venue
      rw [MI.size_basis, tick_one]
      exact A.chest_met hk hw i j
    simp only [Studio.single_other _ _ _ _ ht0 ht1]
    exact (b.sound.stable le).zero
  f i := by
    unfold Tape.page
    rw [MI.size_basis, tick_one]
    exact A.chest_pro hk hw i

/-- Paired form of `Ledger.Owns.fOne`. -/
theorem performance_F1 (i j) :
    c.Armor s v (k * c.full.cap) r l
      (fun t z => (c.performance w (t,z.1)).F1 z.2 i j) := by
  rw [← tick_size c.full.cap]
  change c.chest s v r l k (tick c.full.cap) _
  have b := A.chest_bank hc
  have deck := b.deck (σ := Unit) mild_still le_rfl A.mint.cap_pos
  have hr := A.script hk hc hw fine
  let f (e : MI (c.full.Tag Unit)) : Strip Bool (Fin 3) :=
    fun t z => let u := c.performance w (t,z.1); (u.bare + u.bill) e z.2 i j
  have eq : (fun t (z : Sky × K4) => (c.performance w (t,z.1)).F1 z.2 i j) =
      ∑ e ∈ MI.cap c.full.cap, f e := by
    funext t z
    simp only [f, Studio.Take.F1, Series.eval, Finset.sum_apply, Matrix.sum_apply]
  rw [eq]
  refine (b.stable le_rfl).sum fun e he => ?_
  have le := MI.mem_cap.mp he
  refine b.raise le le_rfl ((b.stable le).add ?_ (A.mint.bill deck hr A.mint.toSpecs le i j))
  by_cases keep : c.full.Keep e
  · obtain ⟨_,recn⟩ := A.mint.thin deck
    exact recn.bare hr ⟨le,keep⟩ i j
  have hp : 0 < c.full.count c.full.marker e :=
    lt_trans Nat.zero_lt_one (lt_of_not_ge keep)
  simp only [performance_run, Wind.take, A.mint.bare_single _ _ _ _ hp]
  exact (b.stable le).zero

theorem pair_F1 (i j) :
    c.Armor s v (k * c.full.cap) r l
      (fun t z => (Sky.turn z.1).pull ((c.winds w t).take 0).F1 z.2 i j) := by
  convert A.performance_F1 hk hc hw fine i j using 1
  funext t z
  have h (a) : ((c.winds w t).take (still a)).Fine := fine.at_seat (t,a)
  have e := (A.visa.rotates.wind (w := c.winds w t) (a := z.1) (b := 0)
    (by rw [add_zero]; exact h _) (by simpa using h 0)).F1
  rw [add_zero] at e
  rw [performance_run,e]

omit fine

theorem cargo_diff (h : (c.lead.scene still).Fine) (h' : (w.scene still).Fine) :
    c.Cargo s v (k * c.full.cap) r l ((w.take 0).F1 - (c.lead.take 0).F1) := by
  intro i j
  simp only [turn_sub_field]
  exact A.armor_change (A.pair_F1 hk hc hw (performance_fine h h') i j)

omit hk hc hw

theorem legacy_F1 (h : (c.lead.scene still).Fine) (i j) :
    c.Legacy c.full.cap (fun z => (Sky.turn z.1).pull (c.lead.take 0).F1 z.2 i j) := by
  have p := A.pair_F1 le_rfl (by simpa using A.cap_full) .lead (performance_fine h h) i j
  rw [one_mul] at p
  exact (Test.legacy c c.full.cap false).check p (fun _ ⟨_,g⟩ _ => g.base)

end Batch
end

/-! ## Rear cuts

Here and in the pen solver we use depth cutoffs, in particular
to deal with the rear (quiet side). We'll need support relations
for a sleeve near the rear, too. Use absolute exponents in this
calculus. `Mist` and `Haze` are equivalent descriptions at dilated
points, the latter using the depth base fee so the comparison
is sharp.
-/

variable {x y : K} {p : ℝ} {X q : K4}

abbrev Mist (s : Stage) (p : ℝ) (u : K4) :=
  Price p (s.α * u 2)

abbrev Haze (c : Chamber) (p : ℝ) (x : K) :=
  Price (p + c.baseFee) x

/-- Highest sleeve exponent needed. -/
abbrev clearFee (s : Stage) := s.fy (0.99 * s.w)

/-- Generic garth exponent plus range. -/
abbrev garthFee (s : Stage) := s.fy (0.1 * s.w)

theorem mist_mono {p' : ℝ} (h : Mist s p u) (hp : p' ≤ p) : Mist s p' u :=
  h.mono hp

theorem haze_mono {p' : ℝ} (h : c.Haze p x) (hp : p' ≤ p) : c.Haze p' x :=
  h.mono (add_le_add_left hp _)

theorem front_sign (s : Stage) : 0 < s.front := mon_pos _
theorem front_val (s : Stage) : ExactPrice s.frontCost s.front := .mon _

namespace Quay
open D.Clip
variable [RoomTheory] (a : c.Quay s d G)
include a

omit a [RoomTheory] in
theorem mist_pen (h : Mist s (garthFee s) u) : u ∈ s.U :=
  h.high (by xpay s.weight_pos [])

theorem haze_center : c.Haze (clearFee s) c.xJ :=
  a.center_exact.price.mono (by xpay s.weight_pos [a.base_bounds])

theorem haze_pitch (hp : p ≤ clearFee s) :
    c.Haze p (c.ann.x x) ↔ Price p (c.pJ - x) := by
  have j := haze_mono a.haze_center hp
  have e : c.xJ - c.ann.x x = (c.pJ - x) * c.ann.a := depth_diff ..
  constructor
  · intro h
    have g := j.sub h
    rw [e] at g
    simpa only [mul_div_cancel_right₀ _ a.a_pos.ne',add_sub_cancel_right] using g.div a.a_exact.low
  · intro h
    have g := j.sub (h.mul a.a_exact.price)
    rwa [← e,sub_sub_cancel] at g

theorem haze_depth (hu : u ∈ s.U) (hp : p ≤ clearFee s) :
    c.Haze p (c.depth s u) ↔ Mist s p u := by
  rw [a.depth_down hu, a.haze_pitch hp]
  exact a.price_axis hu (hp.trans (by xpay s.weight_pos []))

theorem haze_price (h : c.Haze p x) : Price p x :=
  h.mono (le_add_of_nonneg_right a.base_bounds.1)

theorem haze_range (h : c.Haze (garthFee s) x) : InRange d x :=
  (inRange_zero _).perturb (by
    rw [sub_zero,a.span_eq]
    exact (a.haze_price h).high (by xpay s.weight_pos []))

theorem haze_tip : c.Haze (clearFee s) (-2 * s.front) := by
  have e := front_val s
  unfold Params.frontCost at e
  have h : Price (s.fy (s.β + 0.05*s.w)) (-2 * s.front) := by
    zprice [e]
  exact h.mono (by xpay s.weight_pos [a.base_bounds])

theorem haze_shallow (lo : -2*s.front ≤ x) (hi : x ≤ c.xJ) :
    c.Haze (clearFee s) x := by
  rcases le_total 0 x with g|g
  · exact a.haze_center.of_le g hi
  · exact a.haze_tip.of_abs_le (by rw [abs_of_nonpos g]; exact (neg_le_neg lo).trans (neg_le_abs _))

theorem wake_haze (w : c.Wake s x) : c.Haze (s.fy (0.321*s.w)) x :=
  w.2.mono (by xpay s.weight_pos [a.base_bounds])

theorem haze_wake (h : c.Haze (s.fy (0.322*s.w)) x) (hx : 0 ≤ x) : c.Wake s x :=
  ⟨fun ε he => le_trans (mul_nonpos_of_nonpos_of_nonneg
    ((K.real_strictMono (by linarith : -0.00095 - ε < 0)).le.trans (map_zero _).le)
    a.lip_pos.le) hx, a.haze_price h⟩

theorem haze_trail (h : c.Haze (s.fy (0.333*s.w)) (c.ann.level X)) (he : x ≤ c.ann.level X) :
    X ∈ c.Trail s x :=
  ⟨a.haze_price h,.of_le he⟩

theorem trail_haze (h : X ∈ c.Trail s x) :
    c.Haze (s.fy (0.332*s.w)) (c.ann.level X) :=
  h.1.mono (by xpay s.weight_pos [a.base_bounds])

end Quay

/-- Width through a batch. -/
abbrev clusterFee (s : Stage) := s.fy (0.34 * s.w)

namespace Batch
variable [RoomTheory]
include A

theorem r_slot : clusterFee s ≤ s.fy r ∧ s.fy r ≤ clearFee s :=
  ⟨mul_le_mul_of_nonneg_left A.lower s.weight_pos.le,
   (mul_le_mul_of_nonneg_left A.upper s.weight_pos.le).trans
     (show s.fy _ ≤ _ by xpay s.weight_pos [])⟩

theorem haze_forest (h : c.Haze (s.fy r) (c.ann.level X)) :
    X ∈ c.forest s r :=
  (A.buds A.lower).mpr
    ⟨A.haze_range (haze_mono h (le_trans (by xpay s.weight_pos []) A.r_slot.1)),by
      rcases le_total 0 (c.ann.level X) with g|g
      · rw [max_eq_right g]; exact h
      · rw [max_eq_left g]; exact .zero⟩

theorem forest_haze (h : X ∈ c.forest s r) (hx : -2*s.front ≤ c.ann.level X) :
    c.Haze (s.fy r) (c.ann.level X) := by
  rcases le_total 0 (c.ann.level X) with g|g
  · simpa only [max_eq_right g] using ((A.buds A.lower).mp h).2
  · exact haze_mono (A.haze_shallow hx (g.trans A.center_pos.le)) A.r_slot.2

end Batch

/-! ## Depth cutoffs

Global lift and width at chamber front. `Batten` provides
front-width scalars with price zero (absolute width and price).
-/

structure Batten (s : Stage) (h : K → K) : Prop extends UniformZ s.frontCost h where
  price : Price 0 h

namespace Batten

theorem one (s : Stage) : Batten s (fun _ => 1) :=
  ⟨⟨.const _,fun _ => .const _⟩,fun _ => Price.one⟩

theorem sub {h g} (f : Batten s h) (e : Batten s g) :
    Batten s (fun x => h x - g x) where
  lifts := f.lifts.sub e.lifts
  hol x := (f.hol x).sub (e.hol x)
  price := f.price.sub e.price

theorem mul {h g} (f : Batten s h) (e : Batten s g) :
    Batten s (fun x => h x * g x) where
  lifts := f.lifts.mul e.lifts
  hol x := (f.hol x).mul (e.hol x)
  price x := by simpa using (f.price x).mul (e.price x)

variable [ElemTheory]

theorem step {t : K} (ht : Low s.frontCost t) (a b : K) (hb : Low 0 b) :
    Batten s (fun x => K.smoothTransition ((x/t-a)/b)) where
  lifts := by
    simp only [div_eq_mul_inv]
    exact .smoothTransition (.mul (.sub (.mul .id (.const _)) (.const _)) (.const _))
  hol x := by
    refine (hol_smoothTransition ((x/t-a)/b)).comp (f := fun x => (x/t-a)/b) ?_ ?_
    · simp only [div_eq_mul_inv]
      exact .mul (.sub (.mul .id (.const _)) (.const _)) (.const _)
    · intro y hy
      rw [mem_disc, ← sub_div, sub_sub_sub_cancel_right, ← sub_div]
      simpa only [sub_self] using ((mem_disc.mp hy).div ht).div hb
  price _ := Price.smoothTransition _

theorem tail (s : Stage) : Batten s s.χtail := by
  unfold Params.χtail
  simpa only [div_one,sub_neg_eq_add] using step (front_val s).low (-2) 1 (by zprice [])

theorem low (s : Stage) : Batten s s.χ :=
  step (front_val s).low 0.58 0.04 (by zprice [])

theorem high (s : Stage) : Batten s s.χhi :=
  step (front_val s).low 0.76 0.06 (by zprice [])

end Batten

theorem tail_zero (h : x ≤ -2 * s.front) : s.χtail x = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  rw [← sub_neg_eq_add,sub_nonpos,div_le_iff₀ (front_sign s)]
  exact h

theorem tail_one (h : 0 ≤ x) : s.χtail x = 1 :=
  K.smoothTransition.one_of_one_le ((show (1 : K) ≤ 2 by norm_num).trans
    (le_add_of_nonneg_left (div_nonneg h (front_sign s).le)))

theorem tail_bound (h : s.χtail x ≠ 0) : -2 * s.front ≤ x :=
  (lt_of_not_ge (fun e => h (tail_zero e))).le

/-! A pair of cutoffs for extracting loads. We use the high
one when earnings are known only from slightly farther in. -/

structure Screen (s : Stage) (p q : K) (h : K → K) : Prop extends Batten s h where
  bound (x : K) : h x ≠ 0 → p * s.front ≤ x
  one (x : K) : Fuzzy (q * s.front) x → h x = 1

private theorem Screen.step {p q w : K} (hw : 0 < w) (hq : 0 < q)
    (gap : w+p ≤ q * (95/100))
    (hb : Batten s (fun x => K.smoothTransition ((x/s.front-p)/w))) :
    Screen s p q (fun x => K.smoothTransition ((x/s.front-p)/w)) where
  toBatten := hb
  bound x h := by
    by_contra! e
    exact h (K.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        ((div_le_iff₀ (front_sign s)).mpr e.le)) hw.le))
  one x h := by
    apply K.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hw,one_mul,le_sub_iff_add_le,le_div_iff₀ (front_sign s)]
    apply (mul_le_mul_of_nonneg_right gap (front_sign s).le).trans
    have hx := h.nonneg (mul_pos hq (front_sign s)).le
    have g := h.coeff hx (show (1 : ℝ) < 100/95 by norm_num)
    rw [map_div₀,map_ofNat,map_ofNat] at g
    rw [mul_right_comm]
    karith [g]

theorem screen_low [ElemTheory] (s : Stage) : Screen s 0.58 0.70 s.χ :=
  .step (w:=0.04) (by norm_num) (by norm_num) (by norm_num) (.low _)

theorem screen_high [ElemTheory] (s : Stage) : Screen s 0.76 0.90 s.χhi :=
  .step (w:=0.06) (by norm_num) (by norm_num) (by norm_num) (.high _)

variable {j : K → K}

/-- Depth cutoff, on the tape. -/
def lid (c : Chamber) (j : K → K) : SkyField :=
  fun z => j (c.ann.level z.2)

namespace Quay
open T.Glide
variable (a : c.Quay s d G)
include a

theorem level_lifts : Lifts c.ann.level :=
  .mul (.const _) (.sub a.proper.regular.pitch_lifts (.const _))

theorem lid_lifts (hj : Batten s j) : Lifts (c.lid j) :=
  .ofK (.post (.post (.snd .id) a.level_lifts) hj.lifts)

omit a in
theorem turn_pos (z : Sky) (X : K4) :
    z.turn.pos X = AxK.shiftT (z 0) (AxK.rot (z 1) X) := by
  rw [Sky.turn,Rotate.Iso.pos_az]
  funext i; fin_cases i <;> rfl

theorem pitch_turn (z : Sky) (X : K4) :
    c.ann.pitch (z.turn.pos X) = c.ann.pitch X := by
  rw [turn_pos,a.proper.regular.pitch_time,a.proper.regular.pitch_rot]

theorem level_turn (z : Sky) (X : K4) :
    c.ann.level (z.turn.pos X) = c.ann.level X :=
  congrArg c.ann.x (a.pitch_turn z X)

variable [RoomTheory]

theorem level_chart (hq : q ∈ c.Q s) :
    c.ann.level (c.ann.chart q) = c.ann.x (q 2) :=
  congrArg c.ann.x (a.proper.regular.pitch_chart (a.proper.kit.Q_band hq))

theorem lid_hol (hj : Batten s j) (hq : q ∈ c.Q s)
    (hp : s.frontCost ≤ p) (hcoarse : rindBox s p q ⊆ disc s.rindTurn q) :
    Hol (fun z => j (c.ann.level (c.ann.chart z))) (rindBox s p q) := by
  have level : Hol (fun z => c.ann.x (z 2)) (rindBox s p q) :=
    .mul (.const _) (.sub (.apply .id 2) (.const _))
  refine ((hj.hol (c.ann.x (q 2))).comp level ?_).congr ?_
  · intro z hz
    rw [mem_disc,depth_diff]
    simpa only [add_zero] using ((mem_disc.mp (hz 2)).mono hp).mul_price a.a_price
  · intro z hz
    exact congrArg j (a.level_chart (a.proper.kit.disc_Q hq
      (disc_anti (by xpay s.weight_pos []) (hcoarse hz)))).symm

variable [ElemTheory]

theorem batten_shadow : Batten s c.shadow :=
  Batten.step (a.center_exact.low.mono (by unfold Params.frontCost; xpay s.weight_pos []))
    _ _ (by zprice [])

theorem shadow_one (h : c.xJ ≤ x) : c.shadow x = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by norm_num),le_sub_iff_add_le,le_div_iff₀ a.center_pos]
  exact (mul_le_of_le_one_left a.center_pos.le (by norm_num)).trans h

end Quay

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]
variable [IntegrationTheory] [HullTheory] [RindTheory] [RawTheory]

namespace Batch
include A

theorem rind_lid (hj : Batten s j) : c.Rind s v l 0 (c.lid j) := by
  refine A.rind_nil (fun q p h => ⟨fun _ _ => trivial,
    A.thin_const (j (c.ann.level (c.ann.chart q))),?_⟩)
  intro z t ht hm
  have hp : s.frontCost ≤ p :=
    le_trans (by unfold Params.frontCost; xpay s.weight_pos []) h.lower
  exact (A.lid_hol hj (h.mem_Q A.toQuay) hp h.coarse
    (g := fun x => (t x).2) ht.2 (fun _ hx => (hm hx).2)).ofK

theorem pull_lid (f : MF) (j : K → K) (z : Sky) (X : K4) :
    z.turn.pull (fun y => j (c.ann.level y) • f y) X =
      c.lid j (z,X) • z.turn.pull f X := by
  dsimp only [Rotate.Iso.pull,lid]
  rw [← Rotate.Iso.mat_symm,← Rotate.Iso.mat_symm,A.level_turn,← Rotate.Iso.mat_smul]
  rw [show ((j (c.ann.level X) : K) : KC) • f (z.turn.pos X) =
    j (c.ann.level X) • f (z.turn.pos X) from algebraMap_smul KC _ _]

theorem lid_old (hj : Batten s j) (h : ∀ x, j x ≠ 0 → c.Haze (s.fy r) x)
    (hf : c.Legacy k f) (hk : k ≤ s.armCap) :
    c.Copper s v k r l (c.lid j * f) := by
  refine A.copper_atom (m := 0) (by simp) ⟨?_,?_⟩ ((A.lid_lifts hj).mul (Hull.lifts hf ()))
  · simpa only [zero_add] using A.rind_mul (by simp)
      (A.rind_lid hj) (A.legacy_rind A.visa hf hk)
  · intro a X hn
    have p := left_ne_zero_of_mul hn
    exact A.haze_forest (h _ (fun e => p (by simp only [lid,e]; simp)))

/-- Masking the inherited surrogate is also on tape. -/
theorem cargo_stub (hf : (c.lead.scene still).Fine) :
    c.Cargo s v c.full.cap r l (c.stub s) := by
  let h := (Batten.tail s).mul ((Batten.one s).sub A.batten_shadow)
  intro i j
  have e (z : Sky) (X) : z.turn.pull (c.stub s) X =
      c.lid (fun x => s.χtail x * (1-c.shadow x)) (z,X) •
        z.turn.pull (c.lead.take 0).F1 X :=
    A.pull_lid _ (fun x => s.χtail x * (1-c.shadow x)) z X
  simp only [e]
  refine A.lid_old h ?_ (A.legacy_F1 hf i j) A.cap_full
  intro x hx
  have hi : x ≤ c.xJ := by
    by_contra! g
    rw [A.shadow_one g.le,sub_self,mul_zero] at hx
    exact hx rfl
  exact haze_mono (A.haze_shallow (tail_bound (left_ne_zero_of_mul hx)) hi) A.r_slot.2

end Batch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
