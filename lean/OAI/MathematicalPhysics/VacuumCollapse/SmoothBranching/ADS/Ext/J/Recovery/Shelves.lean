module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Dispatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Lanes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadBark
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book.SysWords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Combining frequencies

Low recovery (ADS jbelt). We set out the packet of data in which
to recover the equations. We give some Fourier summation formulas
including a regrouping by beat tones, and spin out a first consequence,
the mismatch decomposition for the recovery of the middle overlap
(`Press.seam`; uses absence of hard contributions there).

We introduce slot accounts `due`, `cash`, and the bootstrap price
`Level`. The crucial regrouping here uses each hard residual's
agreement with a letter slot *up to its cue*: the corresponding
frequency agrees, including the slow modulation, so that observed
tangential slots in physical space are precisely the deployment
`pages` of `due` (`hard_pages`). Also the ledger readings are
`cash` up to adequate error (`Level.pay`).

Thus in the bootstrap step we want to improve `cash`. The remaining
issue is the charge channel (odd payments); this file leaves to the
Ward and flux arguments showing these are small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped XPay
open ZoomCalc Pod
open scoped Matrix ZoomCalc.Tablet FastAdd

variable [Request] [Design] [Forecast] [Zoom]

/-- Full readings of the tuning equations. -/
abbrev bill {σ : Type} [Finite σ] {b : Book} (T : Tree σ b) (n : ℕ) : Bill b :=
  T.tally n (fun _ _ => 1)

/-- Recovery packet. -/
structure Press (s : Stage) (c : Chamber) (b : Book) (G : Rest) (n : ℕ) (σ : Type)
    [Finite σ] where
  r : Row b
  v : Speed b
  k : b.Net
  T : Tree σ b
  D : Sides σ b MF
  g0 : MF
  F0 : MF

  hs : s.Valid
  hb : b.Valid s
  hk : Book.Net.FrameOK s k
  laws : b.Laws s
  bark : b.Bark s
  one : 1 ≤ n
  cap : n < s.shelves
  store : n < s.storeCap

  chart : Chart s c
  currency : c.Currency s.toParams
  calm : Soft.Calm s G
  earns : c.Earns s G g0 F0

  valid : v.Valid s s.fullWidth
  motion : v.Motion s s.fullWidth

  story : Story s G c r n T D
  delivery : Delivery s G c n v T D g0 F0
  gear : Gear k (bill T n) (100*c.p)
  ww (l : b.Wave → b.Wave → K) : Lifts (Function.uncurry l) → (∀ a, Rot s b (l a)) →
    ∀ i, Lifts (fun a => (bill T n).ww i (l a))

  report : Report s r
  slow (a i) : r.strike a i ≠ 0 → i.1 = 0
  strike : Lifts (Function.uncurry r.strike)

  wage (d : Degree σ) : d.size ≤ n → d ≠ 0 → ∀ m i e, ∀ X ∈ zone s c e,
    Price (s.fy (s.v 219) + m.card * s.volume) (T.g e d m i X)
  high (d : Degree σ) : d.size ≤ n → ∀ m i, b.Clear m → i + b.cue m ≠ 0 →
    ∀ e, ∀ X ∈ zone s c e,
      Price (s.fy (s.v 231.22) + m.card * s.volume) (T.g e d m i X)
  top (d : Degree σ) : d.size = n → ∀ m i,
    Price (60*c.p + m.card * s.volume) (T.sec d m i)

/-! ## Shelf counts -/

abbrev Rack (b : Book) (σ : Type) := Degree σ × Ink b.Wave
abbrev Slip (b : Book) (σ : Type) := Rack b σ × Beat

abbrev rack (b : Book) (σ : Type) [Finite σ] (n : ℕ) : MeasureZ (Rack b σ) :=
  (degreeZ (Tag σ) n).prod (Ink.countZ b.Wave n)

abbrev rolls (s : Stage) (b : Book) (σ : Type) [Finite σ] (n : ℕ) : MeasureZ (Slip b σ) :=
  (rack b σ n).prod s.beats

variable {s : Stage} {c : Chamber} {b : Book} {G : Rest} {n : ℕ} {σ : Type} [Finite σ]

section
variable [GenericTheory]

omit [Request] [Design] [Forecast] in
theorem rack_counts : (rack b σ n).Counts :=
  prod_counts (counts_degreeZ _ _) Ink.counts_countZ

theorem rolls_counts : (rolls s b σ n).Counts :=
  prod_counts rack_counts s.counts_beats

omit [Request] [Design] [Forecast] in
theorem bill_rack (T : Tree σ b) (n i path) :
    bill T n i path =
      ∫ᶻ x, T.read x.1 x.2 (i - b.cue x.2) path ∂rack b σ n := by
  simp only [rack, bill, Tree.tally, settle, one_mul, integralZ_prod, integral_degreeZ]

variable {V R : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]

theorem rolls_sweep (f : Degree σ → Ink b.Wave → Beat → V) :
    sweep s b n f =
      ∫ᶻ x, f x.1.1 x.1.2 x.2 ∂rolls s b σ n := by
  rw [rolls, integralZ_prod, rack, integralZ_prod, integral_degreeZ]
  rfl

theorem rolls_send [SMul KC V] (v : Speed b)
    (f : Degree σ → Ink b.Wave → Beat → K4 → V) (X) :
    send s n v f X =
      ∫ᶻ x, plume s v x.1.2 X • f x.1.1 x.1.2 x.2 X ∂rolls s b σ n :=
  rolls_sweep _

variable [Reps V R] [AddCommGroup R] [Module ℝ R] [RepsCart V R]

theorem price_rack (hb : b.Valid s) {f : Rack b σ → V}
    (hf : LiftsOn f (rack b σ n).set) {p : ℝ}
    (hp : ∀ x ∈ (rack b σ n).set, Price (p + x.2.card * s.volume) (f x)) :
    Price p (integralZ (rack b σ n) f) := by
  rw [rack, integralZ_prod, integral_degreeZ]
  refine Price.sum fun d hd => ?_
  rw [MI.mem_cap] at hd
  exact Ink.price_countZ (by xpay s.weight_pos []) hb.wave_card
    (hf.comp (.pair (.const d) .id) fun _ hm => ⟨hd,hm⟩)
    (fun m hm => hp (d,m) ⟨hd,hm⟩)

theorem price_rolls (hb : b.Valid s) {f : Slip b σ → V}
    (hf : LiftsOn f (rolls s b σ n).set) {p : ℝ}
    (hp : ∀ x ∈ (rolls s b σ n).set, Price (p + x.1.2.card * s.volume) (f x)) :
    Price (p - s.fy (70*s.b')) (integralZ (rolls s b σ n) f) := by
  rw [rolls, integralZ_prod]
  refine price_rack hb ?_ fun x hx => ?_
  · exact .integralZ_finite hf
  rw [sub_add_eq_add_sub]
  exact Stage.price_beats
    (hf.comp (.pair (.const x) .id) fun _ hi => ⟨hx,hi⟩)
    (fun i hi => hp (x,i) ⟨hx,hi⟩)

/-- Group by the observed tone `i`: a translation of the frequency
offset separately for each shelf. We stay in the buffered beats
range on all nonzero contributions. -/
theorem rolls_shift {f : Slip b σ → V}
    (hf : LiftsOn f ((rack b σ n).set ×ˢ Set.univ))
    (hs : ∀ x ∈ (rack b σ n).set, ∀ i, f (x,i) ≠ 0 → s.Allows s.fullWidth i)
    (j : Rack b σ → Beat) (hj : LiftsOn j (rack b σ n).set)
    (hs' : ∀ x ∈ (rack b σ n).set, s.Allows s.fullWidth (j x)) :
    integralZ (rolls s b σ n) f =
      ∫ᶻ i, (∫ᶻ x, f (x,i - j x) ∂rack b σ n) ∂s.beats := by
  rw [rolls, integralZ_prod, integralZ_swap_finite (μ := s.beats)]
  · refine integralZ_congr fun x hx => ?_
    simp only [sub_eq_add_neg]
    exact (Stage.beats_add (hs' x hx).neg (f := fun i => f (x,i))
      (hf.comp (.pair (.const x) .id) fun _ _ => ⟨hx,trivial⟩) (hs x hx)).symm
  · exact hf.comp (.pair (.snd .id)
      (.sub (.fst .id) (hj.comp (.snd .id) fun _ h => h.2))) fun _ h => ⟨h.2,trivial⟩

end

/-! ## Field tables -/

namespace Tables
variable {F R : Type} [Zero F] [SMul KC F] [Reps F R] [Arcs F]
variable {f : Sides σ b (K4 → F)}

theorem read (t : Tables s n f) (e) {A B : Type} [Reps A B] {U : Set A}
    {d : A → Degree σ} {m : A → Ink b.Wave} {i : A → Beat} {X : A → K4}
    (hd : LiftsOn d U) (hm : LiftsOn m U) (hi : LiftsOn i U) (hX : LiftsOn X U)
    (cap : ∀ a ∈ U, (d a).size ≤ n) :
    LiftsOn (fun a => f e (d a) (m a) (i a) (X a)) U :=
  liftsOn_reel hd cap (fun _ h => (hm.pair (hi.pair hX)).post (t.lifts e _ h))

end Tables

section

/-- Contribution from one slip, in physical space. -/
def term {F : Type} [SMul KC F]
    (s : Stage) (v : Speed b) (f : Sides σ b (K4 → F)) (e : ℤˣ)
    (x : Slip b σ) (X : K4) : F :=
  plume s v x.1.2 X • f e x.1.1 x.1.2 x.2 X

variable {v : Speed b} {l : ℝ} {f : Sides σ b MF}

omit [Finite σ] in
theorem term_sym (v : Speed b) (e : ℤˣ) (x : Slip b σ)
    (sym : SymF (f e x.1.1 x.1.2 x.2)) :
    SymF (term s v f e x) :=
  fun X => (sym X).smul _

theorem Tables.palette (hs : s.Valid) (hv : v.Motion s l) (t : Tables s n f) (e) :
    Palette (fee s) (term s v f e) ((rack b σ n).set ×ˢ Set.univ) where
  rows := (liftsOn_plume hv (.snd (.fst (.fst .id))) (.snd .id)).smul
    (t.read e (.fst (.fst (.fst .id))) (.snd (.fst (.fst .id))) (.snd (.fst .id)) (.snd .id)
      (fun _ h => h.1.1.1))
  hol x h := ((uniform_plume hs hv (w := fee s) (by xpay s.weight_pos []) x.1.2).smul
    (t.width e x.1.1 h.1.1 x.1.2 x.2)).hol

theorem Tables.rolls (hs : s.Valid) (hv : v.Motion s l) (t : Tables s n f) (e) :
    Palette (fee s) (term s v f e) (rolls s b σ n).set :=
  (t.palette hs hv e).comp .id fun _ h => ⟨h.1,trivial⟩

variable [GenericTheory]

theorem send_term {F : Type} [SMul KC F] [AddCommGroup F] [Module K F]
    [Prices F] [Arcs F] [Cart F]
    (f : Sides σ b (K4 → F)) (e X) :
    send s n v (f e) X = ∫ᶻ x, term s v f e x X ∂rolls s b σ n :=
  rolls_send (v := v) (f := f e) (X := X)

theorem Tables.uniform [IntegrationTheory]
    (hs : s.Valid) (hv : v.Motion s l) (t : Tables s n f) (e) :
    UniformZ (fee s) (send s n v (f e)) := by
  rw [funext (send_term f e)]
  exact (t.rolls hs hv e).total

theorem sym_send (e : ℤˣ)
    (sym : ∀ (d : Degree σ) (_ : d.size ≤ n) m i, SymF (f e d m i)) :
    SymF (send s n v (f e)) := by
  intro X
  rw [send_term]
  refine Matrix.IsSymm.ext fun j k => ?_
  rw [int_entry, int_entry]
  exact integralZ_congr fun x hx =>
    (term_sym (s := s) v e x (sym _ hx.1.1 _ _) X).apply _ _

end

/-! ## Realized metrics and defects -/

theorem zero_rolls : (0 : Slip b σ) ∈ (rolls s b σ n).set :=
  ⟨⟨show (0 : Degree σ).size ≤ n by simp, show (0 : Ink b.Wave).card ≤ n by simp⟩,
    Stage.allows_zero.mem_beats le_rfl⟩

namespace Press
variable (z : Press s c b G n σ)

def sheets : Sheets s c where
  g0 := z.g0
  F0 := z.F0
  h e := send s n z.v (z.T.g e)
  D e := send s n z.v (z.D e)

theorem outside_price {x : Slip b σ} (hd : x.1.1.size ≤ n) (hne : x ≠ 0)
    {e : ℤˣ} {X} (hx : X ∈ zone s c e) :
    Price (s.fy (s.v 219) + x.1.2.card * s.volume) (z.T.g e x.1.1 x.1.2 x.2 X) := by
  rcases x with ⟨⟨d,m⟩,i⟩
  dsimp only
  by_cases d0 : d = 0
  · subst d
    rw [z.story.base, ite_eq_right]
    · exact Price.zero
    · rintro ⟨rfl,rfl⟩
      exact hne rfl
  · exact z.wage d hd d0 _ _ _ _ hx

theorem ready [GenericTheory] [IntegrationTheory] : z.sheets.Ready G where
  toChart := z.chart
  currency := z.currency
  calm := z.calm
  earns := z.earns
  opening := z.delivery.opening
  uniform := z.story.metric.uniform z.hs z.motion
  uniformD := z.story.defect.uniform z.hs z.motion
  sym e := sym_send (f := z.T.g) e fun d h m i => (z.story.cell d h m i).sym e
  symD e := sym_send (f := z.D) e fun d h m i => (z.story.cell d h m i).symD e
  gross e X hx := by
    classical
    change Price _ (send s n z.v (z.T.g e) X - _)
    let base (x : Slip b σ) := if x = 0 then (G.pen s.α).gc X else 0
    have single : integralZ (rolls s b σ n) base = (G.pen s.α).gc X :=
      (rolls_counts.single zero_rolls (fun _ _ h => ite_eq_right h)).trans (ite_eq_left rfl)
    rw [send_term, ← single, ← integralZ_sub]
    refine (price_rolls z.hb (p := s.fy (s.v 219)) ?_ ?_).mono (by xpay s.weight_pos [])
    · exact ((z.story.metric.rolls z.hs z.motion e).liftsAt X).sub
        ((LiftsOn.id.eq (.const _)).if_then_else (.const _) (.const _))
    · intro x h
      by_cases h0 : x = 0
      · subst x
        simp only [term, Prod.fst_zero, Prod.snd_zero, plume_zero, z.story.base, base,
          and_self, ↓reduceIte, one_smul, sub_self]
        exact Price.zero
      · rw [show base x = 0 from ite_eq_right h0, sub_zero]
        simpa only [zero_add, term] using (price_plume s z.v x.1.2 X).smul
          (z.outside_price h.1.1 h0 hx)

end Press

/-! ## Grouping by the beat -/

theorem full {i} (h : Soft.Tick s i) : s.Allows s.fullWidth i :=
  h.mono (by xpay s.weight_pos [])

theorem tick_cue (hb : b.Valid s) (m) : Soft.Tick s (b.cue m) :=
  (hb.allows_cue m).mono (by xpay s.weight_pos [])

theorem freq_clear (hb : b.Valid s) {m} (h : b.Clear m) (i) :
    freq s b m i = (s.sound (i + b.cue m), 0) := by
  rw [freq, hb.charge_of_clear h, s.sound_add]
  exact Prod.ext (add_comm ..) (add_zero _)

theorem soft_clear (hb : b.Valid s) {m} (h : b.Clear m) (i) : (freq s b m i).2 = 0 :=
  congrArg Prod.snd (freq_clear hb h i)

theorem tine_clear (hb : b.Valid s) {m} (h : b.Clear m) (i) :
    b.tine s m (s.sound i) = Soft.lab s (i + b.cue m) :=
  congrArg s.frame.lab (freq_clear hb h i)

theorem hard_of_sector (hb : b.Valid s) {m : Ink b.Wave} (hm : m.card ≤ s.storeCap)
    (sec : b.Sector s m) (h : ¬ b.Clear m) (i) : (freq s b m i).2 ≠ 0 := by
  rw [freq, Prod.snd_add, add_zero]
  exact mt (hb.clear_of_sector sec hm) h

namespace Press
variable (z : Press s c b G n σ)

open Classical in
/-- Overlap part of the metric difference at one slip. -/
def softGap (x : Slip b σ) : MF :=
  if b.Clear x.1.2 then z.T.g 1 x.1.1 x.1.2 x.2 - z.T.g (-1) x.1.1 x.1.2 x.2 else 0

theorem softGap_pal :
    Palette (fee s) z.softGap ((rack b σ n).set ×ˢ Set.univ) := by
  classical
  have rows (e) :
      LiftsOn (fun y => z.T.g e y.1.1.1 y.1.1.2 y.1.2 y.2)
        (((rack b σ n).set ×ˢ Set.univ) ×ˢ Set.univ) :=
    z.story.metric.read e (.fst (.fst (.fst .id))) (.snd (.fst (.fst .id))) (.snd (.fst .id))
      (.snd .id) (fun _ h => h.1.1.1)
  constructor
  · change LiftsOn (fun y : Slip b σ × K4 => z.softGap y.1 y.2) _
    simp only [softGap, ite_apply, Pi.sub_apply]
    exact ((LiftsOn.id.fst.fst.snd).post z.hb.lifts_clear).if_then_else
      ((rows _).sub (rows _)) (.const 0)
  · intro x h X
    rw [softGap]
    split
    · exact ((z.story.metric.width 1 _ h.1.1 _ _).hol X).sub
        ((z.story.metric.width (-1) _ h.1.1 _ _).hol X)
    · exact Hol.const _

theorem softGap_tick {x : Slip b σ} (h : x.1 ∈ (rack b σ n).set)
    (hne : z.softGap x ≠ 0) : Soft.Tick s x.2 := by
  by_contra ht
  have zero (e) : z.T.g e x.1.1 x.1.2 x.2 = 0 :=
    not_ne_iff.mp fun g => ht (z.story.metric.fits e _ h.1 _ _ g).2
  simp [softGap, zero] at hne

theorem softGap_color {x : Slip b σ} (h : x.1 ∈ (rack b σ n).set) :
    Color s (x.2 + b.cue x.1.2) (z.softGap x) := by
  rcases x with ⟨⟨d,m⟩,i⟩
  by_cases clear : b.Clear m
  · have c := z.story.cell d h.1 m i
    have lit (e) : s.Lit (b.sites s) (Soft.lab s (i + b.cue m)) (z.T.g e d m i) := by
      rw [← tine_clear z.hb clear]
      exact (z.story.metric.cane e d h.1 m i).toLit
    refine ⟨fun hn => (z.softGap_tick h hn).add (tick_cue z.hb _), ?_, ?_, ?_, ?_⟩ <;>
      simp only [softGap, ite_eq_left clear]
    · exact fun X => (c.sym 1 X).sub (c.sym (-1) X)
    · exact (lit 1).flo.sub (lit (-1)).flo
    · intro t ht u
      have pt : Price 0 t :=
        (Price.ofNat 2).of_abs_le (by simpa using middle.small _ ht)
      have g : t ∈ s.garth :=
        ((Price.mon _).mul pt).mono (by xpay s.weight_pos [])
      have a (e) :=
        (lit e).soft (mul_zero _) _ _ g (z.bark.stage.wide _ _) u
      exact (a 1).sub (a (-1))
    · exact fun X hx => (c.soft (soft_clear z.hb clear i)).2.2 X (middle.small _ hx)
  · simp only [softGap, ite_eq_right clear]
    exact Color.zero _ _

/-- Combined mismatch at observed tone `j`. -/
def gather (j : Beat) : MF := fun X =>
  ∫ᶻ x, z.softGap (x,j - b.cue x.2) X ∂rack b σ n

theorem gather_term (j : Beat) :
    Palette (fee s) (fun x => z.softGap (x,j - b.cue x.2)) (rack b σ n).set :=
  z.softGap_pal.comp (.pair .id ((LiftsOn.const j).sub
    (LiftsOn.id.snd.post (z.hb.lifts_cue z.hs)))) fun _ h => ⟨h,trivial⟩

end Press

open Soft (TrackRules sight mid)

theorem zero_sight (t : TrackRules (Soft.pen s G)) (j) :
    sight s j (mid s G j 0) = 0 := by
  have r : Reg (0 : MF) := ⟨0,.mk (.const 0) (fun _ => Hol.const _)⟩
  have m : mid s G j 0 = 0 := by
    simpa only [zero_smul] using t.smul 0 _ _ r
  funext a
  simp [m, sight, Soft.pins, Soft.keep, Soft.mask]

namespace Palette

variable [GenericTheory] [IntegrationTheory]

theorem sight_rack (t : TrackRules (Soft.pen s G))
    {f : Rack b σ → MF} {w : ℝ} (h : Palette w f (rack b σ n).set) (j a) :
    sight s j (mid s G j (fun X => ∫ᶻ x, f x X ∂rack b σ n)) a =
      ∫ᶻ x, sight s j (mid s G j (f x)) a ∂rack b σ n := by
  simp only [rack, integralZ_prod]
  have outer : Palette w (fun d X => ∫ᶻ m, f (d,m) X ∂Ink.countZ b.Wave n)
      (degreeZ (Tag σ) n).set :=
    Palette.collect h
  have h₁ := (outer.comp (.val .id) (degree_bij _ _).mapsTo).sight_tally t j a
  refine h₁.trans (integralZ_congr fun d _ => ?_)
  have inn : Palette w (fun m : {m : Ink b.Wave // m.card ≤ n} => f (d.1,m.1)) Set.univ :=
    h.comp (.pair (.const d.1) (.val .id)) fun m _ => ⟨MI.mem_cap.mp d.2,m.2⟩
  exact inn.sight_tally t j a

end Palette

namespace Press
variable (z : Press s c b G n σ) [GenericTheory] [IntegrationTheory]

theorem gather_palette : Palette (fee s) z.gather s.beats.set :=
  Palette.collect (g := fun x => z.softGap (x.2,x.1 - b.cue x.2.2))
    (z.softGap_pal.comp (.pair (.snd .id)
      (.sub (.fst .id) (LiftsOn.id.snd.snd.post (z.hb.lifts_cue z.hs)))) fun _ h => ⟨h.2,trivial⟩)

theorem gather_color (j) : Color s j (z.gather j) := by
  refine (z.gather_term j).color fun x hx => ?_
  simpa only [sub_add_cancel] using z.softGap_color (x := (x,j - b.cue x.2)) hx

theorem gather_sight [ProfileTheory] [Soft.Edge] (j) :
    sight s j (mid s G j (z.gather j)) = (bill z.T n).jump j := by
  have t : TrackRules (Soft.pen s G) :=
    Soft.Edge.generic z.ready.valid_pen
      (z.calm.timber.valid.field.pen_gaussian z.calm.timber.gaussian (mon_pos _).ne')
  funext a
  unfold Bill.jump
  rw [bill_rack]
  refine ((z.gather_term j).sight_rack t j a).trans (integralZ_congr ?_)
  rintro ⟨d,m⟩ ⟨hd,_⟩
  suffices q : z.T.jump d m (j - b.cue m) =
      sight s j (mid s G j (z.softGap ((d,m), j - b.cue m))) from congrFun q.symm a
  rw [(z.story.cell d hd _ _).jump]
  by_cases h : b.Clear m
  · simp only [ite_eq_left h, sub_add_cancel, softGap]
  · simp only [ite_eq_right h, softGap, zero_sight t]

/-- No metric contributions from hard modes on the middle overlap. -/
def Turns : Prop :=
  ∀ e (x : Slip b σ), x ∈ (rolls s b σ n).set → ¬ b.Clear x.1.2 →
    ∀ X, Soft.lane s X ∈ middle → z.T.g e x.1.1 x.1.2 x.2 X = 0

omit [IntegrationTheory] in
theorem gather_mid (h : z.Turns) (X) (hx : Soft.lane s X ∈ middle) :
    z.sheets.delta X = ∫ᶻ j, z.gather j X ∂s.beats := by
  change send s n z.v (z.T.g 1) X - send s n z.v (z.T.g (-1)) X = _
  rw [send_term, send_term, ← integralZ_sub]
  refine Eq.trans ?_ (rolls_shift (z.softGap_pal.liftsAt X)
    (fun x hw i g => full (z.softGap_tick (x := (x,i)) hw (fun u => g (congrFun u X))))
    (fun x => b.cue x.2)
    (LiftsOn.id.snd.post (z.hb.lifts_cue z.hs))
    (fun _ _ => full (tick_cue z.hb _)))
  refine integralZ_congr fun x hw => ?_
  unfold term softGap
  split
  · rename_i hc
    rw [plume_clear z.valid hc, one_smul, one_smul]
    rfl
  · rename_i hc
    rw [h _ x hw hc X hx, h _ x hw hc X hx, sub_self]
    rfl

theorem seam [ProfileTheory] [Soft.Edge] (h : z.Turns) :
    z.sheets.Seam G z.gather where
  palette := z.gather_palette
  color j _ := z.gather_color j
  together := z.gather_mid h
  seam j _ := by
    rw [z.gather_sight]
    refine (z.gear.jump j).mono (mul_le_mul_of_nonneg_right (by norm_num) ?_)
    simp only [Chamber.p, Year.p, Fin.val_zero, pow_zero, mul_one]
    xpay s.weight_pos [z.currency.future, z.currency.advance]

end Press

/-! ## Slot accounts

Index a slot by the tested letter: thus a contribution at
letter `a`'s *opposite* frequency is entered in `due a`.
This convention means the payment uses `strike a`.
The offset in `due` is still signed with the frequency of
the *defect* (not the test), after adding in the test's base
frequency.

We compute the Gear payment: through high error it is
strike convolved with due, by adding one letter to the shelf,
then controlling the loss of one degree at the cap.
-/

namespace Press

variable (z : Press s c b G n σ)

open Classical in
def part (a : Atom b) (x : Rack b σ) (j : Beat) : KC :=
  if b.Clear (x.2 + {a}) ∧ j.1 = 0 then
    z.T.sec x.1 x.2 (j - b.cue (x.2 + {a}))
  else 0

def due (a : Atom b) (j : Beat) : KC :=
  ∫ᶻ x, z.part a x j ∂rack b σ n

structure CalmBeat (s : Stage) (j : Beat) : Prop where
  tick : Soft.Tick s j
  slow : j.1 = 0

theorem CalmBeat.zero : CalmBeat s 0 :=
  ⟨Stage.allows_zero,rfl⟩

theorem CalmBeat.mem {j} (h : CalmBeat s j) : j ∈ s.beats.set :=
  (full h.tick).mem_beats le_rfl

theorem CalmBeat.sub {i j} (h : CalmBeat s i) (g : CalmBeat s j) : CalmBeat s (i-j) :=
  ⟨h.tick.sub g.tick, by rw [Prod.fst_sub, h.slow, g.slow, sub_zero]⟩

theorem part_fits {a x j} (hx : x ∈ (rack b σ n).set) (h : z.part a x j ≠ 0) :
    x.2.card ≤ x.1.size ∧ CalmBeat s j := by
  rw [part] at h
  split at h
  · rename_i g
    obtain ⟨h₁,h₂⟩ := (z.story.cell _ hx.1 _ _).fits h
    exact ⟨h₁, by simpa only [sub_add_cancel] using h₂.add (tick_cue z.hb (x.2 + {a})), g.2⟩
  · exact (h rfl).elim

theorem due_calm {a j} (h : z.due a j ≠ 0) : CalmBeat s j := by
  by_contra bad
  refine h ((integralZ_congr (g := fun _ => 0) fun _ hx => ?_).trans (integralZ_zero _))
  exact not_ne_iff.mp fun g => bad (z.part_fits hx g).2

theorem lifts_part {A R : Type} [Reps A R] {U : Set A}
    {a : A → Atom b} {x : A → Rack b σ} {j : A → Beat}
    (ha : LiftsOn a U) (hx : LiftsOn x U)
    (h : Set.MapsTo x U (rack b σ n).set)
    (hj : LiftsOn j U) :
    LiftsOn (fun t => z.part (a t) (x t) (j t)) U := by
  classical
  have hm := hx.snd.ms_add ha.ms_singleton
  have off := hj.sub (hm.post (z.hb.lifts_cue z.hs))
  exact ((hm.post z.hb.lifts_clear).and (hj.fst.eq (.const 0))).if_then_else
    (liftsOn_reel hx.fst (fun _ ht => (h ht).1)
      fun d hd => (hx.snd.pair off).post (z.story.sec d hd)) (.const 0)

omit [Request] [Design] [Forecast] in
theorem size_cost (a : Atom b) : (cost b a : Degree σ).size = 1 := by
  simp [cost, Degree.ofToken]

variable [GenericTheory]

theorem lifts_due : Lifts (Function.uncurry z.due) :=
  LiftsOn.integralZ_finite
    (z.lifts_part (.fst (.fst .id)) (.snd .id) (fun _ h => h.2) (.snd (.fst .id)))

private def tail (a : Atom b) (k : Beat) (x : Rack b σ) : KC :=
  ∫ᶻ j, z.r.strike a j * z.part a x (k-j) ∂s.beats

omit [GenericTheory] in
private theorem tail_lifts (a k) :
    LiftsOn (fun y => z.r.strike a y.2 * z.part a y.1 (k-y.2)) (rolls s b σ n).set :=
  ((LiftsOn.const a).pair (.snd .id) |>.post z.strike).mul
    (z.lifts_part (.const _) (.fst .id) (fun _ h => h.1) (.sub (.const k) (.snd .id)))

private theorem tail_total (a k) :
    integralZ (rack b σ n) (z.tail a k) =
      ∫ᶻ j, z.r.strike a j * z.due a (k-j) ∂s.beats := by
  unfold tail
  rw [integralZ_swap_finite]
  · exact integralZ_congr fun j _ => integralZ_csmul _ (z.r.strike a j) _
  · exact z.tail_lifts a k

section
omit [GenericTheory]

private theorem tail_card {a k x} (hx : x ∈ (rack b σ n).set) (h : z.tail a k x ≠ 0) :
    x.2.card ≤ x.1.size := by
  by_contra bad
  refine h ((integralZ_congr (g := fun _ => 0) fun _ _ => mul_eq_zero_of_right _ ?_).trans
    (integralZ_zero _))
  exact not_ne_iff.mp fun g => bad (z.part_fits hx g).1

private theorem pay_tail (a : Atom b) {d : Degree σ} (hd : d.size < n) (m)
    {k : Beat} (hk : k.1 = 0) :
    z.T.pay (d + cost b a) (m + {a}) (k - b.cue (m + {a})) a = z.tail a k (d,m) := by
  rw [z.story.pay a d hd, sub_add_cancel]
  by_cases hc : b.Clear (m + {a})
  · rw [ite_eq_left ⟨hc,hk⟩]
    refine integralZ_congr fun j _ => ?_
    by_cases h : z.r.strike a j = 0
    · simp only [h, zero_mul]
    · rw [part, ite_eq_left ⟨hc, by rw [Prod.fst_sub, hk, z.slow a j h, sub_zero]⟩, sub_right_comm]
  · rw [ite_eq_right fun g => hc g.1]
    simp [tail, part, hc]

end

private def tailLow (a : Atom b) (k : Beat) (x : Rack b σ) : KC :=
  if x.1.size < n then z.tail a k x else 0

private theorem lifts_tailLow (a k) : LiftsOn (z.tailLow a k) (rack b σ n).set :=
  LiftsOn.if_then_else
    (liftsOn_reel (f := fun d _ => d.size < n) (.fst .id) (fun _ h => h.1) fun _ _ => .const _)
    (.integralZ_finite (z.tail_lifts a k)) (.const _)

private theorem pay_integral (a : Atom b) {k : Beat} (hk : k.1 = 0) :
    (bill z.T n).pay k a = integralZ (rack b σ n) (z.tailLow a k) := by
  rw [Bill.pay, bill_rack]
  symm
  refine rack_counts.reindex rack_counts (e := fun x => (x.1 + cost b a,x.2 + {a}))
    (z.lifts_tailLow a k) ?_ ?_ ?_ ?_ ?_
  · exact .pair (liftsOn_reel (f := fun d _ => d + cost b a) (.fst .id)
      (fun _ h => h.1) fun _ _ => .const _) (.ms_add (.snd .id) (.const _))
  · exact fun _ _ _ _ h => Prod.ext
      (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))
  · rintro ⟨d,m⟩ _ h
    have hd : (d + cost b a).size ≤ n := h.1
    rw [MI.size_add, size_cost] at hd
    exact (ite_eq_left (show d.size < n from hd)).trans (z.pay_tail a hd m hk).symm
  · intro x hx h
    rw [tailLow]
    split
    · rename_i hlt
      by_contra ne
      apply h
      constructor
      · change (x.1 + cost b a).size ≤ n
        rw [MI.size_add, size_cost]
        exact hlt
      · change (x.2 + {a}).card ≤ n
        rw [Multiset.card_add, Multiset.card_singleton]
        exact lt_of_le_of_lt (z.tail_card hx ne) hlt
    · rfl
  · rintro ⟨d,m⟩ ⟨hd,hm⟩ h
    change d.size ≤ n at hd
    change m.card ≤ n at hm
    by_contra ne
    obtain ⟨ha,le⟩ := z.story.pay_shape a d hd m _ ne
    obtain ⟨d',rfl⟩ := exists_add_of_le le
    obtain ⟨m',rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [MI.size_add, size_cost] at hd
    rw [Multiset.card_cons] at hm
    exact h ⟨(d',m'),⟨show d'.size ≤ n by omega, show m'.card ≤ n by omega⟩,
      Prod.ext (add_comm ..) ((add_comm ..).trans (Multiset.singleton_add ..))⟩

theorem lifts_pay {k} (hk : CalmBeat s k) : Lifts (fun a => (bill z.T n).pay k a) := by
  rw [funext fun a => z.pay_integral a hk.slow]
  refine LiftsOn.integralZ_finite ?_
  refine LiftsOn.if_then_else
    (liftsOn_reel (f := fun d _ => d.size < n) (.fst (.snd .id))
      (fun _ h => h.2.1) fun _ _ => .const _)
    (.integralZ_finite ?_) (.const _)
  exact ((LiftsOn.id.fst.fst.pair (.snd .id)).post z.strike).mul
    (z.lifts_part (.fst (.fst .id)) (.snd (.fst .id)) (fun _ h => h.1.2)
      (.sub (.const k) (.snd .id)))

omit [GenericTheory] in
theorem price_strike (a j) : Price 0 (z.r.strike a j) := by
  have le : 0 ≤ s.fy (0.9*s.cost) + 0 := by xpay s.weight_pos []
  exact ((z.report.basic.strike a).apply j).mono le

private theorem tail_price (a k) (x) (hx : x ∈ (rack b σ n).set) (hd : x.1.size = n) :
    Price ((60 * c.p + x.2.card*s.volume) - s.fy (70*s.b')) (z.tail a k x) := by
  refine Stage.price_beats ((z.tail_lifts a k).comp (.pair (.const x) .id)
    (fun _ h => ⟨hx,h⟩)) fun j _ => ?_
  rw [part]
  split
  · simpa only [zero_add] using (z.price_strike a j).mul (z.top _ hd _ _)
  · rw [mul_zero]
    exact .zero

/-- The payment identity with top-degree error. -/
theorem pay_convolution (a) {k} (hk : CalmBeat s k) :
    Price (60 * c.p - s.fy (70*s.b'))
      ((bill z.T n).pay k a - (∫ᶻ j, z.r.strike a j * z.due a (k-j) ∂s.beats)) := by
  rw [← z.tail_total, z.pay_integral a hk.slow, ← integralZ_sub]
  refine price_rack z.hb ((z.lifts_tailLow a k).sub
    (.integralZ_finite (z.tail_lifts a k))) fun x hx => ?_
  rw [tailLow]
  split
  · rw [tail, sub_self]
    exact .zero
  · rename_i h
    rw [zero_sub, sub_add_eq_add_sub]
    exact (z.tail_price a k x hx (le_antisymm hx.1 (not_lt.mp h))).neg

end Press

/-! ## Bootstrapping the accounts -/

namespace Press
variable (z : Press s c b G n σ)

/-- Inductive hypothesis: price on slots, middle mismatch and density. -/
structure Level (p : ℝ) : Prop extends z.sheets.Paid p where
  slots (a k) : Price p (z.due a k)

variable {z} {p q : ℝ}

theorem Level.mono (h : z.Level p) (le : q ≤ p) : z.Level q :=
  ⟨h.toPaid.mono le, fun a k => (h.slots a k).mono le⟩

variable (z)

/-- Dominant part of a slot payment. -/
def cash (a : Atom b) (k : Beat) : KC :=
  z.r.strike a 0 * z.due a k

include z in
/-- Useful room for fee changes in the bootstrap. -/
theorem room : s.fy (s.v 232) ≤ 0.01 * c.p := by
  simp only [Chamber.p, Year.p, Fin.val_zero, pow_zero, mul_one]
  xpay s.weight_pos [z.currency.future, z.currency.advance]

variable [GenericTheory]

theorem start [IntegrationTheory] : ∃ p, z.Level p := by
  obtain ⟨p,hp⟩ := z.ready.start
  obtain ⟨q,hq⟩ := (compactZ_tabular.prod s.beats.compact_set).exists_price_image
    (z.lifts_due.restrict _)
  refine ⟨min p q, hp.mono (min_le_left _ _), fun a k => ?_⟩
  by_cases h : z.due a k = 0
  · rw [h]
    exact .zero
  · exact (hq (a,k) ⟨trivial,(z.due_calm h).mem⟩).mono (min_le_right _ _)

theorem lifts_cash : Lifts (Function.uncurry z.cash) :=
  ((LiftsOn.id.fst.pair (.const 0)).post z.strike).mul z.lifts_due

theorem price_beats_off {k} (hk : k ∈ s.beats.set) {f : Beat → KC}
    (lf : LiftsOn f s.beats.set)
    (h : ∀ i ∈ s.beats.set, i ≠ k → Price p (f i)) :
    Price (p - s.fy (70*s.b')) ((∫ᶻ i, f i ∂s.beats) - f k) := by
  classical
  let g (i) := if i = k then f k else 0
  have gk : integralZ s.beats g = f k :=
    (s.counts_beats.single hk fun _ _ ne => ite_eq_right ne).trans (ite_eq_left rfl)
  rw [← gk, ← integralZ_sub]
  have lg : LiftsOn g s.beats.set :=
    (LiftsOn.id.eq (.const k)).if_then_else (.const _) (.const _)
  refine Stage.price_beats (lf.sub lg) fun i hi => ?_
  unfold g
  split
  · subst i; rw [sub_self]; exact .zero
  · rw [sub_zero]; apply h i hi; assumption

omit [GenericTheory] [Request] [Design] [Forecast] [Zoom] in
theorem triangle {V : Type} [AddCommGroup V] [Prices V] [PriceGroup V] {x y v : V}
    (h : Price p (x-y)) (g : Price p (y-v)) : Price p (x-v) := by
  simpa only [sub_add_sub_cancel] using h.add g

variable {z}

theorem Level.pay (hz : z.Level p) (hp : p ≤ 40.6 * c.p) (a) {k} (hk : CalmBeat s k) :
    Price (p + s.fy (s.v 231.39)) ((bill z.T n).pay k a - z.cash a k) := by
  have drop := price_beats_off (CalmBeat.zero (s := s)).mem
    (f := fun j => z.r.strike a j * z.due a (k-j))
    (((LiftsOn.const a).pair .id |>.post z.strike).mul
      (((LiftsOn.const a).pair ((LiftsOn.const k).sub .id)).post z.lifts_due))
    (fun _ _ ne => (z.report.strike a _ ne).mul (hz.slots a _))
  rw [sub_zero] at drop
  refine triangle ((z.pay_convolution a hk).mono ?_) (drop.mono ?_)
  · have fees : s.fy (s.v 231.39) + s.fy (70*s.b') ≤ s.fy (s.v 232) := by
      xpay s.weight_pos []
    linarith only [fees, hp, z.room, show 0 ≤ s.fy (s.v 232) by xpay s.weight_pos []]
  · rw [add_comm _ p, add_sub_assoc]
    exact add_le_add_right (by xpay s.weight_pos []) _

end Press

/-! ## Recognizing slots -/

section
omit [Request] [Design] [Forecast]

theorem twin_twin (a : Atom b) : b.twin (b.twin a) = a :=
  Prod.ext (neg_neg _) rfl

theorem word_twin (a : Atom b) : Ink.word {b.twin a} = -Ink.word {a} := by
  simpa only [Ink.flip_singleton, Book.twin] using Ink.word_flip ({a} : Ink b.Wave)

theorem letter_twin (a : Atom b) : b.letterFreq (b.twin a) = -b.letterFreq a := by
  rw [← b.charge_singleton (b.twin a), word_twin, b.charge_neg, b.charge_singleton]

theorem clear_twin (a : Atom b) : b.Clear ({b.twin a}+{a}) :=
  .of_zero (by rw [Ink.word_add, word_twin, neg_add_cancel])

end

theorem alias_freq (hb : b.Valid s) {a m} (h : b.Clear (m+{a})) (i) :
    freq s b m i = b.letterFreq (b.twin a) + (s.sound (i + b.cue (m+{a})),0) := by
  rw [letter_twin, eq_neg_add_iff_add_eq, ← freq_clear hb h]
  rw [freq, freq, Ink.word_add, b.charge_add, b.charge_singleton, ← add_assoc, add_comm
    (b.letterFreq a)]

theorem alias_plume {v : Speed b} {l} (hv : v.Valid s l) {a m}
    (h : b.Clear (m+{a})) (X) :
    plume s v m X = plume s v {b.twin a} X := by
  apply mul_right_cancel₀ (show plume s v {a} X ≠ 0 from KC.phase_ne_zero _)
  rw [← plume_add, ← plume_add, plume_clear hv h, plume_clear hv (clear_twin _)]

theorem tone_liftsOn (s) {A R : Type} [Reps A R] {U : Set A} {j : A → Beat} {X : A → K4}
    (hj : LiftsOn j U) (hx : LiftsOn X U) :
    LiftsOn (fun t => tone s (j t) (X t)) U :=
  ((s.lifts_sound hj).mul (hx.linear s.frame.tLin)).phase

omit [Request] [Design] [Forecast] in
theorem lifts_twin : Lifts b.twin :=
  (LiftsOn.id.fst.standard (- ·)).pair LiftsOn.id.snd

namespace Press

variable (z : Press s c b G n σ)

open Classical in
/-- Hard slip contribution. -/
def hardTerm (e : ℤˣ) (x : Slip b σ) : MF :=
  if b.Clear x.1.2 then 0 else term s z.v z.D e x

/-- Hard part, for the half-sheet recovery. -/
def hard (e : ℤˣ) : MF := fun X =>
  ∫ᶻ x, z.hardTerm e x X ∂rolls s b σ n

/-- Modulated pin for testing with letter `a`. -/
def flag (a : Atom b) (X : K4) : KM :=
  plume s z.v {b.twin a} X • pin s G b (b.twin a) X

def page (a : Atom b) (j : Beat) (X : K4) : KM :=
  tone s j X • z.flag a X

/-- Net slot residual. -/
def pages (X : K4) : KM :=
  ∫ᶻ a, (∫ᶻ j, z.due a j • z.page a j X ∂s.beats) ∂tabZ (Atom b)

/-- An echo under the reading letter. -/
private def echo (X : K4) (a : Atom b) (x : Slip b σ) : KM :=
  let j := x.2 + b.cue (x.1.2 + {a})
  z.part a x.1 j • z.page a j X

open Classical in
private theorem echo_eq (X a d m i) :
    let j := i + b.cue (m + {a})
    z.echo X a ((d,m),i) =
      if b.Clear (m + {a}) ∧ j.1 = 0 then z.T.sec d m i • z.page a j X else 0 := by
  simp only [echo, part, add_sub_cancel_right]
  split
  · rfl
  · exact zero_smul _ _

include z in
theorem alias_slot {a m i j} (h : b.Clear (m + {a})) (hj : CalmBeat s j)
    (he : j = i + b.cue (m + {a})) :
    b.slot s (freq s b m i) = some (b.twin a,j) :=
  z.laws.slot_eq_some.mpr
    ⟨hj.slow,hj.tick.1,hj.mem,by rw [he, alias_freq z.hb h]⟩

omit [Request] [Design] [Forecast] in
theorem keep_smul (a : Fin 4) (p : K4 → KC) (f : MF) (X) :
    keepOff a (fun Y => p Y • f Y) X = p X • keepOff a f X := by
  ext i j : 1
  simp only [keepOff_apply, Matrix.smul_apply]
  split
  · exact (smul_zero _).symm
  · rfl

private theorem keep_silent {d m i e X}
    (hd : d.size ≤ n) (hm : m.card ≤ n) (hx : X ∈ zone s c e)
    (silent : z.T.sec d m i = 0) :
    keepOff 1 (z.hardTerm e ((d,m),i)) X = 0 := by
  by_cases h : b.Clear m
  · simp only [hardTerm, ite_eq_left h, keepOff_zero]; rfl
  simp only [hardTerm, ite_eq_right h]
  unfold term
  rw [keep_smul]
  suffices keepOff 1 (z.D e d m i) X = 0 by simp only [this, smul_zero]
  by_cases d0 : z.D e d m i = 0
  · rw [d0, keepOff_zero]; rfl
  have sec := (z.story.defect.cane e d hd m i).sector d0
  have hard := (z.story.cell d hd m i).hard
    (hard_of_sector z.hb (hm.trans z.store.le) sec h i)
  obtain ⟨_,q⟩ := hard
  split at q
  · exact q.2 e (zone_subset hx)
  · simpa only [silent, zero_smul, Pi.zero_apply] using q.1 e (zone_subset hx)

variable [GenericTheory]

private theorem echo_all {x : Slip b σ} {e X}
    (h : x.1 ∈ (rack b σ n).set) (hx : X ∈ zone s c e) :
    keepOff 1 (z.hardTerm e x) X =
      ∫ᶻ a, z.echo X a x ∂tabZ (Atom b) := by
  rcases x with ⟨⟨d,m⟩,i⟩
  have hd : d.size ≤ n := h.1
  have hm : m.card ≤ n := h.2
  by_cases silent : z.T.sec d m i = 0
  · rw [z.keep_silent hd hm hx silent]
    simp [z.echo_eq, silent, integralZ_zero]
  have cell := z.story.cell d hd m i
  have loud : (freq s b m i).2 ≠ 0 := fun g => silent (cell.soft g).1
  have hc : ¬ b.Clear m := fun g => loud (soft_clear z.hb g i)
  obtain ⟨_,q⟩ := cell.hard loud
  split at q
  · exact (silent q.1).elim
  rename_i a j st
  have tick := (cell.fits silent).2
  obtain ⟨buck,rel,_⟩ := z.laws.slot_cue
    (hm.trans_lt z.store) (cell.sector silent) (full tick) st
  have slow := (z.laws.slot_eq_some.mp st).1
  rw [tabInt_single (b.twin a)]
  · rw [echo_eq, ← rel, ite_eq_left ⟨buck,slow⟩]
    simp only [hardTerm, ite_eq_right hc]
    have pv := alias_plume z.valid buck X
    unfold term
    rw [keep_smul, q.1 e (zone_subset hx)]
    change plume s z.v m X •
      z.T.sec d m i • tone s j X • pin s G b a X = _
    rw [smul_comm (plume ..), smul_comm (plume ..), page, flag, pv, twin_twin]
  · intro a' ne
    rw [echo_eq]
    refine ite_eq_right fun ⟨h',s'⟩ => ?_
    have slot := z.alias_slot h' ⟨tick.add (tick_cue z.hb _),s'⟩ rfl
    have same : b.twin a' = a := congrArg Prod.fst (Option.some.inj (slot.symm.trans st))
    exact ne (same ▸ (twin_twin a').symm)

omit [GenericTheory] in
private theorem echo_tick (X a x) (hx : x.1 ∈ (rack b σ n).set) (h : z.echo X a x ≠ 0) :
    Soft.Tick s x.2 := by
  rcases x with ⟨⟨d,m⟩,i⟩
  refine ((z.story.cell d hx.1 m i).fits ?_).2
  intro g
  simp [z.echo_eq, g] at h

variable {X : K4} (lf : Lifts (fun a => z.flag a X))

include lf

omit [GenericTheory] in
private theorem lifts_echo :
    LiftsOn (fun y => z.echo X y.2 y.1)
      (((rack b σ n).set ×ˢ Set.univ) ×ˢ Set.univ) := by
  let S : Set (Slip b σ × Atom b) :=
    (((rack b σ n).set ×ˢ Set.univ) ×ˢ Set.univ)
  have hc : LiftsOn (fun y => y.1.2 + b.cue (y.1.1.2 + {y.2})) S :=
    (LiftsOn.id.fst.snd).add
      ((LiftsOn.id.fst.fst.snd.ms_add LiftsOn.id.snd.ms_singleton).post (z.hb.lifts_cue z.hs))
  exact (z.lifts_part (.snd .id) (.fst (.fst .id)) (fun _ h => h.1.1) hc).smul
    ((tone_liftsOn _ hc (.const X)).smul (LiftsOn.id.snd.post lf))

private theorem total_echo (a) :
    integralZ (rolls s b σ n) (z.echo X a) =
      ∫ᶻ j, z.due a j • z.page a j X ∂s.beats := by
  let m (x : Rack b σ) := x.2 + ({a} : Ink b.Wave)
  have lm : LiftsOn m (rack b σ n).set :=
    LiftsOn.id.snd.ms_add (.const _)
  refine (rolls_shift (s := s) (n := n) (f := z.echo X a)
    ((z.lifts_echo lf).comp (f := fun x => (x,a)) (.pair .id (.const a)) (fun _ h => ⟨h,trivial⟩))
    (fun x hx i h => full (z.echo_tick X a (x,i) hx h))
    (fun x => b.cue (m x))
    (lm.post (z.hb.lifts_cue z.hs))
    (fun x _ => full (tick_cue z.hb (m x)))).trans ?_
  simp only [m, echo, sub_add_cancel, integralZ_csmul_const, due]

omit [GenericTheory] [Request] [Design] [Forecast] lf in
theorem keep_integral {A : Type} (μ : MeasureZ A) (a : Fin 4) (f : A → MF) :
    keepOff a (fun Y => ∫ᶻ x, f x Y ∂μ) X = ∫ᶻ x, keepOff a (f x) X ∂μ := by
  ext i j : 1
  rw [int_entry, keepOff_apply, int_entry]
  by_cases h : i = a ∨ j = a
  · simp only [keepOff_apply, ite_eq_left h, integralZ_zero]
  · simp only [keepOff_apply, ite_eq_right h]

theorem hard_pages {e} (hx : X ∈ zone s c e) :
    keepOff 1 (z.hard e) X = z.pages X := by
  unfold hard
  rw [keep_integral (f := z.hardTerm e)]
  refine (integralZ_congr (μ := rolls s b σ n) fun x h => z.echo_all (x := x) h.1 hx).trans ?_
  rw [integralZ_swap_finite]
  · exact integralZ_congr fun a _ => z.total_echo lf a
  · exact (z.lifts_echo lf).mono fun _ h => ⟨⟨h.1.1,trivial⟩,trivial⟩

omit lf

theorem soft_sum (e) : z.sheets.D e - z.hard e = fun X =>
    ∫ᶻ x, (term s z.v z.D e x - z.hardTerm e x) X ∂rolls s b σ n := by
  funext X
  simp only [sheets, hard, Pi.sub_apply, send_term, integralZ_sub]

theorem keep_soft {e} (hx : X ∈ zone s c e) :
    keepOff 2 (z.sheets.D e - z.hard e) X = 0 := by
  rw [z.soft_sum, keep_integral (f := fun x => term s z.v z.D e x - z.hardTerm e x)]
  refine (integralZ_congr (g := fun _ => 0) ?_).trans (integralZ_zero _)
  rintro ⟨⟨d,m⟩,i⟩ hi
  by_cases h : b.Clear m
  · have g := ((z.story.cell d hi.1.1 m i).soft (soft_clear z.hb h i)).2.1 e
      (zone_subset hx)
    change keepOff 2 (z.D e d m i) X = 0 at g
    simp only [hardTerm, ite_eq_left h, sub_zero]
    unfold term
    rw [keep_smul, g, smul_zero]
  · simp only [hardTerm, ite_eq_right h, sub_self, keepOff_zero]
    rfl

abbrev spreadZ (s : Stage) (b : Book) : MeasureZ (Atom b × Beat) :=
  (tabZ (Atom b)).prod s.beats

omit [GenericTheory] in
theorem pages_spread : z.pages X =
    ∫ᶻ x, z.due x.1 x.2 • z.page x.1 x.2 X ∂spreadZ s b := by
  rw [spreadZ, integralZ_prod]; rfl

omit [GenericTheory] in
theorem atoms_card (hb : b.Valid s) : Price (-s.volume) (tabCard (Atom b)) := by
  have h : Price 0 (tabCard ℤˣ) := by rw [tabCard_fintype]; exact Price.natCast _
  rw [tabCard_prod]
  simpa only [zero_add] using h.mul hb.wave_card

include lf in
theorem pages_price {p q}
    (hp : ∀ a j, Price p (z.due a j)) (hq : ∀ a, Price q (z.flag a X)) :
    Price (-s.volume + -s.fy (70*s.b') + (p+q)) (z.pages X) := by
  rw [z.pages_spread]
  apply price_integralZ_finite
  · rw [MeasureZ.prod_mass, tabZ_mass]
    exact (atoms_card z.hb).mul s.price_beats_mass
  · exact (z.lifts_due.restrict _).smul
      ((tone_liftsOn s (.snd .id) (.const X)).smul (LiftsOn.id.fst.post lf))
  · exact fun x _ => (hp _ _).smul
      (by simpa only [zero_add, page] using (price_tone s x.2 X).smul (hq x.1))

end Press

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery
