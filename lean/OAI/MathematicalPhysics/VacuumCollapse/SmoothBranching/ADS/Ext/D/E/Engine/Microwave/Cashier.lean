module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Wallet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Power
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowPurse

/-!
# Reserve accounting and star-bank solvency

Part of the axial jet prescription (ADS dann; cf F D7).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

/-! ## Accounts: Reserve accounting -/

/-!
"Reserve accounting" proves that the mask-emitter recipes meet
leg-by-leg launch standards, at specified prices. Then in "Cashier"
we formulate the billing facts we need about these launches
(Market + Paid); given them, collecting our recipes at all dates
yields a Stable star program.
-/

section Accounts

open Place Aurora Latch Reserve

variable [Request] [Design] [Forecast] [Zoom]

abbrev Q (b : Book) := b.d - Depth.pitch b.yr.x

variable {b : Book} (a : Atlas b) (d : Date b.page)

def beta (c : a.Cell) := (a.lensAt c).tc.ratio / (a.lensAt c).A

abbrev balance := a.scale ^ 4 / 2

abbrev owe := (Rung.order - 1 : ℝ) * b.flameLeaf d.val

/-- Multiplier per participant in a packet, to pay for putting
its responses into the gain normalization. Product is the balance. -/
def credit (i : Part) :=
  if i = dims.mark then balance a / mon (owe d) else mon (b.flameLeaf d.val)

/-- Corresponding price. Marker leg compensates all the others. -/
def principal (i : Part) :=
  if i = dims.mark then 4 * Q b - owe d else b.flameLeaf d.val

/-- Price including the signal, given request price q. -/
def face (q : ℝ) (i) := principal d i + share b q i

lemma rates (hf : 0 < b.f) : Display.Rates b where
  narrow := by eprice [hf]
  head := by eprice [hf]
  bill := by eprice [hf]
  spot := by eprice []
  box := by eprice [hf]

lemma loss_le (hf : 0 < b.f) : loss b ≤ 0.01 * b.i 10 := by
  unfold loss
  eprice [hf]

lemma loss_covered (hf : 0 < b.f) : loss b ≤ 4 * Q b :=
  (loss_le hf).trans (by eprice [hf])

open Finset

lemma rest_owe :
    ((#(univ.erase dims.mark) : ℕ) : ℝ) * b.flameLeaf d.val = owe d := by
  rw [card_erase_of_mem (mem_univ _), Nat.cast_sub (card_pos.mpr ⟨dims.mark, mem_univ _⟩),
    card_univ, ZMod.card, Nat.cast_one]
  rfl

lemma principal_sum : ∑ i, principal d i = 4 * Q b := by
  have t : ∀ i ∈ univ.erase dims.mark, principal d i = b.flameLeaf d.val :=
    fun _ h => ite_eq_right (mem_erase.mp h).1
  rw [← add_sum_erase _ _ (mem_univ dims.mark), sum_congr rfl t, sum_const,
    nsmul_eq_mul, rest_owe, principal, ite_eq_left rfl, sub_add_cancel]

lemma face_sum (q : ℝ) :
    ∑ i, face d q i = 4 * Q b + (q - loss b) := by
  simp [face, sum_add_distrib, principal_sum, share]

lemma face_tick {q} (hf : 0 < b.f) :
    q - owe d ≤ face d q dims.mark := by
  rw [face, principal, share, ite_eq_left rfl, ite_eq_left rfl]
  linarith only [loss_covered hf]

lemma face_other {i q} (ne : i ≠ dims.mark) :
    face d q i = b.flameLeaf d.val := by
  simp [face, principal, share, ne]

omit [Request] [Design] [Forecast] in
lemma mon_pow (p : ℝ) (n : ℕ) : mon p ^ n = mon (n * p) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, mon_add]

lemma credit_prod : ∏ i, credit a d i = balance a := by
  have t : ∀ i ∈ univ.erase dims.mark, credit a d i = mon (b.flameLeaf d.val) :=
    fun _ h => ite_eq_right (mem_erase.mp h).1
  rw [← mul_prod_erase _ _ (mem_univ dims.mark), prod_congr rfl t, prod_const,
    mon_pow, rest_owe, credit, ite_eq_left rfl, div_mul_cancel₀ _ (mon_pos _).ne']

omit [Request] [Design] [Forecast] in
lemma exact_two : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (show (2 : ℝ) ≠ 0 by norm_num)

lemma balance_exact (t : a.Tariff) :
    ExactPrice (4 * Q b) (balance a) := by
  simpa using (t.scale.pow 4).div exact_two

lemma credit_exact (t : a.Tariff) (i) :
    ExactPrice (principal d i) (credit a d i) := by
  unfold principal credit
  split
  · exact (balance_exact a t).div (.mon _)
  · exact .mon _

lemma ratio_exact (h : a.Venue) (c) : ExactPrice 0 (a.lensAt c).tc.ratio := by
  obtain ⟨l, u⟩ := abs_le.mp (h.lit c).fair.ratio
  refine ⟨exact_two.price.of_abs_le ?_, (exact_two.inv.low.of_abs_le ?_).mono (by simp)⟩
  · rw [abs_of_pos (show (0 : K) < 2 by norm_num), abs_le]; constructor <;> linarith only [l, u]
  · apply le_trans _ (le_abs_self _)
    norm_num
    linarith only [l]

lemma beta_exact (h : a.Venue) (t : a.Tariff) (c) :
    ExactPrice 0 (beta a c) := by
  simpa [beta] using (ratio_exact a h c).div (t.A c)

lemma beta_lifts (t : a.Tariff) (v : a.View) :
    Lifts (beta a) :=
  v.ratio.div v.A fun c _ => (t.A c).low.ne_zero

/-- Margin for angle booking at cell centers. -/
def Apron :=
  ∃ f : a.Cell → K,
    Lifts f ∧ Price 0 f ∧
    (∀ c, f c ≠ 0 → Age.Ap b (d.val + 0.85) (a.y c)) ∧
    (∀ c, Age.Ap b (d.val + 0.75) (a.y c) → f c = 1)

variable {a d}

structure Solvent (r : Reserve a d) : Prop where
  fee : r.fee = principal d
  purse : r.purse = balance a
  beta : r.beta = beta a
  small : Small r.stencil

section
variable [FrameTheory] {roll} {s : Sprite b roll} {o : Assay} {tests}
  (rect : a.Record s o tests)
include rect

/-- Installing the reserve: stencil, pixel masks, etc., within budget. -/
theorem paid [Elastic.Symbol.Quill] [TestLaw] [Tree.Theory] [IntegrationTheory]
    (ho : o.star = slide) (h : Pane a) (u : Apron a d) :
    ∃ r : Reserve a d, Solvent r := by
  obtain ⟨S, hS⟩ := exists_small h
  obtain ⟨f, l, p, m, g⟩ := u
  have v := beta_exact a rect.toVenue rect.tariff
  refine ⟨{ fee := principal d
            base := credit a d
            price := fun i => (credit_exact a d rect.tariff i).price
            apron := f
            apron_lift := l
            apron_price := p
            apron_book := m _
            apron_one := g _
            stencil := S
            rates := rates h.pos
            beta := beta a
            beta_exact := v
            ready := fun hc => Display.ready (rates h.pos) rect ho (fun j => rect.star j hc)
            lift := fun j z => Display.mask_lifts j _ _ rect ho z
              ((beta_lifts a rect.tariff rect.view).mono (Set.subset_univ _))
              (fun c _ => v c) (fun _ hc k => rect.star k hc) },
          rfl, credit_prod .., rfl, hS⟩

end

section
variable (d)
variable (p : Pixel b.page) (x : Chit b.page K)

/-- Slate on an encounter subset. -/
def roll (I : Finset Place.Part) :=
  ∑ i ∈ I, (ray d p i).put x

lemma roll_all : roll d p x univ = (ask d p).invoice x := by
  rw [Ask.invoice_eq, show (ask d p).carry x = 0 from rfl, sub_zero]
  rfl

lemma roll_half : roll d p x dims.half = (ask d p).half x := rfl

variable (I : Finset Place.Part)

lemma roll_far (r) (h : ∀ i ∈ I, r ≠ ray d p i) :
    roll d p x I r = 0 := by
  rw [roll, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => Pi.single_eq_of_ne (h i hi) _

lemma roll_ray {i} (hi : i ∈ I) :
    roll d p x I (ray d p i) = lid d p i x := by
  rw [roll, Finset.sum_apply, Finset.sum_eq_single_of_mem i hi]
  · exact Pi.single_eq_same _ _
  · exact fun j _ ne => Pi.single_eq_of_ne
      (fun (e : ray d p i = ray d p j) => ne (congrArg Ray.part e.symm)) _

lemma roll_ne {r} (ne : roll d p x I r ≠ 0) :
    ∃ i ∈ I, r = ray d p i := by
  by_contra! h
  exact ne (roll_far _ _ _ _ _ h)

lemma roll_owned : Slate.Owned (roll d p x I) (.star d p) := by
  intro r ne
  obtain ⟨_, _, rfl⟩ := roll_ne _ _ _ _ ne
  rfl

lemma roll_copy [Wire] : Slate.copy (roll d p x I) = 0 := by
  rw [Wire.law.copy_owned (roll_owned _ _ _ _)]
  rfl

lemma roll_fold {M : Type} [AddCommMonoid M]
    (f : Ray b.page → Chit b.page K → M) (hf : ∀ r, f r 0 = 0) :
    ∑ r, f r (roll d p x I r) =
      ∑ i ∈ I, f (ray d p i) (lid d p i x) := by
  symm
  refine Finset.sum_of_injOn (ray d p) (fun _ _ _ _ e => congrArg Ray.part e)
    (fun _ _ => mem_univ _) ?_ ?_
  · intro r _ h
    rw [roll_far d p x I r (fun i hi e => h ⟨i, hi, e.symm⟩)]
    exact hf r
  · intro i hi
    rw [roll_ray _ _ _ _ hi]

lemma roll_theme (c : a.Cell) (ξ u) :
    a.theme c (roll d p x I) ξ u =
      ∑ i ∈ I, a.note c (ray d p i) (lid d p i x) ξ u :=
  roll_fold d p x I (fun r y => a.note c r y ξ u) (by simp [Atlas.note])

variable [Wire] [FrameTheory] {r} {s : Sprite b r} {o : Assay} {tests}

/-- Invoice phase identity: at the whole star transaction, the sum of the
notes is just the bar, even before applying launch amplitudes. -/
lemma phase_paid (h : a.Record s o tests)
    (c) (hc : a.purpose c = .star d) (t k ξ u) :
    (∑ i, a.note c (ray d p i) (lid d p i (Latch.pack d t k)) ξ u) =
      a.bar c (node d p).job (k.1 * b.mz) ξ u := by
  have g := h.change (h.star p hc) (roll_owned d p (Latch.pack d t k) univ)
  rw [← roll_theme, g.copy_free (roll_copy ..), roll_all, Wire.law.rect_invoice,
    Wire.law.cash_invoice, mul_comm k.1]
  rw [show a.theme c 0 ξ u = 0 by simp [Atlas.theme, Atlas.note], zero_add,
    show Latch.pack d t k ((ask d p).node.date, .cash) = k.1 from
      congrArg Prod.fst (pack_pair d t k)]

end

namespace Reserve

abbrev stem (c : a.Cell) (p : Pixel b.page) (d : Date b.page) (i : Place.Part)
    (x : Chit b.page K) : Stem a :=
  (c, ray d p i, x)

variable [Wire]
variable {c : a.Cell} {p : Pixel b.page} {i : Place.Part} {x : Chit b.page K}

omit [Wire] in
lemma stem_page :
    (stem c p d i x).page = roll d p x {i} := by
  rw [roll, sum_singleton]
  rfl

lemma stem_copy : (stem c p d i x).word.2 = 0 := by
  change Slate.copy _ = 0
  rw [stem_page, roll_copy]

lemma stem_shear (q : Shear b.page) :
    q.b (stem c p d i x).word = 0 := by
  have h := q.hidden_of_not_cut (y := roll d p x {i}) (fun r t ht =>
    by_contra fun ne => (by cases ((roll_owned _ _ _ _ _ ne).symm.trans ht)))
  simp only [Stem.word, Stem.code, stem_page]
  simpa only [add_zero, map_zero] using h.b (a.lane c (.star d p)) 0

omit [Wire] in
lemma stem_shift (q : Shear b.page) (n : K) :
    (stem c p d i x).shift q n = stem c p d i x := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  change (ray d p i).shift 0 .knot (q.bump n _) x j = _
  rw [q.ray_apply, show q.dir (ray d p i).node.job = 0 from rfl,
    mul_zero, zero_mul, ite_self, add_zero]

variable {j : Jar b} (r : Reserve j.a d) (F : AXJet b.page)

lemma sample : Sample j (r.emit F i) := by
  rintro ⟨c, R, x⟩ u q l _ _ _
  by_cases h : ∃ p, R = ray d p i
  · obtain ⟨p, rfl⟩ := h
    let k := stem c p d i x
    exact (Slow.const (r.emit F i k u l)).congr (fun n _ => by
      change _ = KC.wave (n * (q.b k.word / _)) * r.emit F i (k.shift q n) u l
      unfold k
      rw [stem_shear, stem_shift, zero_div, mul_zero, KC.wave_zero, one_mul])
  · exact (Slow.const 0).congr fun n _ => by
      have e : r.emit F i (Stem.shift (c, R, x) q n) = 0 := by_contra fun ne =>
        h (r.is_ray F ne)
      simp [e]

omit [Wire] in
lemma support {k} (ne : r.emit F i k ≠ 0) :
    ∃ c p x, k = stem c p d i x ∧ r.Enabled c p F i x := by
  obtain ⟨c, R, x⟩ := k
  obtain ⟨p, e⟩ := r.is_ray F ne
  change R = _ at e
  subst R
  rw [emit_lamp] at ne
  exact ⟨_, _, _, rfl, r.enabled ne⟩

lemma copy_zero {k} (ne : r.emit F i k ≠ 0) :
    k.word.2 = 0 := by
  obtain ⟨_, _, _, rfl, -⟩ := r.support F ne
  exact stem_copy

/-! Offers for emitted recipes: call shape, cash budget. -/

lemma offers {w} {e : Age}
    (u : Kick.SetUp (e.program j.a) j.g w (r.emit F i))
    (cash : ∀ k, r.emit F i k ≠ 0 → k.bill = 0 ∨
      (Price (-w.time) (k.bill * b.cashUnit) ∧ ¬ w.axial)) :
    (e.showing j).Offers w (r.emit F i) := by
  refine ⟨u, fun {k} ne => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [r.copy_zero F ne]; exact fun _ => .zero
  · intro _ _ no; cases no
  · intro _ _ _
    rw [r.copy_zero F ne]
    exact ⟨fun _ f => (f rfl).elim, fun _ f => (f rfl).elim⟩
  · rcases cash k ne with g | g
    · rw [g, zero_mul]; exact .zero
    exact g.1
  · intro ax
    exact (cash k ne).resolve_right fun g => g.2 ax

omit [Wire]
lemma at_mark : r.emit F dims.mark = r.tick F := rfl

lemma free {k} (ne : r.emit 0 i k ≠ 0) : i ≠ dims.mark := by
  rintro rfl
  rw [at_mark, map_zero] at ne
  exact ne rfl

lemma dated {k} (ne : r.emit F i k ≠ 0) :
    (∃ p, k.r = ray d p i) ∧ (Latch.sign d k.x = 1 ∨ Latch.sign d k.x = -1) := by
  obtain ⟨_, _, _, rfl, e⟩ := r.support F ne
  exact ⟨⟨_, rfl⟩, e.permit.1.2.1⟩

end Reserve

/-- Certificate for applying this reserve. -/
structure Chest (j : Jar b) (r : Reserve j.a d) : Prop where
  pane : Pane j.a
  limit : KHuge j.g.limit
  solvent : Solvent r
  cash c p i x :
    (stem c p d i x : Stem j.a).bill =
      if i = dims.mark then (pair d x).1 else 0

namespace Chest

variable {j : Jar b} {r : Reserve j.a d} (h : Chest j r)
  {F : AXJet b.page} {e : Age}
include h

lemma gentle (he : e.Valid b) : Gentle b (e.widths b) :=
  ⟨(he.width_x h.pane.pos).1, (he.width_x h.pane.pos).2, (he.width_time h.pane.pos).2⟩

lemma zero_bill {i k} (hi : i ≠ dims.mark) (ne : r.emit F i k ≠ 0) :
    k.bill = 0 := by
  obtain ⟨_, _, _, rfl, -⟩ := r.support F ne
  rw [h.cash, ite_eq_right hi]

lemma free {i k} (ne : r.emit 0 i k ≠ 0) : k.bill = 0 :=
  h.zero_bill (r.free ne) ne

variable [MosaicLaw]

lemma near {k} (ne : r.tick F k ≠ 0) :
    ∃ p v, Focus j.a k.c p ∧ F v p ≠ 0 := by
  obtain ⟨_, _, _, rfl, t⟩ := r.support F ne
  obtain ⟨_, _, s⟩ := r.mark_near _ _ h.pane _ t.light
  exact ⟨_, _, s⟩

variable [BlinkLaw]

lemma idle [Wire] {w : Widths} (lo : b.blank ≤ w.x) (i) :
    (Age.idle.showing j).Offers w (r.emit 0 i) :=
  r.offers 0 (r.setUp (Age.idle_valid b) (Nat.zero_le _) h.pane h.solvent.small
    .zero lo (.inr rfl) _ _) (fun _ ne => .inl (h.free ne))

lemma blank_contract [Wire] [ElemTheory] (he : e.Valid b) (i) :
    (e.showing j).Contract (r.emit 0 i) := by
  have I := Age.idle_valid b
  have lo := (h.gentle I).1
  have n := h.pane.pos
  have v := he.from_idle.program I he n j.a
  exact ⟨r.offers 0
    (v.setUp (I.program_sound n _) (he.program_sound n _) n
      (hush h.pane) h.limit (h.idle lo i).setUp)
    (fun _ ne => .inl (h.free ne)), fun _ => r.sample _⟩

section
variable (he : e.Valid b) (hf : F.Ready j.a d e.t)
include he hf

lemma bill {k} (ne : r.tick F k ≠ 0) :
    k.bill ≠ 0 ∧ Price (-(e.widths b).time) (k.bill * b.cashUnit) := by
  obtain ⟨_, _, _, rfl, t⟩ := r.support F ne
  have ix := cartInt_pi.mp t.permit.1.1
  obtain ⟨x, y, -⟩ := r.marker _ _ hf.toValid h.pane (h.gentle he) t.purpose
    (cartInt_prod.mpr ⟨ix _, ix _⟩) t.light
  rw [h.cash, ite_eq_left rfl]
  exact ⟨x, y⟩

lemma contract [Wire] (le : e.j ≤ d.val) (i) :
    (e.showing j).Contract (r.emit F i) := by
  refine ⟨r.offers F (r.setUp he le h.pane h.solvent.small hf.toValid
    (h.gentle he).1 (.inl (h.gentle he)) i _) ?_, fun _ => r.sample _⟩
  intro k ne
  by_cases eq : i = dims.mark
  · subst i
    exact .inr ⟨(h.bill he hf ne).2, id⟩
  exact .inl (h.zero_bill eq ne)

variable [IntegrationTheory] {q} (hp : Price q F)
include hp

lemma face_price (i) : Price (face d q i) (r.emit F i) := by
  rw [face, ← h.solvent.fee]
  exact r.emit_price hf.toValid h.pane (h.gentle he) hp i

lemma price : Price (q - owe d) (r.tick F) :=
  (h.face_price he hf hp _).mono (face_tick d h.pane.pos)

end

lemma blank_price [IntegrationTheory] : Price (b.flameLeaf d.val) (r.emit 0) := by
  intro i
  by_cases eq : i = dims.mark
  · rw [eq, at_mark, map_zero]; exact .zero
  rw [← face_other (q := 0) d eq]
  exact h.face_price (Age.idle_valid _) .zero .zero _

end Chest

end Accounts

/-! ## Cashier: From moon-chip pricing to star-bank solvency -/

section Cashier

open Place Aurora Kiln
open Latch Reserve
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

/-! If we need the response, we're within the shutter. -/

section Shutter

variable {a : Atlas b}

lemma floor_zone (h : a.FieldOK) (d : Date b.page) (s)
    (g : a.Zone (.star d) s) :
    0.125 * b.δ ^ 2 ≤ a.depth s := by
  have j : (d.val : K) ≤ Rung.steps b.page :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ d.isLt)
  unfold Atlas.Zone at g
  have y := g.2
  split at y
  · exact y
  have one := ((khuge_iff h.pos.le).mpr h.long).one_lt.le
  exact mul_le_mul (by linarith only [y, j]) (le_mul_of_one_le_left (sq_nonneg _) one)
    (sq_nonneg _) (by linarith only [y, j])

lemma shutter (h : a.FieldOK) {d F t}
    (hf : AXJet.Ready a F d t) {v p} (w : Walk b p)
    (ne : F v p ≠ 0) : b.Shutter p := by
  obtain ⟨g, k⟩ := hf.band ne
  have y := floor_zone h d _ g
  have nz : b.δ ≠ 0 := (mon_pos _).ne'
  rw [Atlas.day, Atlas.depth, FieldData.depth, FieldData.day, sub_sub_cancel,
    div_mul_cancel₀ _ (mul_ne_zero h.pos.ne' (pow_ne_zero _ nz))] at y
  refine ⟨k.mono (mon_pos _).le (by norm_num), w.2, ?_⟩
  have l : 1e-20 * b.dial.Ldiam ≤ p 2 :=
    le_trans (by rw [Dial.Ldiam, ← mul_assoc]
                 exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) y
  rw [max_eq_right (sub_nonpos.mpr l)]
  exact .zero

end Shutter

open scoped ComplexConjugate

/-! Price after conjugating and removing axial mean. -/

section Projection

variable {a : Atlas b} {d : Date b.page} {F : AXJet b.page} {t}
    (hf : F.Ready a d t) (T : AXJet b.page) (v : K) (i : Slot b.page) (q : ℝ)
include hf

lemma double_price (p)
    (hp : Price q ((2 : K) • T v p i - F v p i)) :
    Price q ((T + star T) v p i - F v p i) := by
  have e : conj (F v p i) = F v p i := by
    apply KC.ext
    · simp
    · simp [hf.real]
  have g := exact_two.inv.price.smul (hp.add hp.conj)
  simp only [neg_zero, zero_add, two_smul, map_sub, map_add, e] at g
  convert g using 1
  change T v p i + conj (T v p i) - F v p i = _
  rw [KC.smul_def, KC.ofK_inv]
  push_cast
  ring

variable [IntegrationTheory] [GenericTheory]

lemma project (hp : ∀ p, Walk b p → Price q ((2 : K) • T v p i - F v p i))
    (hl : LiftsOn (fun p => (2 : K) • T v p i) {p | Walk b p})
    (p) (w : Walk b p) :
    Price q (feeZ b (T + star T) v p i - F v p i) := by
  let move z := SmoothBranching.ADS.Ext.T.Glide.slide 0 (zstep b * z) p
  have wm (z) : Walk b (move z) := by
    change _ ∧ _
    rw [show move z 3 = p 3 from add_zero _, show move z 2 = p 2 from add_zero _]
    exact w
  have lm : Lifts move := by
    refine (LiftsOn.const p).add (.pi fun j => ?_)
    fin_cases j
    · exact .const _
    · exact (LiftsOn.const _).mul LiftsOn.id
    · exact .const _
    · exact .const _
  have lt : Lifts (fun z => T v (move z) i) :=
    ((LiftsOn.const ((2 : K)⁻¹)).smul (hl.comp lm (fun _ _ => wm _))).congr
      fun _ _ => inv_smul_smul₀ exact_two.low.ne_zero _
  have lx : Lifts (fun z => (T + star T) v (move z) i - F v (move z) i) :=
    (lt.add lt.conj).sub (((LiftsOn.const v).pair lm).post (hf.page i).lift)
  have l := Wallet.price_unit (lx.mono (Set.subset_univ _))
    (fun z _ => double_price hf T v i q _ (hp _ (wm z)))
  rw [integralZ_sub, show integralZ unitZ (fun z => F v (move z) i) = 0 from hf.mean i v p,
    sub_zero] at l
  rw [feeZ, sub_right_comm]
  exact (double_price hf T v i q _ (hp _ w)).sub l

end Projection

variable [E.Size] {o : Office b}

/-- One test of a reserve. -/
structure Trial (o : Office b) where
  d : Date b.page
  r : Reserve o.a d
  chest : Chest o.toJar r
  e : Age
  valid : e.Valid b
  stage : e.stage ≠ .idle
  le : e.j ≤ d.val
  F : AXJet b.page
  ready : F.Ready o.a d e.t
  q : ℝ
  price : Price q F

namespace Trial
variable (t : Trial o)

abbrev batch : Batch o.a := t.r.emit t.F

lemma night : t.batch.Night t.d :=
  fun ne => t.r.dated t.F ne

lemma self : t.batch.Self := t.r.pair_emits t.ready.toValid

lemma good [MosaicLaw] [BlinkLaw] [Wire] : t.batch.Good o.toJar t.e :=
  t.chest.contract t.valid t.ready t.le

lemma bound [MosaicLaw] [BlinkLaw] [IntegrationTheory] :
    ∃ q, Price q t.batch :=
  ⟨Finset.univ.inf' Finset.univ_nonempty (face t.d t.q),
    fun i => (t.chest.face_price t.valid t.ready t.price i).mono
      (Finset.inf'_le _ (Finset.mem_univ i))⟩

abbrev plus (p : Pixel b.page) (x : Chit b.page K) :=
  (node t.d p).Dated x ∧ x (t.d, .head) = 1

def raw (v : K) (u : KV 4) (i) (c : o.a.Cell) (p) (x) :=
  if t.plus p x then t.batch.glint o t.d t.e.j c p x v u i else 0

def due (v : K) (u : KV 4) (i) (c : o.a.Cell) (p) (x) :=
  (2 : K) • t.raw v u i c p x

abbrev tally := t.batch.tally o t.d t.e.j
abbrev bid := t.batch.bid o 0 t.e.j

/-- Billing laws needed for the reserve. Reduction to doubled
individual pricing dealt with by these, including needed lift
and support as we reindex to open transactions. -/
structure Market : Prop where
  twice (v u) : Walk b u → feeZ b t.bid v u = feeZ b (t.tally + star t.tally) v u
  lift (v i p) : LiftsOn (fun z : (KV 4 × o.a.Cell) × Chit b.page K =>
      t.raw v z.1.1 i z.1.2 p z.2)
    ({z | Walk b z.1} ×ˢ gridZ.set)
  opens {v u i c p x} : Walk b u → CartInt x → t.raw v u i c p x ≠ 0 →
    t.r.Opens t.F c p x

end Trial

/-- One open, positive-head transaction within a trial. -/
structure Shot (o : Office b) extends Trial o where
  c : o.a.Cell
  p : Pixel b.page
  t : Setts
  tray : t ∈ r.tray.set
  k : Tones
  intK : CartInt k
  opens : r.Opens F c p (Latch.pack d t k)
  v : K
  u : KV 4
  walk : Walk b u

namespace Shot
variable (s : Shot o)

abbrev x := Latch.pack s.d s.t s.k
abbrev job := (node s.d s.p).job
abbrev key := leg s.c (moon s.d s.p) s.x
abbrev sample := (s.batch.focus s.c (moon s.d s.p) s.x).moonPack o s.e.j
abbrev output := s.sample.grit o.rig
abbrev bill (i) := s.due s.v s.u i s.c s.p s.x

abbrev X := b.ann.pocketChart s.u
abbrev momentum (r z : K) := (Ark.string b.yr b.ann s.u).draw r z 0
abbrev sky := Sky.rest s.v

/-- Doubled straight-jet pool. -/
def pool (r z) := b.dial.pi ^ 2 • (s.output Finset.univ).J s.sky (s.X, s.momentum r z)

abbrev u' := o.a.pull s.c s.u
abbrev fire := s.r.fire s.F s.c s.p s.v s.u' s.x
abbrev field := s.r.field s.c s.p s.t

lemma plus : s.toTrial.plus s.p s.x := ⟨pack_dated _ _ _ _, pack_sign ..⟩

lemma int : CartInt s.x :=
  pack_int _ _ _ (mem_gridBoxZ_set.mp s.tray).1 s.intK

lemma active (i) : s.batch i (s.key i) ≠ 0 := s.opens i

lemma enabled (i) : s.r.Enabled s.c s.p s.F i (lid s.d s.p i s.x) :=
  s.r.enabled (by rw [← strike_lamp]; exact s.opens i)

lemma purpose : o.a.purpose s.c = .star s.d := (s.enabled dims.mark).purpose

lemma works : o.a.works s.c s.job := s.chest.pane.venue.star s.p s.purpose

lemma white (i u) : s.batch i (s.key i) u 1 = 0 := by
  change s.r.strike _ _ _ _ _ _ _ = 0
  rw [strike_lamp, lamp_second]

/-- The bill (doubled as in Trial.due) is by grid extraction from the pool. -/
lemma bill_eq (i) : s.bill i = (Ark.grid b.yr).jet _ s.pool i := by
  rw [bill, Trial.due, Trial.raw, ite_eq_left s.plus, Batch.glint, bolt, Ark.straight]
  simp only [Ark.Grid.jet, Ark.Grid.double, Ark.Grid.sample, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [smul_comm (2 : K), smul_comm (2 : K), smul_smul (2 : K), mul_div_cancel₀ _ (by norm_num)]
  rfl

/-- Leading model: the content of the pole calculation. -/
structure Paid : Prop where
  support {i} : s.bill i ≠ 0 → b.Shutter s.u ∧ o.a.Close s.c s.u
  model : b.Shutter s.u → o.a.Close s.c s.u →
    ∀ r z, Price (Ark.step b.yr) r → Price (Ark.step b.yr) z →
      Price (s.q + 0.5 * b.i 10) (s.pool r z -
        (s.field r z / s.r.purse) • integralZ unitZ s.fire)

end Shot

/-- Ingredients of the power theorem, at a single honest office. -/
structure Cashier (o : Office b) : Prop where
  launch (d) : ∃ r : Reserve o.a d, Chest o.toJar r
  view : o.a.View
  balance : balance o.a ≠ 0
  phase (d c p) : o.a.purpose c = .star d → ∀ t k ξ u,
    (∑ i, o.a.note c (ray d p i) (lid d p i (Latch.pack d t k)) ξ u) =
      o.a.bar c (node d p).job (k.1 * b.mz) ξ u
  market (t : Trial o) : t.Market
  shot (s : Shot o) : s.Paid

namespace Cashier
variable (h : Cashier o) (t : Trial o) (v : K) (i : Slot b.page)

def wallet {u} (w : Walk b u) : Wallet t.r where
  pane := t.chest.pane
  view := h.view
  phase := h.phase t.d
  cash := by rw [t.chest.solvent.purse]; exact h.balance
  e := t.e
  valid := t.valid
  le := t.le
  F := t.F
  ready := t.ready
  q := t.q
  price := t.price
  v := v
  u := u
  shut := shutter t.chest.pane.venue.toFieldOK t.ready w
  z := i
  due := t.due v u i
  lift p := (LiftsOn.const _).smul (((h.market t).lift v i p).comp
    (((LiftsOn.const u).pair LiftsOn.id.fst).pair LiftsOn.id.snd)
    (fun _ ix => ⟨w, ix⟩))
  awake {c p x} ix ne := by
    have n : t.raw v u i c p x ≠ 0 := fun e => ne (by rw [Trial.due, e, smul_zero])
    have g : t.plus p x := by_contra fun e => n (ite_eq_right e)
    exact ⟨g.1, g.2, (h.market t).opens w ix n⟩
  pole {c p s k} hs ik op :=
    let a : Shot o := ⟨t, c, p, s, hs, k, ik, op, v, u, w⟩
    let g := h.shot a
    ⟨g.support, fun sh nu => ⟨a.pool, a.bill_eq i, g.model sh nu⟩⟩

lemma tally_eq (u) :
    (2 : K) • t.tally v u i =
      ∑ p, ∫ᶻ c, integralZ gridZ (t.due v u i c p) ∂tabZ _ := by
  simp only [Trial.tally, Batch.tally, Finset.smul_sum, ← integralZ_smul]
  rfl

variable [IntegrationTheory] [GenericTheory]
include h

lemma tally_lifts :
    LiftsOn (fun u => (2 : K) • t.tally v u i) {u | Walk b u} := by
  simp only [tally_eq]
  refine LiftsOn.sum fun p _ => LiftsOn.integralZ_finite ?_
  refine LiftsOn.integralZ ?_ (Wallet.grid_support (-b.i 2) ?_)
  · exact ((LiftsOn.const (2 : K)).smul ((h.market t).lift v i p)).mono
      (fun _ hw => ⟨hw.1.1, hw.2⟩)
  · intro z hz x ix ne
    exact ((h.wallet t v i hz.1).claim z.2 p x ix ne).price

variable [MosaicLaw] [BlinkLaw] [Ark.RootTheorem]

lemma tally_price (u) (w : Walk b u) :
    Price (t.q + b.i 8) ((2 : K) • t.tally v u i - t.F v u i) := by
  rw [tally_eq]
  exact (h.wallet t v i w).pay_price

lemma bid (u) (w : Walk b u) :
    Price (t.q + b.i 8) (feeZ b t.bid v u - t.F v u) := by
  rw [(h.market t).twice _ _ w]
  exact fun i => project t.ready _ _ _ _ (h.tally_price t v i) (h.tally_lifts ..) u w

variable [Wire] [ElemTheory]

theorem flame : ∃ s, Stable o s := by
  choose r g using h.launch
  let s : Flame o.a := ⟨fun d => (r d).emit 0, fun d => (r d).tick⟩
  have eq d F : s.act d F = (r d).emit F := by
    funext i
    unfold Flame.act
    split
    · subst i; rfl
    · exact ((r d).other F ‹_›).symm
  have night d F : Batch.Night ((r d).emit F) d :=
    fun ne => (r d).dated F ne
  have hollow d F : Batch.Hollow ((r d).emit F) d :=
    fun c p x t => (r d).hollow c p F t x
  refine ⟨s, fun d => map_zero (r d).tick,
    fun d => (g d).blank_price,
    fun d => (r d).pair_emits (AXJet.Valid.zero (w := Age.idle.widths b)),
    fun d _ => (g d).blank_contract,
    fun d i _ lo => (g d).idle lo i,
    fun d => night d _, fun d => hollow d _, fun {d} => (g d).free, ?_⟩
  intro d F e he stage le hf
  refine ⟨fun ne => ((g d).bill he hf ne).1, (g d).near, (g d).price he hf, ?_, ?_, ?_, ?_, ?_⟩
    <;> rw [eq]
  · exact (g d).contract he hf le
  · exact night d _
  · exact (r d).pair_emits hf.toValid
  · exact hollow d _
  · exact fun {q} hp v => h.bid ⟨d, r d, g d, e, he, stage, le, F, hf, q, hp⟩ v

end Cashier

section

variable [FrameTheory] [Elastic.Symbol.Quill] [TestLaw] [Tree.Theory]
  [IntegrationTheory] [Wire]

theorem cashier {roll} {s : Sprite b roll} {a : Assay} {tests}
    (h : o.a.Record s a tests)
    (star : a.star = slide) (pan : Pane o.a)
    (u : KHuge o.g.limit)
    (apron : ∀ d, Apron o.a d)
    (market : ∀ t : Trial o, t.Market)
    (pole : ∀ s : Shot o, s.Paid) :
    Cashier o where
  launch d := by
    obtain ⟨r, e⟩ := paid h star pan (apron d)
    exact ⟨r, pan, u, e, fun _ p i x =>
      Purse.cash_put (moon d p) (.inr rfl) i x⟩
  view := h.view
  balance := (balance_exact _ h.tariff).low.ne_zero
  phase d c p := phase_paid d p h c
  market := market
  shot := pole

end

end Cashier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
