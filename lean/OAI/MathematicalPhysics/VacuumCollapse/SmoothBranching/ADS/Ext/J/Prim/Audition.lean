module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim.Rejet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMADyeing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Seat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.PrismShape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Measuring a chord

ADS jbelt. Test and action readouts for the primitive interactions
(`Score` notation). In particular:

* `measure`: computation of the tested response from the actual
  (dressed) density and the measured actions, including handling
  approximation of either. Half-domain Green step and counterterms.
* Set up to compare to a hard combat (`Trial`), including geometry,
  effective frequencies, and correspondence of the slots. The
  combat signals/readouts are to be our approximants. Besides the
  combat results, what it takes to compare the calculations:
  * hard solver uniqueness or cost, applied to the difference;
  * a sparse sensitivity estimate for nonlinear sources.

The comparison is exact except when there's a soft return inside
the interaction (quartets). After specializing to
bonds (quartets), locks and probes, gives these parts of
`Prim.Responses`: see `quartet_of_fresh`, `unison_lock`,
`unison_probe`, `renders`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Pod Det Det.Code Soft
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom]

/-! ## Effective beat at soft return -/

namespace Score

variable [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {ι : Type} [Finite ι]
variable (S : Score s b ι)

/-- Whole interaction cue. -/
def cue := b.cue (S.ink war)

abbrev listenAt := ear S.cue

/-- The test field. -/
def probe := test s S.prism.G S.listenAt

/-- Orientation (half on which the Green measurement is done). -/
def sign : K := (S.side : ℤ)

theorem sign_pm : Sign S.sign := by
  unfold sign Sign
  rcases Int.units_eq_one_or S.side with e|e <;> simp [e]

theorem listenAt_zero : S.listenAt = 0 ↔ S.cue.1 = 0 := ear_zero_iff _

theorem neg_still : -still S.cue = S.listenAt :=
  Prod.ext rfl (neg_zero)

theorem played_war : S.label war = lab s (still S.cue) := S.music.actual

theorem ink_war_ne : S.ink war ≠ 0 := by
  intro e
  have := S.music.size
  simp [e] at this

include S in
theorem inhabitant : Nonempty ι := by
  obtain ⟨a, h⟩ := Multiset.exists_mem_of_ne_zero S.ink_war_ne
  obtain ⟨i, _⟩ := S.mem_war.mp h
  exact ⟨i⟩

def payment (T : Code ι) := S.tape.pay (S.degree T) (S.ink war) 0

def jump (T : Code ι) := S.tape.jump (S.degree T) (S.ink war) 0

def tested (T : Code ι) := S.tape.tested s S.prism.G (S.degree T) (S.ink war) 0

/-- Ribbon readout after dressing (on our side). -/
def ribbon (T : Code ι) :=
  keep s (still S.cue) (mid s S.prism.G (still S.cue) (S.voice T))

/-- An interaction index at the full ink (with or without mark). -/
structure End (T : Code ι) : Prop where
  ok : T ∈ S.range
  ink : S.ink T = S.ink war

theorem end_war : S.End war := ⟨S.unmarked le_rfl, rfl⟩

namespace End

variable {S} {T : Code ι} (h : S.End T)
include h

theorem nz : S.ink T ≠ 0 := h.ink ▸ S.ink_war_ne

theorem pos : T ≠ 0 := by rintro rfl; exact h.nz S.ink_zero

theorem soft : SoftInk b (S.ink T) :=
  h.ink ▸ S.music.soft_war S.music.valid.book

theorem brief : (S.glass T).Brief b (S.ink T) := ⟨S.dry _, h.nz⟩

theorem tone : Pod.tone b (S.ink T) 0 = S.cue := by rw [h.ink, Pod.tone, zero_add]; rfl

theorem private_side {e} (p : Private b e (S.degree T) (S.ink T)) : e = S.side := by
  obtain ⟨i⟩ := S.inhabitant
  exact (p.atom _ (h.ink ▸ S.mem_war.mpr ⟨i, rfl⟩)).symm.trans (S.same i)

variable [ColdTheory]

theorem single_side {e} (ne : e ≠ S.side) :
    S.tape.g e (S.degree T) (S.ink T) 0 = 0 := by
  by_contra n
  exact ne (h.private_side (((S.cut.fine e _).stock _ _ n).side (Degree.dry_empty _)))

section

attribute [local irreducible] Rest.L

theorem surface {X} (hx : X ∈ verge s S.sign) :
    keepOff 2 (S.pen.L (S.voice T) + S.source T) X = 0 := by
  have eq := ((S.exit h.ok).balsa h.soft).2 hx
  rw [← (S.bound h.ok h.pos).eqn] at eq
  have dressed : S.dress T (keepOff 2 (S.prism.Ld (S.glass T) (S.ink T) 0
      (S.field T) + S.input T)) X = 0 := by
    rw [dress, Frame.modulate, eq, Pi.zero_apply, smul_zero]
  rw [dress, Frame.modulate_keepOff, Frame.modulate_add] at dressed
  change keepOff 2 (S.dress T _ + _) X = 0 at dressed
  rw [Prism.Ld, S.dress_undress h.ok, S.prism_dress h.ok] at dressed
  exact dressed

end

section

variable [PrismTheory] [BarkTheory]

omit [ColdTheory] in
/-- The dressed field occupies the effective belt. Invoke the
prism's band conversion by treating (minus) the field as an entry;
its support is core, hence it fits even the inner aperture. -/
private theorem belt_of {f}
    (tine : Tine s b (S.ink T) 0 f)
    (core : Function.support f ⊆ Soft.core s) :
    PlumeIn s (still S.cue) (S.dress T f) := by
  have w := S.music.valid.laws
  have short : ShortAt s b (S.glass T) (S.glass T).inner (S.ink T) f :=
    ⟨core.trans (w.core_gap (lens_valid s _).inner), fun _ => core⟩
  have bark := S.music.valid.book.bark S.music.valid.stage
  have e : Entry s b (S.glass T) (S.ink T) 0 (-f) 0 :=
    ⟨tine.neg bark, short.neg, fun g => (g rfl).elim⟩
  have p := w.plume_in (S.live h.ok) h.soft e h.brief
  rw [Lens.change, ite_eq_left (S.dry T), h.tone, S.prism_dress h.ok,
      dress, ← zero_sub f, Frame.modulate_sub, Frame.modulate_zero, zero_sub, neg_neg] at p
  exact p

theorem belt : PlumeIn s (still S.cue) (S.voice T) :=
  h.belt_of (S.tine h.ok h.pos) ((S.short h.pos).core h.brief)

theorem plume : PlumeIn s (still S.cue) (S.source T) :=
  h.belt_of (S.entry h.ok).toTine ((S.entry h.ok).core h.brief)

end

variable [ProfileTheory] [Edge]

theorem retime :
    mid s S.prism.G (still S.cue) (S.voice T) =
      mid s S.prism.G S.cue (S.field T) := by
  let b₀ := s.frame.α * s.frame.ct * (s.sound (still S.cue) - s.sound S.cue)
  let δ := (lab s (still S.cue)).ell - (lab s S.cue).ell
  have f : S.voice T = fun X =>
      KC.phase (b₀ * X 0 + 0 * X 1 + δ * X 3) • S.field T X := by
    funext X
    rw [voice, dress, Frame.modulate, h.ink, S.music.roll]
    change KC.phase ((s.sound (still S.cue) - s.sound S.cue) * _) • _ = _
    simp only [δ, b₀, lab, s.frame.lab_delta, Label.ell, Frame.t]
    ring_nf
  rw [f]
  have mf := S.music.valid.pilot.timber
  have tr := Edge.generic S.pen_valid (mf.valid.field.pen_gaussian mf.gaussian (mon_pos _).ne')
  have t := S.tine h.ok h.pos
  apply tr.retime _ _ _ _ t.reg t.sym
  intro X g
  exact S.fall h.ok h.pos h.soft X (.inl (by simp [lane, g]))

theorem pins_zero :
    pins s (still S.cue) (mid s S.prism.G (still S.cue) (S.voice T)) = 0 := by
  have z := (S.bound h.ok h.pos).pins h.soft
  rw [h.tone] at z
  rw [h.retime]
  exact z

theorem ribbon_eq : S.ribbon T = S.prism.mark (S.ink T) 0 (S.field T) := by
  rw [ribbon, Prism.mark, h.retime, h.tone]
  rfl

variable [PrismTheory]

theorem pad : Pad s.bandN (S.ribbon T) := by
  rw [h.ribbon_eq]
  exact (S.music.valid.laws.mark_spec (S.tine h.ok h.pos)).1

theorem jump_eq : S.jump T = (S.sign : KC) • S.ribbon T := by
  rw [jump, ← h.ink]
  change S.drive.jump S.tape.g _ _ _ = _
  rw [Drive.jump, ite_eq_left (h.ink ▸ S.music.clear), h.ribbon_eq,
    ← S.music.valid.laws.mark_smul _ (S.tine h.ok h.pos)]
  have eq :
      S.tape.g 1 (S.degree T) (S.ink T) 0 - S.tape.g (-1) (S.degree T) (S.ink T) 0 =
      (S.sign : KC) • S.field T := by
    unfold sign field
    rcases Int.units_eq_one_or S.side with e|e
    · rw [h.single_side (e := -1) (by simp [e])]
      simp [e]
    rw [h.single_side (e := 1) (by simp [e])]
    simp [e]
  rw [eq]

end End

/-! ## Half Green identity -/

/-- A density we can test by Green: correct label, vanishing
on the other half. -/
structure Target (n : MF) : Prop where
  reg : Reg n
  flo : Flo (S.label war) n
  support (X : K4) : S.sign * X 2 < 0 → n X = 0

section
variable {S} {T : Code ι} (h : S.End T)
include h
variable [ColdTheory] [PrismTheory] [BarkTheory]

theorem End.target
    (hs : ∀ X : K4, S.sign * X 2 < 0 → S.source T X = 0) :
    S.Target (S.source T) :=
  ⟨h.plume.reg, S.played_war ▸ h.plume.flo, hs⟩

variable [ProfileTheory] [Edge] [Test] [GenericTheory] [RoundKit]

attribute [local irreducible] Rest.L couple

theorem End.green {p q} {n v}
    (hv : TestIn s S.listenAt v) (pv : Price q v)
    (t : S.Target n) (d : Price p (S.source T - n)) :
    Price (p+q - Soft.fee s) (omega (S.jump T) v - couple (S.probe v) n) := by
  rw [h.jump_eq, omega_smul_left h.pad.padded hv.pad.padded, probe, ← S.neg_still]
  rw [← KC.smul_def, ribbon]
  refine (Test.rules S.music.valid.stage S.music.valid.pilot).green (p := p)
    (S.neg_still ▸ hv) pv h.belt.toBelt h.belt.sym
    (by rw [h.pins_zero]; exact .zero) S.sign_pm t.reg
    (S.played_war ▸ t.flo) t.support ?_
  intro X x
  have v : X ∈ verge s S.sign := by
    change -2 ≤ _ * lane _ _
    rw [lane, ← mul_div_assoc]
    exact (div_nonneg x (S.music.valid.stage.frame.plane.ξ_pos _).le).trans' (by norm_num)
  change Price _ (keepOff 2 (S.pen.L _ + n) X)
  rw [← sub_zero (keepOff 2 _ X), ← h.surface v,
    ← Pi.sub_apply, ← keepOff_sub, add_sub_add_left_eq_sub]
  exact price_keepOff d.sub_symm 2 X

end

/-! ## Leaf sums -/

section
variable [GenericTheory]

/-- For a payment supported on our signed letters the integral is
just a finite sum, even if both orientations can occur. -/
private theorem tabulate (f : Atom b → KC) (h : ∀ a, f a ≠ 0 → a ∈ S.ink war) :
    (∫ᶻ i, f (1, i) + f (-1, i) ∂tabZ _) =
      ∑ j ∈ MI.letters ι, f (S.atom j) := by
  classical
  let g (j : ι) (a : Atom b) : KC := if a = S.atom j then f (S.atom j) else 0
  have e (a) : f a = ∑ j ∈ MI.letters ι, g j a := by
    by_cases m : a ∈ S.ink war
    · obtain ⟨j, rfl⟩ := S.mem_war.mp m
      simp [g, S.injective.eq_iff]
    rw [of_not_not (mt (h a) m)]
    exact (Finset.sum_eq_zero (fun j _ =>
      ite_eq_right (fun z => m (S.mem_war.mpr ⟨j, z.symm⟩)))).symm
  refine Eq.trans ?_ (b := ∫ᶻ i, ∑ j ∈ MI.letters ι, (g j (1, i) + g j (-1, i)) ∂tabZ _) ?_
  · exact integralZ_congr fun i _ => by rw [Finset.sum_add_distrib, ← e, ← e]
  rw [integralZ_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [g]
  rcases S.atom j with ⟨u, x⟩
  rw [tabInt_single x]
  · rcases Int.units_eq_one_or u with rfl|rfl <;> simp
  · intro y ne
    simp [ne]

variable [ColdTheory] {S} {T} (h : S.End T)
include h

theorem End.tested_eq (v) :
    S.tested T v = omega (S.jump T) v +
      if S.cue.1 = 0 then
        ∑ j ∈ MI.letters ι, b.raise s S.prism.G v (S.atom j).2 * S.payment T (S.atom j)
      else 0 := by
  let f (a : Atom b) := b.raise s S.prism.G v a.2 * S.payment T a
  have eq : b.counter s S.prism.G (S.payment T) v = _ :=
    (integralZ_congr fun i _ => mul_add ..).trans
      (S.tabulate f fun a nz =>
        ((S.sound.harvest (S.cap h.ok)).pay _ _ _ (right_ne_zero_of_mul nz)).1)
  rw [tested, Tree.tested, Book.tested, Pod.tone, zero_add]
  change omega _ _ + (if _ then b.counter _ _ (S.payment T) _ else 0) = _
  rw [eq]; rfl

end

/-- Predicted tested value from proxy density `n` and action `z`
(the latter should be zero for fast return). -/
def response (H n : MF) (z : KC) :=
  couple H n + (∑ j ∈ MI.letters ι, S.keys.a H (s.frame.reed (S.note j))) * z

section
variable [ModeTheory] [Test]

include S in
theorem rules : b.Rules s := Book.rules S.music.valid.stage S.music.valid.book

theorem raise {v} (hv : TestIn s 0 v) (a : Atom b) :
    S.keys.a (test s S.prism.G 0 v) (s.frame.reed (S.prism.played a)) =
      b.raise s S.prism.G v a.2 := by
  rcases a with ⟨u, i⟩
  rcases Int.units_eq_one_or u with rfl|rfl
  · rw [Prism.played_pos, S.music.valid.reed_note]; rfl
  · rw [Prism.played_neg, Frame.reed_opp, S.music.valid.reed_note]
    exact (S.rules.at_reed S.music.valid.pilot hv i).opp

variable {S} {T} (h : S.End T)
include h
variable [ColdTheory] [ProfileTheory] [Edge] [PrismTheory] [BarkTheory]
variable [GenericTheory] [RoundKit]

attribute [local irreducible] Rest.L couple Keyboard.a

/-- Measure a chord. If the proxy and the payments are accurate,
so is the test. -/
theorem End.measure {p q} {n z v}
    (hv : TestIn s S.listenAt v) (pv : Price q v) (t : S.Target n)
    (hz : S.cue.1 ≠ 0 → z = 0)
    (d : Price p (S.source T - n))
    (pay : ∀ j, Price p (S.payment T (S.atom j) - z)) :
    Price (p+q - Soft.fee s - s.pinLoss) (S.tested T v - S.response (S.probe v) n z) := by
  rw [h.tested_eq, response, add_sub_add_comm]
  refine Price.add ((h.green hv pv t d).mono (by eprice [s.weight_pos])) ?_
  split
  next slow =>
    have e := S.listenAt_zero.mpr slow
    rw [e] at hv
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Price.sum
    intro j _
    rw [probe, note, e, S.raise hv, ← mul_sub]
    exact ((S.rules.raise_price S.music.valid.pilot hv pv _).mul (pay _)).mono (by eprice [])
  next fast =>
    rw [hz fast, mul_zero, sub_zero]
    exact .zero

theorem End.exact_measure {z v}
    (hv : TestIn s S.listenAt v) (t : S.Target (S.source T))
    (hz : S.cue.1 ≠ 0 → z = 0)
    (pay : ∀ j, S.payment T (S.atom j) = z) :
    S.tested T v = S.response (S.probe v) (S.source T) z := by
  obtain ⟨q, pv⟩ := hv.pad.exists_price
  apply eq_of_price
  intro p
  exact (h.measure (p := p-q + Soft.fee s + s.pinLoss) hv pv t hz
    (by rw [sub_self]; exact .zero)
    (fun j => by rw [pay, sub_self]; exact .zero)).mono (by eprice [])

end

end Score
end

section
namespace Score

open ZoomCalc Pod Det Det.Code

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {ι : Type} [Finite ι]
variable (S : Score s b ι)
variable {I J : Code ι}

/-! ## Shape: the only discrepancy germ

When comparing with an action computed by hard solves, discrepancy
can occur if there is a proper soft return (skipped in that computation).
That happens only for quartets, on complementary balanced pairs. On a
hard subinteraction the only risk is then at a triple (pinned cost);
in price comparisons the complementary interactions to any risk
will stay within the keen tariffs.
-/

/-- Contains a proper soft return. -/
def Risk (I : Code ι) := ∃ J ≤ I, Active J ∧ ¬ S.Loud J

theorem Risk.mono {S : Score s b ι} (r : S.Risk I) (l : I ≤ J) : S.Risk J :=
  ⟨_, r.choose_spec.1.trans l, r.choose_spec.2⟩

theorem risk_zero : ¬ S.Risk 0 := by
  rintro ⟨J, l, ha, _⟩
  exact ha.1 (le_antisymm l zero_le)

theorem ink_ne (ha : Active I) : S.ink I ≠ 0 := by
  rw [Ne, ← Multiset.card_eq_zero.not, S.ink_card ha.le, MI.size_eq_zero.not]
  exact ha.1

theorem balance (ha : Active I) : S.Loud I ↔ (S.ink I).word ≠ 0 :=
  not_congr ⟨S.music.balanced S.music.valid.book (S.ink_strict le_rfl ha.2),
    fun z => by rw [SoftInk, z, b.charge_zero]; rfl⟩

theorem complement (ha : Active I) : S.Loud I ↔ S.Loud (war-I) := by
  rw [S.balance ha, S.balance ha.co]
  exact (S.music.complement (by rw [← ink_add, add_tsub_cancel_of_le ha.le])
    (S.ink_ne ha) (S.ink_ne ha.co)).not

theorem word_zero (ha : Active I) (soft : ¬ S.Loud I) : (S.ink I).word = 0 :=
  not_not.mp ((S.balance ha).not.mp soft)

omit [Zoom] [Request] [Design] [Forecast] in
theorem co_size (h : I ≤ war) :
    I.size + (war-I).size = (war : Code ι).size := by
  rw [← MI.size_add, add_tsub_cancel_of_le h]

theorem pure (z : (S.ink war).word.ink = S.ink war) : ¬ S.Risk I := by
  rintro ⟨J, _, ha, t⟩
  have e := Ink.ink_word_down z (S.ink_mono ha.le)
  rw [S.word_zero ha t, Word.ink_zero] at e
  exact S.ink_ne ha e.symm

theorem size_lower (ha : Active I) (t : ¬ S.Loud I) : 2 ≤ I.size := by
  rw [← S.ink_card ha.le]
  exact Ink.word_zero_cost (S.word_zero ha t) (S.ink_ne ha)

theorem four (r : S.Risk I) : (war : Code ι).size = 4 ∧ S.cue.1 = 0 := by
  obtain z|⟨z, c⟩ := S.music.shape
  · exact (S.pure z r).elim
  refine ⟨?_, by rw [cue, S.music.valid.book.cue_of_word_zero S.music.valid.stage z]; rfl⟩
  rw [S.ink_card le_rfl] at c
  obtain ⟨J, _, ha, t⟩ := r
  have := S.size_lower ha t
  have := S.size_lower ha.co ((S.complement ha).not.mp t)
  have := co_size ha.le
  omega

theorem soft_risk (ha : Active I) (t : ¬ S.Loud I) : S.Risk I :=
  ⟨I, le_rfl, ha, t⟩

theorem two (ha : Active I) (t : ¬ S.Loud I) : I.size = 2 := by
  have := (S.four (S.soft_risk ha t)).1
  have := S.size_lower ha t
  have := S.size_lower ha.co ((S.complement ha).not.mp t)
  have := co_size ha.le
  omega

theorem triple (ha : Active I) (l : S.Loud I) (r : S.Risk I) : I.size = 3 := by
  have := (S.four r).1
  obtain ⟨J, j, aj, t⟩ := r
  have lt : J < I := lt_of_le_of_ne j (by rintro rfl; exact t l)
  have := MI.size_lt_size lt
  have := S.two aj t
  have := MI.size_lt_size ha.2
  omega

theorem duo (ha : Active I) (t : ¬ S.Loud I) : ∃ i, S.ink I = Ink.duo i := by
  obtain ⟨⟨u, i⟩, x, e⟩ := Multiset.card_eq_two.mp ((S.ink_card ha.le).trans (S.two ha t))
  have z := S.word_zero ha t
  rw [e, Multiset.insert_eq_cons, ← Multiset.singleton_add, Ink.word_add,
    add_eq_zero_iff_neg_eq, ← Ink.word_flip, Ink.flip_singleton] at z
  have ex := congrArg Word.ink z
  rw [Ink.singleton_word_ink, Ink.singleton_word_ink, Multiset.singleton_inj] at ex
  subst x
  refine ⟨i, ?_⟩
  rw [e]
  rcases Int.units_eq_one_or u with rfl|rfl
  · rfl
  · exact Multiset.pair_comm _ _

theorem keen [BookTheory] (le : I ≤ war) (r : S.Risk (war-I)) :
    Keen s b (S.ink I) := by
  obtain ⟨J, j, aj, t⟩ := r
  obtain ⟨i, e⟩ := S.duo aj.co ((S.complement aj).not.mp t)
  have iJ : I ≤ war-J := by
    simpa [tsub_tsub_cancel_of_le le] using tsub_le_tsub_left j war
  exact fun _ m => keen_duo S.music.valid.book S.music.valid.stage i _
    ((m.trans (S.ink_mono iJ)).trans_eq e)

/-! ## The corresponding Battle

All proper nonempty subsets are live, except the balanced pairs.
For combat uses take at least three leaves; this allows the singleton
and complementary slots to be treated separately.

Frequencies are specified by the **played notes**, so there may be
integer relabelings compared to the dressed label. No change in pitch,
character, gap or profile class.
-/

def battle : Battle ι := ⟨S.keys, S.note, fun I => Active I → S.Loud I⟩

def Large (_S : Score s b ι) := 3 ≤ Nat.card ι

theorem duty (big : S.Large) : S.battle.Duty where
  size := big
  lives j _ := S.loud_leg j
  co ha := ⟨fun h _ => (S.complement ha).mp (h ha), fun h _ => (S.complement ha).mpr (h ha.co)⟩

theorem battle_full (r : ¬ S.Risk war) :
    S.battle = Battle.full S.keys S.note := by
  have e : (fun I => Active I → S.Loud I) = (fun _ => True) :=
    funext fun I => eq_true fun ha => of_not_not fun t => r ⟨I, ha.le, ha, t⟩
  rw [battle, e]; rfl

theorem label_add (I J) : S.label (I+J) = S.label I + S.label J := by
  simp [label, Prism.actual_add]

variable [BookTheory]

theorem syn (h : I ≤ war) : (S.battle.label I).Syn (S.label I) := by
  induction I using MI.induction with
  | zero => rw [Battle.label_zero, label, ink_zero, Prism.actual_zero]; exact .refl _
  | step I k ih =>
    rw [Battle.label_add, label_add]
    refine (ih (le_self_add.trans h)).add ?_
    cases k
    · have := none_eq_zero h; simp at this
    · rw [Battle.label_leg, label, S.ink_leg]
      exact S.music.valid.syn_played _

theorem still_iff : S.battle.Still ↔ S.cue.1 = 0 := by
  rw [Battle.Still, ← Battle.label_war, neutral_iff]
  exact (show _ ↔ (S.label war).Syn 0 from
    ⟨(S.syn le_rfl).symm.trans, (S.syn le_rfl).trans⟩).trans S.music.ringing

theorem neutral : Neutral (S.battle.topLabel + Det.tag s S.listenAt.1.val) := by
  have e : Det.tag s S.listenAt.1.val = -S.label war := by
    rw [S.played_war, Soft.lab]
    simp [Det.tag, listenAt, ear, still, Stage.sound, Clk.tone, Frame.lab_delta]
  rw [e, neutral_iff, ← Battle.label_war]
  simpa using (S.syn le_rfl).add (.refl (-S.label war))

theorem audible (ha : Active I) (l : S.Loud I) : s.Audible (S.label I) :=
  S.music.audible (S.ink_mono ha.le) l

def pitch (i : ι) := b.pitch s (S.atom i).2

theorem ticket (ha : Active I) (l : S.Loud I) (i) : Det.Ticket s (S.pitch i) (S.label I) :=
  ⟨S.audible ha l, S.music.near (S.ink_mono ha.le) l (S.mem_war.mpr ⟨i, rfl⟩)⟩

theorem near (i) : S.battle.Near (S.pitch i) :=
  fun _ ha h => ((S.ticket ha (h ha) i).syn (S.syn ha.le).symm).near

theorem slot_free (ha : Active I) (f : S.battle.free I) :
    slot s b (S.ink I) 0 = none :=
  S.music.slot_none (S.ink_mono ha.le) (by rw [S.ink_card ha.le]; exact f.1) (by
    intro h
    rw [S.ink_card ha.le, S.ink_card le_rfl, ← co_size ha.le]
    exact Nat.add_le_add_left (f.2 (S.still_iff.mpr h)) _)

theorem gap (ha : Active I) (l : S.Loud I) (f : S.battle.free I) :
    s.Gap (S.label I) (s.fy 0.1) :=
  S.music.gap (S.ink_mono ha.le) l (S.slot_free ha f)

theorem ready (big : S.Large) : S.battle.Ready s where
  toDuty := S.duty big
  valid := S.music.valid.stage
  keys := ⟨_, S.music.valid.pilot.timber, rfl⟩
  tuned := S.tuned
  audible _ ha h :=
    let j := Classical.choice S.inhabitant
    ((S.ticket ha (h ha) j).syn (S.syn ha.le).symm).toAudible
  gap _ ha h f := gap_syn (S.gap ha (h ha) f) (S.syn ha.le).symm

theorem pin_free (ha : Active I) (f : S.battle.free I) : S.pin I = 0 := by
  simp [pin, Prism.pin, S.slot_free ha f, dress, s.frame.modulate_zero]

theorem pin_comp (j) (t : S.battle.Still) :
    S.pin (war-leg j) = S.keys.pin (S.note j).opp :=
  S.music.pin_co (S.co j) (S.still_iff.mp t)

theorem risk_not_free (ha : Active I) (l : S.Loud I) (r : S.Risk I) :
    ¬ S.battle.free I := by
  intro f
  obtain ⟨e, t⟩ := S.four r
  have := f.2 (S.still_iff.mpr t)
  have := co_size ha.le
  have := S.triple ha l r
  omega

end Score
end

/-! ## Comparing hard solves

The combat below can be arbitrary subject to the hard-combat
specification. We compare *all* proper responses to its fields; here
we prepare the hard step of that comparison.

For active nonsingleton I and live (hard) we want the same
pinned equation on the combat side as on the scored chord:

* free index: neither problem has a pin,
* complementary index in stationary return: both have the pin
  opposite the omitted leaf.

There is some freedom to choose which forcing to use in a cost
comparison: only the part off the gauge row matters. If one already
has solutions in band then that part automatically fits
(`price_solve`).
-/

section

open ZoomCalc Pod Det Det.Code
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage}

attribute [local irreducible] Rest.L listen Rest.scrap

section

variable {G : Rest} {l : Label} {Y f g u w : MF} {a z t : KC}

omit [Request] [Design] [Forecast] in
theorem solution_sub [ProfileTheory] (hG : G.Valid)
    (x : G.Solution l Y f a u z) (y : G.Solution l Y g a w t) :
    G.Solution l Y (f-g) 0 (u-w) (z-t) where
  profile := x.profile.sub y.profile
  light := x.light.sub y.light
  eqn := by
    rw [hG.field.L_sub x.profile.reg y.profile.reg,
        ← add_sub_add_comm, keepOff_sub, x.eqn, y.eqn, sub_smul]
  obs := by rw [listen_sub_right, x.obs, y.obs, sub_self]
  noSlot h := by rw [x.noSlot h, y.noSlot h, sub_self]

theorem price_solve [ProfileTheory] (hs : s.Valid) (hG : s.Timber G)
    (hl : s.Audible l) {c p : ℝ} (pass : (s.keys G).G.Pass l Y (s.hard l) c)
    (x : (s.keys G).G.Solution l Y f a u z) (hu : s.hard l u)
    (pf : Price p f) (pa : Price p a) :
    Price (p-c) (u, z) := by
  have k := hs.fieldStage
  have base := (Seat.penCoat hs hG).toValid.field
  have x' : (s.keys G).G.Solution l Y (keepOff 1 f) a u z :=
    { x with eqn := by rw [keepOff_add, keepOff_idem, ← keepOff_add, x.eqn] }
  have e := x.eqn
  rw [keepOff_add, add_comm, ← eq_sub_iff_add_eq] at e
  have hard : s.hard l (keepOff 1 f) := by
    rw [e]
    exact (pass.slot.const_smul z).sub ((k.L hG hl hu).keepOff _)
  have sym : SymF (keepOff 1 f) := by
    rw [e]
    exact (pass.slot_light.sym.const_smul z).sub
      ((base.sym_L hu.reg x.light.sym).keepOff _).sym
  exact base.price_solution pass x' hu hard sym (price_keepOff pf 1) pa

end

namespace Score

variable {b : Book} {ι : Type} [Finite ι]
variable (S : Score s b ι) {I : Code ι}

theorem complementary (ha : Active I) (size : I.size ≠ 1) (nf : ¬ S.battle.free I) :
    S.battle.Still ∧ ∃ j, I = war-leg j := by
  rcases S.battle.cases_active ha with ⟨j, rfl⟩|t|f
  · simp [leg] at size
  · exact t
  · exact (nf f).elim

open Classical in
def loss (I : Code ι) :=
  if S.battle.free I then s.fy 0.1 + s.overhead else s.pinLoss

def Trial (g : Duel ι) := S.Large ∧ HardCombat s S.battle g

def signal := S.battle.signal

open Classical in
/-- Comparison secularity on nonsingleton active hard indices. -/
def tax (g : Duel ι) (I : Code ι) :=
  if S.battle.free I then 0 else S.signal g

/-- Comparison density with own linear term removed. -/
def target (g : Duel ι) (I : Code ι) :=
  S.pen.hit g I - S.pen.L (g I)

theorem hardRules [WF.HardTheory] : WF.HardLaws s S.keys :=
  WF.HardTheory.actual S.music.valid.stage S.music.valid.pilot.timber

variable [BookTheory]

theorem loss_risk (ha : Active I) (l : S.Loud I) (r : S.Risk I) :
    S.loss I = s.pinLoss :=
  ite_eq_right (S.risk_not_free ha l r)

theorem veto (g) (fast : S.cue.1 ≠ 0) : S.signal g = 0 := by
  rw [signal, Battle.signal, ite_eq_right (S.still_iff.not.mpr fast)]

theorem pay_error [GenericTheory] (g : Duel ι) (j) :
    S.payment war (S.atom j) - S.signal g =
      if S.cue.1 = 0 then S.residual (war-leg j) - S.tax g (war-leg j) else 0 := by
  rw [payment, S.pay rfl (tsub_add_cancel_of_le (leg_le_war j)).symm, ← cue]
  split
  next t =>
    have nf : ¬ S.battle.free (war-leg j) := by
      intro f
      have a := f.2 (S.still_iff.mpr t)
      rw [tsub_tsub_cancel_of_le (leg_le_war j), leg, MI.size_basis] at a
      contradiction
    rw [tax, ite_eq_right nf]
  next t => rw [S.veto g t, sub_self]

section
variable [WF.HardTheory] [PrismTheory]

omit [BookTheory] in
theorem pass_pin (h : I ∈ S.range) (l : S.Loud I) {a j}
    (e : slot s b (S.ink I) 0 = some (a, j)) :
    S.pin I ≠ 0 ∧ S.pen.Pass (S.label I) (S.pin I) (s.hard (S.label I)) s.pinLoss := by
  have t := (S.music.valid.laws.hard_band (S.glass I) (S.live h) l).tuned e
  rw [S.prism_label h, S.prism_dress h] at t
  obtain ⟨v, n, y, p⟩ := t
  rw [pin, p]
  refine ⟨S.hardRules.pin_ne y, ?_⟩
  exact n ▸ S.hardRules.pinned v (n ▸ y)

theorem passes (ha : Active I) (l : S.Loud I) (size : I.size ≠ 1) :
    S.pen.Pass (S.label I) (S.pin I) (s.hard (S.label I)) (S.loss I) := by
  rw [loss]; split
  next f =>
    rw [S.pin_free ha f]
    exact S.hardRules.vacant (S.audible ha l) (by eprice [s.weight_pos]) le_rfl (S.gap ha l f)
  next nf =>
    obtain ⟨t, j, rfl⟩ := S.complementary ha size nf
    exact (S.pass_pin (S.unmarked ha.le) l (S.music.slot_co (S.co j) (S.still_iff.mp t))).2
end

theorem trial [MajorityTheory] (big : S.Large) : ∃ g, S.Trial g :=
  let j := Classical.choice S.inhabitant
  ((MajorityTheory.rules (S.ready big)).combat (S.near j)).imp fun _ hg => ⟨big, hg⟩

namespace Trial

variable {S} {g : Duel ι} (h : S.Trial g)
include h

omit [BookTheory] in
theorem war_zero : g war = 0 := h.2.forget war S.war_ne fun f => lt_irrefl _ f.1.2

theorem hard (ha : Active I) : s.hard (S.label I) (g I) :=
  (h.2.hard I ha).syn (S.syn ha.le)

omit [BookTheory] in
theorem loud (ha : Active I) (nz : g I ≠ 0) : S.Loud I :=
  (h.2.active ha.1 nz).2 ha

variable [MajorityTheory] [WF.HardTheory] [ModeTheory] [PrismTheory] [CombatTheory]

theorem solution (ha : Active I) (l : S.Loud I) (size : I.size ≠ 1) :
    S.pen.Solution (S.label I) (S.pin I) (S.target g I) (S.goal I) (g I) (S.tax g I) := by
  rw [S.goal_zero size, tax]
  have prof := (h.hard ha).toProfile
  have light := h.2.light _ ha
  split
  next f =>
    rw [S.pin_free ha f]
    refine ⟨prof, light, ?_, listen_zero_left _, fun _ => rfl⟩
    rw [target, add_sub_cancel, zero_smul]
    exact h.2.solves I ha (fun _ => l) f
  next nf =>
    have d := (MajorityTheory.rules (S.ready h.1)).legal
    obtain ⟨t, j, rfl⟩ := S.complementary ha size nf
    have ne := (S.pass_pin (S.unmarked ha.le) l (S.music.slot_co (S.co j) (S.still_iff.mp t))).1
    have pin : S.pin (war-leg j) = bar (S.battle.pin j) :=
      (S.pin_comp j t).trans (S.playing j).pin_opp
    refine ⟨prof, light, ?_, ?_, fun e => (ne e).elim⟩
    · rw [pin, target, add_sub_cancel]
      exact h.2.identifies d j
    · rw [pin, listen_bar_left]
      exact h.2.quiet j t

variable [ColdTheory] [ProfileTheory]

theorem compare (ha : Active I) (l : S.Loud I) (size : I.size ≠ 1)
    {p} (d : Price p (S.source I - S.target g I)) :
    Price (p - S.loss I) (S.play I - g I, S.residual I - S.tax g I) := by
  rw [S.play_eq (.inl ha.le)]
  have u := solution_sub S.pen_valid (S.solution (S.unmarked ha.le) l).toSolution
    (h.solution ha l size)
  exact price_solve S.music.valid.stage S.music.valid.pilot.timber (S.audible ha l)
    (S.passes ha l size) u ((S.hard (S.unmarked ha.le) l).sub (h.hard ha)) d .zero

end Trial
end Score
end

section
namespace Score

open ZoomCalc Pod Det Det.Code

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {ι : Type} [Finite ι]
variable (S : Score s b ι)
variable {I : Code ι}

attribute [local irreducible] Rest.L Rest.scrap

/-! ## Sources

At any index except zero, sources are also density coefficients
after dropping the current own field. Thus comparison of sources
is from strictly smaller indices only.
-/

open Classical in
def cutAt (g : Duel ι) (I : Code ι) : Duel ι :=
  ⟨fun J => if J = I then 0 else g J⟩

section
omit [Request] [Design] [Forecast]

omit [Finite ι] in
theorem cutAt_top (g : Duel ι) (I : Code ι) : (cutAt g I).coeff I = 0 := ite_eq_left rfl

omit [Finite ι] in
theorem cutAt_ne (g : Duel ι) {J} (h : J ≠ I) : (cutAt g I).coeff J = g J := ite_eq_right h

private theorem hit_cut [Cal.ZoomTheory]
    {G : Rest} (v : G.Valid) {g : Duel ι} (head : g 0 = G.gc)
    (nz : I ≠ 0) (r : Reg (g I)) :
    G.hit (cutAt g I) I = G.hit g I - G.L (g I) := by
  have eq := v.hit_sub head nz (fun J l => (cutAt_ne g l.ne).symm) r
    (by rw [cutAt_top]; exact Reg.const _)
  rw [cutAt_top, sub_zero] at eq
  rw [← eq, sub_sub_cancel]

end

theorem playing_reg [ColdTheory] [ElemTheory] (h : I ≤ war) (nz : I ≠ 0) :
    Reg (S.play I) := by
  rw [S.play_eq (.inl h)]
  exact (S.phase_reg I).smul (S.tine (S.unmarked h) nz).reg

variable [ProfileTheory] [Cal.ZoomTheory]

theorem Trial.target_eq {S : Score s b ι} {g} (t : S.Trial g) (h : I ≤ war) (nz : I ≠ 0) :
    S.target g I = S.pen.hit (cutAt g I) I := by
  refine (hit_cut S.pen_valid t.2.head nz ?_).symm
  rcases lt_or_eq_of_le h with l|rfl
  · exact (t.2.profile I ⟨nz, l⟩).reg
  rw [t.war_zero]
  exact Reg.const _

variable [ColdTheory] [ElemTheory] [CargoTheory] [RecipeTheory] [GenericTheory] [Cal.Laws K KC]

theorem source_eq (h : I ≤ war) (nz : I ≠ 0) :
    S.source I = S.pen.hit (cutAt S.play I) I := by
  rw [hit_cut S.pen_valid S.head_play nz (S.playing_reg h nz), ← sounder,
      S.hit (S.unmarked h) nz (.inl h), add_sub_cancel_left]

namespace Trial
variable {S} {g : Duel ι} (t : S.Trial g)
include t

theorem source_congr (h : I ≤ war) (nz : I ≠ 0)
    (e : ∀ J : Code ι, Active J → J < I → S.play J = g J) :
    S.source I = S.target g I := by
  rw [S.source_eq h nz, t.target_eq h nz]
  apply Rest.hit_congr
  intro J j
  rcases lt_or_eq_of_le j with l|rfl
  · rw [cutAt_ne _ l.ne, cutAt_ne _ l.ne]
    by_cases z : J = 0
    · subst J
      exact S.head_play.trans t.2.head.symm
    exact e J ⟨z, l.trans_le h⟩ l
  rw [cutAt_top, cutAt_top]

/-! ## Exact comparison away from risk -/

variable [BookTheory] [MajorityTheory] [WF.HardTheory] [ModeTheory] [PrismTheory]
  [CombatTheory]

theorem certain (ha : Active I) (r : ¬ S.Risk I) :
    S.play I = g I ∧ (I.size ≠ 1 → S.residual I = S.tax g I) := by
  induction I using (measure (fun i : Code ι => i.size)).wf.induction with
  | h I ih =>
    by_cases size : I.size = 1
    · obtain ⟨j, rfl⟩ := eq_leg ha.le size
      exact ⟨(S.leg_exact j).1.trans (t.2.leaf j).symm, fun h => (h size).elim⟩
    have e := t.source_congr ha.le ha.1 fun J a l =>
      (ih J (MI.size_lt_size l) a fun q => r (q.mono l.le)).1
    have l : S.Loud I := of_not_not (fun s => r (S.soft_risk ha s))
    have both : (S.play I, S.residual I) = (g I, S.tax g I) := by
      apply eq_of_price
      intro p
      change Price _ (_ - _, _ - _)
      simpa only [add_sub_cancel_right] using
        t.compare ha l size (p := p + S.loss I) (by rw [e, sub_self]; exact .zero)
    exact ⟨congrArg Prod.fst both, fun _ => congrArg Prod.snd both⟩

theorem source_certain (h : I ≤ war) (nz : I ≠ 0) (r : ¬ S.Risk I) :
    S.source I = S.target g I :=
  t.source_congr h nz fun _ ha l => (t.certain ha (fun q => r (q.mono l.le))).1

end Trial
end Score
end

section
namespace Score

open ZoomCalc Pod Det Det.Code

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {ι : Type} [Finite ι]
variable {S : Score s b ι} {I J : Code ι} {p q : ℝ}

/-! ## Source sensitivity

We will need costs for the variation induced by skipping balanced
pairs, **not** via absolute costs at the changed or original
interaction. There's a simple algebra envelope for this. Compare two
costs at the same level; only their difference needs to be cheap,
except that when a change is possible on the complement the terms
themselves need to be cheap. In a product, each difference that
isn't zero can then only meet a cheap factor.
-/

/-- Relation for the comparison of two expansions. -/
structure Delta (S : Score s b ι) (p : ℝ) (I : Code ι) (x y : KC) : Prop where
  diff : Price p (x - y)
  exact : ¬ S.Risk I → x = y
  left : S.Risk (war-I) → Price p x

namespace Delta
variable {x y u v : KC}

theorem right (d : S.Delta p I x y) (r : S.Risk (war-I)) : Price p y := by
  simpa using (d.left r).sub d.diff

theorem mono (d : S.Delta p I x y) (l : q ≤ p) : S.Delta q I x y :=
  ⟨d.diff.mono l, d.exact, fun r => (d.left r).mono l⟩

theorem self (h : Price p x) : S.Delta p I x x :=
  ⟨(by rw [sub_self]; exact .zero), fun _ => rfl, fun _ => h⟩

theorem add (d : S.Delta p I x y) (e : S.Delta p I u v) :
    S.Delta p I (x+u) (y+v) :=
  ⟨by rw [add_sub_add_comm]; exact d.diff.add e.diff, fun r => congrArg₂ _ (d.exact r) (e.exact r),
    fun r => (d.left r).add (e.left r)⟩

theorem neg (d : S.Delta p I x y) : S.Delta p I (-x) (-y) :=
  ⟨by simpa only [sub_eq_add_neg, neg_add] using d.diff.neg,
    fun r => congrArg _ (d.exact r), fun r => (d.left r).neg⟩

theorem mul (d : S.Delta p I x y) (e : S.Delta q J u v) (h : I + J ≤ war) :
    S.Delta (p+q) (I+J) (x*u) (y*v) where
  left r := (d.left (r.mono (tsub_le_tsub_left le_self_add _))).mul
    (e.left (r.mono (tsub_le_tsub_left le_add_self _)))
  exact r := congrArg₂ _ (d.exact (fun g => r (g.mono le_self_add)))
    (e.exact (fun g => r (g.mono le_add_self)))
  diff := by
    refine Price.sub_trans (b := y*u) ?_ ?_
    · by_cases r : S.Risk I
      · rw [← sub_mul]
        exact d.diff.mul (e.left (r.mono (le_tsub_of_add_le_right h)))
      rw [d.exact r, sub_self]; exact .zero
    by_cases r : S.Risk J
    · rw [← mul_sub]
      exact (d.right (r.mono (le_tsub_of_add_le_left h))).mul e.diff
    rw [e.exact r, sub_self]; exact .zero

theorem recipe {f g : Invoice.File (Option ι) KC} {d c : ℕ} {X}
    (hp : p ≤ 0) (h : I ≤ war)
    (ports : ∀ J : Code ι, J ≤ I → ∀ a, S.Delta p J (f a J) (g a J))
    (e : Invoice.Recipe I d c X) :
    S.Delta (c * p) I (X f) (X g) := by
  induction e with
  | atom => rw [Nat.cast_one, one_mul]; exact ports _ le_rfl _
  | zero => exact self .zero
  | one => rw [Nat.cast_zero, zero_mul]; exact self .one
  | half =>
    rw [Nat.cast_zero, zero_mul]; apply self
    rw [EE.half, map_inv₀, map_ofNat]
    simpa [map_ofNat] using (Price.real 2⁻¹).ofK
  | mono _ l ih =>
    exact (ih h ports).mono (mul_le_mul_of_nonpos_right (by exact_mod_cast l) hp)
  | neg _ ih => exact (ih h ports).neg
  | add _ _ ih jh => exact (ih h ports).add (jh h ports)
  | mul _ _ ih jh =>
    rw [Nat.cast_add, add_mul]
    exact (ih (le_self_add.trans h) fun _ l => ports _ (l.trans le_self_add)).mul
      (jh (le_add_self.trans h) fun _ l => ports _ (l.trans le_add_self)) h

theorem hit {G : Rest} {u v : Duel ι} {X : K4} (hp : p ≤ 0) (h : I ≤ war)
    (ports : ∀ J : Code ι, J ≤ I → ∀ a, S.Delta p J
      (G.post G.rate u X a J) (G.post G.rate v X a J)) :
    Price ((29 + 5*I.size) * p) (G.hit u I X - G.hit v I X) := by
  intro i j
  have d := (recipe hp h ports (Invoice.density I i j)).diff
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at d
  exact d

end Delta

omit [Request] [Design] [Forecast] in
theorem cut_hit_vanish {G : Rest} {u : Duel ι} (nz : I ≠ 0) {X : K4}
    (ports : ∀ J : Code ι, J ≠ 0 → J < I → jet4 (u J) X = 0) :
    G.hit (cutAt u I) I X = 0 := by
  obtain ⟨a, t⟩ := MI.exists_basis_le nz
  apply hit_vanish_at _ _ (MI.basis_le_iff.mp t)
  intro J l pos
  rcases lt_or_eq_of_le l with j|rfl
  · rw [cutAt_ne _ j.ne, ports J (by rintro rfl; simp at pos) j]
  rw [cutAt_top, jet4_zero]; rfl

variable [ProfileTheory] [Cal.ZoomTheory]
  [ColdTheory] [ElemTheory] [CargoTheory] [RecipeTheory] [GenericTheory] [Cal.Laws K KC]
  [BookTheory] [MajorityTheory] [WF.HardTheory] [ModeTheory] [PrismTheory] [CombatTheory]

attribute [local irreducible] Rest.L Rest.scrap

/-- Cost of discrepancy, from

* exact agreement of the fields at non-risky lower indices (`certain`),
* jet cost on needed subsets (complementary to risky subsets),
* discrepancy cost on risk,
* confinement of both sets of lower fields to the core.
-/
theorem Trial.source_cost {g : Duel ι} (t : S.Trial g)
    (h : I ≤ war) (nz : I ≠ 0) (hp : p ≤ 0)
    (head : ∀ X ∈ Soft.core s, Price p (S.pen.base X))
    (needed : ∀ J : Code ι, Active J → J < I → S.Risk (war-J) →
      Price p (jet4 (S.play J)))
    (risk : ∀ J : Code ι, Active J → J < I → S.Risk J →
      Price p (jet4 (S.play J) - jet4 (g J)))
    (core : ∀ J : Code ι, Active J → J < I → ∀ X ∉ Soft.core s,
      jet4 (S.play J) X = 0 ∧ jet4 (g J) X = 0) :
    Price ((29 + 5*I.size) * p) (S.source I - S.target g I) := by
  rw [S.source_eq h nz, t.target_eq h nz]
  intro X
  by_cases hx : X ∈ Soft.core s
  swap
  · rw [Pi.sub_apply, cut_hit_vanish nz (fun J z l =>
      (core J ⟨z, l.trans_le h⟩ l X hx).1)]
    rw [cut_hit_vanish nz (fun J z l => (core J ⟨z, l.trans_le h⟩ l X hx).2), sub_self]
    exact .zero
  apply Delta.hit (S := S) hp h
  intro J j a
  by_cases z : J = 0
  · subst J
    rw [S.pen.post_head ((cutAt_ne _ nz.symm).trans S.head_play),
        S.pen.post_head ((cutAt_ne _ nz.symm).trans t.2.head)]
    exact .self (head X hx a)
  rw [Rest.post_pos _ _ _ z, Rest.post_pos _ _ _ z]
  cases a with
  | metric k =>
    rcases lt_or_eq_of_le j with l|rfl
    · rw [cutAt_ne _ l.ne, cutAt_ne _ l.ne]
      have ha : Active J := ⟨z, l.trans_le h⟩
      refine ⟨?_, fun no => by rw [(t.certain ha no).1],
        fun r => needed J ha l r X k⟩
      by_cases r : S.Risk J
      · exact risk J ha l r X k
      rw [(t.certain ha r).1, sub_self]; exact .zero
    rw [cutAt_top, cutAt_top, jet4_zero]
    exact .self .zero
  | _ => exact .self .zero

end Score
end

section
namespace Score

open ZoomCalc Pod Det Det.Code Soft
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {ι : Type} [Finite ι]
variable (S : Score s b ι)

attribute [local irreducible] Rest.L Rest.scrap

/-! ## Support

Hard fields in the comparison are confined to the core, on the
selected side; indeed the corresponding current cutoff is one there.
-/

def roost : Set K4 :=
  {X | X ∈ core s ∧ 0 < S.sign * X 2 ∧ Recovery.wing s S.side (X 2) = 1}

section
variable [ProfileTheory] [PlaneTheory] [BookTheory]

theorem jet_roost {l j} (t : Det.Ticket s (S.pitch j) l) {f : MF}
    (hf : s.hard l f) {X} (hn : jet4 f X ≠ 0) : X ∈ S.roost := by
  have hs := S.music.valid.stage
  have hp := hs.fieldStage.plane
  have k := hs.fieldStage
  have hj := k.hardLaw.jet4 hf t.top t.low
  refine ⟨(k.support t.toAudible hj X hn).mono (by eprice [s.weight_pos]), ?_⟩
  have en := hj.within (s.site (-l.pitch) X) (by
    rw [Plane.centered, Plane.site_site, add_neg_cancel, Plane.site_zero]
    exact hn)
  have u := (hp.bounds.ξ_unit (X 3)).exactPrice
  have high : High (-s.belt) (lane s X - l.pitch) := by
    apply Seat.energy_gap t.low
    have e : lane s X - l.pitch = s.site (-l.pitch) X 2 / s.ξ (X 3) := by
      simp [lane, Plane.site, add_div, neg_div, u.ne_zero, sub_eq_add_neg]
    unfold Params.Energy
    rw [e, div_pow, ← mul_div_assoc]
    simpa using en.div ((u.pow 2).low)
  have ht : High (-s.belt) (lane s X - S.pitch j) := by
    simpa using high.add (t.near.high (by eprice [s.weight_pos]))
  unfold pitch at ht
  have hb := S.music.valid.book
  constructor
  · have pos := Seat.sign_near hb (hb.laws hs) ht
    rw [S.same j, lane, ← mul_div_assoc, div_pos_iff_of_pos_right (hp.ξ_pos _)] at pos
    exact pos
  · rw [Seat.wing_near hs hb (hb.laws hs) ht, ite_eq_left (S.same j)]

namespace Trial
variable {S} {g : Duel ι} (t : S.Trial g)
include t

theorem leaves {I : Code ι} (ha : Active I) {X} (h : X ∉ S.roost) :
    jet4 (g I) X = 0 := by
  by_cases z : g I = 0
  · rw [z, jet4_zero]; rfl
  obtain ⟨j⟩ := S.inhabitant
  exact of_not_not (mt (S.jet_roost (S.ticket ha (t.loud ha z) j) (t.hard ha)) h)

variable [LedgerTheory]

omit [BookTheory] [PlaneTheory] in
theorem top : S.target g war = S.pen.hit g war := by
  rw [target, t.war_zero, LedgerTheory.L_zero S.pen_valid, sub_zero]

theorem suitable [Cal.ZoomTheory] : S.Target (S.target g war) := by
  have v := S.pen_valid
  have pages : Pages S.pen S.battle.freq g S.pen.rate := by
    refine ⟨t.2.head, fun I => ?_, fun I nz => ?_⟩
    · by_cases z : g I = 0
      · rw [z]; exact .zero
      by_cases i : I = 0
      · subst I; rw [MI.weight_zero, t.2.head]
        exact ⟨v.reg.linear (Algebra.linearMap K KC).mapMatrix,
          (v.still.post (·.map (algebraMap K KC))).flo, v.sym.map _⟩
      exact t.2.wear I i z
    · by_cases z : I = 0
      · rw [z, MI.weight_zero, neutral_iff]
        exact .refl _
      exact (nz (Series.C_ne _ z)).elim
  have w : Wear (S.label war) (S.target g war) := by
    rw [t.top]
    exact ((LedgerTheory.content v pages).scrap war).syn (S.syn le_rfl)
  refine ⟨w.reg, w.flo, fun X x => ?_⟩
  rw [t.target_eq le_rfl S.war_ne]
  exact cut_hit_vanish S.war_ne (fun I n l => t.leaves ⟨n, l⟩ fun h => x.not_gt h.2.1)

end Trial
end

variable {I : Code ι}

section
variable [ColdTheory]

theorem field_core (ha : Active I) : Function.support (S.field I) ⊆ core s := by
  have := S.ink_strict ha.le (pos_of_ne_zero ha.1)
  rw [ink_zero] at this
  exact (S.short ha.1).core ⟨S.dry _, this.ne'⟩

theorem play_core (ha : Active I) {X} (h : X ∉ core s) :
    jet4 (S.play I) X = 0 := by
  have v : S.play I =ᶠ[nhdsZ X] 0 := by
    rw [S.play_eq (.inl ha.le)]
    filter_upwards [disc_mem_nhdsZ (-s.bandR)] with Y y
    have z : S.field I Y = 0 := by
      by_contra ny
      apply h
      have c : Price (-s.bandR) (Y 2) := S.field_core ha ny
      have d : Price (-s.bandR) (Y 2 - X 2) := (mem_disc.mp y).price 2
      simpa [core] using c.sub d
    rw [voice, dress, Frame.modulate, z, smul_zero]; rfl
  rw [jet4_congr v, jet4_zero]; rfl

end

/-! ## Cost on the subsets needed in the comparison -/

/-- No constant velocity input. -/
def Standard := S.v = 0

theorem Standard.payment {S : Score s b ι} (std : S.Standard) :
    S.payment war = S.prism.payment (S.ink war) := by
  rw [Score.payment, S.degree_bare le_rfl, tape, show S.v = 0 from std]
  rfl

theorem Standard.tested {S : Score s b ι} (std : S.Standard) :
    S.tested war = S.prism.tested (S.ink war) := by
  rw [Score.tested, S.degree_bare le_rfl, tape, show S.v = 0 from std]
  rfl

private def silence (b : Book) : Wage b := ⟨0, 0, 0, 0, 0⟩

private theorem gratis (I) :
    (silence b).sum s (S.degree I) (S.ink I) = 0 := by
  induction I using MI.induction with
  | zero => simp [Wage.sum]
  | step I a ih =>
    rw [degree_add, ink_add, Wage.sum_add, ih, zero_add]
    cases a with
    | none => rw [S.degree_mark, S.ink_mark]; simp [Wage.sum, Wage.token, silence]
    | some j => rw [S.degree_leg, S.ink_leg]; simp [Wage.sum, Pod.toll, Wage.token, silence]

theorem slim (I) : Slim (S.degree I) :=
  ⟨S.no I (by simp) (by simp), S.no I (by simp) (by simp)⟩

theorem play_price [ColdTheory] (std : S.Standard) (ha : Active I)
    (k : Keen s b (S.ink I)) :
    Price (-(I.size * discount s)) (S.play I) := by
  have pays : (silence b).Pays (sandbox b S.v) (core s) := by
    rw [show S.v = 0 from std]
    refine ⟨fun a i => ?_, fun a i => ?_, fun _ _ => .zero, .zero, .zero⟩
    · simp only [silence, sandbox, Pi.zero_apply, add_zero]
      split; exact .one; exact .zero
    · simp only [sandbox, Pi.zero_apply, ite_self]
      exact .zero

  have cash := S.sound.paid _ _ (S.cap (S.unmarked ha.le)) (.cheap (S.slim I) k) _ pays
  rw [gratis, chargeFee, S.ink_card ha.le, degree_size, sub_self, zero_mul, add_zero,
    zero_sub] at cash
  have nz := S.ink_strict ha.le (pos_of_ne_zero ha.1)
  rw [ink_zero] at nz
  rw [S.play_eq (.inl ha.le), voice, dress]
  exact s.frame.price_modulate _ fun X =>
    cash.g S.side 0 X (mt S.degree_eq_zero.mp ha.1) (.inr nz.ne')

variable [ProfileTheory] [ColdTheory] [PrismTheory] [BarkTheory] [BookTheory]

theorem uniform (ha : Active I) : UniformZ s.bandR (S.play I) := by
  rw [S.play_eq (.inl ha.le)]
  have hs := S.music.valid.stage
  have u := S.unmarked ha.le
  by_cases l : S.Loud I
  · exact (hs.fieldStage.uniform (S.audible ha l) (S.hard u l)).mono' (by eprice [s.weight_pos])
  rw [voice, dress, Prism.roll, S.word_zero ha l, Word.zero_dot, Frame.zero_modulate]
  have bark := S.music.valid.book.bark hs
  refine .matrix (fun i j => bark.uniform (bark.matrix.mp (S.tine u ha.1).toCane i j)
    (by rw [s.sound_zero]; exact Price.zero) (by rw [S.ink_card ha.le]; exact u.2) ?_)
  intro X nz
  have c : Price (-s.bandR) (X 2) :=
    S.field_core ha fun z => nz (congrArg (fun a => a i j) z)
  exact ((Price.mon _).mul c).mono (by eprice [s.weight_pos])

/- The unit cost here will be the discount tariff (a positive
cost; negative in prices). -/

private abbrev junior (s : Stage) := -10 * discount s
private abbrev senior (s : Stage) := -1000 * discount s
abbrev expense (s : Stage) := s.ny (s.v 230.467)

omit [ColdTheory] [PrismTheory] [BarkTheory] [BookTheory] in
private theorem base_cost (X) (hx : X ∈ core s) : Price (junior s) (S.pen.base X) := by
  have k := S.music.valid.stage.fieldStage.plane.fieldTape
  have z := k.tape_pen S.music.valid.pilot.timber (Seat.alpha_price s) le_rfl (X := X)
    (R := s.bandR) (by eprice [s.weight_pos]) (by eprice [s.weight_pos]) hx
  exact z.base.plus.mono (by eprice [s.weight_pos])

variable [ArcTheory]

private theorem needed (std : S.Standard) (ha : Active I)
    (r : S.Risk (war-I)) : Price (junior s) (jet4 (S.play I)) := by
  have px := S.play_price std ha (S.keen ha.le r)
  intro X
  refine (price_jet4 (by eprice [s.weight_pos]) ((S.uniform ha).hol X) (fun Y _ => px Y)).mono ?_
  have l := MI.size_mono ha.le
  rw [(S.four r).1] at l
  have : (I.size : ℝ) ≤ 4 := by exact_mod_cast l
  eprice [this, s.weight_pos]

namespace Trial
variable {S} {g : Duel ι} (t : S.Trial g) (std : S.Standard)
include t std

private theorem soft_cost (ha : Active I) (h : ¬ S.Loud I) :
    Price (junior s) (jet4 (S.play I) - jet4 (g I)) := by
  have z := of_not_not (mt (t.loud ha) h)
  rw [z, jet4_zero, sub_zero]
  exact S.needed std ha (S.soft_risk ha.co ((S.complement ha).not.mp h))

variable [PlaneTheory] [Cal.ZoomTheory] [ElemTheory] [CargoTheory] [RecipeTheory]
  [GenericTheory] [Cal.Laws K KC] [MajorityTheory] [WF.HardTheory] [ModeTheory] [CombatTheory]

private theorem source_step (h : I ≤ war) (nz : I ≠ 0)
    {p : ℝ} (hp : p ≤ junior s)
    (below : ∀ J : Code ι, Active J → J < I → S.Loud J → S.Risk J →
      Price p (jet4 (S.play J) - jet4 (g J))) :
    Price ((29+5*I.size) * p) (S.source I - S.target g I) := by
  refine t.source_cost h nz (by eprice [hp, s.weight_pos])
    (fun X hx => (S.base_cost X hx).mono hp)
    (fun _ a _ r => (S.needed std a r).mono hp) (fun J a lt r => ?_)
    (fun _ a _ _ x => ⟨S.play_core a x, t.leaves a (fun q => x q.1)⟩)
  by_cases l : S.Loud J
  · exact below J a lt l r
  exact (t.soft_cost std a l).mono hp

private theorem triple_cost (ha : Active I) (l : S.Loud I) (r : S.Risk I) :
    Price (senior s) (jet4 (S.play I) - jet4 (g I)) ∧
    Price (senior s) (S.residual I - S.tax g I) := by
  have e := S.triple ha l r
  have dc := t.compare ha l (by omega) (t.source_step std ha.le ha.1 le_rfl
    (fun J a lt h q => by
      have := S.triple a h q
      have := MI.size_lt_size lt
      omega))
  rw [S.loss_risk ha l r, e, Nat.cast_ofNat] at dc
  refine ⟨fun X => ?_, dc.snd.mono (by eprice [s.weight_pos])⟩
  have f : s.hard (S.label I) (S.play I) := by
    rw [S.play_eq (.inl ha.le)]
    exact S.hard (S.unmarked ha.le) l
  have u := S.music.valid.stage.fieldStage.uniform (S.audible ha l) (f.sub (t.hard ha))
  rw [Pi.sub_apply, ← jet4_sub (f.reg.holAt X) ((t.hard ha).reg.holAt X)]
  exact (price_jet4 (by eprice [s.weight_pos]) (u.hol X) (fun Y _ => dc.fst Y)).mono
    (by eprice [s.weight_pos])

theorem top_cost {p} (hp : S.Risk war → p ≤ -expense s) :
    Price p (S.source war - S.target g war) := by
  by_cases r : S.Risk war
  · have d := t.source_step std le_rfl S.war_ne (by eprice [s.weight_pos])
      (fun _ a _ l q => (t.triple_cost std a l q).1)
    rw [(S.four r).1, Nat.cast_ofNat] at d
    exact d.mono (by eprice [hp r, s.weight_pos])
  rw [t.source_certain le_rfl S.war_ne r, sub_self]
  exact .zero

/-! ## Payments and tests -/

theorem action_cost {p} (hp : S.Risk war → p ≤ -expense s) :
    ∀ a ∈ S.ink war, Price p (S.prism.payment (S.ink war) a - S.signal g) := by
  intro a ha
  obtain ⟨j, rfl⟩ := S.mem_war.mp ha
  have h := S.live_leg j
  have size : (war-leg j).size ≠ 1 := by
    have eq := co_size h.le
    rw [size_war, leg, MI.size_basis] at eq
    have : 3 ≤ Nat.card ι := t.1
    unfold leg; omega
  rw [← std.payment, S.pay_error]
  split
  · by_cases r : S.Risk (war-leg j)
    · have l := (S.complement h).mp (S.loud_leg j)
      exact (t.triple_cost std h.co l r).2.mono (by eprice [hp (r.mono h.co.le), s.weight_pos])
    rw [(t.certain h.co r).2 size, sub_self]; exact .zero
  exact .zero

theorem action_exact (r : ¬ S.Risk war) :
    ∀ a ∈ S.ink war, S.prism.payment (S.ink war) a = S.signal g :=
  fun _ ha => eq_of_price (fun _ => t.action_cost std (fun q => (r q).elim) _ ha)

theorem common (r : ¬ S.Risk war) :
    S.prism.action (S.ink war) = S.signal g := by
  have e : (S.ink war).map (S.prism.payment (S.ink war)) = (S.ink war).map (fun _ => S.signal g) :=
    Multiset.map_congr rfl (t.action_exact std r)
  have h : (S.ink war).card ≠ 0 := by have := S.music.size; omega
  rw [Prism.action, e]
  simp [nsmul_eq_mul, h]

theorem unison (r : ¬ S.Risk war) : Unison S.prism (S.ink war) := by
  rw [Unison, t.common std r]; exact ⟨t.action_exact std r, S.veto g⟩

variable [LedgerTheory] [Edge] [Test] [RoundKit] {v : Ribbon}

theorem test_cost {p q} (hp : S.Risk war → p ≤ -expense s)
    (hv : TestIn s S.listenAt v) (pv : Price q v) :
    Price (p+q - Soft.fee s - s.pinLoss)
      (S.prism.tested (S.ink war) v - S.battle.test g (S.probe v)) := by
  have act := t.action_cost std hp
  rw [← std.payment] at act
  have d := S.end_war.measure hv pv t.suitable (S.veto g) (t.top_cost std hp)
    (fun j => act _ (S.mem_war.mpr ⟨j, rfl⟩))
  rw [std.tested, t.top] at d
  exact d

theorem test_exact (r : ¬ S.Risk war) (hv : TestIn s S.listenAt v) :
    S.prism.tested (S.ink war) v = S.battle.test g (S.probe v) := by
  obtain ⟨q, pv⟩ := hv.pad.exists_price
  exact eq_of_price fun p => (t.test_cost (p := p + Soft.fee s + s.pinLoss - q) std
    (fun a => (r a).elim) hv pv).mono (by eprice [])

end Trial
end Score
end

section

open ZoomCalc Pod Det Det.Code Soft
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {ι : Type} [Finite ι]
variable {π : Prism s b} {m : Ink b.Wave}

/-! ## Consequences for locks and probes -/

variable [BookTheory]

theorem Concert.score (C : Concert π m) (f : ι → Atom b)
    (e : (MI.letters ι).val.map f = m) {v} (lv : Lifts v) :
    ∃ S : Score s b ι, S.prism = π ∧ S.ink war = m ∧ S.atom = f ∧ S.v = v := by
  have nz : m ≠ 0 := by have := C.size; rintro rfl; simp at this
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero nz
  have same (j) : b.side (f j).2 = b.side a.2 := by
    have p := C.loc (f j) (by rw [← e]; simp) a ha
    have t := (C.valid.book.laws C.valid.stage).team_eq
      (p.high (by eprice [s.weight_pos]))
    exact congrArg Team.side t
  let S : Score s b ι := ⟨π, v, _, f, lv, same, e ▸ C⟩
  exact ⟨S, rfl, S.ink_war.trans e, rfl, rfl⟩

namespace Score
variable (S : Score s b ι)

omit [BookTheory] in
theorem large (h : 3 ≤ (S.ink war).card) : S.Large := by
  rwa [S.ink_card le_rfl, size_war] at h

theorem fresh_note (h : S.prism.Fresh) (j) : Fresh s (S.note j) := by
  refine ⟨S.tuned j, ?_⟩
  rw [note]
  rcases S.atom j with ⟨u,i⟩
  rcases Int.units_eq_one_or u with rfl|rfl
  · rw [Prism.played_pos]; exact (h i).resonance
  rw [Prism.played_neg, Plane.Λ_opp]
  exact (h i).resonance.neg

omit [BookTheory] in
theorem sreed (j) : s.frame.reed (S.note j) = b.sreed s (S.atom j) := by
  rw [note]
  rcases S.atom j with ⟨u,i⟩
  rcases Int.units_eq_one_or u with rfl|rfl <;>
    simp [Prism.played_pos, Prism.played_neg, Frame.reed_opp,
      S.music.valid.reed_note, Book.sreed]
end Score

variable [ProfileTheory] [ColdTheory] [PrismTheory] [BarkTheory] [ArcTheory]
  [PlaneTheory] [Cal.ZoomTheory] [ElemTheory] [CargoTheory] [RecipeTheory]
  [GenericTheory] [Cal.Laws K KC] [MajorityTheory] [WF.HardTheory] [ModeTheory] [CombatTheory]

theorem Concert.unison {w : Word b.Wave} (C : Concert π w.ink) (h : 3 ≤ w.len) :
    Unison π w.ink := by
  let u : Finset (Atom b) := ⟨_, C.clean⟩
  have e : (MI.letters u).val.map Subtype.val = w.ink := by
    rw [show MI.letters u = u.attach from Finset.ext (by simp), Finset.attach_val]
    exact Multiset.attach_map_val _
  obtain ⟨S, E, i, _, std⟩ := C.score _ e (.const 0)
  obtain ⟨g, t⟩ := S.trial (S.large (i ▸ h))
  rw [← E, ← i]
  exact t.unison std (S.pure (by rw [i, Word.word_ink]))

theorem unison_lock (h : π.Valid) (l) (d : (b.lock l).dot π.delta = 0) :
    Unison π (b.lock l).ink :=
  (concert_lock h d).unison ((lock_min h.book h.stage l).trans' (by decide))

theorem unison_probe (h : π.Valid) (d : π.NoSlow) (p) :
    Unison π (b.probe p).ink :=
  (concert_probe h p d).unison ((probe_min h.book h.stage p).trans' (by decide))

variable [LedgerTheory] [Edge] [Test] [RoundKit]

theorem Concert.calibrated {w : Word b.Wave} (C : Concert π w.ink)
    (h : 3 ≤ w.len) (fresh : π.Fresh) :
    Input.Calibrated s π.G (ear (b.cue w.ink)) w (π.action w.ink) (π.tested w.ink) := by
  intro N σ hσ
  have e : (MI.letters (Quire N)).val.map σ = w.ink := by
    rw [show MI.letters _ = Finset.univ from Finset.ext (by simp)]
    exact hσ
  obtain ⟨S, rfl, i, atom, std⟩ := C.score _ e (.const 0)
  obtain ⟨g, t⟩ := S.trial (S.large (i ▸ h))
  have r : ¬ S.Risk war := S.pure (by rw [i, Word.word_ink])
  rw [← i]
  refine ⟨S.note, g, ?_⟩
  rw [show Battle.full _ S.note = S.battle from (S.battle_full r).symm]
  obtain ⟨j⟩ := S.inhabitant
  exact ⟨S.fresh_note fresh, fun k => by rw [S.sreed, atom], S.ready t.1,
    ⟨_, S.near j⟩, S.neutral, S.still_iff.trans S.listenAt_zero.symm, t.2, t.common std r,
    fun _ hv => t.test_exact std r (testIn hv)⟩

theorem renders [IntegrationTheory]
    (h : π.Valid) (f : π.Fresh) (l : ∀ j, (b.lock j).dot π.delta = 0)
    {π' : Prism s b} (h' : π'.Valid) (e : π'.G = π.G) (f' : π'.Fresh) (p : π'.NoSlow) :
    (π.input π').Renders s π'.G := by
  have L j := concert_lock h (l j)
  have m := h.book.lifts_lock.word_ink
  exact {
    fresh := f'
    reed := h'.reed_note
    lock := fun j => by
      rw [e, ← ear_zero, ← h.book.cue_lock h.stage j]
      exact (L j).calibrated ((lock_min h.book h.stage j).trans' (by decide)) f
    probe := fun j => by
      rw [← h.book.cue_probe h.stage j]
      exact (concert_probe h' j p).calibrated ((probe_min h.book h.stage j).trans' (by decide)) f'
    lifts_j := h.liftsOn_action m (fun j _ => (L j).cap)
    lifts_t := fun v hv =>
      h.liftsOn_tested (v := fun _ => v) m (LiftsOn.id.snd.post hv.pad.lifts)
        (fun j _ => (L j).cap) (fun _ _ => hv.pad.padded) (fun _ _ _ => testIn hv)
  }

end

open ZoomCalc Pod Det Det.Code Soft
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {π : Prism s b}

/-! ## Bond quartets -/

/-- Ordering for comparison with the bond hand. -/
def roster (s : Stage) (b : Book) (i : b.Wave) : Fin 4 → Atom b :=
  let x := b.pair s i
  ![(-1, x.1), (1, x.2), (1, x.1), (-1, x.2)]

private theorem roster_ink (i : b.Wave) :
    (MI.letters _).val.map (roster s b i) =
      Ink.duo (b.pair s i).1 + Ink.duo (b.pair s i).2 := by
  rw [show MI.letters (Fin 4) = {2, 0, 1, 3} from Finset.ext (fun j => by fin_cases j <;> simp)]
  conv_lhs => simp [roster]
  rfl

private theorem pair_ink (i : b.Wave) :
    Ink.duo (b.pair s i).1 + Ink.duo (b.pair s i).2 =
      Ink.duo i + Ink.duo (b.bond i) := by
  simp only [Book.pair]; split; rfl; exact add_comm ..

namespace Score

variable {S : Score s b (Fin 4)} {i : b.Wave} (h : S.atom = roster s b i)
include h

private theorem total :
    S.ink war = Ink.duo (b.pair s i).1 + Ink.duo (b.pair s i).2 := by
  rw [S.ink_war, h]
  exact roster_ink i

private theorem lives :
    (fun I => Active I → S.Loud I) = Hand.alive := by
  have x : Active (leg (0 : Fin 4) + leg 2) := Hand.active_pair (by decide)
  have y : Active (leg (1 : Fin 4) + leg 3) := Hand.active_pair (by decide)
  have ex : S.ink (leg 0 + leg 2) = Ink.duo (b.pair s i).1 := by
    rw [ink_add, ink_leg, ink_leg, h, add_comm]; rfl
  have ey : S.ink (leg 1 + leg 3) = Ink.duo (b.pair s i).2 := by
    rw [ink_add, ink_leg, ink_leg, h]; rfl
  funext I; apply propext
  constructor
  · intro l
    constructor
    · rintro rfl; apply l x; rw [SoftInk, ex, Ink.word_duo, b.charge_zero]; rfl
    · rintro rfl; apply l y; rw [SoftInk, ey, Ink.word_duo, b.charge_zero]; rfl
  intro a ha
  by_contra n
  obtain ⟨j, e⟩ := S.duo ha n
  have same {J} (u : Active J) (m : S.ink I = S.ink J) : I = J :=
    S.ext_degree (by rw [S.degree_bare ha.le, S.degree_bare u.le, m]) m
  have t : ((1,j) : Atom b) ∈ S.ink war :=
    Multiset.mem_of_le (S.ink_mono ha.le) (e ▸ Ink.mem_duo.mpr rfl)
  rw [total h, Multiset.mem_add, Ink.mem_duo, Ink.mem_duo] at t
  rcases t with t|t
  · exact a.1 (same x (by rw [e, ex]; exact congrArg _ t))
  · exact a.2 (same y (by rw [e, ey]; exact congrArg _ t))

private theorem notes : S.note = (b.hand s S.prism.note i).four := by
  funext j
  rw [note, h]
  fin_cases j <;> simp [roster, Prism.played_neg, Prism.played_pos, Book.hand, Hand.four,
    Hand.of, Hand.a, Hand.b, Note.opp_opp]

private theorem ring :
    (b.hand s S.prism.note i).ring S.keys = S.battle := by
  rw [battle, lives h, notes h]; rfl

variable [BookTheory]

private theorem other_gap :
    let k := b.hand s S.prism.note i
    s.Gap (k.a.lab - k.b.lab) s.pairGap := by
  let I := leg (0 : Fin 4) + leg 3
  have ha : Active I := Hand.active_pair (by decide)
  have l : Hand.alive I := Hand.alive_pair (by decide)
  rw [← lives h] at l
  have e : b.charge (S.ink I).word = b.letterFreq (S.atom 0) + b.letterFreq (S.atom 3) := by
    simp only [I, ink_add, ink_leg, Ink.word_add, b.charge_add, b.charge_singleton]
  have n := l ha
  rw [Loud, SoftInk, e] at n
  have v := S.music.valid
  have g : s.Gap (S.label I) s.pairGap := by
    rw [label, Prism.actual, e]
    refine (v.book.laws v.stage).pair_gap (.inr (by rw [h]; rfl)) ?_ n (v.roll_price _)
    exact S.music.loc _ (S.mem_war.mpr ⟨0,rfl⟩) _ (S.mem_war.mpr ⟨3,rfl⟩)
  have d := gap_syn g (S.syn ha.le).symm
  unfold I at d
  rw [Battle.label_add, Battle.label_leg, Battle.label_leg, ← ring h] at d
  dsimp only; rw [sub_eq_add_neg]
  exact d

variable [ProfileTheory] [ColdTheory] [PrismTheory] [BarkTheory] [ArcTheory]
  [PlaneTheory] [Cal.ZoomTheory] [ElemTheory] [CargoTheory] [RecipeTheory]
  [GenericTheory] [Cal.Laws K KC] [MajorityTheory] [WF.HardTheory] [ModeTheory] [CombatTheory]
variable [LedgerTheory] [Edge] [Test] [RoundKit]

/-- The slot payments and tested output are given to sufficient accuracy
by the hand's pole terms. -/
private theorem quartet (std : S.Standard) {t}
    (r : Rates b s S.prism.G S.prism.note t) :
    Quartet S.prism i := by
  obtain ⟨g, tr⟩ := S.trial (by simp [Large])
  have q := r.core.quartic (r.sound i) (range_pole _ _) (r.active i).gap
    (by rw [ring h]; exact S.ready tr.1)
    (y := S.pitch 0) (by rw [ring h]; exact S.near 0)
    (other_gap h) (g := g) (by rw [ring h]; exact tr.2)
  have m := (total h).trans (pair_ink i)
  constructor
  · rw [← m]
    intro a ha
    have d := q.signal
    rw [ring h] at d
    rw [r.swap_eq i]
    exact ((tr.action_cost std (fun _ => le_rfl) a ha).sub_trans
      (d.mono (by eprice []))).mono (by eprice [s.weight_pos])
  intro v hv tv
  have med := medic r.rules r.calm hv tv
  have d := q.test med
    ((tv.p_price _ rfl (((r.rules.board r.calm).playing (r.active i).tuned).reed)).mono
      (by unfold inkPrice Params.pole; split_ifs <;> eprice [s.weight_pos]))
  rw [ring h] at d
  have e : S.listenAt = 0 := by
    unfold listenAt cue
    rw [m, S.music.valid.book.cue_of_word_zero S.music.valid.stage (by simp), ear_zero]
  have hv' : TestIn s S.listenAt v := by rw [e]; exact testIn hv
  have a := tr.test_cost std (fun _ => le_rfl) hv' tv.price
  rw [probe, e] at a
  rw [← m, ← r.mVar_eq]
  exact (a.mono (by eprice [s.weight_pos])).sub_trans (d.mono (by eprice [s.weight_pos]))

omit h

theorem quartet_of_fresh [CoreTheory] [BondTheory]
    (v : π.Valid) {t} (f : π.Fresh) (ht : Bond.TrueScale s t) (pairs : b.Pairs s t) (j) :
    Quartet π j := by
  obtain ⟨T, rfl, _, atom, std⟩ := (concert_bond v j).score _
    ((roster_ink (s := s) j).trans (pair_ink j)) (.const 0)
  exact quartet atom std (rates v.stage v.book v.pilot f v.reed_note v.lifts_note ht pairs)

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prim
