module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Rhythm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Inverted

/-!
# Crossing the y-width on the edge

Reduce a seed request at low y-width to the one at the
increased y-width. The high short and long durations are
longer by a guard for this width gap.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Short Log Response

variable {α I : Type} [Finite I] [LinearOrder I] {b : Budget α}

/-- Cumulation of guard on a marker, adding another marker. -/
lemma sustain {P : Panel b I} {p q : Cut (OTb b I)}
    (h : (P.cons p).Guard q) (hp : (P.cons p).Safe)
    (m : Cut (OTb b I)) :
    (P.cons (m+p)).Guard (m+q) := by
  intro A
  simp only [Arena.slot,Panel.cuts_cons,List.map_cons]
  rw [map_add,map_add]
  have w := Sat.Slides.of_killed (hp A).head (h A)
  exact Sat.Slides.killed ((w.mono (le_add_of_nonneg_left (by exact bot_le))).relax (by simp))

namespace Stage
variable {R : Realization} [R.World]
variable {N : Model R} {W : α → AxBlock ℝ Ax} (P : Stage N b W)


abbrev post := P.panel.cons (iarch y P.jump)
abbrev mixed (s) := P.panel.cons (iarch x s + iarch y P.jump)

lemma post_guard : P.post.Guard (iarch x P.gap) := swap_rule (P.rule P.jump_le)

lemma post_chamber : Chamber Set.univ P.post :=
  ⟨swap_safe (Panel.safe_rule (P.rule P.jump_le)),
    armed P.post_guard (t := P.jump) (Panel.guard_mem (by simp [post]))⟩

lemma mixed_guard (s) : (P.mixed s).Guard (iarch x (s + P.gap)) := by
  rw [iarch_add]
  exact sustain P.post_guard P.post_chamber.safe _

lemma guard_all (s) : ∀ q ∈ (P.marker (s + P.gap)).cuts, (P.mixed s).Guard q := by
  simp only [marker,Panel.cuts_cons,List.mem_cons]
  rintro q (rfl|h)
  · exact P.mixed_guard s
  · exact Panel.guard_mem (List.mem_cons_of_mem _ h)

lemma mixed_chamber (s) : Chamber Set.univ (P.mixed s) := by
  refine ⟨Panel.safe_cons_add.mpr ⟨(P.instrument.marked s).safe,P.post_chamber.safe⟩, ?_⟩
  intro i hi
  obtain ⟨_,g⟩ := (P.instrument.marked (s+P.gap)).armed i hi
  exact ⟨_,g.weaken (P.guard_all s)⟩


lemma tuneStep {s t} (e : s + P.gap = t) :
    Step R W P.high (P.marker t) P.high (P.mixed s) := by
  subst t
  refine ⟨le_rfl, fun a _ => QSlot.Step.self.mpr ?_⟩
  rw [Panel.on_eq (P.marker _)]
  intro q hq
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp hq
  exact (P.guard_all _ _ h).killed a _

lemma postStripe : Stripe P.low P.high P.panel P.panel P.post :=
  QSlot.Stripe.cut P.jump_add

lemma mixStripe (s) : Stripe P.low P.high (P.marker s) (P.mixed s) P.post :=
  QSlot.Stripe.tail P.jump_add rfl

abbrev top := P.instrument.glass P.high
abbrev bot := P.instrument.glass P.low
abbrev mix (s) := seat R W P.c.pair.word P.high (P.mixed s)
abbrev mixRig (s) : Rig (saw ..) (P.mix s) :=
  P.instrument.tuned.rig ((P.mixed_chamber s).mono (Set.subset_univ _)) _

abbrev up : P.bot.wire ⟶ P.top.wire :=
  (P.postStripe.fst R W).arrow _
abbrev tap : P.top.wire ⟶ seat R W P.c.pair.word P.high P.post :=
  (P.postStripe.snd R W).arrow _
abbrev tail (s) : P.bot.mark s ⟶ P.mix s :=
  ((P.mixStripe s).fst R W).arrow _
abbrev tune {s t} (e : s + P.gap = t) : P.top.mark t ⟶ P.mix s :=
  (P.tuneStep e).arrow _
abbrev rise (s) : P.bot.mark s ⟶ P.top.mark s :=
  (Step.inc (P.postStripe.fst R W).le).arrow _

lemma lift_rise (s) : (P.bot.rig s).Lift (P.top.rig s) (P.rise s) :=
  P.instrument.tuned.lift (P.instrument.chamber s) (P.instrument.chamber s) _

lemma lift_tune {s t} (e : s + P.gap = t) :
    (P.top.rig t).Lift (P.mixRig s) (P.tune e) :=
  P.instrument.tuned.lift (P.instrument.chamber _) ((P.mixed_chamber _).mono (Set.subset_univ _)) _

lemma lsm_tail (s) : (P.bot.rig s).LSM (P.mixRig s) (P.tail s) :=
  (P.instrument.tuned.split (P.instrument.chamber s)
    ((P.mixed_chamber s).mono (Set.subset_univ _))
    (P.post_chamber.mono (Set.subset_univ _))
    (P.mixStripe s)
    (P.instrument.tuned.warm_all
      (P.instrument.marked s).safe (P.instrument.marked s).armed)).1

@[reassoc]
lemma read_rise (s) : P.bot.read s ≫ P.rise s = P.up ≫ P.top.read s := by
  simp only [bot,top,Instrument.glass,Instrument.probe,up,rise,Step.arrow_trans]

lemma read_tail {s t} (e : s + P.gap = t) :
    P.bot.read s ≫ P.tail s = P.up ≫ P.top.read t ≫ P.tune e := by
  simp only [bot,top,Instrument.glass,Instrument.probe,up,tune,tail,Step.arrow_trans]


lemma tune_short :
    P.rise P.mid ≫ P.top.clip P.highShort_le ≫ P.tune P.short_add =
      P.bot.clip P.short_le ≫ P.tail P.short := by
  simp only [bot,top,Instrument.glass,rise,tune,tail,Step.arrow_trans]

lemma tap_zero {s t} (e : s + P.gap = t) {Z} (z : Z ⟶ P.top.wire)
    (a : Z ⟶ P.bot.mark s)
    (h : z ≫ P.top.read t ≫ P.tune e = a ≫ P.tail s) :
    z ≫ P.tap = 0 := by
  let j := ((P.mixStripe s).snd R W).arrow P.c.pair.word
  have f : (P.top.read t ≫ P.tune e) ≫ j = P.tap := by
    simp only [top,Instrument.glass,Instrument.probe,tune,j,tap,Step.arrow_trans]
  have g : P.tail s ≫ j = 0 := ((P.mixStripe s).exact (P.post_chamber.safe.regular R W) _).zero
  rw [← f, ← Category.assoc, h, Category.assoc, g, comp_zero]


lemma retune (high : P.HighSeed) : P.Seed := by
  change P.top.Seed _ _ at high
  change P.bot.Seed _ _
  have hr := P.post_chamber.safe.regular R W
  have exact : ExactPair P.up P.tap := P.postStripe.exact hr _
  have : Mono P.up := P.postStripe.mono hr _
  obtain ⟨r,fixes,shorter,lift⟩ := high
  let z := P.rise P.mid ≫ r
  have tail :
      z ≫ P.top.read P.highShort ≫ P.tune P.short_add = P.bot.clip P.short_le ≫ P.tail P.short := by
    rw [← P.tune_short, ← shorter, Category.assoc, Category.assoc]
  refine ⟨exact.lift z (P.tap_zero _ _ _ tail), ?_, ?_, ?_⟩
  · rw [← cancel_mono P.up,Category.assoc,ExactPair.lift_f,Category.id_comp]
    rw [read_rise_assoc, fixes, Category.comp_id]
  · have := (P.lsm_tail P.short).split
    rw [← cancel_mono (P.tail P.short),Category.assoc,P.read_tail P.short_add,
      ExactPair.lift_f_assoc,tail]
  · apply (P.lsm_tail _).lift_of_comp
    rw [Category.assoc,P.read_tail P.long_add,ExactPair.lift_f_assoc]
    rw [Category.assoc, ← Category.assoc r]
    exact (P.lift_rise _).comp (lift.comp (P.lift_tune _))

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
