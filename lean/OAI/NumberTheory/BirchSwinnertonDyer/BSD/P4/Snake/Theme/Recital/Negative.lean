module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme.Recital.Venue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Clear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Moon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TreeWireSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 BSD.Bound P6 P6.Motion
open Log

namespace Theme.Recital

set_option maxHeartbeats 30000

variable {T : Theme} {C : Context} {coeff : ℝ → Wrd Unit}
  {cap : ℝ → Wide.Pole (BSD.Place ℚ)}
  (h : T.Recital C coeff cap)
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

section
open _root_.HomologicalComplex HomologicalComplex

variable {P : Type*} [Category* P] [Preadditive P] [IsIdempotentComplete P]

lemma represented_tail {X Y Z : Obj P} {f : X ⟶ Y} {g : Y ⟶ Z}
    (s : IsSES f g) (hx : (reps P).essImage X) (hy : (reps P).essImage Y) :
    (reps P).essImage Z := by
  have := s.mono
  have := Obj.splitMono hx hy f
  have := s.epi
  refine ObjectProperty.IsStableUnderRetracts.of_retract
    ⟨s.desc (𝟙 _ - retraction f ≫ f) (by simp),g,?_⟩ hy
  rw [← cancel_epi g, ← Category.assoc, s.g_desc]
  simp [s.zero]

/-- Concentrated, represented cohomology. -/
def PureHom (X : CochainComplex (Obj P) ℤ) (n : ℤ) : Prop :=
  ThinH X n ∧ (reps P).essImage (X.homology n)

lemma pureHom_one {L M R : CochainComplex (Obj P) ℤ} {f : L ⟶ M} {g : M ⟶ R}
    (s : IsSES f g) (l : IsZero (L.homology 0)) (m : PureHom M 0) (r : PureHom R 0) :
    PureHom L 1 := by
  constructor
  · intro i hi
    rcases eq_or_ne i 0 with rfl|ne
    · exact l
    exact s.les.isZero₁ i (r.1 _ (by omega)) (m.1 _ ne)
  · exact represented_tail
      ⟨s.les.exact₃ 0, s.les.mono_g _ l, (s.les.exact₁ 0).epi_iff.mpr
        ((m.1 _ one_ne_zero).eq_of_tgt ..)⟩ m.2 r.2

end

section

open WX
variable {W : WX C}

/-- Vertical Čech complex. -/
abbrev view (x : W.Box) := (RΓ x.slot).obj x.d

lemma pureHom_view {x : W.Box} (s : x.Sound) : PureHom (view x) 0 :=
  ⟨s.conc.isZero, s.repr.ofIso (Γzero x.slot x.d).symm⟩

lemma pureHom_segment {x y z : W.Box} (seg : x.Segment y z)
    (hx : IsZero ((view x).homology 0)) (hy : y.Sound) (hz : z.Sound) :
    PureHom (view x) 1 :=
  pureHom_one ((seg.chart hz.blank).map (cech W.I).cochainFunctor) hx
    (pureHom_view hy) (pureHom_view hz)

private lemma pureHom_wire {w : W.WireBox} (hw : w.Valid) (a)
    (hz : IsZero ((view (w.boxE a)).homology 0)) :
    PureHom (view (w.boxE a)) 1 := by
  let v : W.Plc := Places.const _ arch
  have b : v.Bump a (v.bump a w.ceil) := by
    intro i
    refine ⟨v.le_bump _ _ _, ?_⟩
    intro q hq
    simp [Places.bump,Finsupp.single_eq_of_ne hq]
  exact pureHom_segment (w.segment_bump b) hz
    (hw.soundE (v.high_bump _ _)) (hw.soundR ..)

lemma pureHom_paint {P : Type*} [Category.{0} P] [Preadditive P] (p : W.Paint P)
    (w) (d) (n : ℤ)
    (s : PureHom ((RΓ (W.XG (.clear _) w)).obj d) n) :
    PureHom ((RΓ (p.pa w)).obj d) n := by
  rw [p.pa_def]
  let e (i) :
      p.obs.obj (((RΓ (W.XG (.clear _) w)).obj d).homology i) ≅
        ((RΓ ((Sh.push p.obs).obj (W.XG (.clear _) w))).obj d).homology i :=
    (Sh.cohomPush p.obs _ i).app d
  constructor
  · exact fun i hi => (p.obs.map_isZero (s.1 i hi)).of_iso (e i).symm
  · obtain ⟨a,⟨r⟩⟩ := RepBy.exists_repBy s.2
    exact ((r.change p.f).pre (e n).symm).represented

end

section
variable (a : ↥T.A)

/-- The uncut negative-grade word. -/
abbrev low := h.X.word (.a a.prop)

/-- Grade twist. -/
abbrev when := h.X.pitch (.a a.prop) (T.eve a)

lemma valid_low : (h.W .a).Valid (h.low a) := h.X.valid_word .a _

private abbrev dusk := h.X.orbit.dusk (h.X.zone .a) h.X.coeff a

private lemma when_eq :
    h.when a = ((h.dusk a).boxE (-h.X.cap a)).d := by
  refine (h.X.pitch_night a).trans ?_
  rw [WX.WireBox.boxE_d,map_neg]
  rw [sub_eq_add_neg,h.X.extra_eq]
  rfl

private lemma leg_when : (h.when a).leg = 0 := by
  rw [when_eq,WX.WireBox.leg_cap]
  rfl

private lemma width_when (i : Unit) :
    (h.when a).twist.width a i =
      (T.shadow a).width a + - Wide.deg (cap a) := by
  rw [when_eq,WX.WireBox.width_cap,ite_eq_left (show a = (h.dusk a).root from rfl)]
  change (h.X.orbit.veil C T a).twist.width a i + (-h.X.cap a).deg i = _
  rw [Orbit.veil_plain,LegTwist.twist_plain,Scale.width_tau,Twist.width_const,Scale.sc_apply]
  change (h.X.place i).len • (T.shadow a).width a + _ = _
  rw [place_X,Place.full_len,one_smul]
  simp [cap_X]

lemma low_eq (i : Unit) :
    h.low a i = (coeff a).dual.reaxis (fun _ => a) := by
  change ((h.X.tone a i).reaxis (fun _ => a)).dual = _
  rw [h.tone_X (T.A_all a.prop),WW.reaxis_dual]

private lemma margin_when (i : Unit) :
    (h.W .a).margins (h.valid_low a) (h.when a).leg a i =
      (coeff a).dual.margin C.model.cost () := by
  rw [leg_when]
  simpa [WX.margins,low_eq] using
    (coeff a).dual.margin_reaxis C.model.cost () (f := fun _ => a) (fun _ _ _ => rfl)

private lemma small :
    (-(h.when a).twist).BigOn {a} ((h.W .a).margins (h.valid_low a) (h.when a).leg) := by
  rw [Twist.bigOn_singleton,Twist.width_neg]
  intro i
  rw [margin_when]
  change _ ≤ - ((h.when a).twist.width a i)
  rw [width_when,T.root_shadow]
  have e := h.neg a a.prop
  unfold bar at e
  linarith [T.good.b_pos]

private lemma lower_zero :
    IsZero (((RΓ ((h.W .a).XG (.clear _) (h.low a))).obj (h.when a)).homology 0) := by
  have ge := ((h.W .a).flex_ord (.clear _) (h.valid_low a)).lower (h.small a)
  rw [Set.ncard_singleton, Nat.cast_one] at ge
  exact (CochainComplex.exactAt_of_isGE _ 1 0 (by decide)).isZero_homology

lemma back_pure : PureHom (h.M.backComplex a.prop) 1 := by
  change PureHom ((RΓ ((h.paint .a).pa (h.low a))).obj (h.when a)) 1
  apply pureHom_paint
  have valid : (h.dusk a).Valid :=
    WX.WireBox.Stable.valid (h.X.orbit.stable (h.X.zone .a) h.X.coeff a)
  have z := h.lower_zero a
  rw [when_eq] at z ⊢
  exact pureHom_wire valid _ z

/-- Choose actual representatives in these degrees. -/
def back : room T C .a := (h.back_pure a).2.choose

lemma negative {x} (hx : x ∈ T.A) :
    ThinH (h.M.backComplex hx) 1 ∧
      Nonempty (RepBy ((h.M.backComplex hx).homology 1)
        (pool h.back (Dawn.note T 0 x))) := by
  refine ⟨(h.back_pure ⟨x,hx⟩).1,?_⟩
  rw [show pool h.back (Dawn.note T 0 x) = _ from pool_note h.back ⟨x,hx⟩]
  exact ⟨⟨(h.back_pure ⟨x,hx⟩).2.choose_spec.some.symm⟩⟩

end

end Theme.Recital
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
