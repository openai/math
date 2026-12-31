module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Mic.IrisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Array
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Light
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Optical microscope for the annular axial solver

ADS `dann`, high tones and optical splice averaging; cf also F.D. A joint
optical source must handle not just the first packet modes but also
the much faster new E tones, as well as the pulse mode. The multiplier
here preserves the old wave period on old modes. New hits are introduced
only in the new sectors. Local phase scan width can depend on mode.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Cavity

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open G G.Mic G.Lyre Place Aurora.Weather
open scoped ArrayFast

-- Prioritize the path via the group for elaboration.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom] (i : Issue)

abbrev book := Book.openSet i.y i.h
abbrev idx := Fin (dim i.menu)
abbrev label := Code i.menu K
abbrev box := Lightbox (book i) (label i)
abbrev mode := Spool i.menu

def lamp (h : Haze) (l : Local (idx i)) : Beacon (idx i) where
  scope := l.scope i
  zone := zone i
  per k X := l.per k X
  factor := Local.factor i h
  χ := h.χ

variable (s : Skin i.menu) (a : Atlas (book i)) (h : Haze) (m : box i)
  (Γ : Set (mode i)) (w : ℝ)

/-- Ingredients. -/
structure Oven : Prop where
  credible : i.Credible
  haze : h.Ready i
  fresh : (Glocal s).Legal i w
  compass : Compass a
  tempo : ∃ per, Tempo a m per
  grid {e} : CartInt e → e ≠ 0 → e ∈ m.grid
  vue {X e} : CartInt e → e ≠ 0 → m.vue X e → lit (book i) X
  rotate (φ : Rotate.Map) {X e} : (∃ t z, φ.iso = .az t z) → CartInt e → e ≠ 0 →
    m.vue X e → m.vue (φ.iso.pos X) (sign φ.star e) →
      m.grad (φ.iso.pos X) (sign φ.star e) = sign φ.star (φ.iso.m *ᵥ m.grad X e)
  weight : Clock.Weight Γ w
  has {k} : s.plan.Has k → k ∈ Γ

/-- Tests in three sectors for application of the multiplier. -/
structure Sample (f : mode i → K4 → KC) : Prop where
  spectrum {k} : CartInt k → k ≠ 0 → f k ≠ 0 → k ∈ Γ
  gs {k} : CartInt k → eh k = 0 → gh k ≠ 0 → f k ≠ 0 →
    ∃ Y, (Glocal s).Exam Y ∧ f k = Y k
  hard {k} : CartInt k → eh k ≠ 0 → f k ≠ 0 → FreshEH m (eh k) (f k)
  pure {k} : CartInt k → k ≠ 0 → eh k = 0 → gh k = 0 → f k ≠ 0 →
    Snow (book i) (chi k) ∧ Fresh a (chi k) (f k)

/-- One joint reading, covering the three sectors, usable in the
old scope too. -/
structure Bell (l : Local (idx i)) : Prop where
  legal : l.Legal i w
  switch : (Glocal s).Switch l
  hit {k X} : l.Hit k X → (Glocal s).Hit k X ∨ lit (book i) X
  exam {f} : Sample i s a m Γ f → l.Exam f
  rotate (φ : Rotate.Map) : (∃ t z, φ.iso = .az t z) → l.Rotation l φ Set.univ
  per_g (k) : eh k = 0 → gh k ≠ 0 → l.per k = (Glocal s).per k
  per_pure (k) : eh k = 0 → gh k = 0 → l.per k = fun _ => (chi k * north a)⁻¹
  per_eh : ∃ per, Tempo a m per ∧ ∀ k, eh k ≠ 0 → l.per k = fun X => per X (eh k)

def Done (b : Beacon (idx i)) : Prop :=
  ∃ l, Bell i s a m Γ w l ∧ b = lamp i h l

variable {i s a h m Γ w}

namespace Done
variable {b : Beacon (idx i)} (d : Done i s a h m Γ w b)
include d

theorem lifts : Clock.LiftsSeq b.per := by
  obtain ⟨_, hr, rfl⟩ := d
  exact hr.legal.lifts.ofK

theorem reads (Ω) {P : Space (Site (idx i))}
    (pass : ∀ f, P f → ∀ x, Sample i s a m Γ (Clock.mode (fun t => f (x, t))))
    (paint : ∀ f, P f → P (fun z => Lucid.Scope.paint b.per (fun t => f (z.1, t)) z.2)) :
    b.Reads Ω P := by
  obtain ⟨_, hr, rfl⟩ := d
  exact ⟨fun hf x => (hr.exam (pass _ hf x)).pass i Ω, paint _⟩

theorem clear (Ω) {A : Ether}
    (cut : A (fun _ => h.χ))
    (factor : A (fun _ => Local.factor i h))
    (hol : ∀ F, A F → ∀ x z, z ∈ Ω → z ∈ zone i → close i 10 z.1 →
      Hol (F x) (disc (2.15 * depth i) z)) :
    b.Clear Ω A := by
  obtain ⟨_, hr, rfl⟩ := d
  refine ⟨cut, factor, ?_⟩
  intro k z p hit hp hv F hF x
  have foc := hr.legal.focus (Local.hit_scope.mp hit).2
  exact hol F hF x z hit.here hp.1 foc.close hv.arc
    (fun _ ht => mem_disc.mpr ((mem_disc.mp (hp.2.1 ht)).mono foc.scan))

theorem link {Ω Y : Avg.Port} {φ : Rotate.Map} {c}
    (hh : h.Ready i) (haz : ∃ t z, φ.iso = .az t z) (hd : ∀ z ∈ Y, Dilation i c z.2) :
    b.Link Ω φ Y c := by
  obtain ⟨_, hr, rfl⟩ := d
  constructor
  · intro z hz
    refine (hh.covariance haz (hd z hz)).1.trans (Eq.symm ?_)
    rw [Rotate.Map.scalar_apply]
    cases φ.star
    · rfl
    · exact congrFun hh.real_χ z
  · rintro k _ z rfl hz hk hk'
    exact (hr.rotate φ haz).multiplier_covariant hh haz (Set.mem_univ _) (hd z hz)
      (Local.hit_scope.mp hk).2 (Local.hit_scope.mp hk').2

theorem ready [ArcTheory] {Ω : Avg.Port} {g : MF} {w' ε}
    (hh : h.Ready i)
    (aligned : ∀ k X, (Glocal s).Hit k X ∨ lit (book i) X →
      HolAt g X ∧ Price (1000 * pitch i) (g X - nominal i.ann X) ∧
      ∀ j, Price (-0.001 * depth i) (difZ g X (Pi.single j 1)))
    (window : ∀ z ∈ Ω ∩ zone i, close i 10 z.1 → disc (2.15 * depth i) z ⊆ Ω)
    (wide : Avg.Wide w' Ω) (width : Mic.width i ≤ w') (hw : w ≤ w') (hε : ε ≤ gain i) :
    b.Ready Ω w' ε g := by
  obtain ⟨l, hr, rfl⟩ := d
  have a : l.Alignment i g :=
    ⟨fun hit => (aligned _ _ (hr.hit hit)).1, fun hit => (aligned _ _ (hr.hit hit)).2.1,
      fun hit => (aligned _ _ (hr.hit hit)).2.2⟩
  have r := (hr.legal.mono hw).ready hh a width wide fun z hz _ hit _ hy =>
    window z hz (hr.legal.focus hit).close
      (mem_disc.mpr ((mem_disc.mp hy).mono (hr.legal.focus hit).scan))
  exact { r with aim := fun hit hz =>
    ⟨(r.aim hit hz).ne, fun _ _ _ p q => ((r.aim hit hz).estimate _ _ _ p q).mono
      (add_le_add_right hε _)⟩ }

end Done

/-! ## Combining the three sectors -/

namespace Oven

section
omit [Size] [Socket]

theorem pocket_shutter (hc : i.Credible) {p} (hp : (book i).Shutter p) :
    p ∈ i.ann.pocketBand := by
  have r := hc.regular
  apply Door.band r
  have lt : i.cost < depth i := by eprice [i.y.pos]
  have lt : i.cost + i.cost < 2 * (book i).d := by rw [two_mul]; exact add_lt_add lt lt
  have small := hp.depth.high lt
  have k := small.add small
  have low {x} (hx : T.Glide.Pos i.cost x) : Low i.cost x := by
    simpa using hx.inv.inv (inv_ne_zero hx.pos.ne')
  have h := k.abs_lt ((low r.a).mul (low r.quiet))
  rw [abs_of_pos (mul_pos r.a.pos r.quiet.pos), ← two_mul, abs_mul, abs_of_pos zero_lt_two] at h
  linarith only [h]

theorem close_lit (hc : i.Credible) {X} (hx : lit (book i) X) :
    close i 10 X := by
  obtain ⟨p, hp, rfl⟩ := hx
  have pd := i.y.nextScale.Hdiam_pos
  have lt : i.y.nextDialPrices.W < 2 * depth i := by
    simp [Slip.nextDialPrices, Dial.fees]; eprice [i.y.pos]
  have h := (hp.depth.high lt).abs_lt i.y.nextScale.Hdiam.low
  rw [abs_of_pos pd] at h
  intro e he
  change |i.ann.level (i.ann.pocketChart p)| ≤ _
  rw [Door.level_chart hc.regular (pocket_shutter hc hp)]
  refine h.le.trans (le_mul_of_one_le_left pd.le ?_)
  have : 0 < K.real e := by simpa using K.real_strictMono he
  linarith only [this]

end

private def tune (X r Y : K4) := KC.phase (r ⬝ᵥ (Y - X))

variable (o : Oven i s a h m Γ w)
include o

section
omit [Socket]

private theorem tune_focus [ElemTheory] [ArcTheory]
    {l : Local (idx i)} {k X r}
    (ht : lit (book i) X)
    (hf : 2.15 * depth i ≤ l.fee k X)
    (he : l.phase k X = tune X r)
    (hp : Price (l.fee k X + 0.01 * depth i) (l.per k X))
    (model : let v := l.per k X • ((axesAt i X)ᵀ *ᵥ r)
             Price 0 v ∧ Price (toll i) (v 1 - 1)) :
    l.Focus i k X := by
  have cl := close_lit o.credible ht
  let dot := dotProductBilin K K r
  have hol (u) : HolAt KC.phase u := ⟨_, hol_phase u⟩
  refine ⟨cl, hf, hp, ?_, ?_, ?_⟩
  · intro z _
    rw [he, tune, ← starRingEnd_apply, KC.conj_phase, ← KC.phase_add, neg_add_cancel,
      KC.phase_zero]
  · rw [he]
    exact (hol _).comp ((HolAt.id.sub (.const X)).linear dot)
  intro u hu hx
  rw [← o.haze.axes_pocket (o.haze.toLight.close_mono cl (by norm_num)) hu hx]
  refine ⟨_, ?_, model⟩
  intro v
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, he]
  have hz (d : K4) : HasDifZ (fun x => x - X) X d d :=
    by simpa using (HasDifZ.id (x := X) (v := d)).sub (.const X)
  refine ((hz _).linear dot).phase.difZ.trans ?_
  exact (mul_assoc ..).trans (mul_comm ..)

private theorem axes_shutter {X p} (hp : (book i).Shutter p)
    (hx : (book i).ann.pocketChart p = X) :
    axesAt i X = Aurora.Weather.axes (book i) p :=
  o.haze.axes_pocket (o.haze.toLight.close_mono (close_lit o.credible ⟨p, hp, hx⟩)
    (by norm_num)) (pocket_shutter o.credible hp) hx

private def night (a : Atlas (book i)) (X : K4) (η : K) (r : K4) : Prop :=
  let v := (η * north a)⁻¹ • ((axesAt i X)ᵀ *ᵥ r)
  Price 0 v ∧ Price (toll i) (v 1 - 1) ∧
  ∀ Y, Fresh a η Y → Hol (star (tune X r) * Y) (disc (2.15 * depth i) X)

private def starlet (a : Atlas (book i)) (X : K4) (η : K) :=
  Classical.epsilon (night a X η)

private theorem night_starlet {X η} (hx : lit (book i) X) (hη : Snow (book i) η) :
    night a X η (starlet a X η) := by
  obtain ⟨p, hp, rfl⟩ := hx
  apply Classical.epsilon_spec
  obtain ⟨r, v, v1, hol⟩ := o.compass.patch hp hη
  refine ⟨r, ?_⟩
  rw [night, o.axes_shutter hp rfl]
  have le : toll i ≤ 0.2 * depth i := by eprice [i.y.pos]
  exact ⟨v, v1.mono le, by simp only [← KC.conj_phase] at hol; exact hol⟩

private def per : K4 → label i → K := o.tempo.choose

private theorem hard {X e} (he : CartInt e) (hn : e ≠ 0) (hv : m.vue X e) :
    let v := o.per X e • ((axesAt i X)ᵀ *ᵥ ((2 * K.pi) • m.grad X e))
    v 1 = 1 ∧ Price 0 v ∧ Price (0.62 * flash (book i)) (o.per X e) := by
  obtain ⟨p, hp, rfl⟩ := o.vue he hn hv
  rw [o.axes_shutter hp rfl]
  exact o.tempo.choose_spec.reads p e hp hv

private theorem hard_rotate (φ : Rotate.Map) (haz : ∃ t z, φ.iso = .az t z)
    {X e} (he : CartInt e) (hn : e ≠ 0)
    (hv : m.vue X e) (hv' : m.vue (φ.iso.pos X) (sign φ.star e)) :
    o.per (φ.iso.pos X) (sign φ.star e) = sign φ.star (o.per X e) := by
  have cl := close_lit o.credible (o.vue he hn hv)
  have ax : axesAt i (φ.iso.pos X) = φ.iso.m * axesAt i X := by
    obtain ⟨t, z, e⟩ := haz
    rw [e]
    exact o.haze.axes_az t z (o.haze.toLight.close_mono cl (by norm_num))
  have f := (o.hard he hn hv).1
  have se : CartInt (sign φ.star e) := by cases φ.star; exact he; exact he.neg
  have sne : sign φ.star e ≠ 0 := by cases φ.star <;> simp [sign, hn]
  have g := (o.hard se sne hv').1
  rw [ax, o.rotate φ haz he hn hv hv', Matrix.transpose_mul] at g
  rw [Pi.smul_apply, smul_eq_mul] at f g
  have n := right_ne_zero_of_mul (f ▸ one_ne_zero)
  apply mul_right_cancel₀ n
  have rot (v : K4) :
      ((axesAt i X)ᵀ * φ.iso.mᵀ) *ᵥ ((2 * K.pi) • (φ.iso.m *ᵥ v)) =
      (axesAt i X)ᵀ *ᵥ ((2 * K.pi) • v) := by
    rw [← Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_assoc, φ.iso.orth, mul_one]
  cases heq : φ.star
  · rw [heq] at g
    simp only [sign, Bool.cond_false, rot] at g
    simp only [sign, Bool.cond_false]
    exact g.trans f.symm
  · rw [heq] at g
    simp only [sign, Bool.cond_true, smul_neg, Matrix.mulVec_neg, rot, Pi.neg_apply,
      mul_neg] at g
    simp only [sign, Bool.cond_true, neg_mul, f]
    rw [← g, neg_neg]

end

open scoped Classical

/-- Splice in new readings off the old sector. No extra hits in the
old sector; lit there is exactly the old hit predicate. -/
private def receiver : Local (idx i) where
  seen := Γ
  lit k X :=
    if eh k ≠ 0 then m.vue X (eh k)
    else if gh k ≠ 0 then (Glocal s).Hit k X
    else lit (book i) X ∧ Snow (book i) (chi k)
  fee k X :=
    if eh k ≠ 0 then 0.6 * flash (book i)
    else if gh k ≠ 0 then (Glocal s).fee k X
    else 2.15 * depth i
  per k X :=
    if eh k ≠ 0 then o.per X (eh k)
    else if gh k ≠ 0 then (Glocal s).per k X
    else (chi k * north a)⁻¹
  phase k X :=
    if eh k ≠ 0 then tune X ((2 * K.pi) • m.grad X (eh k))
    else if gh k ≠ 0 then (Glocal s).phase k X
    else tune X (starlet a X (chi k))

omit o in
private theorem old {k X} (hit : (Glocal s).Hit k X) :
    eh k = 0 ∧ gh k ≠ 0 := by
  have hl : s.Legal k := hit.seen
  constructor
  · exact congrArg Code.pack.symm (funext hl.other)
  · intro hn
    have g : (gh k).play = true := hl.play
    rw [hn, Head.Score.play_zero] at g
    contradiction

private theorem switch : (Glocal s).Switch o.receiver where
  hit hit := ⟨hit.int, hit.ne, o.has (Glocal.has hit), by
    simpa only [receiver, ite_eq_left (old hit).2, ite_eq_right (not_not_intro (old hit).1)] using hit⟩
  phase hit := by
    simp only [receiver, ite_eq_left (old hit).2, ite_eq_right (not_not_intro (old hit).1)]
  fee hit := by
    simp only [receiver, ite_eq_left (old hit).2, ite_eq_right (not_not_intro (old hit).1)]
  per hit := by
    simp only [receiver, ite_eq_left (old hit).2, ite_eq_right (not_not_intro (old hit).1)]
  blind h hn _ _ hit := hn (by
    simpa only [receiver, ite_eq_left (old hit).2, ite_eq_right (not_not_intro (old hit).1)] using h.lit)

private theorem hit {k X} (h : o.receiver.Hit k X) :
    (Glocal s).Hit k X ∨ lit (book i) X := by
  have l := h.lit
  dsimp only [receiver] at l
  split at l
  · exact .inr (o.vue (cartInt_decode.mp h.int).1 ‹_› l)
  split at l
  · exact .inl l
  · exact .inr l.1

private theorem exam {f} (hf : Sample i s a m Γ f) : o.receiver.Exam f where
  spectrum {k X} hk hn hv := by
    have ne : f k ≠ 0 := fun e => hv (congrFun e X)
    refine ⟨hk, hn, hf.spectrum hk hn ne, ?_⟩
    dsimp only [receiver]
    split
    · exact (hf.hard hk ‹_› ne).support X hv
    · rename_i he
      split
      · obtain ⟨_, ex, e⟩ := hf.gs hk (not_not.mp he) ‹_› ne
        rw [e] at hv
        exact ex.spectrum hk hn hv
      · rename_i hg
        obtain ⟨s, ex⟩ := hf.pure hk hn (not_not.mp he) (not_not.mp hg) ne
        exact ⟨ex.support X hv, s⟩
  clear {k X} hx := by
    by_cases ne : f k = 0
    · rw [ne, mul_zero]; exact Hol.const 0
    have l := hx.lit
    dsimp only [receiver] at l ⊢
    split_ifs at l ⊢ with he hg
    · refine ((hf.hard hx.int he ne).hol X l).congr ?_
      intro Y _
      rw [Pi.mul_apply, Pi.star_apply, tune, ← starRingEnd_apply, KC.conj_phase,
        smul_dotProduct, smul_eq_mul]
      simp only [KC.wave, mul_neg]
    · obtain ⟨_, ex, e⟩ := hf.gs hx.int (not_not.mp he) hg ne
      rw [e]
      exact ex.clear l
    · exact (o.night_starlet l.1 l.2).2.2 _
        (hf.pure hx.int hx.ne (not_not.mp he) (not_not.mp hg) ne).2

omit [Zoom] [Request] [Design] [Forecast] [Size] [Socket] o in
private theorem sign_ne {A : Type} [AddGroup A] (b : Bool) (x : A) :
    sign b x ≠ 0 ↔ x ≠ 0 := by cases b <;> simp [sign]

private theorem rotated (φ : Rotate.Map) (haz : ∃ t z, φ.iso = .az t z) :
    o.receiver.Rotation o.receiver φ Set.univ := by
  intro k X _ hit hit'
  have l := hit.lit
  have l' := hit'.lit
  have e : eh (sign φ.star k) = sign φ.star (eh k) := by cases φ.star <;> rfl
  have g : gh (sign φ.star k) = sign φ.star (gh k) := by cases φ.star <;> rfl
  have c : chi (sign φ.star k) = sign φ.star (chi k) := by cases φ.star <;> rfl
  simp only [receiver, e, g, c, sign_ne] at l l' ⊢
  split_ifs at l l' ⊢
  · exact o.hard_rotate φ haz (cartInt_decode.mp hit.int).1 ‹_› l l'
  · exact Glocal.rotation rfl φ Set.univ (Set.mem_univ _) l l'
  · cases φ.star <;> simp [sign]

section
omit [Request] [Design] [Forecast] [Size] [Socket] o

private theorem low_int {x : K} (h : IntK x) (hne : x ≠ 0) : Low 0 x := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  rcases hne.lt_or_gt with hn|hn
  · rw [abs_of_neg hn]
    linarith only [h.add_one_le IntK.zero hn]
  · rw [abs_of_pos hn]
    linarith only [IntK.zero.add_one_le h hn]

private theorem lifts_split {A R B S : Type} [Reps A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [Reps B S] [RepsCart B S]
    {U : Set A} {f : A → K} {g : A → B}
    (hg : LiftsOn g U) (hint : ∀ a ∈ U, CartInt (g a))
    (h : LiftsOn f {a ∈ U | g a ≠ 0}) (k : LiftsOn f {a ∈ U | g a = 0}) :
    LiftsOn f U := by
  refine LiftsOn.glue₂ (DetectOn.ne hg (.const 0))
    ((DetectOn.high hg 0).congr ?_) (fun a _ => ne_or_eq (g a) 0) h k
  intro a ha
  constructor
  · intro hv
    apply Cart.coord.injective
    rw [map_zero]
    exact funext fun i => by_contradiction fun hn => low_int (hint a ha i) hn
      (Cart.high_iff.mp hv i)
  · intro hv
    rw [hv]
    exact High.zero

end

private theorem lifts : Clock.LiftsSeq o.receiver.per := by
  refine lifts_split (LiftsOn.id.fst.post lifts_eh)
    (fun _ h => (cartInt_decode.mp h).1) ?_ ?_
  · refine (o.tempo.choose_spec.lifts.comp
      (LiftsOn.id.snd.pair (LiftsOn.id.fst.post lifts_eh))
      (fun _ h => ⟨trivial, o.grid (cartInt_decode.mp h.1).1 h.2⟩)).congr ?_
    intro z hz
    symm
    exact ite_eq_left hz.2
  refine lifts_split (LiftsOn.id.fst.post lifts_gh)
    (fun _ h => (cartInt_decode.mp h.1).2.1) ?_ ?_
  · refine (o.fresh.lifts.mono (fun _ h => h.1.1)).congr ?_
    intro z hz
    simp only [Function.uncurry, receiver, ite_eq_right (not_not_intro hz.1.2), ite_eq_left hz.2]
  refine lifts_split (LiftsOn.id.fst.post lifts_chi)
    (fun _ h => cartInt_k.mpr (cartInt_decode.mp h.1.1).2.2) ?_ ?_
  · refine (((LiftsOn.id.fst.post lifts_chi).mul (.const (north a))).inv
      (fun _ h => mul_ne_zero h.2 o.compass.low.ne_zero)).congr ?_
    intro z hz
    simp only [Function.uncurry, receiver, ite_eq_right (not_not_intro hz.1.1.2),
      ite_eq_right (not_not_intro hz.1.2)]
  · refine (LiftsOn.const 0).congr ?_
    intro z hz
    simp only [Function.uncurry, receiver, ite_eq_right (not_not_intro hz.1.1.2),
      ite_eq_right (not_not_intro hz.1.2), hz.2, zero_mul, inv_zero]

variable [ElemTheory] [ArcTheory]

private theorem legal : o.receiver.Legal i w where
  weight := o.weight
  lifts := o.lifts
  dc := by funext X; simp [receiver]
  focus {k X} hx := by
    have l := hx.lit
    have he := (cartInt_decode.mp hx.int).1
    dsimp only [receiver] at l
    split at l
    · rename_i hn
      obtain ⟨one, price, fee⟩ := o.hard he hn l
      have le : 2.15 * depth i ≤ 0.6 * (Rung.freq * depth i) := by eprice [i.y.pos]
      have le' : 0.6 * (Rung.freq * depth i) + 0.01 * depth i ≤
          0.62 * (Rung.freq * depth i) := by eprice [i.y.pos]
      apply o.tune_focus (r := (2 * K.pi) • m.grad X (eh k)) (o.vue he hn l) <;>
        simp only [receiver, ite_eq_left hn]
      · exact le
      · exact fee.mono le'
      · exact ⟨price, by rw [one, sub_self]; exact Price.zero⟩
    rename_i hn
    split at l
    · have f := o.fresh.focus l
      refine ⟨f.close, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [← o.switch.phase l, ← o.switch.fee l, ← o.switch.per l]
      · exact f.scan
      · exact f.price
      · exact f.unit
      · exact f.hol
      · exact f.momentum
    · rename_i hg
      apply o.tune_focus (r := starlet a X (chi k)) l.1 <;>
        simp only [receiver, ite_eq_right hn, ite_eq_right hg]
      · exact le_rfl
      · refine ((low_int l.2.1 l.2.2.1).mul o.compass.low).inv.mono ?_
        change _ ≤ -(0 + -2.2 * depth i)
        linarith only [o.haze.toLight.depth_pos]
      · have f := o.night_starlet l.1 l.2
        exact ⟨f.1, f.2.1⟩

/-- There is one beacon for the joint annular solver. -/
theorem cook : ∃ b, Done i s a h m Γ w b := by
  refine ⟨_, o.receiver, ⟨o.legal, o.switch, o.hit, o.exam, o.rotated, ?_, ?_, ?_⟩, rfl⟩
  · intro k he hg
    funext X
    simp only [receiver, ite_eq_right (not_not_intro he), ite_eq_left hg]
  · intro k he hg
    funext X
    simp only [receiver, ite_eq_right (not_not_intro he), ite_eq_right (not_not_intro hg)]
  · exact ⟨_, o.tempo.choose_spec, fun _ he => funext fun _ => ite_eq_left he⟩

end Oven

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Cavity
