module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Yoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.EEngineYokeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard.EBandSlowSun

/-!
# One harmonic of the ERA space via raw G profiles

This verifies the promises necessary for yoking. Amplitudes and
satellite restrictions can be transferred in either direction; we
take some care with which price bounds are needed on which route.
No operator on the profiles here. See the companion files to combine
this with the aperture geometry, issue admissible twists, and move
operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## On the no-hard-E sector the slot space respects soft-clock slides
-/

section
namespace Yoke
open ZoomCalc Aurora Place G.Head
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom]

abbrev Still {m : Menu} : Film m → Prop :=
  Only (fun k => eh k = 0)

def Parked {m : Menu} (y : Film m) : Prop :=
  ∀ ⦃d l⦄, CartInt l → seat y d l ≠ 0 → l.1 = 0

section
variable [FourierTheory] [IntegrationTheory] {m : Menu} {y : Film m}

theorem Bare.tone_of_seat (hy : Bare y) {d l} (hn : seat y d l ≠ 0) :
    ∃ η, IntK η ∧ tone y d.1 (enc l.1 l.2 η) d.2.2 ≠ 0 := by
  by_contra! hh
  exact hn ((seat_zero_iff hy.lifts hy.loop l).mpr hh d.2.1)

theorem Still.park (h : Still y) (hy : Bare y) : Parked y := by
  intro d l hl hn
  obtain ⟨he,hg⟩ := cartInt_prod.mp hl
  obtain ⟨η,hi,hn⟩ := hy.tone_of_seat hn
  simpa only [eh_enc] using h (cartInt_enc.mpr ⟨he,hg,hi⟩) hn

end

variable {b : Book} {j : Jar b}
variable (s : Show j) {y : Film b.page}

/-! ## Raw allowance -/

structure Paper (x : K4) (g : G.Head.Score b.page K) : Prop where
  budget : RawBudget b.f j.g s.program.raw g
  light : s.LitUp x g
  cellar : s.CellarOK (0,g)
  open_ : ¬s.Open x → g = 0

variable {s} in
omit [Size] [Socket] in
theorem paper_of {d g} (h : s.Admits d (0,g)) : Paper s d.2.2 g :=
  ⟨h.budget, h.light, h.cellar, fun hn => h.zero hn rfl⟩

variable {s} in
omit [Size] [Socket] in
theorem Paper.admits (v : s.canvas.Valid) {d : PixelSite} {g}
    (h : Paper s d.2.2 g) : s.Admits d (0,g) := by
  refine ⟨h.budget, h.light, h.cellar, fun hn => (hn rfl).elim, fun hn _ => h.open_ hn, ?_⟩
  intro hn c job y hy
  have w : s.Admits d (0,0) := v.zero d
  exact (h.open_ hn).trans (w.copy hn hy)

/-! ## Scan tests -/

def Wax (y : Film b.page) : Prop :=
  ∀ ⦃d⦄, s.ZoomPose s.day d → ∀ g, CartInt g →
    Arc fun t => j.dyeG (d t) g * seat y (d t) (0,g)

abbrev oval {m : Menu} (q : Shear m) (g : G.Head.Score m K) (t : K) :=
  g + Shear.mask q.hue (t * q.knot g)

def Orbit (y : Film b.page) : Prop :=
  s.cellar = none → ∀ (d : PixelSite), s.Open d.2.2 → ∀ q g, CartInt g →
    Slow (j.toll (Shear.hue q) q.tag) fun t =>
      (KC.wave (t * q.cost j.g (0,g)) * j.dyeG d (oval q g t)) *
        seat y d (0, oval q g t)

section
variable {s} (z : ∀ d, s.dyeE d 0 = 1)
include z

theorem wax (h : s.canvas.Holds y) : Wax s y := by
  intro d hd g hg
  have hs : s.motion d ∈ s.canvas.scans :=
    Or.inl ⟨d, ⟨_, rfl, hd⟩, rfl⟩
  simpa only [Show.motion, id, Show.dye, z, one_mul] using!
    h.tunes hs (0,g) (cartInt_prod.mpr ⟨.zero,hg⟩)

theorem orbit (h : s.canvas.Holds y) : Orbit s y := by
  intro hc d hd q g hg
  have hs : s.probe q d ∈ s.canvas.scans :=
    Or.inr ⟨hc, q, d, hd, rfl⟩
  simpa only [Show.probe, Shear.slide_G, Show.dye, z, one_mul] using!
    h.tunes hs (0,g) (cartInt_prod.mpr ⟨.zero,hg⟩)

omit [Size] [Socket] z in
private theorem slide_zero_fst {m : Menu} (q : Shear m) (t : K)
    (inj : Function.Injective (q.slide t)) {l}
    (h : (q.slide t l).1 = 0) : l.1 = 0 := by
  generalize he : q.slide t l = u at h
  obtain ⟨e,g⟩ := u
  change e = 0 at h
  subst e
  have : l = (0, oval q g (-t)) := by
    apply inj
    rw [he, Shear.slide_G]
    simp only [oval, Shear.knot, map_add, Shear.read_mask, add_zero, neg_mul, map_neg,
      neg_zero, neg_add_cancel_right]
  rw [this]

theorem tunes (v : s.canvas.Valid) (hp : Parked y) (hw : Wax s y) (ho : Orbit s y)
    {c} (hc : c ∈ s.canvas.scans) : c.Tunes (fun _ => seat y) := by
  rintro ⟨e,g⟩ hl
  by_cases he : e = 0
  · subst e
    have hg := (cartInt_prod.mp hl).2
    rcases hc with ⟨d, ⟨sc, hsc, hd⟩, rfl⟩|⟨hc,q,d,hd,rfl⟩
    · cases Set.mem_singleton_iff.mp hsc
      simpa only [Show.motion, id, Show.dye, z, one_mul] using! hw hd g hg
    · simpa only [Show.probe, Shear.slide_G, Show.dye, z, one_mul] using! ho hc d hd q g hg
  refine (Wash.ok.const 0).congr fun t ht => (mul_eq_zero_of_right _ ?_).symm
  by_contra hn
  have h := hp (((v.scans hc).lat ht _).mpr hl) hn
  obtain ⟨L,hL⟩ := (v.scans hc).rev ht
  have inj : Function.Injective (c.turn t) := by rw [hL]; exact L.injective
  rcases hc with ⟨d, _, rfl⟩|⟨_,q,d,_,rfl⟩
  · exact he h
  · exact he (slide_zero_fst q t inj h)

end

/-! ## Slide -/

variable {s}

private def inc (r : K) (d : PixelSite) : PixelSite :=
  (d.1,d.2.1+r,d.2.2)

omit [Size] [Socket] in
private theorem zoomPose {d} (h : s.ZoomPose s.day d) (r) :
    s.ZoomPose s.day (fun t => inc r (d t)) := by
  obtain ⟨v, ξ, p, hv, ha, hm, hd⟩ := h
  refine ⟨v, fun t => ξ t + r, p, hv, ha.add (.const r), ?_, ?_⟩
  · intro t ht
    simpa only [mem_disc, add_sub_add_right_eq_sub] using hm ht
  · intro t ht
    simp only [inc, add_sub_right_comm (ξ t), add_sub_add_right_eq_sub]
    exact hd t ht

theorem carousel (z : ∀ d, s.dyeE d 0 = 1) (v : s.canvas.Valid)
    (h : s.canvas.Holds y) (hp : Parked y) (r) : s.canvas.Holds (slide y r) := by
  have e (d) : seat (slide y r) d = seat y (inc r d) := seat_slide ..
  refine ⟨regular_slide h.regular r, ?_, ?_, ?_⟩
  · rintro d ⟨f,g⟩ hl hn
    rw [e] at hn
    have : f = 0 := hp hl hn
    subst f
    exact (paper_of (h.carries hl hn)).admits v (d := d)
  · intro c hc
    refine tunes z v ?_ ?_ ?_ hc
    · intro d l hl hn
      rw [e] at hn
      exact hp hl hn
    · intro d hd g hg
      simp only [e]
      exact wax z h (zoomPose hd r) g hg
    · intro hc d hd q g hg
      simp only [e]
      exact orbit z h hc (inc r d) hd q g hg
  · intro x hx a θ θ' l hl
    rw [e,e]
    exact h.dry hx a _ _ l hl

variable [FourierTheory]

private theorem slot_zero (hp : Parked y) (hy : Bare y) {e} (he : CartInt e) (hne : e ≠ 0)
    (d z) : slotE y d e z = 0 := by
  by_contra hn
  obtain ⟨g,hg,hn⟩ := exists_seat_of_slotE hy.lifts hy.loop hn
  exact hne (hp (l := (e,g)) (cartInt_prod.mpr ⟨he,hg⟩) hn)

theorem row_zero (hp : Parked y) (hy : Bare y) {e} (he : CartInt e) (hne : e ≠ 0)
    (i : Brush b.page) (ξ) : i.row y e ξ = 0 := by
  funext p
  simp only [Brush.row, slot_zero hp hy he hne, mul_zero, Pi.zero_apply]

private theorem row_slide (hp : Parked y) (hy : Bare y)
    {i : Brush b.page} (z : ∀ d, i.fee d 0 = 1)
    (r) {e} (he : CartInt e) (ξ) :
    i.row (slide y r) e ξ = i.row y e (ξ+r) := by
  funext p
  have a (d) : slotE (slide y r) d = slotE y (inc r d) := by
    funext f g
    simp only [slotE, slide, ← enc_add, add_zero, inc]
  rw [Brush.row, Brush.row]
  by_cases hz : e = 0
  · subst e
    simp only [z, a, inc, Brush.theta, add_sub_right_comm ξ]
  · simp only [a, slot_zero hp hy he hz, mul_zero]

theorem room_pin [IntegrationTheory] {o : Office b} {s : Show o.toJar} {τ}
    (z : ∀ d, s.dyeE d 0 = 1) (v : s.canvas.Valid) (hs : (o.space s τ).Stable)
    (h : o.space s τ y) (he : Still y) (η) : o.space s τ (pin y η) := by
  have hy := bare h.1.regular
  have hp := he.park hy
  refine pin_mem hs hy (fun t => ⟨carousel z v h.1 hp t, ?_⟩) η
  intro hi e he ξ
  rw [row_slide hp hy (i := o.brush s τ) z t he ξ]
  exact h.2 hi e he _

end Yoke
end

/-!
## Splicing on a single soft-clock frequency
-/

section
namespace Yoke
open ZoomCalc Aurora Place G.Head
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom]

variable {b : Book} {j : Jar b} {η : K} {f y : Film b.page}

/-- Put together a G field with an extra axial pulse harmonic. -/
structure Splice (j : Jar b) (η : K) (f y : Film b.page) : Prop where
  int : IntK η
  bare : Film.Regular j.wide f
  still : Still f
  pure : Pure 0 f
  lit : η ≠ 0 → ∀ p, f p ≠ 0 → b.Lit p.2.2
  reg : Film.Regular j.wide y
  wave (a θ x) : y (a,θ,x) = KC.wave (η * (chi θ + j.yaw a x)) * f (a,θ,x)

private theorem turn (θ : Spool b.page) (η) :
    KC.wave (η * chi θ) = waveZ (enc 0 0 η) θ := by
  conv_rhs => rw [← enc_decode θ, waveZ, pairZ_enc]
  rw [pairZ_zero_left, pairZ_zero_left, zero_add, zero_add]

private theorem tone_rot
    (rot : ∀ a θ x, y (a,θ,x) = KC.wave (η * (chi θ + j.yaw a x)) * f (a,θ,x))
    (a k x) : tone y a k x =
      KC.wave (η * j.yaw a x) * tone f a (k - enc 0 0 η) x := by
  change fourierCoeffZ (fun θ => y (a,θ,x)) k = _
  simp only [rot, add_comm _ (j.yaw a x), mul_add, KC.wave_add, turn, mul_assoc]
  simp only [← smul_eq_mul]
  rw [fourierCoeffZ_smul, fourierCoeffZ_modulate]
  rfl

private theorem turned {ξ}
    (rot : ∀ a θ x, y (a,θ,x) = KC.wave (η * (chi θ + j.yaw a x)) * f (a,θ,x))
    (hi : IntK η) (hf : Still f) (hp : Pure ξ f) : Still y ∧ Pure (ξ + η) y := by
  constructor
  · intro a x k hk hn
    rw [tone_rot rot] at hn
    have := hf (hk.sub (cartInt_enc.mpr ⟨.zero, .zero, hi⟩)) (right_ne_zero_of_mul hn)
    simpa only [eh_sub, eh_enc, sub_zero] using this
  · intro a x k hk hn
    rw [tone_rot rot] at hn
    have := hp (hk.sub (cartInt_enc.mpr ⟨.zero, .zero, hi⟩)) (right_ne_zero_of_mul hn)
    simpa only [chi_sub, chi_enc, sub_eq_iff_eq_add] using this

theorem Pure.seat [FourierTheory] [IntegrationTheory]
    {m : Menu} {y : Film m}
    (hp : Pure η y) (hi : IntK η) (hy : Bare y)
    {l} (hl : CartInt l) (d) :
    seat y d l = waveZ η d.2.1 * tone y d.1 (enc l.1 l.2 η) d.2.2 := by
  let b := tone y d.1 (enc l.1 l.2 η) d.2.2
  have u : Lifts (fun t => waveZ η t • b) :=
    (LiftsOn.pairZ (.const _) .id).wave.mul (.const b)
  refine (seat_eq_iff (a := d.1) (x := d.2.2) hy.lifts hy.loop u ?_).mpr ?_ d.2.1
  · exact fun t x hx => congrArg (· • b) (periodicZ_waveZ (cartInt_k.mpr hi) t x hx)
  intro k hk
  rw [fourierCoeffZ_waveZ_smul _ (cartInt_k.mpr hi) (cartInt_k.mpr hk)]
  split
  · rename_i h; subst k; rfl
  · rename_i h
    by_contra hn
    obtain ⟨h₁,h₂⟩ := cartInt_prod.mp hl
    exact h (by simpa only [chi_enc] using hp (cartInt_enc.mpr ⟨h₁,h₂,hk⟩) hn)

namespace Splice
variable (h : Splice j η f y)
include h

theorem still_y : Still y :=
  (turned h.wave h.int h.still h.pure).1

theorem pure_y : Pure η y := by
  simpa only [zero_add] using (turned h.wave h.int h.still h.pure).2

theorem tone_at (a e g x) :
    tone y a (enc e g η) x = KC.wave (η * j.yaw a x) * tone f a (enc e g 0) x := by
  simp [tone_rot h.wave, ← enc_sub]

theorem lit_at (ne : η ≠ 0) {a k x} (hn : tone f a k x ≠ 0) : b.Lit x := by
  contrapose! hn
  have e : (fun θ => f (a,θ,x)) = fun _ => 0 :=
    funext fun θ => by_contra fun n => hn (h.lit ne (a,θ,x) n)
  change fourierCoeffZ _ k = _
  rw [e, fourierCoeffZ_zero]

variable [FourierTheory] [IntegrationTheory]

theorem slot (d : PixelSite) {l} (hl : CartInt l) :
    seat y d l = KC.wave (η * (d.2.1 + j.yaw d.1 d.2.2)) *
      tone f d.1 (enc l.1 l.2 0) d.2.2 := by
  rw [h.pure_y.seat h.int (Yoke.bare h.reg) hl, h.tone_at, waveZ, pairZ_k,
    mul_add, KC.wave_add, mul_assoc]

theorem dry {x} (hx : ¬ b.Lit x) (a r r') {l} (hl : CartInt l) :
    seat y (a,r,x) l = seat y (a,r',x) l := by
  rw [h.slot _ hl, h.slot _ hl]
  by_cases hz : η = 0
  · simp [hz]
  have e : tone f a (enc l.1 l.2 0) x = 0 := by_contra fun ne => hx (h.lit_at hz ne)
  dsimp only
  rw [e, mul_zero, mul_zero]

end Splice

/-! ## Brush at idle -/

theorem Splice.row [FourierTheory] [IntegrationTheory]
    {o : Office b} {s : Show o.toJar}
    (h : Splice o.toJar η f y) (z : ∀ d, s.dyeE d 0 = 1) (τ ξ) :
    (o.brush s τ).row y 0 ξ = KC.wave (η * ξ) • f := by
  let i := o.brush s τ
  have hz (d) : i.fee d 0 = 1 := z d
  have hf := Yoke.bare h.bare
  have hy := Yoke.bare h.reg
  funext ⟨a,θ,x⟩
  let d : PixelSite := (a, i.theta a ξ x, x)
  have l : Lifts (fun θ => i.row y 0 ξ (a,θ,x)) :=
    (LiftsOn.const (i.fee d 0)).mul (lifts_gh.post (lifts_slotE hy.lifts d 0))
  refine congrFun (fourierCoeffZ_inj l (i.periodic_row hy.loop 0 ξ a x)
    (liftsOn_kc_smul (.const (KC.wave (η * ξ))) (hf.point a x))
    (fun _ _ hn => congrArg (_ • ·) (hf.loop a x _ _ hn)) ?_) θ
  intro k hk
  obtain ⟨he,hg,hc⟩ := cartInt_decode.mp hk
  rw [fourierCoeffZ_smul]
  change Clock.mode (fun p => i.row y 0 ξ (a,p)) k x = KC.wave (η * ξ) * tone f a k x
  rw [i.mode_row hy.lifts _ _ _ _ he hc]
  split
  · rename_i hn
    have eh : enc 0 (gh k) 0 = k := by rw [← hn.1, ← hn.2, enc_decode]
    rw [hz, one_mul, h.slot _ (l := (0, gh k)) (cartInt_prod.mpr ⟨.zero,hg⟩)]
    have e : i.theta a ξ x + o.yaw a x = ξ := sub_add_cancel ..
    dsimp only
    rw [e, eh]
  · rename_i hn
    have e : tone f a k x = 0 := by_contra fun ne => hn ⟨h.still hk ne,h.pure hk ne⟩
    rw [e,mul_zero]

/-! ## Unsplicing

Assume an appropriate extension of a phase through the aperture.
-/

theorem Splice.blank (hr : Film.Regular j.wide f) (hs : Still f) (hp : Pure 0 f) :
    Splice j 0 f f :=
  ⟨.zero,hr,hs,hp,fun ne => (ne rfl).elim,hr,by simp⟩

private theorem twist [ElemTheory] (hi : IntK η) (hc : Price (-j.wide) η)
    {z : Air × K4 → KC} (hz : UniformZ j.wide z) (hr : Film.Regular j.wide y) :
    Film.Regular j.wide (fun p => KC.wave (η * chi p.2.1) * z (p.1,p.2.2) * y p) := by
  refine ⟨⟨?_, fun p v hv hm => ?_⟩, fun a x θ k hk => ?_⟩
  · exact ((((LiftsOn.const _).mul (LiftsOn.id.snd.fst.post lifts_chi)).wave).mul
      ((LiftsOn.id.fst.pair (.snd (.snd .id))).post hz.lifts)).mul hr.width.lifts
  · refine ((Arc.wave ((Arc.const η).mul (arc_unpack hv.snd.fst).snd) ?_).mul
      (hz.hol (p.1,p.2.2) (hv.fst.pair hv.snd.snd) ?_)).mul (hr.width.hol p hv hm)
    · intro t ht
      have h : v t ∈ disc j.wide (v 0) := by rw [disc_eq (hm zero_mem_delta)]; exact hm ht
      rw [← mul_sub]
      exact (hc.mul ((mem_disc.mp h).snd.fst.apply _).price).mono (by linarith)
    · intro t ht
      exact (mem_disc.mp (hm ht)).fst.pair (mem_disc.mp (hm ht)).snd.snd
  · have e : y (a,θ+k,x) = y (a,θ,x) := hr.loop a x θ k hk
    simp only [e, chi_add, mul_add, KC.wave_add,
      (hi.mul (cartInt_decode.mp hk).2.2).wave_eq_one, mul_one]

variable [FourierTheory] [IntegrationTheory]

theorem wet {s : Show j} (h : s.canvas.Holds y)
    {a k x} (hk : CartInt k) (ne : tone y a k x ≠ 0) :
    chi k = 0 ∨ b.Lit x := by
  rw [tone, mode_seat h.regular.width.lifts] at ne
  obtain ⟨he,hg,hc⟩ := cartInt_decode.mp hk
  have hl : CartInt (eh k, gh k) := cartInt_prod.mpr ⟨he,hg⟩
  exact (h.wet hl (cartInt_k.mpr hc) ne).imp id not_not.mp

theorem Pure.lit {s : Show j} (hp : Pure η y) (h : s.canvas.Holds y) (hne : η ≠ 0)
    {p} (hn : y p ≠ 0) : b.Lit p.2.2 := by
  obtain ⟨a,θ,x⟩ := p
  by_contra hd
  have hy := bare h.regular
  apply hn
  refine congrFun (fourierCoeffZ_inj (hy.point a x) (hy.loop a x)
    (.const 0) (fun _ _ _ => rfl) ?_) θ
  intro k hk
  rw [fourierCoeffZ_zero]
  by_contra ne
  exact hne ((hp hk ne).symm.trans ((wet h hk ne).resolve_right hd))

theorem unsplice [ElemTheory] {s : Show j} (hi : IntK η)
    (h : s.canvas.Holds y) (hs : Still y) (hp : Pure η y)
    (hc : Price (-j.wide) η)
    {z : Air × K4 → KC} (hz : UniformZ j.wide z)
    (hw : ∀ a x, b.Lit x → z (a,x) = KC.wave (-η * j.yaw a x)) :
    ∃ f, Splice j η f y := by
  by_cases ne : η = 0
  · subst η; exact ⟨_, Splice.blank h.regular hs hp⟩
  let f : Film b.page := fun p => KC.wave (-η * chi p.2.1) * z (p.1,p.2.2) * y p
  have e (a θ x) : f (a,θ,x) = KC.wave (-η * (chi θ + j.yaw a x)) * y (a,θ,x) := by
    by_cases n : y (a,θ,x) = 0
    · simp only [f,n,mul_zero]
    · simp only [f, hw a x (hp.lit h ne n), mul_add, KC.wave_add]
  have p := turned e hi.neg hs hp
  rw [add_neg_cancel] at p
  refine ⟨f,hi,twist hi.neg hc.neg hz h.regular,p.1,p.2,?_,h.regular,fun a θ x => ?_⟩
  · exact fun _ _ hn => hp.lit h ne (right_ne_zero_of_mul hn)
  · rw [e, neg_mul, KC.wave_neg, mul_inv_cancel_left₀ (KC.wave_ne_zero _)]

end Yoke
end

/-!
## Reading the pulse cost; matching weather scans through a splice
-/

section
namespace Yoke
open ZoomCalc Aurora Place G.Head
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom]

variable {b : Book} {j : Jar b} {η : K} {f y : Film b.page}

variable (s : Show j)

abbrev pay (j : Jar b) (a : Air) (x : K4) :=
  j.dyeG (a,0,x)

/-- G-only weather test on day probes. -/
def Bright (f : Film b.page) : Prop :=
  ∀ ⦃a p⦄, G.Wx.Probe b.ann s.day a p → ∀ g, CartInt g →
    Arc fun t => let x := b.ann.pocketChart (p t)
                 pay j (a t) x g * tone f (a t) (enc 0 g 0) x

variable {s}

variable [FourierTheory] [IntegrationTheory]

theorem Splice.weather [ElemTheory] (h : Splice j η f y) (hc : Price (-s.x) η) :
    Wax s y ↔ Bright s f := by
  constructor
  · intro hw a p hp g hg
    have hd : s.Pose a (fun _ => 0) p :=
      ⟨hp, .const _, by intro _ _; rw [sub_self]; exact .zero⟩
    refine (hw (s.zoomPose_day hd) g hg).congr fun t _ => ?_
    simp only [h.slot _ (l := (0,g)) (cartInt_prod.mpr ⟨.zero,hg⟩), Jar.field, Jar.ring,
      sub_add_cancel, mul_zero, KC.wave_zero, one_mul]
    rfl
  intro hw d hd g hg
  obtain ⟨a,ξ,p,hp,ha,hm,hz⟩ := hd
  have hv : Arc (fun t => KC.wave (η * ξ t)) := by
    refine ((Arc.const η).mul ha).wave fun t ht => ?_
    rw [← mul_sub]
    exact (hc.mul (mem_disc.mp (hm ht)).price).mono (by linarith)
  refine (hv.mul (hw hp g hg)).congr fun t ht => ?_
  obtain ⟨he,hx,hi⟩ := hz t ht
  dsimp only
  rw [h.slot _ (l := (0,g)) (cartInt_prod.mpr ⟨.zero,hg⟩), ← he, ← hx]
  have hh := (h.int.mul hi).wave_eq_one
  rw [sub_sub_eq_add_sub, mul_sub, KC.wave_sub, div_eq_one_iff_eq (KC.wave_ne_zero _)] at hh
  rw [hh]
  exact mul_left_comm ..

theorem tone_paper (h : s.canvas.Holds y) (hs : Still y)
    {a k x} (hk : CartInt k) (hn : tone y a k x ≠ 0) :
    Paper s x (gh k) := by
  obtain ⟨r,hr⟩ := exists_seat_of_mode h.regular.width.lifts hn
  have he : eh k = 0 := hs hk hn
  rw [he] at hr
  exact paper_of (h.carries (cartInt_prod.mpr ⟨.zero,(cartInt_decode.mp hk).2.1⟩) hr)

/-- Through Lit points a constant spatial and atmospheric probe is
available. Even though there is no a priori dry width as strong as the
pulse width, on that probe we can move the pulse angle at that width. -/
theorem day_cost
    (z : ∀ d, s.dyeE d 0 = 1)
    (zone : ∀ p, b.Shutter p → p ∈ s.day.zone)
    (bright : ∀ a x g, CartInt g → Paper s x g → pay j a x g ≠ 0)
    (h : s.canvas.Holds y) (hs : Still y)
    {a k x} (hk : CartInt k) (hn : tone y a k x ≠ 0) :
    Price (-s.x) (chi k) := by
  rcases wet h hk hn with hz | ⟨p,hp,he⟩
  · rw [hz]; exact .zero
  obtain ⟨_,hg,hc⟩ := cartInt_decode.mp hk
  have hv := bright a x (gh k) hg (tone_paper h hs hk hn)
  have eh : eh k = 0 := hs hk hn
  rw [tone, mode_seat h.regular.width.lifts, eh] at hn
  refine (hol_iff_fourierCoeffZ (lifts_seat_angle h.regular.width.lifts a x (0,gh k))
    (periodic_seat h.regular.loop _ _ _)).mp ?_ _ (cartInt_k.mpr hc) hn
  intro r q ha hm
  have hq : s.ZoomPose s.day (fun t => (a, q t, x)) := by
    refine ⟨fun _ => a, fun t => q t + j.yaw a x, fun _ => p,
      (G.Wx.Fair.const a).probe_const (zone p hp), ha.add (.const _), ?_,
      fun _ _ => ⟨rfl, he.symm, by simp [IntK.zero]⟩⟩
    intro t ht
    have : q t ∈ disc s.x (q 0) := by rw [disc_eq (hm zero_mem_delta)]; exact hm ht
    simpa only [mem_disc, add_sub_add_right_eq_sub] using this
  exact ((Arc.const (pay j a x (gh k))⁻¹).mul (wax z h hq (gh k) hg)).congr
    fun _ _ => inv_mul_cancel_left₀ hv _

end Yoke
end

/-!
## Raw budget and occupancy on modes
-/

section

open ZoomCalc Place G G.Head Geo Aurora
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Camera] [Flute] [Bank] [Zoom]

namespace Yoke

section
variable {m : Menu}

omit [Camera] [Flute] [Bank] in
theorem extras (k : Spool m) :
    (∀ j, k (dial m (.inr j)) = 0) ↔ eh k = 0 ∧ chi k = 0 := by
  constructor
  · intro h
    exact ⟨by simp only [eh,h]; exact eh_zero,h none⟩
  rintro ⟨he,hc⟩ (_|j)
  · exact hc
  · exact congrFun (Code.pack.symm.injective (he.trans eh_zero.symm)) j
end

/-- Core paper allowance for a full mode (additional slot restrictions
for cellar and calendar clearance not yet imposed). -/
structure Fit {b : Book} {j : Jar b} (s : Show j) (x : K4) (k : Spool b.page) : Prop where
  no_more : eh k = 0 ∧ chi k = 0
  budget : RawBudget b.f j.g s.program.raw (gh k)
  light : s.LitUp x (gh k)

/-- Preliminary conditions shared between the two frameworks. -/
structure Ticketed {b : Book} {j : Jar b} (s : Show j) (f : Film b.page) : Prop where
  regular : Film.Regular j.wide f
  fit {a x k} : CartInt k → tone f a k x ≠ 0 → Fit s x k

omit [Socket] [Camera] [Flute] [Bank] in
theorem Bare.face_lifts {m : Menu} {f : Film m} (h : Bare f) : Lifts (faceUp f) :=
  (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair (.snd (.snd .id)))).post h.lifts

omit [Socket] [Camera] [Flute] [Bank] in
theorem Bare.face_loop {m : Menu} {f : Film m} (h : Bare f) : Clock.Periodic (faceUp f) :=
  fun x => h.loop x.1 x.2

end Yoke

namespace Office.Alignment
open Yoke

variable {i : G.Issue}
variable {o : Office (agenda i)} {s : Show o.toJar} {τ : Season} {g : Wharf i}
variable (H : o.Alignment i s τ g)

variable {x : K4} {k : Spool i.menu}
include H

theorem soft_patch (x h) :
    o.soft x h ↔ x ∈ g.yard.patch h :=
  (H.soft x h).trans (and_iff_right (show g.yard.skin.enjoys h from .inl rfl)).symm

private theorem cap_eq (h : Hue i.menu) :
    g.yard.skin.f * (g.yard.mask * h.band.gap) = cap (agenda i).f s.program.raw h := by
  change (agenda i).f * (g.mask * _) = _
  rw [H.mask]; unfold cap; ring

private theorem tick_eq (h) :
    g.yard.b.tau * g.yard.b.mesh h * g.yard.limit = tickKnob o.g s.program.raw h := by
  change _ * g.limit = _
  rw [H.limit,H.roll]; rfl

section
variable [Pen.Press] [Heads]

theorem roster : i.roll.Register i.y.f :=
  H.valid.credible.receipt.well.register

theorem has (h : Fit s x k) : g.yard.Has x k := by
  refine ⟨(extras k).mpr h.no_more, fun c p j => ?_, fun c p j => ?_, fun c => ?_,
    fun c hn => (H.soft_patch x c).mp (h.light.soft c hn),
    fun c hn => (H.hard x c).mp (h.light.hard c hn)⟩
  · apply Roll.small_iff.mpr
    change _ ∧ _ ≺ₖ₀ g.limit
    exact ⟨H.valid.limit_pos.le, H.limit.symm ▸ (h.budget c).knot p j⟩
  · apply Roll.small_iff.mpr
    exact ⟨(mul_pos (mul_pos H.roster.tau_pos (H.roster.mesh_pos c)) H.valid.limit_pos).le,
      (H.tick_eq c).symm ▸ (h.budget c).tick p j⟩
  · rw [H.cap_eq]; exact (h.budget c).mask

theorem tight (h : Fit s x k) (c) :
    i.roll.Tight c ((gh k).hard c) := by
  have hp {ε : ℝ} (he : 0 < ε) : 0 ≤ K.real ε := by simpa using (K.real_strictMono he).le
  have r := h.budget c
  have u := H.has h
  refine ⟨r.knot_int,r.tick_int,?_,?_,r.teeth⟩
  · exact fun p j ε he => (u.knot c p j ε he).trans (mul_le_mul_of_nonneg_left
      H.valid.limit (hp he))
  · exact fun p j ε he => (u.tick c p j ε he).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left H.valid.limit
        (mul_pos H.roster.tau_pos (H.roster.mesh_pos c)).le) (hp he))

omit [Pen.Press] [Heads] in
theorem fit [FourierTheory] {f}
    (u : g.yard.Grows f) (hk : CartInt k) {a}
    (hn : Clock.mode f k (a,x) ≠ 0) :
    Fit s x k := by
  have h := u.has k hk a x hn
  refine ⟨(extras k).mp h.extras, fun c => ?_,
    fun c hn => (H.soft_patch x c).mpr (h.patch c hn),
    fun c hn => (H.hard x c).mpr (h.shiny c hn)⟩
  have ink j := cartInt_k.mp (cartInt_pi.mp hk (Yard.clock c j))
  refine ⟨fun p i => ink (.knot p i), fun p i => ink (.tick p i), ink .mask, ?_,?_,?_,?_⟩
  · change ((Lyre.score k).hard c).teeth
    by_cases hz : Lyre.score k c = 0
    · rw [Score.hard,hz]
      exact Hard.teeth_zero
    obtain ⟨p,hp⟩ := (h.patch c hz).2.2
    obtain ⟨θ,hθ⟩ := Yard.mode_ne_slice c
      ((LiftsOn.id.pair (.const _)).post u.lifts) (u.periodic _) hk hn
    rw [← Yard.hard_score_trim c k]
    exact (u.sat c _ (Yard.cartInt_trim _ hk) θ a x hθ p hp).1.teeth
  · rw [← H.limit]
    exact fun p j => (Roll.small_iff.mp (h.knot c p j)).2
  · rw [← H.tick_eq]
    exact fun p j => (Roll.small_iff.mp (h.tick c p j)).2
  · rw [← H.cap_eq]; exact h.mask c

end

/-! ## Demodulation and day arcs -/

theorem pay_eq (a x v) : pay o.toJar a x v = g.dyeG a x v := by
  unfold Yoke.pay Jar.dyeG
  rw [H.roll]; rfl

variable [Quay]

theorem pay_ne {v} (hv : CartInt v) (h : s.LitUp x v) (a) :
    pay o.toJar a x v ≠ 0 := by
  rw [H.pay_eq]
  refine H.valid.scene.unit a x v (fun q => ?_) (fun c hn => (H.soft_patch x c).mp (h.soft c hn))
  rw [← enc_left 0 v 0]
  exact cartInt_k.mp (cartInt_pi.mp (cartInt_enc.mpr ⟨.zero, hv, .zero⟩) _)

omit [Quay] in
theorem poses (z) : z ∈ g.yard.poses ↔ Wx.Trip (agenda i).ann s.day
    (Prod.fst ∘ z) (Prod.snd ∘ z) := by
  unfold Show.day
  rw [← H.time, ← H.x]
  rfl

theorem bright_iff {f} (h : Ticketed s f) :
    Bright s f ↔ ∀ z, z ∈ g.yard.poses → ∀ q, g.yard.Outfit z q →
      ∀ θ, Arc (fun t => faceUp f (θ - q t, z t)) := by
  have hf := bare h.regular
  have allow {a x k} (hk : CartInt k) (ne : tone f a k x ≠ 0) : g.Allowed x k :=
    ⟨(extras k).mpr (h.fit hk ne).no_more, fun c hn =>
       (H.soft_patch x c).mp ((h.fit hk ne).light.soft c hn)⟩
  have iff z hz := H.valid.scene.weather (z := z) hz (faceUp f)
    hf.face_lifts hf.face_loop (fun _ hk t _ => allow (a := (z t).1) (x := (z t).2) hk)
  constructor
  · intro hw z hz
    apply (iff z hz).mpr
    obtain ⟨p,hp,ep⟩ := (H.poses z).mp hz
    intro k hk
    by_cases he : eh k = 0 ∧ chi k = 0
    · refine (hw hp (gh k) (cartInt_decode.mp hk).2.1).congr fun t ht => ?_
      have ex : (z t).2 = (agenda i).ann.pocketChart (p t) := ep ht
      dsimp only
      rw [← ex, H.pay_eq, ← he.1, ← he.2, enc_decode]
      rfl
    · refine (Arc.const 0).congr fun t _ => ?_
      have h0 : tone f (z t).1 k (z t).2 = 0 :=
        by_contra fun ne => he (h.fit hk ne).no_more
      exact (mul_eq_zero_of_right _ h0).symm
  · intro hw a p hp v hv
    let z t := (a t, (agenda i).ann.pocketChart (p t))
    have hz := (H.poses z).mpr ⟨p, hp, fun _ _ => rfl⟩
    refine ((iff z hz).mp (hw z hz) (enc 0 v 0)
      (cartInt_enc.mpr ⟨.zero,hv,.zero⟩)).congr fun t _ => ?_
    have eg : Lyre.score (enc 0 v 0) = v := gh_enc ..
    dsimp only
    rw [H.pay_eq, eg]; rfl

end Office.Alignment
end

/-!
## Satellite restrictions via slot shear probes
-/

section

open ZoomCalc Place G G.Head Geo Aurora
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom]

namespace Yoke

private theorem enc_mask {m : Menu} (c : Hue m) (j) :
    enc 0 (Shear.mask c j) 0 = Yard.spot c j := by
  funext i
  obtain ⟨⟨h,p⟩|i,rfl⟩ := (dial m).surjective i
  · rw [enc_left,Score.write,Shear.mask_apply]
    simp only [Yard.spot, Pi.single_apply, Yard.maskClock, Yard.clock, Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Prod.mk.injEq]
    split <;> cases p <;> simp_all <;> rfl
  · have h : (∀ i, enc 0 (Shear.mask c j) 0 (dial m (.inr i)) = 0) :=
      (extras _).mpr (by simp)
    simp [h,Yard.spot, Yard.maskClock,Yard.clock]

variable {b : Book}

def moved {m : Menu} (q : Shear m) (k : Spool m) (t : K) :=
  k + Yard.spot q.hue (t * q.knot (gh k))

omit [Socket] in
private theorem moved_cart {m : Menu} (q : Shear m) {k : Spool m} (hk : CartInt k)
    {t} (ht : IntK t) : CartInt (moved q k t) :=
  hk.add (Yard.cartInt_spot _ (cartInt_k.mpr
    (ht.mul (Yard.int_score_knot _ hk _ _))))

def lap (j : Jar b) (f : Film b.page) (d : PixelSite)
    (q : Shear b.page) (k : Spool b.page) (t : K) :=
  let r := moved q k t
  let v := (gh k).hard q.hue
  let u := v.knot q.pool q.pin * j.g.pool q.pool + v.tick q.pool q.pin / j.g.mesh q.hue
  KC.wave (t * u) * (j.dyeG d (gh r) * tone f d.1 r d.2.2)

variable {j : Jar b} {η : K} {f y : Film b.page}

theorem off_lap (h : Splice j η f y) (d q ℓ) {k} (hk : CartInt k)
    (hn : ¬(eh k = 0 ∧ chi k = 0)) :
    Slow ℓ (lap j f d q k) := by
  refine (Slow.const 0).congr ?_
  intro t ht
  simp only [lap]
  by_contra ne
  have u := moved_cart q hk ht.1
  have v := right_ne_zero_of_mul (right_ne_zero_of_mul (Ne.symm ne))
  apply hn
  simpa only [moved, ← enc_mask, eh_add, eh_enc, chi_add, chi_enc, add_zero] using
    And.intro (h.still u v) (h.pure u v)

theorem at_lap [FourierTheory] [IntegrationTheory]
    (h : Splice j η f y) (d q ℓ) {v} (hv : CartInt v) :
    Slow ℓ (lap j f d q (enc 0 v 0)) ↔ Slow ℓ (fun t =>
      (KC.wave (t * q.cost j.g (0,v)) * j.dyeG d (oval q v t)) *
        seat y d (0, oval q v t)) := by
  let c := KC.wave (η * (d.2.1 + j.yaw d.1 d.2.2))
  have e (t : K) (ht : IntK t) :
      c * lap j f d q (enc 0 v 0) t =
      (KC.wave (t * q.cost j.g (0,v)) * j.dyeG d (oval q v t)) *
        seat y d (0, oval q v t) := by
    have he : moved q (enc 0 v 0) t = enc 0 (oval q v t) 0 := by
      rw [moved, gh_enc, ← enc_mask, ← enc_add, zero_add, zero_add]
    have hk := moved_cart q (cartInt_enc.mpr ⟨.zero,hv,.zero⟩) ht
    rw [he] at hk
    simp only [lap, he, gh_enc, h.slot d (l := (0, oval q v t))
      (cartInt_prod.mpr ⟨.zero,(cartInt_enc.mp hk).2.1⟩),
      q.cost_apply, q.a_zero, q.b_zero]
    rw [← mul_assoc (KC.wave _) (j.dyeG _ _), mul_left_comm c]
    rfl
  constructor
  · exact fun hy => ((Slow.const c).mul hy).congr fun _ ht => e _ ht.1
  · exact fun hy => ((Slow.const c⁻¹).mul hy).congr fun t ht => by
      dsimp only
      rw [← e t ht.1]
      exact inv_mul_cancel_left₀ (KC.wave_ne_zero _) _

/-- Remaining restrictions from the slot room, besides
the occupancy, budget and scan tests to be matched against `Grows`. -/
def Zoned (s : Show j) (f : Film b.page) : Prop :=
  ∀ ⦃a x k⦄, CartInt k → tone f a k x ≠ 0 →
    s.CellarOK (0, gh k) ∧ (¬s.Open x → gh k = 0)

end Yoke

variable [Camera] [Flute] [Bank]

namespace Office.Alignment
open Yoke

variable {i : G.Issue}
variable {o : Office (agenda i)} {s : Show o.toJar} {τ : Season} {g : Wharf i}
variable (H : o.Alignment i s τ g)

def Satellite (g : Wharf i) (f : Film i.menu) (d : PixelSite) (c : Hue i.menu) : Prop :=
  ∀ k, CartInt k → ∀ θ,
    Yard.slice c (faceUp f) k (θ,d.1,d.2.2) ≠ 0 →
    ∀ p, g.yard.Witness c d.2.2 p →
      g.yard.Orbit c ((gh k).hard c) θ d.1 p

variable {f y : Film i.menu} (hf : Ticketed s f)

variable [Pen.Press] [Heads] [Quay]
variable [FourierTheory] [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
include H hf

theorem sate (hc : s.cellar = none) (d : PixelSite) (c) (tag) :
    Satellite g f d c ↔
    ∀ p n k, CartInt k →
      Slow (i.y.f * c.band.pulse) (lap o.toJar f d ⟨c,p,n,tag⟩ k) := by
  let Q : Set K := {ψ | ∃ p, g.yard.Witness c d.2.2 p ∧ ψ = g.yard.psi c d.1 p.1}
  let D k := o.dyeG d (gh k)
  have sun : Yard.Sun i.roll c Q (faceUp f) (d.1,d.2.2) D := by
    have hy := bare hf.regular
    have through {k} (hk : CartInt k)
        (hn : tone f d.1 k d.2.2 ≠ 0) (hz : (gh k).hard c ≠ 0) :
        d.2.2 ∈ g.yard.patch c :=
      (H.has (hf.fit hk hn)).patch c (fun e => hz (congrArg Row.hard e))
    refine ⟨hy.point d.1 d.2.2, hy.loop d.1 d.2.2, ?_,
      fun hk hn => H.tight (hf.fit hk hn) c, ?_,?_⟩
    · exact ⟨_,fun k hk hn => hf.regular.freq hk hn⟩
    · intro k hk hn hz
      obtain ⟨p,hp⟩ := (through hk hn hz).2.2
      exact ⟨_,p,hp,rfl⟩
    · rintro k hk hn hz _ ⟨p,hp,rfl⟩
      refine ⟨H.pay_ne (cartInt_decode.mp hk).2.1 (hf.fit hk hn).light d.1,
        fun j hj _ => ?_⟩
      have eq (k) : D k = g.dyeG d.1 d.2.2 (Lyre.score k) :=
        H.pay_eq _ _ _
      rw [eq,eq,H.valid.scene.mask _ _ _ _ _ _ hk hj (through hk hn hz) hp,
        mul_comm]
  have eq : g.yard.fixed = none := H.fixed.trans (by rw [hc]; rfl)
  unfold Satellite Yard.Orbit
  simp only [eq, Option.getD_none]
  change _ ↔ Yard.SlowMask o.g _ c (faceUp f) (d.1,d.2.2) D
  have pos : 0 < i.y.f * c.band.pulse :=
    mul_pos H.roster.pos (add_pos (mul_pos (by norm_num) c.band.gap_pos) c.band.gap_pos)
  rw [H.roll, ← sun.sat_iff _ pos]
  constructor
  · rintro sat k hk θ ne _ ⟨p,hp,rfl⟩
    exact sat k hk θ ne p hp
  · exact fun sat k hk θ ne p hp => sat k hk θ ne _ ⟨p,hp,rfl⟩

variable (hz : Zoned s f)
include hz

omit [Quay] [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory] in
theorem auto_sat (d : PixelSite) (off : s.cellar = none → ¬ s.Open d.2.2) (c) :
    Satellite g f d c := by
  intro k hk θ ne _ _
  have t := bare hf.regular
  obtain ⟨j,hj,rfl,hn⟩ := Yard.slice_ne_mode c (x := (d.1,d.2.2)) (f := faceUp f)
    (t.point d.1 d.2.2)
    (t.loop d.1 d.2.2) hk ne
  change tone f d.1 j d.2.2 ≠ 0 at hn
  obtain ⟨hc,ho⟩ := hz hj hn
  have e : (gh (Yard.trim c j)).hard c = (gh j).hard c := Yard.hard_score_trim c j
  unfold Yard.Orbit
  rw [e]
  by_cases h : gh j c = 0
  · have e : (gh j).hard c = 0 := congrArg Row.hard h
    rw [e]; exact .zero H.roster
  match he : s.cellar with
  | none =>
    rw [ho (off he)] at h
    exact (h rfl).elim
  | some (t,σ) =>
    have h' := hc he
    have : c = t.hue := by_contra fun ne => h (h'.other ne)
    subst c
    have fix : g.yard.fixed =
        some (g.yard.b.pool t.pool + σ / g.yard.b.mesh t.hue) := by
      change g.fixed = _
      rw [H.fixed,he,H.roll]
      rfl
    obtain ⟨u,hu,hv⟩ := h'.raw
    refine ⟨H.tight (hf.fit hj hn) _, fun p l => ?_⟩
    rw [fix]
    change ((gh j).hard t.hue).knot = _ at hu
    change ((gh j).hard t.hue).tick = _ at hv
    rw [hu,hv,← smul_eq_mul (α := K) σ u,map_smul]
    suffices t.embed u p l * (g.yard.b.pool t.pool + σ / g.yard.b.mesh t.hue -
      g.yard.b.pool p) - (σ • t.embed u) p l / g.yard.b.mesh t.hue = 0 by
      rw [Option.getD_some, this, KC.wave_zero, sub_self]
      exact .zero
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases e : p = t.pool
    · rw [e]; ring
    · simp [Target.embed,e]

theorem sat_iff {η} (v : Splice o.toJar η f y) :
    Orbit s y ↔ ∀ d c, Satellite g f d c := by
  constructor
  · intro ho d c
    by_cases h : s.cellar = none ∧ s.Open d.2.2
    swap
    · exact H.auto_sat hf hz d (fun hc ho => h ⟨hc,ho⟩) c
    apply (H.sate hf h.1 d c dims.stamp).mpr
    intro p n k hk
    by_cases he : eh k = 0 ∧ chi k = 0
    swap
    · exact off_lap v _ _ _ hk he
    have hi := (cartInt_decode.mp hk).2.1
    rw [← H.stamp]
    have eq : k = enc 0 (gh k) 0 := by rw [← he.1,← he.2,enc_decode]
    rw [eq]
    exact (at_lap v _ _ _ hi).mpr (ho h.1 d h.2 ⟨c,p,n,dims.stamp⟩ _ hi)
  · rintro sat hc d _ ⟨c,p,n,r⟩ v' hv
    apply (at_lap v d _ _ hv).mp
    refine ((H.sate hf hc d c r).mp (sat d c) p n _ (cartInt_enc.mpr ⟨.zero,hv,.zero⟩)).mono ?_
    by_cases he : r = dims.stamp
    · subst r; exact (H.stamp c).le
    change o.toll c r ≤ _
    rw [H.toll c he, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ H.roster.pos.le
    unfold Band.pulse Band.grid
    linarith only [c.band.gap_pos]

end Office.Alignment
end

/-!
## Raw equivalence on one soft-clock harmonic
-/

open ZoomCalc Place G G.Head Geo Aurora
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom]

namespace Yoke

variable {b : Book} {j : Jar b} {s : Show j} {η : K} {f y : Film b.page}

theorem Splice.note (v : Splice j η f y)
    {a x k} (hk : CartInt k) (hn : tone f a k x ≠ 0) :
    ∃ k', CartInt k' ∧ tone y a k' x ≠ 0 ∧ gh k' = gh k := by
  obtain ⟨he,hg,_⟩ := cartInt_decode.mp hk
  refine ⟨_,cartInt_enc.mpr ⟨he,hg,v.int⟩,?_,gh_enc ..⟩
  rw [v.tone_at,← v.pure hk hn,enc_decode]
  exact mul_ne_zero (KC.wave_ne_zero _) hn

theorem Zoned.reel (h : Zoned s y) (v : Splice j η f y) : Zoned s f := by
  intro a x k hk hn
  obtain ⟨k',hk',hn',he⟩ := v.note hk hn
  rw [← he]
  exact h hk' hn'

omit [Socket] in
theorem zoned_idle (hs : s.Sound) (hi : s.program.stage = .idle) : Zoned s y := by
  refine fun _ _ _ _ _ => ⟨fun _ _ hc => ?_,fun hx => ?_⟩
  · cases (hs.cellar hc).1.symm.trans hi
  · exact (hx (.inl (fun h => by cases h.symm.trans hi))).elim

variable [FourierTheory] [IntegrationTheory]

theorem zoned (h : s.canvas.Holds y) (he : Still y) : Zoned s y :=
  fun _ _ _ hk hn => let p := tone_paper h he hk hn; ⟨p.cellar,p.open_⟩

theorem Splice.ticketed (v : Splice j η f y) (h : s.canvas.Holds y) :
    Ticketed s f := by
  refine ⟨v.bare, fun hk hn => ?_⟩
  obtain ⟨k',hk',hn',he⟩ := v.note hk hn
  have p := tone_paper h v.still_y hk' hn'
  rw [he] at p
  exact ⟨⟨v.still hk hn, v.pure hk hn⟩, p.budget, p.light⟩

end Yoke

namespace Office.Alignment
open Yoke

variable [Camera] [Flute] [Bank]

variable {i : G.Issue}
variable {o : Office (agenda i)} {s : Show o.toJar} {τ : Season} {g : Wharf i}
variable (H : o.Alignment i s τ g)

variable {η : K} {f y : Film i.menu} (v : Splice o.toJar η f y) (hc : Price (-s.x) η)
include H v hc

variable [Pen.Press] [Heads] [Quay]
variable [FourierTheory] [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]

theorem canvas_grows (h : s.canvas.Holds y) : g.yard.Grows (faceUp f) := by
  have hy := bare v.bare
  have ht := v.ticketed h
  refine ⟨hy.face_lifts, hy.face_loop, ?_, ?_,
    (H.bright_iff ht).mp ((v.weather hc).mp (wax H.zero h))⟩
  · exact fun k hk a x hn => H.has (ht.fit (a := a) hk hn)
  · have hz := (zoned h v.still_y).reel v
    have sat := (H.sat_iff ht hz v).mp (orbit H.zero h)
    exact fun c k hk θ a x hn => sat (a,0,x) c k hk θ hn

theorem canvas_of (h : g.yard.Grows (faceUp f)) (hy : Zoned s y) : s.canvas.Holds y := by
  have ht : Ticketed s f := ⟨v.bare, fun hk hn => H.fit h hk hn⟩
  have hz := hy.reel v
  have hp := v.still_y.park (bare v.reg)
  refine ⟨v.reg, ?_, fun hq => tunes H.zero H.canvas hp
    ((v.weather hc).mpr ((H.bright_iff ht).mpr h.weather)) ?_ hq,
    fun hx a θ θ' _ hl => v.dry hx a θ θ' hl⟩
  · rintro d ⟨e,r⟩ hl hn
    have : e = 0 := hp hl hn
    subst e
    rw [v.slot d hl] at hn
    have hk := cartInt_enc.mpr ⟨(cartInt_prod.mp hl).1,(cartInt_prod.mp hl).2,IntK.zero⟩
    have hf := ht.fit hk (right_ne_zero_of_mul hn)
    have u := hz hk (right_ne_zero_of_mul hn)
    have p : Paper s d.2.2 _ := ⟨hf.budget, hf.light,u.1,u.2⟩
    rw [gh_enc] at p
    exact p.admits H.canvas
  · exact (H.sat_iff ht hz v).mpr fun d c k hk θ => h.sat c k hk θ d.1 d.2.2

end Office.Alignment

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
