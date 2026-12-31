module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Reader
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Reading the axial spectrum at sunset

Through the shallow corridor all eligible tickets are single-leg
(or zero).  And at any given slot the *same* ray has to carry them.
So the axial cash box (coin) has several useful properties:
liftability when masked by occupancy; invariance under small moves
and some large ones; additive law; and it even identifies the
ticket.  This gives the conditions for axialization (`Prism`) and
the gate enforcing exact axialization.

We read charges on outgoing rays. The license in the atlas was
designed to relate leg phases exactly to those ray phases. With
an occupied ticket we get a living ray at the outgoing node — up
to decks in pulse and angle. The reader lemma for living rays
then lets us check the desired demodulation in a *specified*
window: there's no deck adjustment. The condition follows
through the node window by passing from slot dye to leg phase.

Cf. ADS `dann`, `demit`; F.D. See `Board` and `Color`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Arena

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Engine Place Engine.Aurora T.Glide
open F.Fan (Cast)
open scoped Engine.ArrayFast ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] [E.Size]
variable {b : Book}

-- For typeclass search speed

local instance : Nonempty Place.Dot := ⟨.head⟩

omit [E.Size] in
theorem age : (sunset b).Valid b :=
  Age.dawn_valid (by omega) le_rfl

theorem sound (o : Office b) (hf : 0 < b.f) : (finalShow o).Sound :=
  ⟨age.program_sound hf _, age.width_x hf, age.width_time hf, fun h => by cases h⟩

/-- Input certificates (unpacked from the honest office later). -/
structure House (o : Office b) (C : Cast) : Prop where
  venue : o.a.Venue
  tariff : o.a.Tariff
  ready : b.Ready
  license : o.a.License C
  geometry : o.toJar.Geometry
  admission : (finalShow o).Admission
  coinage : o.vignette.Coinage

namespace House
open scoped ZoomCalc.KGrow
variable {o : Office b} {C : Cast} (h : House o C)
variable {c : o.a.Cell} {job : Job b.page}
variable {X : KV 4} {d d' : PixelSite} {k : Stem o.a}
variable {e : Code b.page K} {y : Slate b.page K} {l l' : Label b.page}

include h

theorem sound : (finalShow o).Sound := Arena.sound o h.tariff.f

section
omit h [E.Size]

theorem L_pos (b : Book) : 0 < b.dial.Ldiam :=
  mul_pos (by norm_num) (sq_pos_of_pos (mon_pos _))

theorem corridor_of_stripe (hx : X ∈ stripe b) : X ∈ corridor b :=
  ⟨hx.1.trans_left (mul_le_mul_of_nonneg_right (by norm_num) (L_pos b).le),
    hx.2.trans_right (mul_le_mul_of_nonneg_right (by norm_num) (L_pos b).le)⟩

theorem shallow (hx : X ∈ corridor b) : |b.ann.level X| ≤ 22e-14 * b.δ^2 := by
  rw [abs_of_pos (hx.1.pos (mul_pos (by norm_num) (L_pos b)))]
  exact (hx.2.two_mul (mul_nonneg (by norm_num) (L_pos b).le)).trans_eq (by
    unfold Dial.Ldiam; ring)
end

/-! ## Exit slot -/

theorem closed (hx : X ∈ corridor b) : ¬ (finalShow o).Open X := by
  rintro (hd | hd)
  · exact hd rfl
  have hdiv : b.ann.level X / (o.a.stretch * b.δ^2) ≤ 1 := by
    rw [div_le_one (mul_pos h.venue.pos (sq_pos_of_pos h.tariff.δ_pos))]
    refine (le_abs_self _).trans ((shallow hx).trans ?_)
    exact mul_le_mul_of_nonneg_right (by kgrow [h.venue.long, h.venue.pos]) (sq_nonneg _)
  have hs : 0.5 ≤ max (o.a.toFieldData.day b (b.ann.level X) - 0.45) 0 := by
    unfold FieldData.day
    apply le_max_of_le_left
    linarith only [hdiv, Nat.cast_nonneg (α := K) (Rung.steps b.page)]
  kgrow [hd, hs]

theorem seated (ha : (finalShow o).Active d c job) :
    ∃ q, o.toJar.Seated c d q :=
  let ⟨_, hq, _⟩ := h.geometry.seating.center ha.lit ha.slot.window
  ⟨_, h.geometry.seating.seated hq⟩

omit h in
theorem window (v : o.a.Venue) {p} (hp : p ∈ o.a.window c) :
    p ∈ Glass.window b.d (o.a.lensAt c).y := by
  rw [v.y_eq]; exact hp

theorem pad : 0 < (finalShow o).program.pad :=
  lt_of_lt_of_le (by eprice [h.tariff.f]) h.sound.program.pad.1

theorem hit_unique (hx : d.2.2 ∈ corridor b) (ha : (finalShow o).Active d c job)
    {r r'} (hr : (finalShow o).Hit d c job r) (hr' : (finalShow o).Hit d c job r') :
    r = r' := by
  let g := o.a.lensAt c
  let p := o.toJar.here c d
  let q := g.back p
  have w := window h.venue ha.slot.window
  have lit := h.venue.lit c
  have hq : q ∈ Glass.patch := lit.into_back w
  have hscreen : g.port q 2 = b.ann.level d.2.2 := by
    obtain ⟨_, hs⟩ := h.seated ha
    rw [show g.port q = p from lit.right w, hs.level]
  apply (h.venue.turf ha.slot.works).exit hr.job hr'.job hq _
    (Price.high hr.onRay h.pad) (Price.high hr'.onRay h.pad)
  have dep := lit.depth hq
  have d2 := sq_pos_of_pos (h.tariff.δ_pos.trans_le h.venue.δ_le)
  rw [hscreen, div_sub' d2.ne'] at dep
  change Price _ ((_ - o.a.deep c q) / _) at dep
  have hdep : |b.ann.level d.2.2 - o.a.deep c q| ≤ 1e-5 * b.δ^2 := by
    kgrow [dep, h.tariff.δ, h.tariff.dilation, h.tariff.d]
  rw [← sub_zero (o.a.deep c q)]
  refine (abs_sub_le _ (b.ann.level d.2.2) 0).trans ?_
  rw [sub_zero,abs_sub_comm]
  refine (add_le_add hdep (shallow hx)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem speaking (hx : d.2.2 ∈ corridor b) (he : (finalShow o).Entry d c job e y)
    (hy : y ≠ 0) :
    ∃ k, (finalShow o).Speaks d k ∧ c = k.c ∧ e = k.code ∧ y = k.page := by
  obtain ⟨r, hn⟩ := Function.ne_iff.mp hy
  have hr := he.witness.hit hn
  obtain rfl := hr.job
  have hv := he.witness.visible r
  let k : Stem o.a := (c, r, y r)
  have hk : y = k.page := by
    funext s
    change _ = r.put (y r) s
    rw [Ray.put_apply]
    split
    · subst s; rw [hv.eq]
    · by_contra hne
      exact ‹s ≠ r› (h.hit_unique hx he.toActive (he.witness.hit hne) hr)
  refine ⟨k, ⟨he.toActive, hv, hn, he.witness.budget r, hr⟩, rfl, ?_, hk⟩
  rw [← he.wire]
  exact congrArg _ hk

theorem entry (hx : d.2.2 ∈ corridor b) (ha : (finalShow o).Admits d l) (hl : l ≠ 0) :
    ∃ c j y, (finalShow o).Entry d c j l.1 y ∧ y ≠ 0 := by
  have hn : l.1 ≠ 0 := fun e => hl (Prod.ext e (ha.zero (h.closed hx) e))
  obtain ⟨c, j, y, he⟩ := ha.entry hn
  refine ⟨c, j, y, he, ?_⟩
  rintro rfl
  exact hn (he.wire.symm.trans (map_zero _))

theorem read (hx : d.2.2 ∈ corridor b) (ha : (finalShow o).Admits d l) (hl : l ≠ 0) :
    ∃ k, (finalShow o).Speaks d k ∧ l = k.word := by
  obtain ⟨c, j, y, he, hy⟩ := h.entry hx ha hl
  obtain ⟨k, hk, _, h₁, h₂⟩ := h.speaking hx he hy
  refine ⟨k, hk, Prod.ext h₁ ?_⟩
  rw [ha.copy (h.closed hx) he, h₂]; rfl

/-! ## Coin law -/

theorem empty (X) : coin o X 0 = 0 := h.coinage.zero _

theorem coins (hk : (finalShow o).Speaks d k) :
    o.vignette.coin d.2.2 k.code = o.a.coin k.c k.r k.x :=
  (h.coinage.speaks h.sound hk).1

theorem collect (hk : (finalShow o).Speaks d k) (i) :
    IntK (k.x i) ∧ Price (-b.i 3) (k.x i) :=
  ⟨hk.budget.int _, (h.admission.grammar.read hk).price i⟩

theorem law (hx : d.2.2 ∈ corridor b) (ha : (finalShow o).Admits d l) (hl : l ≠ 0) :
    IntK (coin o d.2.2 l / b.mz) ∧ coin o d.2.2 l ≠ 0 := by
  obtain ⟨k, hk, rfl⟩ := h.read hx ha hl
  refine ⟨(h.coinage.speaks h.sound hk).2.1, ?_⟩
  change o.vignette.coin _ k.code ≠ 0
  rw [h.coins hk]
  refine h.license.coin k.r hk.active.slot.works k.x hk.visible hk.ne (fun i => ?_)
  exact ⟨(h.collect hk i).1, (h.collect hk i).2.mono (by eprice [h.tariff.f])⟩

omit h [E.Size] in
theorem ite_dotProduct {p : Prop} [Decidable p] (x y : Chit b.page K) :
    (if p then x else 0) ⬝ᵥ y = if p then x ⬝ᵥ y else 0 := by
  split
  · rfl
  · apply zero_dotProduct

theorem toll (hx : d.2.2 ∈ corridor b) (he : (finalShow o).Entry d c job e y) :
    o.vignette.coin d.2.2 e = o.a.toll c y := by
  by_cases hy : y = 0
  · rw [← he.wire, hy, map_zero, h.coinage.zero]
    simp [Atlas.toll, Atlas.coin]
  obtain ⟨k, hk, rfl, rfl, rfl⟩ := h.speaking hx he hy
  rw [h.coins hk]
  simp [Atlas.toll, Atlas.coin, Stem.page, Ray.put_apply, hk.visible.eq, ite_dotProduct]

theorem add (hx : d.2.2 ∈ corridor b) (ha : (finalShow o).Admits d l)
    (ha' : (finalShow o).Admits d l') :
    coin o d.2.2 (l + l') = coin o d.2.2 l + coin o d.2.2 l' := by
  by_cases hz : l = 0
  · simp only [hz, h.empty, zero_add]
  by_cases hz' : l' = 0
  · simp only [hz', h.empty, add_zero]
  obtain ⟨c, j, y, h₁, _⟩ := h.entry hx ha hz
  obtain ⟨c', j', y', h₂, _⟩ := h.entry hx ha' hz'
  obtain ⟨rfl, rfl⟩ := h.geometry.seating.unique h.sound h.sound h₁.toActive h₂.toActive
  simp only [coin, Prod.fst_add, h.toll hx (h₁.add h₂), h.toll hx h₁, h.toll hx h₂]
  simp [Atlas.toll, Atlas.coin, add_dotProduct, Finset.sum_add_distrib]

theorem negate (hx : d.2.2 ∈ corridor b) (ha : (finalShow o).Admits d l) :
    coin o d.2.2 (-l) = -coin o d.2.2 l := by
  have h₁ := h.add hx (h.admission.affordable.neg ha) ha
  rw [neg_add_cancel, h.empty] at h₁
  exact eq_neg_of_add_eq_zero_left h₁.symm

theorem whole {x} (hx : IntK (x / b.mz)) : IntK x := by
  simpa only [div_mul_cancel₀ _ h.ready.mz_pos.ne'] using hx.mul h.ready.mz_int

theorem spectrum (hx : d.2.2 ∈ corridor b) :
    Spectrum ((finalShow o).Admits d) (coin o d.2.2) where
  zero := h.admission.affordable.zero d
  ax_zero := h.empty _
  int {l} _ ha := by
    by_cases hz : l = 0
    · rw [hz, h.empty]; exact .zero
    exact h.whole (h.law hx ha hz).1
  inj {l l'} _ _ ha ha' he := by
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg]
    by_contra hn
    have hb := h.admission.affordable.neg ha'
    refine (h.law hx (h.admission.affordable.add ha hb) hn).2 ?_
    rw [h.add hx ha hb, h.negate hx ha', he, add_neg_cancel]

theorem fixed_coin (hx : d.2.2 ∈ corridor b) (ha : (finalShow o).Admits d l)
    (he : b.Lit d.2.2 → (finalShow o).Also d d') :
    (finalShow o).Admits d' l ∧ coin o d'.2.2 l = coin o d.2.2 l := by
  by_cases hz : l = 0
  · rw [hz, h.empty, h.empty]; exact ⟨h.admission.affordable.zero _, rfl⟩
  obtain ⟨k, hk, rfl⟩ := h.read hx ha hz
  have also := he hk.active.lit
  exact ⟨also.admits.mp ha, (h.coins (also.speaks.mp hk)).trans (h.coins hk).symm⟩

theorem spin (hx : d.2.2 ∈ corridor b) (ha : (finalShow o).Admits d l) (v : Sky) :
    coin o (v.turn.pos d.2.2) l = coin o d.2.2 l := by
  have ht : v.turn.pos d.2.2 = flight v d.2.2 := by
    rw [Sky.turn, Rotate.Iso.pos_az]; funext i; fin_cases i <;> rfl
  rw [ht]
  let z := o.toJar.ring d.1 (d.2.1 + o.toJar.yaw d.1 d.2.2) (flight v d.2.2)
  exact (h.fixed_coin (d' := z) hx ha fun _ =>
    h.admission.sturdy.flight (v := v) rfl (by simp [Jar.beat, z, Jar.ring])).2

/-! ## Gate -/

open Classical in
def gate (o : Office b) : Gate b.page where
  ok _ _ := True
  axis d := d.2.2 ∈ stripe b
  weight u d l :=
    if (finalShow o).Admits d l then KC.phase (u * coin o d.2.2 l) else 1
  quiet := ∅

theorem soft (d) (u k) : (gate o).weight u d (0, k) = 1 := by
  simp [gate, coin, h.coinage.zero]

omit h in
theorem weight (ha : (finalShow o).Admits d l) (u) :
    (gate o).weight u d l = KC.phase (u * coin o d.2.2 l) := ite_eq_left ha

theorem gate_valid : (gate o).Valid (finalShow o).canvas where
  zero _ := trivial
  add _ _ _ _ _ _ := trivial
  weight_zero _ u := h.soft _ u 0
  weight_add _ _ ha ha' _ _ hx u := by
    rw [weight (h.admission.affordable.add ha ha'), weight ha, weight ha',
      h.add (corridor_of_stripe hx) ha ha', mul_add, KC.phase_add]

theorem fixed_weight (hx : d.2.2 ∈ corridor b) (hd : High o.wide (d'-d)) (l u) :
    (gate o).weight u d l = (gate o).weight u d' l := by
  by_cases ha : (finalShow o).Admits d l
  · obtain ⟨ha', hc⟩ := h.fixed_coin hx ha (fun ht => h.admission.sturdy.wide ht hd)
    rw [weight ha, weight ha', hc]
  by_cases ha' : (finalShow o).Admits d' l
  · by_cases hl : l.1 = 0
    · rw [show l = (0, l.2) by exact Prod.ext hl rfl, h.soft, h.soft]
    obtain ⟨_, _, _, he⟩ := ha'.entry hl
    exact False.elim <| ha <|
      (h.admission.sturdy.wide he.lit (show High _ (d-d') by simpa using hd.neg)).admits.mp ha'
  simp [gate, ha, ha']

/-! ## Shift along a zoom -/

theorem turn_pose {D} (hd : (finalShow o).ZoomPose (finalShow o).day D) (u) :
    (finalShow o).ZoomPose (finalShow o).day (fun t => PixelSite.shift (D t) u) := by
  obtain ⟨v, ξ, p, hp, hξ, hm, hv⟩ := hd
  refine ⟨fun t => v t + Pi.single 1 u, ξ, p,
    ⟨?_, hp.arc, hp.zone, hp.move⟩, hξ, hm, fun t ht => ?_⟩
  · refine ⟨hp.fair.arc.add (.const _), fun ht => ?_, fun ht ha => ?_, fun ht => ?_⟩
    · simpa using hp.fair.time ht
    · simpa using hp.fair.axis ht ha
    · simpa using hp.fair.pass ht
  obtain ⟨e, e', g⟩ := hv t ht
  refine ⟨congrArg (· + Pi.single 1 u) e, e', ?_⟩
  change IntK ((D t).2.1 - (ξ t - o.toJar.yaw _ (D t).2.2))
  rwa [(h.admission.sturdy.shift (D t) u).1]

theorem dye_zero {D} (hd : (finalShow o).ZoomPose (finalShow o).day D) {t} (ht : t ∈ delta) :
    (finalShow o).dye (D t) 0 = 1 := by
  have m : (finalShow o).motion D ∈ (finalShow o).canvas.scans :=
    Or.inl ⟨_, ⟨_, rfl, hd⟩, rfl⟩
  exact h.admission.payable.canvas.dye_zero m t ht

theorem turn_dye {D} (hd : (finalShow o).ZoomPose (finalShow o).day D) {t₀} (ht₀ : t₀ ∈ delta)
    (hx : (D t₀).2.2 ∈ corridor b) (ha : (finalShow o).Admits (D t₀) l) (u) :
    ∃ f : K → KC, Arc f ∧ ∀ t ∈ delta,
      (finalShow o).dye (D t) l = f t * (finalShow o).dye (PixelSite.shift (D t) u) l := by
  by_cases hz : l = 0
  · subst l
    refine ⟨_, .const 1, fun t ht => ?_⟩
    exact (h.dye_zero hd ht).trans ((one_mul _).trans
      (h.dye_zero (h.turn_pose hd u) ht)).symm
  obtain ⟨k, hk, rfl⟩ := h.read hx ha hz
  let z := (Slate.cash k.page * b.mz - o.a.toll k.c k.page) * u
  refine ⟨_, .const (KC.phase (-z)), fun t ht => ?_⟩
  have hk' := (h.admission.sturdy.pose hd ht₀ ht hk.active.lit).speaks.mp hk
  have hu : (finalShow o).dye (PixelSite.shift (D t) u) k.word =
      (finalShow o).dye (D t) k.word * KC.phase z :=
    (h.admission.payable.curtain hk'.entry).shift u
  rw [hu, mul_left_comm, ← KC.phase_add, neg_add_cancel, KC.phase_zero, mul_one]

theorem ready_prism {tint} (hw : UniformZ (finalShow o).canvas.w tint)
    (hp : ∀ d, (finalShow o).ZoomPose (finalShow o).day d → Arc (fun t => tint (d t).2.2))
    (ht : Price 0 tint) (hs : ∀ x, tint x ≠ 0 → x ∈ corridor b) :
    Prism.Ready ⟨tint, coin o⟩ (finalShow o) where
  valid := h.admission.payable.canvas
  wide := hw
  pose := hp _
  open_ ho := by_contra fun hn => h.closed (hs _ hn) ho
  shift hh := (h.admission.sturdy.shift _ _).2.admits.mpr hh.2.2
  lifts := by
    refine h.coinage.lift.comp (LiftsOn.id.fst.snd.snd.pair LiftsOn.id.snd.fst) ?_
    rintro ⟨d, l⟩ ⟨_, hn, ha⟩
    by_cases hl : l = 0
    · subst l; exact Or.inr rfl
    obtain ⟨k, hk, rfl⟩ := h.read (hs _ hn) ha hl
    exact Or.inl ⟨_, h.sound, _, _, hk, rfl, rfl⟩
  whole hh := (h.spectrum (hs _ hh.2.1)).int hh.1 hh.2.2
  tiny hh _ hd := (h.fixed_coin (hs _ hh.2.1) hh.2.2 (fun ht => h.admission.sturdy.wide ht hd)).2
  stable hd ht₀ hh _ ht :=
    (h.fixed_coin (hs _ hh.2.1) hh.2.2 (h.admission.sturdy.pose hd ht₀ ht)).2
  shifted hd ht₀ hh u :=
    ⟨h.turn_pose hd u, h.turn_dye hd ht₀ (hs _ hh.2.1) hh.2.2 u⟩
  price := ht

/-! ## Poses through outgoing windows -/

variable {p : KV 4} {n n' : F.Fan.Node}

def band (b : Book) : Set (KV 4) :=
  {q | Fuzzy (1e-14*b.dial.Ldiam) (q 2) ∧ Fuzzy (q 2) (2*b.dial.Ldiam)}

section
omit h [E.Size]

theorem band_pos (hp : p ∈ band b) : 0 < p 2 :=
  hp.1.pos (mul_pos (by norm_num) (L_pos b))

theorem band_bound (hp : p ∈ band b) : |p 2| ≤ 3*b.dial.Ldiam := by
  rw [abs_of_pos (band_pos hp)]
  refine (hp.2.coeff (mul_nonneg (by norm_num) (L_pos b).le)
    (show (1 : ℝ) < 3/2 by norm_num)).trans_eq ?_
  rw [map_div₀, map_ofNat, map_ofNat]; ring

theorem ball_move (hz : n' ∈ n.ball b.yr) :
    High (F.Fan.width b.yr) (n'.1 - n.1) ∧
    High (2*b.d) (n'.pocket 2 - n.pocket 2) ∧
    High b.d (n'.pocket 3 - n.pocket 3) := by
  have hw : 0 < F.Fan.width b.yr := by eprice [b.yr.pos]
  exact ⟨hz.1, High.mono (hz.2.2 2) (le_add_of_nonneg_right hw.le),
    High.mono (hz.2.2 3) (le_add_of_nonneg_right hw.le)⟩

end

theorem ball_band (hn : n.pocket ∈ band b) (hz : n' ∈ n.ball b.yr) :
    n'.pocket ∈ band b :=
  let h₂ := (ball_move hz).2.1
  ⟨hn.1.perturb_right (by unfold Dial.Ldiam Dial.Odiam; ezprice [h.tariff.δ]) h₂,
    hn.2.perturb (by unfold Dial.Ldiam Dial.Odiam; ezprice [h.tariff.δ]) h₂⟩

theorem here (hp : p ∈ band b) : p ∈ b.orifice :=
  hp.2.high (band_pos hp).le (by unfold Dial.Ldiam Dial.Odiam; ezprice [h.tariff.d, h.tariff.δ])

theorem stripe (hp : p ∈ band b) : b.ann.pocketChart p ∈ stripe b := by
  unfold Ark.stripe; rw [Set.mem_ofPred, h.geometry.aperture.level (h.here hp)]
  exact ⟨hp.1.trans_left (mul_le_mul_of_nonneg_right (by norm_num) (L_pos b).le),
    hp.2.trans_right (mul_le_mul_of_nonneg_right (by norm_num) (L_pos b).le)⟩

theorem row (hn : n.pocket ∈ band b) : (site o.toJar n).2.2 ∈ corridor b :=
  corridor_of_stripe (h.stripe hn)

theorem outer (hp : p ∈ band b) (hl : b.Lit (b.ann.pocketChart p)) :
    b.dial.Ap b.ann 540 (p 3) := by
  have hΔ : 0 < b.dial.Δ := mon_pos _
  rcases ((h.geometry.aperture.lit (h.here hp)).mp hl).ap with hh | ⟨i, v, hv, w⟩
  · exact Or.inl hh
  · refine Or.inr ⟨i, v, hv, fun r hr => (w r hr).trans ?_⟩
    unfold Dial.edge
    linarith only [hΔ]

theorem weather (hp : p ∈ band b) : p 2 ∈ G.Wx.field b.yr := by
  apply Fuzzy.of_le
  refine (band_bound hp).trans ?_
  have hc : (2 : K) ≤ Design.c 42 := by
    exact_mod_cast (show 2 ≤ Design.c 42 by eprice [])
  have hw : 0 < b.dial.W := mon_pos _
  have wl : ExactPrice (Depth.W b.yr.x) b.dial.W := .mon _
  unfold Dial.Ldiam Dial.Odiam Dial.Hdiam
  have hi : High (Depth.W b.yr.x) (3*(1e-14*b.δ^2)) :=
    High.mono (Price.high (by ezprice [h.tariff.δ] : Price (2*b.d) _)
      (by eprice [h.tariff.f] : b.d < 2*b.d)) (by eprice [b.yr.pos])
  have hx : 3*(1e-14*b.δ^2) ≤ b.dial.W := by kgrow [hw, wl, hi]
  exact hx.trans (by nlinarith only [hw, hc])

theorem pose (hn : n.pocket ∈ band b) {z} (hz : Arc z)
    (hm : Set.MapsTo z delta (n.ball b.yr)) :
    (finalShow o).ZoomPose (finalShow o).day (fun t => site o.toJar (z t)) := by
  refine (finalShow o).zoomPose_day (field_pose _ hz hm (h.sound.x.2.trans ?_)
    (h.sound.time.2.trans ?_) ?_
    (h.weather (h.ball_band hn (hm zero_mem_delta))))
  · eprice [h.tariff.f]
  · eprice [h.tariff.f]
  · refine (h.tariff.red.low.mul h.tariff.unit_low).mono ?_
    rw [h.ready.width, Book.fare]
    eprice [h.sound.time.2, b.yr.pos]

theorem also (hn : n.pocket ∈ band b) (hz : n' ∈ n.ball b.yr)
    (hl : b.Lit (site o.toJar n).2.2) :
    (finalShow o).Also (site o.toJar n) (site o.toJar n') := by
  obtain ⟨z, ha, hm, rfl, t, ht, rfl⟩ := node_join _ hz
  exact h.admission.sturdy.pose (h.pose hn ha hm) zero_mem_delta ht hl

omit h [E.Size] in
theorem star (n : F.Fan.Node) :
    n.starPoint b.ann = b.fly (n.sky 0) n.pocket := by
  simp [F.Fan.Node.starPoint, F.Fan.starPoint, Book.fly, F.Fan.Node.sky, div_div]

theorem yaw (hn : n.pocket ∈ band b) (hl : b.Lit (b.ann.pocketChart n.pocket)) :
    IntK (n.pass C.lamp b.ann - (site o.toJar n).2.1) := by
  have hs := (h.geometry.aperture.lit (h.here hn)).mp hl
  rw [F.Fan.Node.pass, star, h.license.lamp]
  simp only [site, Jar.field, Jar.ring, sub_sub_sub_cancel_left]
  exact h.geometry.seating.yaw (n.sky 0) hs

/-! ## Living rays -/

theorem flight_star (hn : n.pocket ∈ band b) :
    b.ann.pocketChart (n.starPoint b.ann) =
      flight (site o.toJar n).1 (site o.toJar n).2.2 := by
  rw [star]
  exact h.geometry.aperture.fly (h.here hn) _

/-- Select a pocket window, up to angular deck transformation. -/
theorem pull (hn : n.pocket ∈ band b) (ha : (finalShow o).Active (site o.toJar n) c job) :
    ∃ v, Turn v ∧ ∃ t z,
      n.pocket + Pi.single 3 (b.ann.a * v) =
        slide t z (o.toJar.here c (site o.toJar n)) := by
  let p := n.starPoint b.ann
  let w := o.toJar.here c (site o.toJar n)
  obtain ⟨_, hs⟩ := h.seated ha
  have hp : p ∈ b.orifice := by
    have e : p 2 = n.pocket 2 := add_zero _
    exact h.here ⟨e.symm ▸ hn.1, e.symm ▸ hn.2⟩
  have ew : b.ann.pocketChart p = b.ann.pocketChart w :=
    (h.flight_star hn).trans hs.here.symm
  have ea := (h.geometry.atlas.pull hp c).2.trans ew
  have wa := h.geometry.atlas.pull_window hp hs.window ew
  obtain ⟨z, _, _, ez⟩ := h.geometry.atlas.deck hs.window wa ea.symm
  let k := K.floor ((o.a.y c - p 3)/(b.ann.a*(2*K.pi)) + 1/2)
  let τ := n.2.1.1 / (b.ann.red*b.ann.pocketUnit)
  change (slide τ 0 n.pocket + Pi.single 3 (k * _)) = slide 0 z w at ez
  refine ⟨k*(2*K.pi), ?_, -τ, z, ?_⟩
  · rw [Turn, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)]
    exact .floor _
  · rw [mul_left_comm]
    funext i
    have he := congrFun ez i
    fin_cases i <;> simp only [slide, w, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk] at he ⊢ <;>
      linear_combination he

/-- On a hit ray the intercept, including after fiber deck shifts, is small. -/
theorem hit_slide (hk : (finalShow o).Speaks d k) (t z) :
    let p := slide t z (o.toJar.here k.c d)
    p ∈ o.a.window k.c ∧ Price (F.Fan.pinch b.yr)
      (o.a.intercept k.c k.r ((o.a.lensAt k.c).back p)) := by
  let g := o.a.lensAt k.c
  let w := o.toJar.here k.c d
  let q := g.back w
  have lit := h.venue.lit k.c
  have hp := window h.venue hk.active.slot.window
  have hq := lit.into_back hp
  obtain ⟨u, v, he⟩ := h.geometry.atlas.translate k.c t z
  have hm : slide u v q ∈ Glass.patch := by
    change Price 0 (q 2 + 0) ∧ Price 0 (q 3 + 0)
    rw [add_zero, add_zero]
    exact hq
  have hw : slide t z w = g.port (slide u v q) :=
    (he q |>.trans (congrArg (slide t z) (lit.right hp))).symm
  dsimp only
  rw [hw, lit.left hm]
  constructor
  · simpa only [Atlas.window, h.venue.y_eq] using lit.into hm
  · have hp' := Price.mono hk.hit.onRay (show F.Fan.pinch b.yr ≤ (finalShow o).program.pad from
      le_trans (by eprice [h.tariff.f]) h.sound.program.pad.1)
    simpa [Atlas.intercept, slide] using hp'

omit h in
theorem beat_site (n : F.Fan.Node) : o.toJar.beat (site o.toJar n) = dial n.1 := by
  simp [Jar.beat, site, Jar.field, Jar.ring]

theorem pulse_price : b.pulse < (finalShow o).program.pulse := by
  change b.pulse < b.pp ↑(Rung.steps b.page + 1)
  push_cast
  eprice [h.tariff.f]

/-- The last day still has a pulse budget margin. -/
theorem slot (ha : (finalShow o).Active d c job) (ε : ℝ) (hε : 0.81 < ε) :
    |o.toJar.beat d - o.a.pulse c job| ≤ K.real ε * F.Fan.pulse b.yr := by
  have he : 0 < ε := lt_trans (by norm_num) hε
  unfold F.Fan.pulse
  kgrow [ha.slot.pulse, h.pulse_price, he]

/-- Produce a living ray, with clock and angular decks recorded. -/
theorem lives (hn : n.pocket ∈ band b) (hk : (finalShow o).Speaks (site o.toJar n) k) :
    ∃ a u v, IntK u ∧ Turn v ∧ n.1 + u = dial n.1 ∧
      C.Lives b.yr (C.ray a) (n.1 + u) (n.pocket + Pi.single 3 (b.ann.a * v)) ∧
      C.eye (C.ray a) = o.a.y k.c ∧ C.len a ≤ 1 ∧
      C.ax a = coin o (site o.toJar n).2.2 k.word ∧
      ∀ ξ, ∀ p ∈ o.a.window k.c,
        2*K.pi * (C.phase a).value C.lamp (C.pane (C.ray a)) ξ p =
          o.a.note k.c k.r k.x ξ p := by
  obtain ⟨v, hv, t, z, hp⟩ := h.pull hn hk.active
  let p := n.pocket + Pi.single 3 (b.ann.a*v)
  let g := o.a.lensAt k.c
  let x := g.α * (o.a.line k.c k.r).vX - 2*g.κ*g.back p 3
  obtain ⟨σ, hσ, hs⟩ : ∃ σ, |σ| = 1 ∧ 0 ≤ σ * x := by
    rcases le_total 0 x with e | e
    · exact ⟨1, abs_one, by simpa⟩
    · exact ⟨-1, by simp, by simpa⟩
  obtain ⟨R, s, eye, _, vx, bias, slot₀, hclaim⟩ :=
    h.license.claim k.r σ hk.active.slot.works hσ
  obtain ⟨a, rfl, len, ax, amp⟩ := hclaim k.x hk.visible (h.collect hk)
  refine ⟨a, -n.1.floor, v, (IntK.floor _).neg, hv, (sub_eq_add_neg ..).symm,
    ?_, eye, len, ax.trans (h.coins hk).symm, amp⟩
  have pane : C.pane (C.ray a) = g := by rw [Cast.pane, eye, h.license.lens]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eye, hp]
    exact (h.hit_slide hk t z).1
  · rw [← sub_eq_add_neg, slot₀]
    simpa only [beat_site, dial] using h.slot hk.active
  · rw [Cast.cross, s, pane, vx]
    exact hs
  · rw [Cast.offset, pane, vx, bias, hp]
    exact (h.hit_slide hk t z).2

/-! ## Peeling -/

theorem speak_ball (hn : n.pocket ∈ band b) (hk : (finalShow o).Speaks (site o.toJar n) k)
    (hz : n' ∈ n.ball b.yr) : (finalShow o).Speaks (site o.toJar n') k :=
  (h.also hn hz hk.active.lit).speaks.mp hk

omit h in
theorem window_star (hw : n.pocket ∈ o.a.window c)
    (hz : n' ∈ n.ball b.yr) :
    n'.starPoint b.ann ∈ o.a.window c := by
  let ⟨_, h₂, h₃⟩ := ball_move hz
  change Price (2*b.d) (n'.pocket 2 + 0) ∧ Price b.d (n'.pocket 3 + 0 - o.a.y c)
  simpa using And.intro (h₂.price.add hw.1) (h₃.price.add hw.2)

theorem beat_ball (hk : (finalShow o).Speaks (site o.toJar n) k) (he : n.1 = dial n.1)
    (hz : n' ∈ n.ball b.yr) : o.toJar.beat (site o.toJar n') = n'.1 := by
  have hzero := hk.active.slot.pulse.high
    (lt_trans (by eprice [h.tariff.f]) h.pulse_price : 0 < (finalShow o).program.pulse)
  rw [beat_site, ← he] at hzero
  have hm := (ball_move hz).1.mono (show 0 ≤ _ by eprice [h.tariff.f])
  rw [beat_site]
  exact h.geometry.atlas.dial (by simpa using hm.add hzero)

omit h in
theorem theme (hk : (finalShow o).Speaks d k) (ξ p) :
    o.a.theme k.c k.page ξ p = o.a.note k.c k.r k.x ξ p := by
  simp [Atlas.theme, Atlas.note, Stem.page, Ray.put_apply, hk.visible.eq, ite_dotProduct]

omit h in
theorem no_delay (o : Office b) (j) :
    (finalShow o).program.delay j = false := by
  change decide (_ ∧ Rung.steps b.page + 1 ≤ j.date.val) = _
  exact decide_eq_false fun hh => not_le.mpr j.date.isLt hh.2

theorem hol (hn : n.pocket ∈ band b) (hk : (finalShow o).Speaks (site o.toJar n) k) :
    Hol (fun n' =>
      let d := site o.toJar n'
      conj ((finalShow o).dye d k.word *
        KC.phase (o.a.theme k.c k.page (o.toJar.beat d) (o.toJar.here k.c d))))
      (n.ball b.yr) := by
  intro z hz hm
  have hz₀ := (h.speak_ball hn hk (hm zero_mem_delta)).entry
  have fee := h.admission.aged.cash _ age rfl rfl hz₀ (fun r _ => r.node.date.isLt)
  have g := (h.admission.payable.curtain hz₀).ratio
    (no_delay _ _) fee (h.pose hn hz hm) zero_mem_delta rfl
  exact ZMove.arcConj g

/-- Identify any other living ray bearing this charge. The shell
factor then comes from the exact phase match through the whole window. -/
theorem peel (hn : n.pocket ∈ band b) (hk : (finalShow o).Speaks (site o.toJar n) k)
    (a : C.Label) (ha : C.Lives b.yr (C.ray a) n.1 n.pocket)
    (ax : coin o (site o.toJar n).2.2 k.word = C.ax a) :
    ∃ R, Hol R (n.ball b.yr) ∧ ∀ n' ∈ n.ball b.yr,
      shell C b.ann a n' = R n' * (finalShow o).dye (site o.toJar n') k.word := by
  obtain ⟨a', u, v, hu, hv, he, ha', eye, _, ax', amp⟩ := h.lives hn hk
  obtain ⟨hr, rfl, _⟩ :=
    h.license.clear.lives_unique h.ready.regular (band_bound hn) hu hv ha ha'
  obtain rfl := h.license.clear.closed.unique hr.symm (ax'.trans ax)
  rw [add_zero] at he
  have hw : n.pocket ∈ o.a.window k.c := by simpa only [Atlas.window, eye] using ha.window
  refine ⟨_, h.hol hn hk, fun n' hz => ?_⟩
  have hd := h.ball_band hn hz
  have hs := window_star hw hz
  have hk' := h.speak_ball hn hk hz
  have pay := h.admission.payable.curtain hk'.entry
  dsimp only [shell]
  rw [pay.theme hs (h.flight_star hd), theme hk', h.beat_ball hk he hz,
    map_mul, mul_right_comm, Stem.word, pay.unit, one_mul, KC.conj_phase, KC.wave, mul_neg,
    amp _ _ hs]

/-! ## Assembly -/

theorem palette :
    Palette (finalShow o) (fun d => coin o d.2.2) (gate o) C (band b) where
  outside hn := mt (h.outer hn)
  axis hn hz _ _ := h.stripe (h.ball_band hn hz)
  yaw hn hz := h.yaw (h.ball_band hn hz)
  spectrum hx := h.spectrum (corridor_of_stripe hx)
  weight _ _ ha u := by
    rw [weight ha, waveZ, KC.wave, pairZ_k]
    congr 1
    ring
  move {n n' l} hn hz _ := by
    have hf := fun ha => h.fixed_coin (l := l) (h.row hn) ha (h.also hn hz)
    have hn' := h.ball_band hn hz
    have hz' : n ∈ n'.ball b.yr := by rw [node_ball_eq _ hz]; exact node_center _ _
    exact ⟨⟨fun ha => (h.fixed_coin (h.row hn') ha (h.also hn' hz')).1,
      fun ha => (hf ha).1⟩, fun ha => (hf ha).2⟩
  pose hn := h.pose hn
  valid := h.admission.payable.canvas
  lattice a := h.whole (h.license.clear.ax a)
  witness {n l} hn _ ha he := by
    have hz : l ≠ 0 := by rintro rfl; exact he (h.empty _)
    obtain ⟨k, hk, rfl⟩ := h.read (h.row hn) ha hz
    obtain ⟨a, u, v, hu, hv, _, ls, _, len, ax, _⟩ := h.lives hn hk
    exact ⟨a, ax, len, u, v, hu, hv, ls⟩
  peel {n a l} hn hx _ ls _ ha he := by
    have hz : l ≠ 0 := by rintro rfl; exact hx (he.symm.trans (h.empty _))
    obtain ⟨k, hk, rfl⟩ := h.read (h.row hn) ha hz
    exact h.peel hn hk a ls he

end House

open House

theorem House.board {i z o r C} (t : Tide i z o r) (h : House o C) :
    Board (port i) o r (gate o) C where
  axis := Iff.rfl
  ok _ _ := trivial
  quiet := rfl
  valid := h.gate_valid
  soft d _ := h.soft d
  fixed := by
    refine ⟨o.wide + 1, fun x y e a θ l hx u => h.fixed_weight (corridor_of_stripe hx) ?_ _ _⟩
    simpa [high_prod_iff] using e.high (lt_add_one _)
  clear := by rw [t.y, t.hall]; exact h.license.clear
  palette := by
    have hs : F.stall r = band (port i) := by
      rw [F.stall, t.next, t.dial]; rfl
    rw [hs]; exact h.palette
  coin_zero X _ := h.empty X
  closed _ := h.closed
  negate hx _ := h.negate hx
  spin hx _ := h.spin hx
  ready := h.ready_prism

end

section
open ZoomCalc Engine Engine.Aurora Place Elastic Elastic.Symbol G.Head

variable [Request] [Design] [Forecast] [Touch.Battery]
variable [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable [E.Size] [Socket] [Charter]

theorem assembled [Geo.Camera] [G.Bank] [Calder] : Arena where
  board {_ i z o r} h ht := by
    have ha := h.package.authentic
    obtain ⟨s, _, hc⟩ := h.package.guide.sprite
    obtain ⟨C, hl⟩ := hc.license
    have hs := sound o hc.tariff.f
    have hh : House o C :=
      ⟨hc.toVenue, hc.tariff, hc.ready, hl, ha.lens.geometry, ha.admission hs,
        ha.valid.visible.toCoinage⟩
    exact ⟨_, C, hh.board ht⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Ark.Arena.assembled

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Arena
