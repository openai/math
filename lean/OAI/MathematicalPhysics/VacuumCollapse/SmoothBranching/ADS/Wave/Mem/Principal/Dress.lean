module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Fly

/-!
# Loss accounting in aperture windows

At a Venue from a Meter, working with the cheap currency of the
`thin` budget. Common language for rough estimates of nonlinear,
forward linear and resolvent maps.

* `Dress`: aperture window; `coin` price-size unit for losses.
* `Camp.Dressed`: chamber quantities respect this window.
* `Show`: spot data including steadiness of carrier frequencies.

Reflecting proof (ADS §hcell).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open scoped ZoomCalc.KGrow RealArith
open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory] [Tied]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]

variable [ModeTheory] [LinChangeTheory] [FourierTheory]
variable {T : Troupe}

structure Dress where
  M : Meter
  q : ℝ
  good : M.Good
  width : M.Width q

/-- Does the slot involve satellite frequency? -/
def tag (i : Clr) := decide (i = 0)

def tagH (w : Word) := decide (w 0 ≠ 0)

@[simp] theorem tag_zero : tag 0 = true := by simp [tag]

@[simp] theorem tagH_car (i) : tagH (Stem.car i) = tag i := by
  simp [tagH,tag,Stem.car,Pi.single_apply,eq_comm]

theorem Troupe.Live.tag {i} (hi : T.Live i) : tag i = false := by
  simp [Principal.tag,hi.ne]

namespace Dress
variable (d : Dress)

/-- Maximum bandwidth loss unit (exponent). -/
abbrev u := d.M.m d.q
/-- Our K currency for losses. -/
def coin := tix (2*d.u)

def seed := mon d.M.k

def aperture (i : Bool) := if i then d.M.sat else d.M.r
def span (i : Bool) := if i then max d.q d.M.sat else d.q
def band (i) := d.span i - d.aperture i
def w (i) := d.aperture i - d.M.r
def f (i) := -2 * d.w i

abbrev venue (s : Seat) := s.venue d.M.r d.M.sat d.q

@[simp] theorem pw (s w) : (d.venue s).pw w = d.span (tagH w) := by
  simp [Venue.pw,span,tagH,venue,Seat.venue]

@[simp] theorem ew (s w) : (d.venue s).ew w = d.aperture (tagH w) := by
  simp [Venue.ew,aperture,tagH,venue,Seat.venue]

@[simp] theorem pc (s i) : (d.venue s).pc i = d.span (tag i) := by simp [Venue.pc]
@[simp] theorem ec (s i) : (d.venue s).ec i = d.aperture (tag i) := by simp [Venue.ec]

theorem span_le (i) : d.q ≤ d.span i := by cases i; exact le_rfl; exact le_max_left ..

theorem span_false (i) : d.span false ≤ d.span i := d.span_le i
theorem span_true (i) : d.span i ≤ d.span true := by cases i; exact d.span_le true; exact le_rfl

theorem span_open (h : d.M.sat ≤ d.q) (i) : d.span i = d.q := by cases i; rfl; exact max_eq_left h

theorem U : 0 ≤ d.u ∧ 10^6 * d.u ≤ d.M.H ∧ 1000 * d.M.H ≤ 1 := by
  price [d.M.losses d.q,d.good.ledger]

theorem k_nonneg : 0 ≤ d.M.k := d.good.budget.1

theorem geo (i) :
    0 ≤ d.band i ∧ 0 ≤ d.w i ∧ d.band i + d.w i ≤ 2 * d.u ∧
    d.f i = -2 * d.w i := by
  refine ⟨?_,?_,?_,rfl⟩
  · cases i
    · exact sub_nonneg.mpr d.width.1
    · exact sub_nonneg.mpr (le_max_right ..)
  · cases i
    · exact sub_nonneg.mpr le_rfl
    · exact sub_nonneg.mpr d.good.sat.1
  · rw [band,w,sub_add_sub_cancel,sub_le_iff_le_add']
    exact (d.span_true i).trans (d.good.span d.width)

theorem nonneg (i) : 0 ≤ d.band i := (d.geo i).1

theorem band_le (i) : d.band i ≤ 2 * d.u := by rarith [d.geo i]

theorem bandwidth (i) : Bandwidth (d.band i) :=
  ⟨d.nonneg i,by rarith [d.band_le i,d.U]⟩

theorem fee (i) : tix (d.band i) ≲ₖ[thin] d.coin := by
  unfold coin tix; kgrow [d.band_le i]

theorem cheap : 1 ≲ₖ[thin] d.coin := by unfold coin tix; kgrow [d.U]

theorem small : d.seed ≲ₖ[thin] 1 := by unfold seed; kgrow [d.k_nonneg]

theorem lower (i) : 1 ≲ₖ[thin] mon (d.f i) := by kgrow [d.geo i]

theorem upper (i) : mon (d.f i) ≲ₖ[thin] d.coin^2 := by
  unfold coin tix; kgrow [d.geo i]

theorem beam : Camp.beam d.M ≤ d.q := by
  unfold Camp.beam; split
  · exact d.width.1
  · next e =>
      unfold Reel.mar
      price [d.width,d.good.ord (Bool.eq_false_iff.mpr e)]

@[simp] theorem f_false : d.f false = 0 := by simp [f,w,aperture]

end Dress

variable {d : Dress}

namespace Camp

structure Dressed (d : Dress) (p : Camp T) : Prop extends p.Standard where
  eps_price : ExactPrice d.M.k p.eps
  f_price {i} : T.Play i → ExactPrice (d.f (tag i)) (p.F i)

theorem Accord.dressed {p : Camp T} {s} (a : p.Accord s d.M) :
    p.Dressed d where
  toStandard := a.std
  eps_price := a.eps
  f_price {i} hi := by
    have e := a.sturdy.scales _ ((a.play _).mpr hi)
    change ExactPrice (-2 * (d.venue s).ec i)
      ((s.base.f i 0 0 + s.base.f i 1 0) / 2 / s.ell^2) at e
    rw [a.f hi,a.f hi,←two_mul, mul_div_cancel_left₀ _ two_ne_zero,d.ec] at e
    unfold Dress.f Dress.w
    kgrow [e,a.std.freq hi 0,a.sturdy.ell]

namespace Dressed
variable {p : Camp T} (a : p.Dressed d) {i : Clr}
include a

theorem seed : p.eps ≐ₖ[thin] d.seed := by unfold Dress.seed; kgrow [a.eps_price]

theorem F (hi : T.Play i) : p.F i ≐ₖ[thin] mon (d.f (tag i)) := by kgrow [a.f_price hi]

theorem freq_exact (hi : T.Play i) (ψ) : ExactPrice (d.f (tag i)) (p.f i ψ) := by
  kgrow [a.f_price hi,a.freq hi ψ]

theorem depth_exact {w} (hw : T.String w) : ExactPrice (d.f (tagH w)) (p.depth w) := by
  rw [tagH,depth]
  split
  · next e => simp [e]; kgrow []
  · next e => simpa [e] using a.f_price (hw.play e)

theorem tone_exact {w} (hw : T.String w) (ψ) :
    ExactPrice (d.f (tagH w)) (p.tone w ψ) := by
  kgrow [a.depth_exact hw,a.tone hw ψ]

end Dressed
end Camp

variable {P R : Type} [Reps P R] {s : Spot P} {p : P → Camp T}

/-- The rough regime. -/
def Rough (s : Spot P) := s.b = thin

/-- Frequency channel with room for arc movement. -/
structure Channel (d : Dress) (s : Spot P) (j : Bool) (f : P → K → K) : Prop where
  rough : Rough s
  gem : Gem s (mon (d.f j)) f
  pos (x ψ) : 0 < f x ψ
  exact (x ψ) : ExactPrice (d.f j) (f x ψ)
  slow (ψ b) : ∀ t ∈ delta, High (4*d.u) (s.view f ψ b t - s.view f ψ b 0)

/-- Width channel. -/
structure Lane (d : Dress) (s : Spot P) (j : Bool) (f : P → K → K) : Prop
    extends Belt s (2*d.u) (mon (d.w j)) f where
  rough : Rough s
  exact (x ψ) : ExactPrice (d.w j) (f x ψ)

theorem Gem.thin {A B : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] [Reps A B] {U V} {f : P → K → A}
    (h : Gem s U f) (r : Rough s) (le : U ≲ₖ[thin] V) : Gem s V f :=
  h.mono (by rw [r]; exact le)

theorem Orb.thin {U V q} {f}
    (h : Orb s q U f) (r : Rough s) (le : U ≲ₖ[thin] V) : Orb s q V f :=
  h.mono (by rw [r]; exact le)

theorem Steady.mono {q f} (h : Steady q f) {p} (hp : 0 ≤ p) (le : p ≤ q) : Steady p f :=
  ⟨hp,h.start,fun t ht => (h.high t ht).mono le⟩

namespace Lane
variable {i j : Bool} {f g}
variable (h : Lane d s i f)
include h

theorem belt {p : ℝ} (hp : 0 ≤ p) (le : p ≤ 2*d.u) :
    Belt s p (mon (d.w i)) f where
  toRich := h.toRich
  pos := h.pos
  slow ψ b := (h.slow ψ b).mono (by positivity) (by rarith [le])

theorem gate (g' : Lane d s j g) (he : d.span j ≤ d.span i) :
    Gate s (d.band j) (d.band i) d.coin f g := by
  have r := h.rough
  refine ⟨_,_,h.belt (d.nonneg j) (d.band_le j),g'.belt (d.nonneg j) (d.band_le j),
    ?_,d.nonneg i,?_,fun u => (u r).elim⟩
  · intro x ψ φ
    have e (k) : d.band k + d.w k = d.span k - d.M.r := sub_add_sub_cancel ..
    kgrow [he,h.exact x ψ,g'.exact x φ,e i,e j]
  · rw [r]
    rcases le_total (d.band j) (d.band i) with h|h
    · rw [max_eq_right h]; exact d.fee _
    · rw [max_eq_left h]; exact d.fee _

end Lane

namespace Channel
variable {i : Bool} {f}
variable (h : Channel d s i f)
include h

theorem rich : Rich s (mon (d.f i)) f where
  toGem := h.gem
  nz _ _ := (h.pos ..).ne'
  cover b ψ := by rw [h.rough]; kgrow [h.exact (s.see b 0) ψ]

theorem cheap : Gem s (d.coin^2) f := h.gem.thin h.rough (d.upper i)

theorem inverse : Gem s 1 (fun x ψ => (f x ψ)⁻¹) :=
  h.rich.inv.toGem.thin h.rough (by kgrow [d.lower i])

theorem add {g} (hg : Gem s 1 g) (small : ∀ x ψ, High (4*d.u) (g x ψ)) :
    Channel d s i (fun x ψ => f x ψ + g x ψ) where
  rough := h.rough
  gem := h.gem.add (hg.thin h.rough (d.lower i))
  pos x ψ := by kgrow [small x ψ,h.exact x ψ,d.geo i,h.pos x ψ]
  exact x ψ := by kgrow [small x ψ,h.exact x ψ,d.geo i]
  slow ψ b t ht := by
    unfold Spot.view
    rw [add_sub_add_comm]
    exact (h.slow ψ b t ht).add ((small ..).sub (small ..))

theorem steady (ψ b) : Steady (2*(2*d.u)) (s.view f ψ b) := by
  refine ⟨by rarith [d.U],h.pos _ _,fun t ht => ?_⟩
  have e : ExactPrice (d.f i) (s.view f ψ b 0) := h.exact ..
  rw [div_sub_one e.ne_zero]
  kgrow [h.slow ψ b t ht,e,d.geo i]

variable (a : Shade s p) (l : T.Line)
include a

theorem D : Rich s (mon (d.w i))⁻¹ (fun x ψ => T.scaleF l (f x ψ)) :=
  (a.scaleF l h.rich h.pos (mon_pos _)).mono (by rw [h.rough]; kgrow [d.geo i])

theorem width : Lane d s i (fun x ψ => T.width l (f x ψ)) where
  rough := h.rough
  toRich := (a.width_of l h.rich h.pos (mon_pos _)).mono (by rw [h.rough]; kgrow [d.geo i])
  pos x ψ := div_pos (a.eye.Rpos _) (K.sqrt_pos.mpr (mul_pos (a.eye.Rpos _) (h.pos ..)))
  exact x ψ := by
    unfold Troupe.width Troupe.scaleF
    kgrow [a.eye.R l.1,a.eye.Rpos l.1,h.exact x ψ,h.pos x ψ,d.geo i]
  slow ψ b := by
    have r := Steady.const (h.steady ψ b).nonneg (a.eye.Rpos l.1)
    unfold Troupe.width
    simp only [div_eq_mul_inv]
    exact r.mul (r.mul (h.steady ψ b)).root.inv

theorem dial (j : Clr) {B u} (hu : Orb s (d.band i) B u) (k) :
    Orb s (d.band i) (B * d.coin^6)
      (fun x ψ => T.dial j (T.scaleF l (f x ψ)) ψ k (u x ψ)) :=
  (a.dial j (d.nonneg i) (h.D a l) hu k).thin h.rough (by kgrow [d.fee i,d.geo i])

theorem press (j : Clr) {C B u} (hu : Orb s (d.band i) B u) {g : P → Hart.Pin}
    (hg : ∀ k, Token s C (fun x => g x k)) :
    Orb s (d.band i) (C * (B * d.coin^6))
      (fun x ψ => T.press j (T.scaleF l (f x ψ)) ψ (g x) (u x ψ)) :=
  .sum fun _ _ => (h.dial a l j hu _).smul (hg _)

end Channel

/-- Spot scene in an aperture window. -/
structure Show (d : Dress) (s : Spot P) (p : P → Camp T) : Prop extends Scene s p where
  rough : Rough s
  dressed (x) : (p x).Dressed d
  slow {i} : T.Play i → ∀ ψ b,
    let f := s.view (fun x => (p x).f i) ψ b
    ∀ t ∈ delta, High (4*d.u) (f t - f 0)

/-- Spot motif with the word fixed along each path. -/
structure Piece (s : Spot P) (p : P → Camp T) (w : P → Word) : Prop extends Riff s p w where
  fixed (b) : ∀ t ∈ delta, w (s.see b t) = w (s.see b 0)

theorem Motif.piece {w} (m : Motif p w) (k : Skid P) : Piece k.spot p w :=
  ⟨m.skid k,fun b _ _ => by cases b <;> rfl⟩

theorem piece_const {u : Word} (h : ∀ x, (p x).Cue u) : Piece s p (fun _ => u) :=
  ⟨riff_const h,fun _ _ _ => rfl⟩

theorem Motif.tagH {w} (m : Motif p w) (x y) : tagH (w x) = tagH (w y) := by
  simp [Principal.tagH,m.zero x y]

namespace Show
variable (a : Show d s p) {i : Clr}
include a

theorem freq (hi : T.Play i) : Channel d s (tag i) (fun x => (p x).f i) where
  rough := a.rough
  gem := (a.f_gem hi).thin a.rough ((a.dressed s.eye).F hi).1
  pos x := (a.std x).f_pos hi
  exact x := (a.dressed x).freq_exact hi
  slow := a.slow hi

theorem lane (hi : T.Play i) : Lane d s (tag i) (fun x => (p x).width i) :=
  (a.freq hi).width a.toShade (T.line i)

theorem channel {w} (m : Piece s p w) :
    Channel d s (tagH (w s.eye)) (fun x => (p x).tone (w x)) where
  rough := a.rough
  gem := (a.tone m.toRiff).toGem.thin a.rough (by
    kgrow [(a.dressed s.eye).depth_exact (m.cue s.eye).toString])
  pos x := (a.std x).tone_pos (m.cue x)
  exact x := m.tagH x s.eye ▸ (a.dressed x).tone_exact (m.cue x).toString
  slow ψ b t ht := by
    unfold Spot.view; beta_reduce
    rw [Camp.tone_eq,Camp.tone_eq,←Finset.sum_sub_distrib,m.fixed b t ht]
    refine High.sum fun j hj => ?_
    rw [←mul_sub]
    have z := a.slow ((T.mem_plays j).mp hj) ψ b t ht
    unfold Spot.view at z; beta_reduce at z
    kgrow [z,(m.cue (s.see b 0)).size j]

theorem note {z : P → Vars} (hi : T.Play i) (j)
    (hz : Gem s 1 (fun x => (z x).f i j))
    (small : ∀ x ψ, High (4*d.u) ((z x).f i j ψ)) :
    Channel d s (tag i) (fun x => (p x).note (z x) i j) :=
  (a.freq hi).add hz small

theorem fan {w} (m : Piece s p w) {z : P → Vars}
    (hz : ∀ i, w s.eye i ≠ 0 → ∀ j, Gem s 1 (fun x => (z x).f i j))
    (small : ∀ i, T.Play i → ∀ x j ψ, High (4*d.u) ((z x).f i j ψ)) :
    Channel d s (tagH (w s.eye)) (fun x => (p x).fan (z x) (w x)) := by
  have e x := funext ((p x).fan_eq (z x) (w x))
  simp only [e]
  refine (a.channel m).add (m.blend hz) fun x ψ => High.sum fun i hi => ?_
  have g j := small i ((T.mem_plays i).mp hi) x j ψ
  rw [halfPair_k]
  kgrow [g 0,g 1,(m.cue x).size i]

theorem unit_mass (hi : T.Play i) : Rich s 1 (fun x => (p x).m i) :=
  (a.m hi).mono (by
    rw [a.rough]; unfold Troupe.mat Troupe.scale; split <;> kgrow [])

theorem unit_gap (i) : (p s.eye).gap i ≐ₖ[s.b] d.seed⁻¹ := by
  rw [a.rough]
  unfold Camp.gap Troupe.pit Troupe.scale
  split <;> kgrow [(a.dressed s.eye).seed]

theorem wing (hi : T.Play i) :
    Orb s (d.band (tag i)) 1 (fun x => (p x).u i) :=
  (a.u hi).widen (d.nonneg _)

end Show

theorem Scene.show_skid {k : Skid P} (a : Scene k.spot p)
    (r : k.b = thin) (h : ∀ x, (p x).Dressed d) :
    Show d k.spot p where
  toScene := a
  rough := r
  dressed := h
  slow _ _ b _ _ := by
    have g (x : K) : High (4*d.u) (x-x) := by rw [sub_self]; exact .zero
    cases b <;> exact g _

namespace Camp

theorem Picture.show_screen {p : K → Camp T} {θ}
    (a : Picture p d.M θ) (h : ∀ t ∈ delta, (p t).Dressed d)
    {e} (pay : mon (d.M.H/2) ≲ₖ[thin] e) (he : e ≲ₖ[thin] 1) :
    Show d (screen θ he) (fun x => p (screenTime x)) where
  toScene := a pay he
  rough := rfl
  dressed _ := h _ (screenTime_delta _)
  slow {i} hi ψ b t ht := by
    cases b
    · change High _ ((p 0).f i (ψ+0) - (p 0).f i (ψ+0))
      rw [sub_self]; exact .zero
    have e' : mon (d.M.H/2) ≲ₖ[thin] 1 := pay.trans he
    have z := (((a .rfl e').f_gem hi).streak ψ).diff
    have g (v) (hv : v ∈ delta) :
        High (4*d.u) ((p (screenTime ⟨(true,v)⟩)).f i (ψ+θ v) - (p 0).f i (ψ+0)) := by
      have r := z.bound hv
      rw [Cart.size_k] at r
      change |(p (screenTime ⟨(true,v)⟩)).f i (ψ+θ v) - (p 0).f i (ψ+0)| ≲ₖ[thin]
        mon (d.M.H/2) * (p 0).F i at r
      kgrow [r,(h _ zero_mem_delta).F hi,d.geo (tag i),d.U,d.M.H_pos]
    have r := (g t ht).sub (g 0 zero_mem_delta)
    rw [sub_sub_sub_cancel_right] at r; exact r

end Camp

/-! ## Sup and angular costs -/

open ZoomCalc.Cart

section Scalar
variable {A B : Type} [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] [Reps A B]
  [AddCommGroup B] [Module ℝ B] [RepsCart A B]
variable {r q : ℝ}

theorem price_money {x : A} :
    Price r x ↔ size x ≲ₖ[thin] mon r := price_size.symm.trans price_iff_kbound

theorem move {f : K → A} (l : Lifts f) (h : Speed q f) (x y) :
    size (f y - f x) ≲ₖ[thin] mon q * (y-x) := by
  have e a b (hab : a < b) (i) :
      ∃ z, coord (f b) i - coord (f a) i = coord (difZ f z 1) i * (b-a) := by
    have m z : HasDifZ (fun t => coord (f t) i) z 1 (coord (difZ f z 1) i) := by
      intro p
      obtain ⟨r,g⟩ := h.hasDifZ z p
      refine ⟨r,fun t hp tn => ?_⟩
      simpa only [map_sub,map_smul,Pi.smul_apply,Pi.sub_apply] using
        Cart.price_iff.mp (g t hp tn) i
    obtain ⟨z,_,s⟩ := mean_valueZ hab ((l.coord.apply i).mono (Set.subset_univ _)) (fun z _ => m z)
    exact ⟨z,s⟩
  by_cases z : y = x
  · rw [z,sub_self,size_zero]; exact .zero
  have p : Price q ((y-x)⁻¹ • (f y - f x)) := by
    refine Cart.price_iff.mpr fun i => ?_
    rw [map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    rcases lt_or_gt_of_ne z with hy|hy
    · obtain ⟨t,g⟩ := e y x hy i
      rw [←neg_sub (coord (f x) i),g,←mul_neg, neg_sub,
        mul_comm _ (y-x), inv_mul_cancel_left₀ (sub_ne_zero.mpr z)]
      exact Cart.price_iff.mp (h.price t) i
    obtain ⟨t,g⟩ := e x y hy i
    rw [g,mul_comm _ (y-x), inv_mul_cancel_left₀ (sub_ne_zero.mpr z)]
    exact Cart.price_iff.mp (h.price t) i
  rw [price_money,size_smul] at p
  kgrow [p,sub_ne_zero.mpr z]

theorem speed_iff {f : K → A} (h : Ribbon r f) :
    Speed q f ↔ ∀ x a, size (f (x+a) - f x) ≲ₖ[thin] mon q * a := by
  refine ⟨fun sp x a => by simpa using move h.lifts sp x (x+a),fun g => ?_⟩
  have hd x := (show HolAt f x from ⟨_,h.hol x⟩).hasDifZ 1
  refine ⟨hd,fun x => ?_⟩
  obtain ⟨p,hp⟩ := hd x q
  have b := hp (mon p) (Price.mon _) (mon_pos _).ne'
  rw [smul_eq_mul,mul_one] at b
  have c : Price q ((mon p)⁻¹ • (f (x+mon p) - f x)) := by
    rw [price_money,size_smul]
    kgrow [g x (mon p)]
  simpa using c.sub b

variable {M : K}

theorem rough_streak (r : Rough s) {z : Bool → K → A} :
    Streak s M z ↔
      (∀ i, Arc (z i)) ∧
      (∀ i, ∀ t ∈ delta, size (z i t) ≲ₖ[thin] M) ∧
      ∀ t ∈ delta, size (z true t - z false t) ≲ₖ[thin] s.cost * M := by
  constructor
  · intro h
    rw [←show s.b = thin from r]
    exact ⟨fun _ => (h.fog _).arc,fun _ _ => (h.fog _).bound,fun _ => h.diff.bound⟩
  · rintro ⟨ar,b,d⟩
    exact ⟨fun i => by rw [r]; exact .of_thin (ar i) (b i),
      by rw [r]; exact .of_thin ((ar _).sub (ar _)) d⟩

theorem ice_gem {X : Type} {s : Spot (Ice X)} {f : Ice X → K → A}
    (l : ∀ x, Lifts (f x)) (hp : ∀ x, PeriodicAngle (f x))
    (z : ∀ ψ, Streak s M (s.view f ψ)) : Gem s M f :=
  ⟨hp,over_ice l,z⟩

end Scalar

/-- To show regularity by traveling through frozen angle arcs. -/
def Listen {A : Type} [Arcs A] (r : ℝ) (f : K → A) :=
  ∀ (θ : K → K), Arc θ → (∀ t ∈ delta, High r (θ t)) → ∀ ψ,
    Arc fun t => f (ψ+θ t)

theorem listen_iff {A : Type} [Arcs A] {f : K → A} {r} :
    Listen r f ↔ ∀ ψ, Hol f (disc r ψ) := by
  constructor
  · intro h ψ θ ar hi
    have z := h _ (ar.sub (.const ψ)) hi ψ
    simpa using z
  · intro h θ ar hi ψ
    apply h ψ ((Arc.const ψ).add ar)
    intro t ht; change High _ (_ + _ - _); rw [add_sub_cancel_left]; exact hi t ht

theorem listen_weave {q r} {w : K → Orbital} :
    Web r q q w ↔ Laced q w ∧ Listen r w :=
  ⟨fun h => ⟨lace h,listen_iff.mpr (web_hol h)⟩,
    fun h => web_intro h.1 (listen_iff.mp h.2)⟩

theorem web_ribbon {q r} {w : K → Orbital} (h : Web r q q w) (y) :
    Ribbon r (fun ψ => w ψ y) where
  periodic ψ _ hk := congrFun (h.periodic ψ hk) y
  lifts := (LiftsOn.id.pair (.const y)).post h.lifts
  hol ψ _ a m := (web_hol h ψ a m).apply _

theorem Orb.lace {q M f} (h : Orb s q M f) (x) : Laced q (f x) where
  periodic := h.per _
  band := h.band x
  lifts := (h.left x).lifts.mono fun _ _ => ⟨trivial,trivial⟩

theorem ice_clear {X : Type} {q} {f : Ice X → K → Orbital}
    (c : ∀ x, Laced q (f x)) :
    Clear q (Function.uncurry f) where
  band _ _ := (c _).band _
  lifts := ((LiftsOn.id.fst.fst).pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)).post
    (over_ice (fun x => (c x).lifts))

theorem sob_sup_money {v : Orbital} {M q}
    (b : Band q v) (hq : 0 ≤ q) (h : ∀ y, size (v y) ≲ₖ[thin] M) (j : ℕ) :
    sob j v ≲ₖ[thin] M * tix q ^ (j+1) := by
  by_cases z : M = 0
  · have e : v = 0 := by
      funext y; change _ = (0 : KC)
      rw [←size_eq_zero]
      kgrow [h y,z]
    rw [e,sob_null]; exact .zero
  obtain ⟨p,e⟩ := exists_exact z
  have a : Price p v := fun y => price_money.mpr (by kgrow [h y,e])
  rw [pow_succ',←mul_assoc]
  have u := norm_price b a
  exact (sob_fee b hq j).trans (.mul (by kgrow [u,e,tix_price q]) .rfl)

theorem rough_orb {q M} {f : P → K → Orbital} (r : Rough s) (hq : 0 ≤ q)
    (c : Clear q (Function.uncurry f)) (hp : ∀ x, PeriodicAngle (f x))
    (h : ∀ ψ y, Streak s M (fun i t => s.view f ψ i t y)) :
    Orb s q (M * tix q ^ 6) f where
  per := hp
  clear := c
  curl ψ := by
    have z (y) := (rough_streak r).mp (h ψ y)
    have b i t : Band q (s.view f ψ i t) := c.band (_,_) trivial
    have g i : Arc (s.view f ψ i) := fun y => (z y).1 i
    refine ⟨fun i => .of_thin r (fun _ _ => b ..) (g i)
      (fun t ht => sob_sup_money (b i t) hq (fun y => (z y).2.1 i t ht) 5),
      .of_thin r (fun _ _ => (b ..).sub (b ..)) (fun y => ((g _).apply y).sub ((g _).apply y)) ?_⟩
    intro t ht
    refine (KBound.of_le (sob_nonneg ..) (sob_mono ((b ..).sub (b ..)).softZ
      (by decide : 3 ≤ 5))).trans ?_
    rw [←mul_assoc]
    exact sob_sup_money ((b ..).sub (b ..)) hq (fun y => (z y).2.2 t ht) 5

theorem Dress.rough_orb (d : Dress) {j M} {f : P → K → Orbital} (r : Rough s)
    (c : Clear (d.band j) (Function.uncurry f)) (hp : ∀ x, PeriodicAngle (f x))
    (h : ∀ ψ y, Streak s M (fun i t => s.view f ψ i t y)) :
    Orb s (d.band j) (M*d.coin^6) f :=
  (Principal.rough_orb r (d.nonneg j) c hp h).thin r (by kgrow [d.fee j])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
