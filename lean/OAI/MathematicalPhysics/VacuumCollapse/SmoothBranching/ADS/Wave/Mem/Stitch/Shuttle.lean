module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Motif

/-!
# Slide continuation

ADS hmem. The main longitudinal calculation. We continue paired
patch values analytically in frequency changes on a much larger
disc than allowed by individually varying the packets.
Instead of iterating phase integrations by parts, we Fourier-invert
in a slide auxiliary parameter, getting the cancellation exactly.

* `Stream`: a locally small frequency change on a wing.
* `Wisp`: germ regime (extremely small everywhere).
* `boost` on a tile: change on packet amplitude to represent the
  change of stamp.
* `zip_first` (`zip_second`): the zipper identity. Given a wing
  with the boost on both legs, transfer the boost from ket to bra
  in the coarse/fine valuation, at the expense of an integral over
  a frequency slide and Fourier parameter. The resulting net multiplier
  (`tug`) involves a *difference* of phase at two very close arguments;
  it stays analytic in a large regime.
* `paddle`: the continued formula, using a double application of
  the identity.
* `paddle_error`: its price against the motif formula, on full streams.
  Here we use the edge match (`rig_error`); getting the right leading
  expression involves reproducing in the slide integral at each pair
  of local longitudes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Edge

abbrev jawW (m : ℝ) := tick m 61
abbrev pW (m : ℝ) := tick m 62
abbrev flowW (m : ℝ) := tick m 63

abbrev Dir := K → K

structure Current (r m : ℝ) (h : Dir) : Prop where
  ribbon : Ribbon (r+m) h
  zero : integralZ circleZ h = 0

structure Stream (r m : ℝ) (ℓ α : K) (h : Dir) : Prop extends Current r m h where
  near (t : K) : Price (-reachW m) t → Price (flowW m) (h (α+ℓ*t))

abbrev germW (r m : ℝ) := r + tick m 78

structure Wisp (r m : ℝ) (h : Dir) : Prop extends Current r m h where
  price : Price (germW r m) h

variable {α : K} {h : Dir}

theorem Current.wind (a : Current r m h) (ℓ : K) : Wind ℓ h := by
  rw [Wind,a.zero,zero_div]
  exact IntK.zero

theorem Spool.stream (l : Spool r m ℓ) (b : Wisp r m h) (α : K) :
    Stream r m ℓ α h :=
  ⟨b.toCurrent,fun _ _ => (b.price _).mono (by price [l.active,l.room])⟩

/-! ## Boost phases -/

def boost (ℓ α : K) (h : Dir) (t : K) :=
  stamp ℓ h (α+ℓ*t) * conj (stamp ℓ h α)

/-- Net dye, represented on the conjugate bra. -/
def tug (ℓ α : K) (h : Dir) (p t : K) :=
  boost ℓ α h (t+ℓ*p) * conj (boost ℓ α h t)

def rate (ℓ α : K) (h : Dir) (p t : K) :=
  (primitive h (α+ℓ*(t+ℓ*p)) - primitive h (α+ℓ*t)) / ℓ^2

theorem tug_phase (ℓ α : K) (h : Dir) (p t : K) :
    tug ℓ α h p t = KC.phase (rate ℓ α h p t) := by
  simp only [tug,boost,stamp,KC.conj_phase,← KC.phase_add,rate]
  congr 1
  ring

theorem tug_bound (ℓ α : K) (h : Dir) (p t : K) :
    Price 0 (tug ℓ α h p t) := by rw [tug_phase]; zprice []

theorem boost_price (ℓ α : K) (h : Dir) : Price 0 (boost ℓ α h) := by
  intro t; rw [boost,stamp,stamp]; zprice []

theorem Current.boost_lifts [RibbonTheory] (a : Current r m h) (ℓ α : K) :
    Lifts (boost ℓ α h) :=
  (((LiftsOn.const _).add ((LiftsOn.const _).mul .id)).post
    (lifts_stamp a.ribbon.lifts ℓ)).mul (.const _)

theorem Current.tug_lifts [RibbonTheory] (a : Current r m h) (ℓ α : K) :
    Lifts (Function.uncurry (tug ℓ α h)) :=
  have k := a.boost_lifts ℓ α
  ((LiftsOn.id.snd.add ((LiftsOn.const _).mul (.fst .id))).post k).mul
    (LiftsOn.id.snd.post k).conj

theorem Current.primitive_eq (a : Current r m h) (ψ : K) :
    primitive h ψ = saw h ψ := by simp [primitive,a.zero]

namespace Spool
variable (l : Spool r m ℓ)
include l

variable [Rack] [RibbonTheory]

section
variable (b : Stream r m ℓ α h) {p t : K} (hp : Price (-pW m) p) (ht : Price (-reachW m) t)
include b hp ht

theorem rate_error :
    Price r (rate ℓ α h p t - h (α+ℓ*t)*p) := by
  let x := α+ℓ*t
  let y := α+ℓ*(t+ℓ*p)
  have near (z : K) (hz : z ∈ disc (r+m) x) : Price (flowW m) (h z) := by
    have w : Price (-reachW m) (t+(z-x)/ℓ) := by
      zprice [ht,mem_disc.mp hz,l.price,l.active]
    have a := b.near _ w
    rwa [mul_add,mul_div_cancel₀ _ l.pos.ne',← add_assoc,add_sub_cancel] at a
  have e : y-x = p*ℓ^2 := by unfold x y; ring
  have a : Price (2*r-pW m) (y-x) := by rw [e]; zprice [hp,l.price]
  have g : Price ((2*r-pW m)+(flowW m+(2*r-pW m)-(r+m)))
      (∫ᶻ z in x..y, h z - h x) := by
    refine price_integralZ_finite (by rwa [boxZ_mass_k])
      ((b.ribbon.lifts.sub (.const _)).restrict _) ?_
    intro z hz
    rw [boxZ_set_k] at hz
    have d := a.of_abs_le (Set.abs_sub_left_of_mem_uIcc hz)
    exact (b.ribbon.hol x).price_sub_disc near
      (d.high (by price [l.active,l.room])) mem_disc_self d
  rw [integralZ_sub,integralZ_const,boxZ_mass_k,e,smul_eq_mul,mul_comm (_ * _),← mul_assoc,
    ← b.ribbon.primitive_sub] at g
  change Price r ((primitive h y - primitive h x) / ℓ^2 - h x*p)
  rw [div_sub' (pow_ne_zero _ l.pos.ne'),mul_comm (ℓ^2)]
  zprice [g,l.price,l.active]

theorem rate_price : Price 0 (rate ℓ α h p t) := by
  zprice [l.rate_error b hp ht,hp,b.near t ht,l.active,l.room]

theorem tug_error : Price r (tug ℓ α h p t - mode p (h (α+ℓ*t))) := by
  rw [tug_phase]
  exact (l.rate_error b hp ht).phase_sub

end

/-- Arc variation in both the frequency change and the
local longitude. -/
private theorem tug_path {p : K} (hp : Price (-pW m) p)
    {u : K → Dir} (a : Arc u) (b : ∀ i ∈ delta, Stream r m ℓ α (u i))
    {t : K → K} (c : Arc t)
    (d : ∀ i ∈ delta, Price (-reachW m) (t i))
    (f : ∀ i ∈ delta, High m (t i-t 0)) :
    Arc (fun i => tug ℓ α (u i) p (t i)) := by
  simp only [tug_phase]
  have g i (hi : i ∈ delta) := l.rate_price (b i hi) hp (d i hi)
  refine Arc.phase ?_ (fun _ hi => (g _ hi).sub (g _ zero_mem_delta))
  have rib i (hi : i ∈ delta) : Ribbon (r+m) (primitive (u i)) := by
    rw [funext (b i hi).toCurrent.primitive_eq]
    exact (b i hi).ribbon.saw_ribbon
  have path := arc_primitive (fun i hi => (b i hi).ribbon) a
  simp only [rate,div_eq_mul_inv]
  refine ((arc_eval_ribbon rib path (.add (.const _) (.mul (.const _)
    (c.add (.const _)))) ?_).sub
    (arc_eval_ribbon rib path (.add (.const _) (.mul (.const _) c)) ?_)).mul (.const _)
  · intro i hi
    rw [add_sub_add_left_eq_sub, ← mul_sub, add_sub_add_right_eq_sub]
    zprice [f i hi,l.price]
  · intro i hi
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    zprice [f i hi,l.price]

theorem tug_arc {p : K} (hp : Price (-pW m) p)
    {u : K → Dir} (a : Arc u) (b : ∀ i ∈ delta, Stream r m ℓ α (u i))
    {t : K} (ht : Price (-reachW m) t) :
    Arc (fun i => tug ℓ α (u i) p t) :=
  l.tug_path hp a b (.const _) (fun _ _ => ht) (fun _ _ => by zprice [])

theorem tug_hue (b : Stream r m ℓ α h) {p : K} (hp : Price (-pW m) p) :
    Hue m (tug ℓ α h p) where
  lifts := (LiftsOn.pair (.const p) .id).post (b.toCurrent.tug_lifts ℓ α)
  price := tug_bound ℓ α h p
  hol t ht _ a d := by
    refine l.tug_path hp (.const _) (fun _ _ => b) a (fun i hi => ?_) (fun i hi => ?_)
    · zprice [mem_disc.mp (d hi),ht,l.active]
    · rw [← sub_sub_sub_cancel_right _ _ t]
      zprice [mem_disc.mp (d hi),mem_disc.mp (d zero_mem_delta),l.active]

end Spool

/-! ## The tiny regime -/

abbrev cork (m : ℝ) := -(tick m 24)

def plug (m : ℝ) (ℓ α : K) (h : Dir) (t : K) :=
  cap (cork m) t * boost ℓ α h t

namespace Spool
variable (l : Spool r m ℓ)
include l

theorem plug_eq [ElemTheory] {t : K} (ht : Price (-reachW m) t) :
    plug m ℓ α h t = boost ℓ α h t := by
  rw [plug,cap_one (ht.high (show cork m < _ by price [l.active])),one_mul]

variable [RibbonTheory] (b : Wisp r m h)
include b

theorem boost_ink {p : ℝ} (hp : m ≤ p) (α : K) :
    Ink p (boost ℓ α h) := by
  have w := b.ribbon.stamp_ribbon (b.toCurrent.wind ℓ)
    (fun ψ => by zprice [b.price ψ,l.price,l.active])
  refine ⟨b.toCurrent.boost_lifts _ _,?_⟩
  intro t f a d
  refine ((w.hol (α+ℓ*t)) ((Arc.const _).add ((Arc.const _).mul a)) ?_).mul (.const _)
  intro i hi
  rw [mem_disc,add_sub_add_left_eq_sub,← mul_sub]
  zprice [mem_disc.mp (d hi),l.price,hp]

theorem boost_hue (α : K) : Hue m (boost ℓ α h) :=
  .of_ink (l.boost_ink b (by price [l.active]) α) (boost_price ℓ α h)

theorem plug_band [ElemTheory] (α : K) :
    PhaseBand (-cork m) m (plug m ℓ α h) :=
  have g := l.boost_ink b le_rfl α
  have v := (cap_band (cork m)).mono le_rfl (show cork m ≤ m by price [l.active])
  ⟨v.lifts.mul g.lifts,fun _ ne => v.support _ (left_ne_zero_of_mul ne),
    fun _ => (v.hol _).mul (g.hol _)⟩

end Spool

/-! ## Zipper mechanics -/

variable {k : Lane} {d e : Dyad}

def Lane.raw (k : Lane) (r m : ℝ) (ℓ : K) (d e : Dyad) :=
  k.form r m (d.ket ℓ) (e.ket ℓ) (d.bra ℓ) (e.bra ℓ)

def pushBra (v : Taper) (d : Dyad) : Dyad := { d with v := dye v d.v }

def run (ℓ α : K) (h : Dir) (d : Dyad) : Dyad :=
  { pushBra (boost ℓ α h) d with u := dye (boost ℓ α h) d.u }

def reel (ℓ α : K) (h : Dir) (d : Dyad) (b : Minibox) :=
  clad d b.2 (tug ℓ α h b.1)

def slipPost (d : Dyad) (s : K) : Dyad := { d with p := slide d.p s }

theorem press_smul (n : ℝ) (s : K) (f : Minibox → KC) :
    press n (fun b => s • f b) = s • press n f := by
  simp only [KC.smul_def,press_mul]

theorem Gutters.symm {L M : Line} (h : Gutters m L M) : Gutters m M L := by
  have e : span M L = span L M := by
    unfold span Bowl.span
    congr 1
    ring
  rcases h with h|h
  · exact .inl ⟨h.1.symm,by rw [h.2,neg_neg]⟩
  · exact .inr (by rw [e]; exact h)

theorem Zone.symm {L M : Line} {a b : K} (h : Zone k m L M a b) :
    Zone k m M L b a :=
  ⟨h.frame.symm,h.gutters.symm,fun e => ⟨(h.guard e).1.symm,(h.guard e).2.symm⟩⟩

theorem Parcel.swap (a : Parcel k m ⟨d,e⟩) : Parcel k m ⟨e,d⟩ :=
  ⟨a.right,a.left,a.zone.symm⟩

theorem Selvedge.push (a : Selvedge m d) {v : Taper} (b : Hue m v) (hm : 0 ≤ m) :
    Selvedge m (pushBra v d) :=
  ⟨a.mild,a.left,a.right.painted b hm⟩

theorem move_const (p : Post) (m : ℝ) : Post.Move (fun _ => p) m := by
  constructor
  · exact .const p
  all_goals intro _ _; simp only [sub_self]; exact High.zero

namespace Spool
variable (l : Spool r m ℓ)
include l

private theorem slide_motion {p : Post} (a : p.Mild (smallW m)) {s : K → K}
    (hs : Arc s) (d : ∀ i ∈ delta, High (gear m) (s i)) :
    Post.Move (fun i => slide p (s i)) (toll m) := by
  have q := move_const p (toll m)
  refine ⟨?_,q.frm,q.time,q.radius,q.angle,?_⟩
  · refine ⟨q.arc.1,q.arc.2.1,?_⟩
    simp only [slide,div_eq_mul_inv]
    exact (Arc.const _).add (hs.mul (.const _))
  · intro i hi
    simp only [slide, add_sub_add_left_eq_sub]
    zprice [d i hi,d _ zero_mem_delta,a.valid.radius,l.active]

theorem jaw_point {b : Minibox} (hb : b ∈ (jaw (jawW m)).set) :
    Price (-pW m) b.1 ∧ High (gear m) b.2 :=
  ⟨(jaw_price hb).1.mono (by price [l.active]),
    (jaw_price hb).2.high (by price [l.active])⟩

variable [Rack]

theorem raw_swap (a : Parcel k m ⟨d,e⟩) :
    k.raw r m ℓ d e = k.raw r m ℓ e d :=
  (k.core r m).swap (l.ket_nice a.chart.left) (l.ket_nice a.chart.right)
    (l.bra_nice a.chart.left) (l.bra_nice a.chart.right)

omit [Rack] in
theorem mass_ne (k : Lane) : k.mass ℓ ≠ 0 := by
  cases k
  · exact pow_ne_zero _ l.fan_price.ne_zero
  · exact l.fan_price.ne_zero

variable [EdgeTheory]

private theorem hol_slide (a : Parcel k m ⟨d,e⟩) :
    Hol (fun s => k.raw r m ℓ (slipPost d s) e) (tin (jawW m)).set := by
  intro s arc hs
  have tiny i (hi : i ∈ delta) : High (gear m) (s i) :=
    (tin_price (hs hi)).high (by price [l.active])
  let c := fun i => (⟨slipPost d (s i),e⟩ : Chord)
  have b i (hi : i ∈ delta) : Parcel k m (c i) :=
    ⟨⟨slide_mild a.left.mild (by price [l.active])
        ((tiny i hi).mono (by price [l.active])),a.left.left,a.left.right⟩,a.right,a.zone⟩
  have motion : Chord.Motion c (toll m) :=
    ⟨⟨l.slide_motion a.left.mild arc tiny, fun _ _ => rfl, fun _ _ => rfl,
       .const d.u,.const d.v⟩,
     ⟨move_const e.p _,fun _ _ => rfl, fun _ _ => rfl,.const e.u,.const e.v⟩⟩
  have v := l.value_arc (fun i hi => (b i hi).chart) motion (fun _ _ => rfl) (fun _ _ => rfl)
  exact ((Arc.const (k.mass ℓ)⁻¹).smul v).congr
    fun _ _ => inv_smul_smul₀ (l.mass_ne k) _

end Spool

namespace Spool
variable [Rack] (l : Spool r m ℓ)
include l

section
variable {u : Tile} (a : Peaked m u)
include a

theorem plug_dye :
    dye (plug m ℓ α h) u = dye (boost ℓ α h) u := by
  funext y
  by_cases eu : u y = 0
  · rw [dye,dye,eu,mul_zero,mul_zero]
  · rw [dye,dye,l.plug_eq (tin_price (a _ eu))]

theorem hook_dye {p : K} (hp : Price (-pW m) p) :
    dye (fun x => conj (plug m ℓ α h (x+ℓ*p))) (dye (boost ℓ α h) u) =
      backDye (tug ℓ α h p) u := by
  funext y
  simp only [backDye,dye]
  by_cases eu : u y = 0
  · rw [eu,mul_zero,mul_zero,mul_zero]
  · have b := tin_price (a y eu)
    rw [l.plug_eq (by zprice [b,l.price,hp,l.room,l.active]),tug,map_mul,
        starRingEnd_self_apply,mul_assoc]

end

variable [RibbonTheory]

omit [Rack] in
theorem run_ok (a : Selvedge m d) (w : Wisp r m h) (α : K) :
    Selvedge m (run ℓ α h d) :=
  ⟨a.mild,a.left.painted (l.boost_hue w α) l.active.le,
    a.right.painted (l.boost_hue w α) l.active.le⟩

theorem reel_ok (a : Selvedge m d) (w : Stream r m ℓ α h)
    {b : Minibox} (hb : b ∈ (jaw (jawW m)).set) :
    Selvedge m (reel ℓ α h d b) :=
  a.dress (l.tug_hue w (l.jaw_point hb).1) l.active.le (l.jaw_point hb).2

variable [EdgeTheory]

/-- Zip the first wing: representing a phase change. -/
theorem zip_first (a : Parcel k m ⟨d,e⟩) (w : Wisp r m h) (α : K) :
    k.raw r m ℓ (run ℓ α h d) e =
      press (jawW m) (fun b => k.raw r m ℓ (reel ℓ α h d b) e) := by
  have p := a.left.push (l.boost_hue w α) l.active.le
  have hp : d.p.Mild (bigW m) := a.left.mild.mono (by price [l.active])
  change k.form r m (d.p.vector ℓ d.i (dye (boost ℓ α h) d.u)) (e.ket ℓ)
    (d.p.vector ℓ d.j (dye (boost ℓ α h) d.v)) (e.bra ℓ) = _
  rw [← l.plug_dye a.left.left.peak]
  refine (l.big_stage.zip_ket (v := dye (boost ℓ α h) d.v) (k.core ..)
    (l.ket_nice a.chart.right) (l.bra_nice a.chart.right) hp
    a.left.left.band p.right.band (l.plug_band w α)
    (by price [l.active]) (n := jawW m) (by price [l.active])
    (by price [l.active,l.room]) ?_).trans ?_
  · intro ξ hx
    have hu : Hue m (mode (-ξ)) :=
      .of_ink (mode_ink hx.neg) fun t => by unfold mode; zprice []
    exact l.hol_slide (e := e) (k := k)
      (d := pushBra (mode (-ξ)) (pushBra (boost ℓ α h) d)) ⟨p.push hu l.active.le,a.right,a.zone⟩
  · refine press_congr fun b hb => ?_
    rw [l.hook_dye a.left.right.peak (l.jaw_point hb).1]
    rfl

theorem zip_second (a : Parcel k m ⟨d,e⟩) (w : Wisp r m h) (α : K) :
    k.raw r m ℓ d (run ℓ α h e) =
      press (jawW m) (fun b => k.raw r m ℓ d (reel ℓ α h e b)) := by
  rw [l.raw_swap (d := d) (e := run ℓ α h e) ⟨a.left,l.run_ok a.right w α,a.zone⟩,l.zip_first a.swap w α]
  exact press_congr fun _ hb =>
    l.raw_swap ⟨l.reel_ok a.right (l.stream w α) hb,a.left,a.swap.zone⟩

end Spool

/-! ## Nested slide integrals -/

abbrev JawPair := Minibox × Minibox
abbrev mouth (m : ℝ) := (jaw (jawW m)).set ×ˢ (jaw (jawW m)).set
def voice (b : JawPair) : Spin := (b.1.1,b.2.1)
def slideBy (b : JawPair) : Spin := (b.1.2,b.2.2)
def music (p q : Spin) := mode p.1 q.1 * mode p.2 q.2

def nest (m : ℝ) (f : JawPair → KC) :=
  press (jawW m) (fun b => press (jawW m) (fun c => f (b,c)))

theorem nest_smul (m : ℝ) (s : K) (f : JawPair → KC) :
    nest m (fun b => s • f b) = s • nest m f := by
  simp only [nest,press_smul]

theorem nest_sub (m : ℝ) (f g : JawPair → KC) :
    nest m (fun b => f b - g b) = nest m f - nest m g := by
  simp only [nest,press_sub]

theorem lifts_voice : Lifts voice := .pair (.fst (.fst .id)) (.fst (.snd .id))
theorem lifts_slideBy : Lifts slideBy := .pair (.snd (.fst .id)) (.snd (.snd .id))

theorem lifts_music {I R : Type} [Reps I R] {U : Set I} {p q : I → Spin}
    (a : LiftsOn p U) (d : LiftsOn q U) :
    LiftsOn (fun i => music (p i) (q i)) U :=
  (d.fst.mul a.fst).phase.mul (d.snd.mul a.snd).phase

section
variable [Rack]

theorem nest_arc {f : K → JawPair → KC} (h : ∀ i ∈ delta, LiftsOn (f i) (mouth m))
    (a : ∀ b ∈ mouth m, Arc (fun i => f i b)) :
    Arc (fun i => nest m (f i)) :=
  press_arc (fun _ hi => press_lifts (h _ hi)) (fun _ hb =>
    press_arc (fun _ hi => (h _ hi).comp (.pair (.const _) .id) (fun _ hc => ⟨hb,hc⟩))
      (fun _ hc => a _ ⟨hb,hc⟩))

theorem nest_price {q : ℝ} {f : JawPair → KC} (h : LiftsOn f (mouth m))
    (a : ∀ b ∈ mouth m, Price q (f b)) :
    Price (q - 4 * jawW m) (nest m f) :=
  (press_price (press_lifts (f := fun b c => f (b,c)) h) (fun _ hb =>
    press_price (h.comp (.pair (.const _) .id) (fun _ hc => ⟨hb,hc⟩))
      (fun _ hc => a _ ⟨hb,hc⟩))).mono (by price [])

theorem nest_integral {I R : Type} [Reps I R] {μ : MeasureZ I} [μ.Finite]
    {f : JawPair → I → KC} (h : LiftsOn (Function.uncurry f) (mouth m ×ˢ μ.set)) :
    nest m (fun b => ∫ᶻ i, f b i ∂μ) =
      ∫ᶻ i, nest m (fun b => f b i) ∂μ := by
  calc
    _ = press (jawW m) (fun b => ∫ᶻ i, press (jawW m) (fun c => f (b,c) i) ∂μ) :=
      press_congr fun _ hb => press_integral
        (h.comp (.pair (.pair (.const _) (.fst .id)) (.snd .id))
          (fun _ hi => ⟨⟨hb,hi.1⟩,hi.2⟩))
    _ = _ := press_integral (press_lifts
        (h.comp (.pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id)))
          (fun _ hi => ⟨⟨hi.1.1,hi.2⟩,hi.1.2⟩)))

end

def basin (m : ℝ) : Set Spin := {s | High (gear m) s}

namespace Spool
variable (l : Spool r m ℓ)
include l

theorem slideBy_price {b : JawPair} (hb : b ∈ mouth m) :
    High (gear m) (slideBy b) :=
  (l.jaw_point hb.1).2.pair (l.jaw_point hb.2).2

theorem nest_reproduce [Rack] {f : Spin → KC} (h : LiftsOn f (basin m))
    (a : Hol f (basin m)) {s : Spin} (hs : Price (flowW m) s) :
    nest m (fun b => music (voice b) s * f (slideBy b)) = f s := by
  have pos : 0 < jawW m := by price [l.active]
  have tiny (x : K) (hx : x ∈ (tin (jawW m)).set) :=
    (tin_price hx).high (show gear m < jawW m by price [l.active])
  have inc := hs.high (show 2 * jawW m < flowW m by price [l.active])
  have t : High (gear m) s.2 := inc.snd.mono (by price [l.active])
  have left : Set.MapsTo (fun x => (x,s.2)) (tin (jawW m)).set (basin m) :=
    fun _ hx => (tiny _ hx).pair t
  calc
    _ = press (jawW m) (fun b => mode b.1 s.1 * f (b.2,s.2)) := by
      refine press_congr fun b hb => ?_
      have right : Set.MapsTo (fun x => (b.2,x)) (tin (jawW m)).set (basin m) :=
        fun _ hx => (l.jaw_point hb).2.pair (tiny _ hx)
      simp only [music,voice,slideBy,mul_assoc]
      rw [press_mul,press_reproduce pos (h.comp (.pair (.const _) .id) right)
        (a.comp (.pair (.const _) .id) right) inc.snd]
    _ = _ := press_reproduce pos (h.comp (.pair .id (.const _)) left)
      (a.comp (.pair .id (.const _)) left) inc.fst

end Spool

/-! ## Continuity on the slide boxes -/

namespace Spool
variable [Rack] [RibbonTheory] (l : Spool r m ℓ) (a : Selvedge m d)
include l a

theorem reel_gang (w : Stream r m ℓ α h) :
    Gang (fun b => (reel ℓ α h d b).ket ℓ) (jaw (jawW m)).set ∧
    Gang (fun b => (reel ℓ α h d b).bra ℓ) (jaw (jawW m)).set :=
  have small : smallW m ≤ bigW m := by price [l.active]
  have post b hb := (l.reel_ok a w (b := b) hb).mild.mono small
  ⟨l.big_stage.gang (slide_lifts (.snd .id) _) post
    (LiftsOn.id.snd.post a.left.band.lifts) (fun _ _ => a.left.band),
   l.big_stage.gang (slide_lifts (.snd .id) _) post
    ((((LiftsOn.id.fst.fst.pair (.fst (.snd .id))).post
       (w.toCurrent.tug_lifts ℓ α)).conj).mul (LiftsOn.id.snd.post a.right.band.lifts))
    (fun _ hb => (l.reel_ok a w hb).right.band)⟩

theorem reel_motion {u : K → Dir} (path : Arc u)
    (w : ∀ i ∈ delta, Stream r m ℓ α (u i))
    {b : Minibox} (hb : b ∈ (jaw (jawW m)).set) :
    Dyad.Motion (fun i => reel ℓ α (u i) d b) (toll m) :=
  ⟨move_const (slide d.p b.2) _, fun _ _ => Eq.refl d.i, fun _ _ => Eq.refl d.j, .const d.u,
   fun y => by
     change Arc (fun i => conj (tug ℓ α (u i) b.1 y.1) * d.v y)
     by_cases e : d.v y = 0
     · simp only [e,mul_zero]
       exact .const 0
     · exact (arc_conj (l.tug_arc (l.jaw_point hb).1 path w
         (tin_price (a.right.peak _ e)))).mul (.const _)⟩

end Spool

/-! ## Continuation -/

private theorem rig_angle (c : Chord) (s : Spin) (v w : Dyes) :
    (rig c s v).θ = (rig c s w).θ := rfl

private theorem rig_gap (c : Chord) (s : Spin) (v w : Dyes) :
    (rig c s v).sep = (rig c s w).sep := by
  unfold Chord.sep
  exact congr (congr (congrArg Bowl.sep
    (show (rig c s v).x.bowl = (rig c s w).x.bowl from rfl))
    (show (rig c s v).y.bowl = (rig c s w).y.bowl from rfl)) (rig_angle ..)

def Streams (r m : ℝ) (ℓ : K) (β : Spin) (H : Fold.Freqs) : Prop :=
  Stream r m ℓ β.1 H.1 ∧ Stream r m ℓ β.2 H.2

def Wisps (r m : ℝ) (H : Fold.Freqs) : Prop :=
  Wisp r m H.1 ∧ Wisp r m H.2

def waveDye (ℓ : K) (β : Spin) (H : Fold.Freqs) (b : JawPair) : Dyes :=
  (tug ℓ β.1 H.1 b.1.1, tug ℓ β.2 H.2 b.2.1)

namespace Lane
variable (k : Lane)

def oar (r m : ℝ) (ℓ : K) (x : Fold) (z : Spin) (H : Fold.Freqs) (b : JawPair) :=
  k.value r m ℓ (rig (k.sheet m ℓ x z) (slideBy b) (waveDye ℓ (k.spot z) H b))

/-- Continued patch value at a stream. -/
def paddle (r m : ℝ) (ℓ : K) (x : Fold) (z : Spin) (H : Fold.Freqs) :=
  nest m (k.oar r m ℓ x z H)

def tune (ℓ : K) (z : Spin) (H : Fold.Freqs) (u : Spin) :=
  readPair H (k.spot z + ℓ • u)

end Lane

variable {x : Fold} {z : Spin} {H : Fold.Freqs}

namespace Streams
variable (w : Streams r m ℓ (k.spot z) H)
include w

theorem tune_lifts : Lifts (k.tune ℓ z H) :=
  ((LiftsOn.const _).add ((LiftsOn.const _).smul .id)).post
    (lifts_readPair w.1.ribbon.lifts w.2.ribbon.lifts)

theorem tune_price {u : Spin} (hu : u ∈ (ticks m).set) :
    Price (flowW m) (k.tune ℓ z H u) :=
  (w.1.near _ (ticks_left hu)).pair (w.2.near _ (ticks_right hu))

end Streams

namespace Spool
variable [Rack] [RibbonTheory] (l : Spool r m ℓ)
include l

theorem waveDye_ok (w : Streams r m ℓ (k.spot z) H) {b : JawPair} (hb : b ∈ mouth m) :
    Dressed m (slideBy b) (waveDye ℓ (k.spot z) H b) :=
  ⟨l.slideBy_price hb,l.tug_hue w.1 (l.jaw_point hb.1).1,l.tug_hue w.2 (l.jaw_point hb.2).1⟩

variable (hx : x.Easy r m ℓ) (g : k.Guard x)
include hx g

theorem lifts_oar (w : Streams r m ℓ (k.spot z) H) :
    LiftsOn (k.oar r m ℓ x z H) (mouth m) :=
  have p := l.sheet_parcel hx g z
  have A := l.reel_gang p.left w.1
  have B := l.reel_gang p.right w.2
  have a : Set.MapsTo Prod.fst (mouth m) (jaw (jawW m)).set := fun _ hb => hb.1
  have b : Set.MapsTo Prod.snd (mouth m) (jaw (jawW m)).set := fun _ hb => hb.2
  have f := lifts_form (k.core r m) (A.1.comp (.fst .id) a) (B.1.comp (.snd .id) b)
    (A.2.comp (.fst .id) a) (B.2.comp (.snd .id) b)
  (LiftsOn.const (k.mass ℓ)).smul f

theorem paddle_arc [EdgeTheory] {F : K → Fold.Freqs} (path : Arc F)
    (w : ∀ i ∈ delta, Streams r m ℓ (k.spot z) (F i)) :
    Arc (fun i => k.paddle r m ℓ x z (F i)) :=
  have p := l.sheet_parcel hx g z
  nest_arc (fun _ hi => l.lifts_oar hx g (w _ hi)) (fun _ hb =>
    l.value_arc (fun _ hi => (p.dress l.active.le (l.waveDye_ok (w _ hi) hb)).chart)
      ⟨l.reel_motion p.left path.fst (fun _ hi => (w _ hi).1) hb.1,
        l.reel_motion p.right path.snd (fun _ hi => (w _ hi).2) hb.2⟩
      (fun _ _ => rig_angle ..) (fun _ _ => rig_gap ..))

end Spool

/-! ## Germ agreement -/

section

variable (ℓ α : K)

private theorem post_tone_tile {y : Leaf} (v : y.L.Valid) (f : Taper) (t : K) (z : Y) :
    (y.post α).tone ℓ t * y.tile ℓ α f (t,z) =
      boost ℓ α y.g t * (f t * y.U (α+ℓ*t) z) := by
  have e : (y.post α).g = y.g α := mul_div_cancel₀ _ v.radius.ne_zero
  dsimp only [Post.tone,Leaf.tile,chirp,boost]
  rw [e,← mul_assoc,mul_left_comm _ (f t),mul_left_comm _ (_ * _),
    ← KC.phase_add,add_neg_cancel,KC.phase_zero,mul_one]
  ac_rfl

theorem boost_vector {y : Leaf} (v : y.L.Valid) (h : Dir) (f : Taper) :
    let x := { y with g := y.g + h }
    (x.post α).vector ℓ y.hel (x.tile ℓ α f) =
      (y.post α).vector ℓ y.hel (dye (boost ℓ α h) (y.tile ℓ α f)) := by
  intro x
  suffices (x.post α).wave ℓ (x.tile ℓ α f) =
      (y.post α).wave ℓ (dye (boost ℓ α h) (y.tile ℓ α f)) by
    unfold Post.vector Post.ray; rw [this]; rfl
  funext ψ z
  let t := (y.post α).tick ℓ ψ
  change (x.post α).tone ℓ t * x.tile ℓ α f (t,z) =
    (y.post α).tone ℓ t * (boost ℓ α h t * y.tile ℓ α f (t,z))
  rw [post_tone_tile ℓ α (y := x) v,mul_left_comm ((y.post α).tone ℓ t),post_tone_tile _ _ v]
  simp only [x,boost,stamp_add,Pi.mul_apply,map_mul]
  ac_rfl

theorem swatch_run {w : Wing} (v : w.L.Valid) (h : Dir) (f g : Taper) :
    let d := swatch ℓ (w.windBy h) f g α
    let e := run ℓ α h (swatch ℓ w f g α)
    d.ket ℓ = e.ket ℓ ∧ d.bra ℓ = e.bra ℓ :=
  ⟨boost_vector ℓ α (y := w.ket) v h f,boost_vector ℓ α (y := w.bra) v h g⟩

end

namespace Spool
variable [Rack] [RibbonTheory] [EdgeTheory] (l : Spool r m ℓ)
include l

theorem paddle_eq (hx : x.Easy r m ℓ) (g : k.Guard x) (z : Spin)
    (w : Wisps r m H) :
    k.patch r m ℓ (x.windBy H) z = k.paddle r m ℓ x z H := by
  let β := k.spot z
  let c := k.sheet m ℓ x z
  let d := run ℓ β.1 H.1 c.x
  let e := run ℓ β.2 H.2 c.y
  have p := l.sheet_parcel hx g z
  have a : Parcel k m ⟨c.x,e⟩ := ⟨p.left,l.run_ok p.right w.2 β.2,p.zone⟩
  have start : k.patch r m ℓ (x.windBy H) z = k.mass ℓ • k.raw r m ℓ d e := by
    have left := swatch_run ℓ z.1 (w := x.a) hx.left.ketEasy.carrier.valid H.1 thread (wide m)
    have right := swatch_run ℓ (k.right z) (w := x.b) hx.right.ketEasy.carrier.valid H.2 (k.pick m) (wide m)
    dsimp only [Lane.patch,Lane.value,Lane.score,Lane.sheet,Fold.windBy]
    rw [left.1,left.2,right.1,right.2]
    rfl
  rw [start,l.zip_first a w.1 β.1,← press_smul]
  refine press_congr fun b hb => ?_
  have t : Parcel k m ⟨reel ℓ β.1 H.1 c.x b,c.y⟩ :=
    ⟨l.reel_ok p.left (l.stream w.1 β.1) hb,p.right,p.zone⟩
  rw [l.zip_second t w.2 β.2,← press_smul]
  rfl

end Spool

/-! ## Motif continuation

For the motif we don't need a new formula. Rather, `motif_windBy`
already gives a formula with the actual shifts at the actual tick
angles; it makes sense even if the would-be global perturbation
doesn't stay in the easy class.
-/

namespace Spool
variable [Rack] [QuadTheory] [CLogTheory] (l : Spool r m ℓ)
    (hx : x.Easy r m ℓ)
include l hx

theorem motif_arc {F : K → Fold.Freqs} (path : Arc F)
    (w : ∀ i ∈ delta, Streams r m ℓ (k.spot z) (F i)) :
    Arc (fun i => k.motif m ℓ (x.windBy (F i)) z) := by
  simp only [motif_windBy]
  refine arc_integralZ_finite ?_ ?_
  · intro u hu
    exact coupon_arc hx k z u (.pair (path.fst _) (path.snd _))
      (fun _ hi => ((w _ hi).tune_price hu).high (by price [l.active]))
  · intro i hi
    exact coupon_lifts hx k l.pos (.const _) .id ((w i hi).tune_lifts.restrict _)
      (fun _ hu => ((w i hi).tune_price hu).high (by price [l.active]))

theorem motif_price (g : k.Guard x)
    (w : Streams r m ℓ (k.spot z) H) {b : Bill} (hb : k.Budget m ℓ x z b) :
    Price (-(tick m 41)) (due b • k.motif m ℓ (x.windBy H) z) := by
  rw [motif_windBy]
  exact l.coupon_estimate hx g hb (w.tune_lifts.restrict _)
    (fun _ hu => (w.tune_price hu).high (by price [l.active]))

end Spool

/-! ## Price against the motif -/

def Lane.song (k : Lane) (ℓ : K) (x : Fold) (z : Spin)
    (H : Fold.Freqs) (b : JawPair) (u : Spin) : KC :=
  music (voice b) (k.tune ℓ z H u) * k.coupon ℓ x z u (slideBy b)

namespace Spool
variable (l : Spool r m ℓ) (w : Streams r m ℓ (k.spot z) H)
include l w

private theorem dyePair_approx [Rack] [RibbonTheory]
    {b : JawPair} (hb : b ∈ mouth m) {u : Spin} (hu : u ∈ (ticks m).set) :
    Price r (dyePair (waveDye ℓ (k.spot z) H b) u - music (voice b) (k.tune ℓ z H u)) := by
  rw [dyePair,music]
  have e (x y z t : KC) : x*y - z*t = (x-z)*y + z*(y-t) := by ring
  rw [e]
  exact ((l.tug_error w.1 (l.jaw_point hb.1).1 (ticks_left hu)).mul
    (tug_bound ..)).mono (by rw [add_zero]) |>.add
    (((show Price 0 (mode (voice b).1 (k.tune ℓ z H u).1) by unfold mode; zprice []).mul
      (l.tug_error w.2 (l.jaw_point hb.2).1 (ticks_right hu))).mono (by rw [zero_add]))

variable [Rack] [QuadTheory] [CLogTheory] (hx : x.Easy r m ℓ)
include hx

private theorem song_lifts :
    LiftsOn (Function.uncurry (k.song ℓ x z H)) (mouth m ×ˢ (ticks m).set) :=
  (lifts_music (LiftsOn.id.fst.post lifts_voice) (LiftsOn.id.snd.post w.tune_lifts)).mul
    (coupon_lifts hx k l.pos (.const _) (.snd .id) (LiftsOn.id.fst.post lifts_slideBy)
      (fun _ hi => (l.slideBy_price hi.1).mono (by price [l.active])))

theorem nest_song :
    nest m (fun b => ∫ᶻ u, k.song ℓ x z H b u ∂(ticks m)) = k.motif m ℓ (x.windBy H) z := by
  rw [nest_integral (l.song_lifts w hx), motif_windBy]
  refine integralZ_congr' fun u hu => ?_
  have n t (ht : t ∈ basin m) : High (gear m) t := ht
  exact l.nest_reproduce
    (coupon_lifts hx k l.pos (.const z) (.const u) .id
      (fun _ ht => (n _ ht).mono (by price [l.active])))
    (fun _ a d => coupon_arc hx k z u a
      (fun _ hi => (n _ (d hi)).mono (by price [l.active])))
    (w.tune_price hu)

variable [RibbonTheory] [EdgeTheory]

theorem paddle_error (g : k.Guard x) (hm : x.Match)
    {v : Bill} (hv : k.Budget m ℓ x z v) :
    Price (r-tick m 83) ((alarm k ℓ x z)⁻¹ • due v •
      (k.paddle r m ℓ x z H - k.motif m ℓ (x.windBy H) z)) := by
  rw [Lane.paddle,← l.nest_song w hx,← nest_sub,← nest_smul,← nest_smul]
  have f := (l.lifts_oar hx g w).sub (LiftsOn.integralZ_finite (l.song_lifts w hx))
  refine (nest_price ((LiftsOn.const _).smul ((LiftsOn.const _).smul f))
    ?_ (q := r-tick m 82)).mono (by price [l.active])
  intro b hb
  exact l.rig_error hx g hv hm (l.waveDye_ok w hb)
    (lifts_music (.const _) (w.tune_lifts.restrict _))
    (fun _ hu => (l.dyePair_approx w hb hu).mono (by price [l.active]))

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
