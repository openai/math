module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ImageAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Frame.ImageRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Payload
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ChartAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Layers of a cell portrait

Reflecting proof, ADS hcell. Ordinary membranes.

* `Stage`: broad displacement for carrier calculations, with brightness.
* `Fade`: compare an actual and an ideal layer. We can suppress the
  longitude shear by comparison in a good-data stencil at two sets
  of mold variables. Only the ideal side needs extra width. Include
  versions that pay less but do not estimate the Lipschitz norm.
* `Trial`: include harmonics, with room for losses in longitude.
* `daub` and `fleck`: carrier and harmonic readings. Bounds and
  accuracy of prediction by ideal (ink) readings.
* `Slide`: analytic motion before any summing.
* `stain`: leading predictor summed. Matches sweep formulas.
* `Sight`: layer made from actual packets. Exact matching and
  sharper support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Frame

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Pack
open scoped KOrder ComplexConjugate

section
variable [Zoom] [IntegrationTheory]
  {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem Hem.of_speed {f : K → A} {w p : ℝ}
    (hl : Lifts f) (hp : Price p f) (hd : Speed (p-w) f) :
    Hem true w p f where
  val := hp
  lip _ r φ ψ hr := by
    have step {a b : K} (h : a < b) (hab : Price r (b-a)) : Price (p-w+r) (f b-f a) := by
      refine Cart.price_iff.mpr fun i => ?_
      let L : A →ₗ[K] K := (LinearMap.proj i).comp Cart.coord.toLinearMap
      obtain ⟨x,_,e⟩ := mean_valueZ h ((hl.linear L).mono (Set.subset_univ _))
        (f' := fun x => L (difZ f x 1)) (fun x _ => (hd.hasDifZ x).linear L)
      change Price _ (L (f b-f a))
      rw [map_sub, e]
      exact (Cart.price_iff.mp (hd.price x) i).mul hab
    rcases lt_trichotomy ψ φ with h|rfl|h
    · exact step h hr
    · rw [sub_self]; exact .zero
    · exact (step h hr.sub_symm).sub_symm

end

variable [Request] [Design]

/-- Cost unit in image estimates. Fixed on ordinary reels. -/
abbrev toll : ℝ := a₁ * c 19 / 1000

variable [Block] [Loom]
  {s : Seat} {M : Meter} {z z' : Vars} {i : Clr} {p q r : ℝ} {v : Bool}

theorem funds (h : s.Lit M) :
    1 ≤ M.r ∧ M.r ≤ M.sat ∧ M.sat ≤ auxTop ∧ M.a = a₁ ∧
    0 ≤ M.k ∧ 0 ≤ M.sig ∧ M.D ≤ M.r ∧ M.L ≤ M.D ∧
    M.sig + 10000*M.H ≤ M.L ∧ M.B = min M.L (M.sig + M.r - (1-a₀)) := by
  obtain ⟨a,b,c⟩ := h.head.good.ord h.ord
  obtain ⟨d,e,f,g,k⟩ := h.head.good.budget
  exact ⟨a,b,c,by simp [Meter.a, h.ord],d,sub_nonneg.mpr e,f,k,g,rfl⟩

abbrev floorVenue (s : Seat) (M : Meter) := s.venue M.r M.sat auxTop

theorem costs (h : s.Lit M) (a : Word) :
    M.r ≤ (floorVenue s M).ew a ∧ (floorVenue s M).ew a ≤ (floorVenue s M).pw a ∧ (floorVenue s M).pw a ≤ auxTop := by
  simp only [floorVenue, Seat.venue, Venue.ew, Venue.pw]
  split <;> price [funds h]

theorem costs_i (h : s.Lit M) (i : Clr) :
    M.r ≤ (floorVenue s M).ec i ∧ (floorVenue s M).ec i ≤ (floorVenue s M).pc i ∧ (floorVenue s M).pc i ≤ auxTop :=
  costs h _

def strand (z : Vars) (i : Clr) (j : Fin 2) (φ : K) :=
  (z.m i j φ, z.f i j φ, z.u i j φ)

theorem strand_price (hz : Price p z) (i j) : Price p (strand z i j) :=
  fun φ => ⟨hz.1 i j φ,hz.2.1 i j φ,hz.2.2.1 i j φ⟩

theorem strand_hem [IntegrationTheory] {V : Venue} (h : s.Lit M)
    (hf : V.Fit z) (hb : M.Bright p z) (i j) :
    Hem true 0 p (strand z i j) := by
  have hp := hb.price
  have e : p-0 ≤ p+M.k := by price [funds h]
  exact (Hem.of_speed ((hf.m i).ribbon j).lifts (hp.1 i j) ((hb.dm i j).mono e)).pair <|
    (Hem.of_speed ((hf.f i).ribbon j).lifts (hp.2.1 i j) ((hb.df i j).mono e)).pair <|
    .pi fun y => Hem.of_speed (((hf.u i).web j).ribbon y).lifts
      (fun φ => hp.2.2.1 i j φ y) ((hb.du i j y).mono (by simp))

theorem strand_lag [ArcTheory] (hb : z.Blur i q) {j} {w}
    (h : Hem true w p (strand z i j)) {k : K} (hk : Price r k) :
    Hem true q (p-w+r) (fun φ => strand z i j (φ+k)-strand z i j φ) :=
  (h.fst.lag (hb.m j) hk).pair <| (h.snd.fst.lag (hb.f j) hk).pair <|
    .pi fun y => (h.snd.snd.apply y).lag (hb.u j y) hk

/-- Broad enough for the payload calculations. -/
structure Stage (s : Seat) (M : Meter) (z : Vars) : Prop extends s.Lit M where
  fit : (floorVenue s M).Fit z
  bright : M.Bright toll z

namespace Stage

variable (h : Stage s M z)
include h

theorem payload : s.Payload false M.r M.sat auxTop z :=
  ⟨h.ord ▸ h.head.toSound, h.head.good.top.1, le_rfl, h.fit,
    h.bright.price.high (by price [funds h.toLit])⟩

variable [PayloadTheory]

theorem skin : s.Skin M.r M.sat auxTop z := PayloadTheory.skin h.payload

variable [ArcTheory] [IntegrationTheory]

/-- Include the smallness of derivatives when `sig` is positive. -/
theorem base (hi : s.Active i) (j) :
    Hem true (-M.sig) (-(toll/8)) (strand s.base i j) := by
  let a := -(toll/8)
  have vp : a ≤ 0 := by unfold a; price []
  have e : a - -M.sig ≤ M.sig - M.m M.r * c 12 := by
    unfold a
    rw [M.m_ord h.ord]
    price []
  have S := h.head.shape
  have m := (S.m i).ribbon j
  have f := (S.f i).ribbon j

  have hd := h.head.slow i j
  exact (Hem.of_speed m.lifts (fun φ => (h.head.mass hi j φ).2.1.mono vp)
    ⟨fun φ => (m.holAt φ).hasDifZ _, fun φ => (hd φ).1.mono e⟩).pair <|
    (Hem.of_speed f.lifts (fun φ => (h.skin.good hi j φ).f.2.1.mono
      (by unfold a; price [funds h.toLit,costs_i h.toLit i]))
      ⟨fun φ => (f.holAt φ).hasDifZ _, fun φ => (hd φ).2.1.mono e⟩).pair <|
    .pi fun y =>
      have u := ((S.u i).web j).ribbon y
      Hem.of_speed u.lifts (fun φ => (h.head.u i j φ y).mono vp)
        ⟨fun φ => (u.holAt φ).hasDifZ _, fun φ => ((hd φ).2.2 y).mono e⟩

theorem mold (hi : s.Active i) (j) :
    Hem true 0 (-(toll/8)) (s.mold z i j) := by
  have F := funds h.toLit
  have b := (h.base hi j).widen (w' := 0) (by price [F])
  have k := (strand_hem h.toLit h.fit h.bright i j).mono
    (q := -(toll/8)) (by price [])
  exact (Hem.const ((h.head.price.2.2 i).mono (by price []))).pair <|
    (b.fst.add k.fst).pair <| b.snd.fst.pair <| b.snd.snd.pair k.snd

end Stage

omit [Loom] in
private theorem stencil [MoldTheory] {j d : ℝ}
    (he : 100*(j+d) ≤ toll/8) (y : Y) :
    Stencil (toll/8) 0 (fun m : Mold => m.Good j d) (fun m => m.amp y) where
  val hx := (MoldTheory.shape hx).price.2.2.2 y
  chord {x z} hx hz {s} hd := by
    let u := s • (z-x)
    let f (t : K) := x + t • u
    have a {t} (ht : t ∈ delta) : High (100*(j+d)) (t • u) :=
      ((mem_delta.mp ht).smul_price hd).mono (by simpa)
    have hb (t : K) : Mold.Band (t • u) j :=
      ⟨((hz.band.1.sub hx.band.1).const_smul s).const_smul t,
       ((hz.band.2.sub hx.band.2).const_smul s).const_smul t⟩
    have g t (ht : t ∈ delta) : (f t).Good j d := MoldTheory.perturb hx (hb t) (a ht)
    have af : Arc f := ⟨Arc.line x.1 u.1, Arc.line x.mass u.mass, Arc.line x.f u.f,
      fun v => Arc.line (x.u v) (u.u v), Arc.line x.df u.df,
      fun v => Arc.line (x.du v) (u.du v)⟩
    refine ⟨g, (MoldTheory.arc g af ?_).2.2.2 y⟩
    intro t ht
    have w : High (100*(j+d)) (f t - f 0) := by simpa [f] using a ht
    exact ⟨w.fst.mono (by linarith only [hx.d_nn,hx.j_nn]),
      w.snd.snd.fst.mono (by linarith only [hx.d_nn,hx.j_nn])⟩

theorem dye (h : s.Lit M) (i j) : (s.dye i j).abs = 1 := by
  have he : |s.sign i| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, h.head.sign_sq, one_pow])
  rw [Seat.dye, KC.smul_def, Menu.phase, KC.abs_mul, KC.abs_phase, mul_one, KC.abs_ofK]
  split
  · simp
  · exact he

theorem dye_price (h : s.Lit M) (i j) : Price 0 (s.dye i j) :=
  price_norm_iff.mp (by rw [dye h]; exact .one)

section

variable [MoldTheory] [ArcTheory] [IntegrationTheory] [PayloadTheory]
local notation "V" => floorVenue s M

omit [ArcTheory] [IntegrationTheory] [PayloadTheory] in
private theorem stamp (h : s.Lit M) (i y) :
    Stencil (toll/8) 0
      (fun m : Mold => m.Good ((V).pc i - (V).ec i) ((V).ec i - M.r))
      (fun m => m.amp y) :=
  stencil (by price [funds h, costs_i h i]) y

theorem Stage.wash (h : Stage s M z) (hi : s.Active i) :
    Wash v 0 M.r toll (-toll) s.ell (s.β i) (s.β i)
      (s.g (s.atZ z) i) (s.amp (s.atZ z) i) := by
  have F := funds h.toLit
  have C := costs_i h.toLit i
  have hb := (h.skin.good hi 0 0).beta
  refine ⟨le_rfl, by price [], by price [F], h.head.ell.1, hb, hb.1,
    fun j => (h.skin.amp i j).mono (by price [F,C]) (by price [F,C]) (by price [F,C]),
    ?_, ?_, ?_⟩
  · exact fun j => (.const _ : Ribbon _ _).mul
      (((h.skin.shape.f i).ribbon j).mono (by price [F,C]))
  · intro j
    have m := h.mold hi j
    exact (((Hem.const hb.1).mul0
      (m.snd.snd.fst.add m.snd.snd.snd.snd.fst)).mono (by price [])).both

  · intro j
    simp only [show s.amp (s.atZ z) i j = _ from funext (s.amp_eq z i j)]
    refine Hem.both (.pi fun y => ?_)
    have k := (stamp h.toLit i y).curve (by price []) (h.skin.good hi j) (h.mold hi j)
    exact ((Hem.const (dye_price h.toLit i j)).mul0 k).mono (by price [])

end

structure Fade (v : Bool) (s : Seat) (M : Meter) (z z' : Vars) (i : Clr) (p : ℝ) : Prop where
  actual : Stage s M z
  ideal : Stage s M z'
  tier : p ≤ M.r
  price : Price (p-toll) (z-z')
  bright : v = true → M.Bright (p-toll) (z-z')
  margin : v = true → p ≤ M.B
  lag : v = true →
    M.Bright (p-toll) z' ∨ (p ≤ a₀/2 ∧ z'.Blur i (1-a₀/2))

namespace Fade

variable (h : Fade v s M z z' i p) {k : K} (hk : Price (M.r-toll) k)
variable [ArcTheory] [IntegrationTheory]

include h

omit [ArcTheory] in
theorem change (j) :
    Hem v 0 (p-toll) (fun φ => strand z i j φ - strand z' i j φ) := by
  cases v
  · exact .off (strand_price h.price i j)
  · exact strand_hem h.actual.toLit (h.actual.fit.sub h.ideal.fit) (h.bright rfl) i j

include hk

theorem strand_shift (j) :
    Hem v 0 (p-2*toll) (fun φ => strand z i j (φ+k) - strand z' i j φ) := by
  have F := funds h.actual.toLit
  apply Hem.sub_trans (((h.change j).shift k).mono (by price []))
  have ha := strand_hem h.actual.toLit h.ideal.fit h.ideal.bright i j

  cases v
  · exact .off (fun φ => (ha.lip rfl (show Price (M.r-toll) (φ+k-φ) by
      rwa [add_sub_cancel_left])).mono (by price [h.tier]))
  · rcases h.lag rfl with l | ⟨hp,l⟩
    · have he := strand_hem h.actual.toLit h.ideal.fit l i j
      exact ((he.shift k).sub he).mono (by price [])
    · exact (strand_lag l ha hk).weaken (by price [F,hp]) (by price [F,hp])

variable [PayloadTheory]

theorem base_shift (hi : s.Active i) (j) :
    Hem v 0 (p-2*toll) (fun φ => strand s.base i j (φ+k) - strand s.base i j φ) := by
  have F := funds h.actual.toLit
  have b := strand_lag (h.actual.blur i) (h.actual.base hi j) hk
  cases v
  · exact .off (b.val.mono (by price [F,h.tier]))
  · exact b.weaken (by price [F,h.tier]) (by price [F,h.margin rfl])

theorem gap (hi : s.Active i) (j) :
    Hem v 0 (p-2*toll) (fun φ => s.mold z i j (φ+k) - s.mold z' i j φ) := by
  have b := h.base_shift hk hi j
  have a := h.strand_shift hk j
  exact (Hem.const (show Price (p-2*toll) (s.β i - s.β i) by rw [sub_self]; exact .zero)).pair <|
    ((b.fst.add a.fst).change (fun _ => (add_sub_add_comm ..).symm)).pair <|
    b.snd.fst.pair <| b.snd.snd.pair a.snd

omit hk

theorem close [MoldTheory] (hi : s.Active i) :
    Close v 0 M.r toll (-toll) (p-2*toll) s.ell (s.β i) (s.β i)
      (s.g (s.atZ z) i) (s.amp (s.atZ z) i)
      (s.g (s.atZ z') i) (s.amp (s.atZ z') i) := by
  refine ⟨h.actual.wash hi, h.ideal.wash hi, by price [h.tier], ?_, ?_⟩
  · intro j k hk
    have g := (h.gap hk hi j).snd.snd
    apply (((Hem.const (h.actual.head.price.2.2 i)).mul0
      (g.fst.add g.snd.snd.fst)).mono (q := -toll+(p-2*toll)) (by price [])).change
    intro φ
    simp only [Prod.fst_sub,Prod.snd_sub]
    rw [← add_sub_add_comm, mul_sub]
    rfl
  · intro j k hk
    simp only [Seat.amp_eq, ← smul_sub]
    refine .pi fun y => ?_
    have he := (stamp h.actual.toLit i y).change (by price [])
      (h.ideal.skin.good hi j) (fun φ => h.actual.skin.good hi j (φ+k))
      (h.ideal.mold hi j).both ((h.actual.mold hi j).shift k).both (h.gap hk hi j)
    exact ((Hem.const (dye_price h.actual.toLit i j)).mul0 he).mono (by price [])

end Fade

/-! ## Packet by packet -/

def daub (ink : Bool) (c : Flavor) (s : Seat) (z : Vars) (i : Clr) :=
  printSpot ink c s.ell (s.β i) (s.β i) (s.g (s.atZ z) i) (s.amp (s.atZ z) i)

def fleck (c : Flavor) (s : Seat) (z : Vars) (a : Word) :=
  printSpot false c s.ell (s.lineH a).β (s.β 1) (s.gH (s.atZ z) a) (s.ampH (s.atZ z) a)

/-- Additional size restriction on harmonic amplitudes. -/
structure Trial (s : Seat) (M : Meter) (z : Vars) : Prop extends Stage s M z where
  harm : Price (M.r-toll) z.harm

variable {a : Word} {c : Flavor}

theorem Stage.actual_harm (h : Stage s M z) :
    (s.atZ z).harm = z.harm := by simp [Seat.atZ, h.head.harm]

variable [PayloadTheory]

namespace Stage
variable (h : Stage s M z)
include h

theorem off (hi : ¬s.Active i) :
    s.amp (s.atZ z) i = 0 := by
  funext j ψ
  simp [Seat.amp, (h.skin.shape.off hi).1]

theorem offH (hn : z.harm a = 0) : s.ampH (s.atZ z) a = 0 :=
  PriceGroup.sep fun p => h.skin.price_ampH a (by rw [h.actual_harm,hn]; exact .zero)

theorem daub_off (hi : ¬s.Active i) (ink c y φ) : daub ink c s z i y φ = 0 :=
  print_zero (by rw [h.off hi]; intros; rfl) ..

theorem fleck_off (hn : z.harm a = 0) (c y φ) : fleck c s z a y φ = 0 :=
  print_zero (by rw [h.offH hn]; intros; rfl) ..

theorem daub_support (ink c i φ) {y} (hy : ¬Price (-toll) y) :
    daub ink c s z i y φ = 0 :=
  print_zero (fun j _ _ => (h.skin.amp i j).eq_zero _ fun hz =>
    hy ((hz 1).mono (by price [funds h.toLit,costs_i h.toLit i]))) ..

theorem fleck_support (c a φ) {y} (hy : ¬Price (-toll) y) :
    fleck c s z a y φ = 0 :=
  print_zero (fun j _ _ => (h.skin.ampH a j).eq_zero _ fun hz =>
    hy ((hz 1).mono (by price [funds h.toLit,costs h.toLit a]))) ..

end Stage

variable [ArcTheory]

theorem Trial.washH (h : Trial s M z) (hp : s.board.Positive a) (hq : s.board.Pure a) :
    Wash v (M.r+toll) M.r toll (M.r-toll) s.ell (s.lineH a).β (s.β 1)
      (s.gH (s.atZ z) a) (s.ampH (s.atZ z) a) := by
  have F := funds h.toLit
  have C := costs h.toLit a
  have bowl := h.skin.bowlH hp hq

  have U j : Web (M.r+toll) toll toll (s.ampH (s.atZ z) a j) :=
    (h.skin.ampH a j).mono (by price [F,C]) (by price [F,C]) (by price [F,C])
  have G j : Ribbon (M.r+toll) (s.gH (s.atZ z) a j) :=
    (.const _ : Ribbon _ _).mul (bowl.ribbon.mono (by price [F,C]))
  have hu := h.skin.price_ampH a (h.actual_harm.symm ▸ h.harm a)
  exact ⟨by price [F], by price [], by price [F], h.head.ell.1, bowl.beta, h.head.price.2.2 1,
    U, G,
    fun j => Hem.analytic (G j).hol (fun ψ =>
      (bowl.beta.1.mul (bowl.freq ψ).2.1).mono (by price [F,C])),
    fun j => .pi fun y => Hem.analytic ((U j).ribbon y).hol (fun ψ => hu j ψ y)⟩

variable [IntegrationTheory] [RibbonTheory]

theorem Trial.fleck_hem (h : Trial s M z) (hc : c.Mild) (a y) :
    Hem v 0 (M.r-5*toll) (fleck c s z a y) := by
  by_cases hn : z.harm a = 0
  · exact Hem.zero.change fun _ => (h.fleck_off hn ..).symm
  obtain ⟨_,_,hp,hq⟩ := h.fit.shot hn
  exact ((h.washH hp hq).print_guard hc false y).weaken (by price [funds h.toLit]) (by price [])

variable [MoldTheory]

theorem Stage.daub_hem (h : Stage s M z) (hc : c.Mild) (ink i y) :
    Hem v 0 (-4*toll) (daub ink c s z i y) := by
  by_cases hi : s.Active i
  · exact ((h.wash hi).print_guard hc ink y).mono (by price [])
  · exact Hem.zero.change fun _ => (h.daub_off hi ..).symm

theorem Stage.daub_canceled (h : Stage s M z) (hc : c.Mild) (hz : c.Canceled) (i y) :
    Hem v 0 (M.r-5*toll) (daub false c s z i y) := by
  by_cases hi : s.Active i
  · exact ((h.wash hi).print_canceled hc hz rfl y).mono (by price [])
  · exact Hem.zero.change fun _ => (h.daub_off hi ..).symm

theorem Fade.daub (h : Fade v s M z z' i p) (hc : c.Mild) (y) :
    Hem v 0 (p-7*toll) (fun φ => daub false c s z i y φ - daub true c s z' i y φ) := by
  by_cases hi : s.Active i
  · exact ((h.close hi).print_compare hc y).mono (by price [])
  · exact Hem.zero.change fun φ => by rw [h.actual.daub_off hi, h.ideal.daub_off hi, sub_self]

end

/-! ## Moving through layers -/

open ZoomCalc Pack
open scoped KOrder ComplexConjugate

variable [Request] [Design] [Block] [Loom]

/-- Chart motion preserving apertures and the marks needed for imaging. -/
structure Slide (s : K → Seat) (M : K → Meter) (z : K → Vars) : Prop where
  stage : ∀ t ∈ delta, Stage (s t) (M t) (z t)
  width : ∀ t ∈ delta, (M t).r = (M 0).r ∧ (M t).sat = (M 0).sat
  fixed : ∀ t ∈ delta, (s t).marks = (s 0).marks ∧ (s t).χ = (s 0).χ
  base : Arc (fun t => (s t).base)
  arc : Arc z
  step : ∀ t ∈ delta, High (100*(auxTop - (M 0).r)) ((s t).base.f - (s 0).base.f)

namespace Slide

variable {s : K → Seat} {M : K → Meter} {z : K → Vars} (h : Slide s M z)
include h

variable {t : K}

theorem marks (ht : t ∈ delta) :
    (s t).ell = (s 0).ell ∧ (s t).β = (s 0).β ∧ (s t).flag = (s 0).flag ∧
    (s t).sign = (s 0).sign ∧ (s t).wind (s t).base = (s 0).wind (s 0).base := by
  simpa only [Seat.marks,Prod.mk.injEq] using (h.fixed _ ht).1

theorem sound (ht : t ∈ delta) : (s t).Sound false (M 0).r (M 0).sat := by
  rw [← (h.width _ ht).1, ← (h.width _ ht).2]
  exact (h.stage _ ht).payload.toSound

theorem fit_eq [Through] [CoverTheory] (ht : t ∈ delta) :
    (floorVenue (s t) (M t)).Fit = (floorVenue (s 0) (M 0)).Fit := by
  rw [floorVenue, (h.width _ ht).1, (h.width _ ht).2]
  obtain ⟨_,_,hf,hs,hw⟩ := h.marks ht
  exact CoverTheory.same (h.sound ht) (h.sound zero_mem_delta) hs hf hw auxTop

variable [PayloadTheory]
local notation "x" => fun t => Seat.atZ (s t) (z t)

theorem packets :
    Arc (fun t => (x t).f) ∧ Arc (fun t => (s t).amp (x t)) ∧
      Arc (fun t => (s t).ampH (x t)) := by
  have b : ∀ t ∈ delta, (s t).Payload false (M 0).r (M 0).sat auxTop (z t) := by
    intro t ht
    rw [← (h.width _ ht).1, ← (h.width _ ht).2]
    exact (h.stage _ ht).payload
  obtain ⟨ha,_,hu,hv⟩ := PayloadTheory.arc b
    ⟨h.base, (Arc.const _).congr (fun _ ht => by
      dsimp only
      rw [(h.marks ht).1,(h.marks ht).2.2.1,(h.marks ht).2.1,(h.marks ht).2.2.2.1,
        (h.fixed _ ht).2])⟩ h.arc
    (fun _ ht => by rw [(h.marks ht).2.1,(h.fixed _ ht).2,sub_self,sub_self]
                    exact (h.step _ ht).pair (High.zero.pair .zero))
  exact ⟨ha.2.1,hu,hv⟩

omit [PayloadTheory] in
theorem lineH (a) (ht : t ∈ delta) : ((s t).lineH a).β = ((s 0).lineH a).β := by
  simp only [Menu.lineH,(h.marks ht).2.1]

theorem g_arc (i) : Arc (fun t => (s t).g (x t) i) :=
  fun j ψ => ((Arc.const _).congr (fun _ ht => congrFun (h.marks ht).2.1.symm i)).mul
    (h.packets.1 i j ψ)

theorem gH_arc (a) : Arc (fun t => (s t).gH (x t) a) := by
  have w : Arc (fun t => (s t).ell^2) :=
    ((Arc.const _).congr (fun _ ht => congrArg (·^2) (h.marks ht).1.symm))
  have l : Arc (fun t => ((s t).lineH a).β) :=
    (Arc.const _).congr (fun _ ht => (h.lineH a ht).symm)
  intro _ ψ
  simp only [Menu.gH,Menu.bowlH,Canopy.F,Menu.can,div_eq_mul_inv]
  exact l.mul (w.mul (.sum fun i _ => (Arc.const _).mul
    ((((h.packets.1 i 0 ψ).add (h.packets.1 i 1 ψ)).mul (.const _)).mul
      ((Arc.const _).congr (fun _ ht => congrArg (fun t : K => (t^2)⁻¹) (h.marks ht).1.symm)))))

variable [ArcTheory] [IntegrationTheory] [RibbonTheory]

theorem daub_arc [MoldTheory] (ink c i y φ) :
    Arc (fun t => daub ink c (s t) (z t) i y φ) := by
  have act {t} (ht : t ∈ delta) : (s t).Active i ↔ (s 0).Active i := by
    rw [Menu.Active,(h.marks ht).2.2.1]; rfl
  by_cases hi : (s 0).Active i
  · have hw : ∀ t ∈ delta,
        Wash true 0 (M 0).r toll (-toll) (s 0).ell ((s 0).β i) ((s 0).β i)
          ((s t).g (x t) i) ((s t).amp (x t) i) := fun t ht => by
      rw [← (h.width _ ht).1, ← (h.marks ht).1, ← (h.marks ht).2.1]
      exact (h.stage _ ht).wash ((act ht).mpr hi)
    exact (print_arc hw (h.g_arc i) (h.packets.2.1 i) ink c y φ).congr (fun _ ht => by
      rw [daub,(h.marks ht).1,(h.marks ht).2.1])
  · exact (Arc.const _).congr fun _ ht => ((h.stage _ ht).daub_off ((act ht).not.mpr hi) ..).symm

theorem fleck_arc [Through] [CoverTheory] (hb : ∀ t ∈ delta, Trial (s t) (M t) (z t))
    (c a y φ) : Arc (fun t => fleck c (s t) (z t) a y φ) := by
  by_cases hn : ∀ t ∈ delta, (z t).harm a = 0
  · exact (Arc.const _).congr fun _ ht => ((h.stage _ ht).fleck_off (hn _ ht) ..).symm
  push Not at hn
  obtain ⟨k,hk,hn⟩ := hn

  have hw : ∀ t ∈ delta,
      Wash true ((M 0).r+toll) (M 0).r toll ((M 0).r-toll)
        (s 0).ell ((s 0).lineH a).β ((s 0).β 1)
        ((s t).gH (x t) a) ((s t).ampH (x t) a) := fun t ht => by
    have f : (floorVenue (s t) (M t)).Fit (z k) := by
      rw [h.fit_eq ht,← h.fit_eq hk]
      exact (h.stage _ hk).fit
    obtain ⟨_,_,hp,hq⟩ := f.shot hn
    rw [← (h.width _ ht).1, ← (h.marks ht).1, ← h.lineH _ ht, ← (h.marks ht).2.1]
    exact (hb _ ht).washH hp hq
  exact (print_arc hw (h.gH_arc a) (h.packets.2.2 a) false c y φ).congr (fun _ ht => by
    rw [fleck,(h.marks ht).1,h.lineH _ ht,(h.marks ht).2.1])

end Slide

/-! ## Leading colors -/

namespace Stage

variable {s : Seat} {M : Meter} {z : Vars} [PayloadTheory] [MoldTheory]

private theorem hue (h : Stage s M z) {i} (hi : s.Active i) (j ψ) :
    let x := s.atZ z
    (∀ v, HolAt (s.naked x i j ψ) v) ∧
    ∃ a : KC, a.normSq = x.m i j ψ ∧
      s.amp x i j ψ = fun v => a * s.naked x i j ψ v := by
  have g := h.skin.good hi j ψ
  have hs := MoldTheory.shape g
  let x := s.atZ z
  have hm : 0 < x.m i j ψ := g.mass.1
  have ht : (s.tint x i j ψ).abs = 1 := by
    rw [Seat.tint_eq, KC.abs_mul, dye h.toLit, hs.tone, one_mul]
  refine ⟨fun _ => hs.raw.holAt _, (K.sqrt (x.m i j ψ) : KC) * s.tint x i j ψ, ?_, ?_⟩
  · rw [← KC.sq_abs, KC.abs_mul, KC.abs_ofK, ht, mul_one, sq_abs, K.sq_sqrt hm.le]
  · funext v
    rw [mul_assoc, Seat.amp, Pi.smul_apply, KC.smul_def]
    rfl

variable [ArcTheory]

theorem chip_leaves (h : Stage s M z) (i j ψ v) :
    let x := s.atZ z
    let C := chip s.ell (s.β i) (s.g x i j) (s.amp x i j) ψ v
    C.energy = s.leafEnergy x i j ψ v ∧ C.y = s.leafRise x i j ψ v := by
  let x := s.atZ z
  by_cases hi : s.Active i
  · obtain ⟨hh,a,ha,e⟩ := h.hue hi j ψ

    have hd (V) : difZ (s.amp x i j ψ) v V = a * difZ (s.naked x i j ψ) v V := by
      rw [e]
      simpa using ((HasDifZ.const a).mul ((hh v).hasDifZ V)).difZ
    dsimp only [chip]
    constructor
    · have eβ : s.β i ≠ 0 := (h.skin.good hi j ψ).beta.ne_zero
      rw [Menu.g, inv_mul_cancel_left₀ eβ, e,
        KC.normSq_mul, ha, Seat.leafEnergy]
      ring
    · rw [hd,e,map_mul,mul_mul_mul_comm,mul_comm _ a,KC.mul_conj,ha,← KC.smul_def,KC.smul_im]
      rfl
  · simp [chip, h.off hi, Seat.leafEnergy, Seat.leafRise, (h.skin.shape.off hi).1]

end Stage

def weight (lam : K) (i : Clr) : K := if i = 0 then lam else 1

/-- Ideal colors. -/
def stain (c : Flavor) (s : Seat) (lam : K) (z : Vars) (y φ : K) : K :=
  ∑ i, weight lam i * daub true c s z i y φ

section

variable {s : Seat} {M : Meter} {z : Vars}

theorem Stage.stains [ArcTheory] [MoldTheory] [PayloadTheory] (h : Stage s M z) (lam) :
    stain .q s lam z = s.paint lam z ∧ stain .u s lam z = s.paintU lam z ∧
      stain .l s lam z = s.paintL lam z := by
  refine ⟨?_, ?_, ?_⟩ <;> funext y φ
  all_goals simp only [stain,daub,printSpot,spot,ite_true,Chip.van,lead,
    (h.chip_leaves _ _ _ _).1,(h.chip_leaves _ _ _ _).2]; rfl

theorem stain_canceled {c : Flavor} (hz : c.Canceled) (s lam z y φ) :
    stain c s lam z y φ = 0 := by
  simp [stain,daub,printSpot,spot,van_canceled hz]

variable [PayloadTheory]

theorem Stage.stain_support (h : Stage s M z) {y} (hy : ¬Price (-toll) y) (c lam φ) :
    stain c s lam z y φ = 0 := by simp [stain, h.daub_support _ _ _ _ hy]

omit [PayloadTheory] in
theorem weight_price {lam : K} (hp : Price 0 lam) (i) : Price 0 (weight lam i) := by
  unfold weight
  split
  · exact hp
  · exact .one

variable [MoldTheory] [ArcTheory] [IntegrationTheory] [RibbonTheory]

theorem Stage.stain_hem (h : Stage s M z) {lam} (hp : Price 0 lam) {c : Flavor} (hc : c.Mild) (y) :
    Hem true 0 (-4*toll) (stain c s lam z y) :=
  .sum fun i _ => (Hem.const (weight_price hp i)).mul0 (h.daub_hem hc true i y)

theorem Slide.stain_arc {s M z} (h : Slide s M z) {lam} (ha : Arc lam) (c y φ) :
    Arc (fun t => stain c (s t) (lam t) (z t) y φ) := by
  refine .sum fun i _ => .mul ?_ (h.daub_arc true c i y φ)
  simp only [weight]
  split
  · exact ha
  · exact .const _

end

/-! ## Exact matching -/

omit [Loom] in
private theorem render_zero (L : Line) (ℓ g) : L.render ℓ g 0 = 0 :=
  (L.renderLinear ℓ g).map_zero

variable [Through]

/-- Actual packets made from the chart. -/
def cell (s : Seat) (lam : K) (z : Vars) : Stem := s.form false lam (s.atZ z)

/-- True visit at aperture p. -/
structure Sight (s : Seat) (M : Meter) (p : ℝ) (lam : K) (z : Vars) : Prop extends Trial s M z where
  stop : s.Stop false M.r M.sat p z
  permit : s.Permit M.sat p lam

namespace Sight

variable [CoverTheory]
  {s : Seat} {M : Meter} {p : ℝ} {lam : K} {z : Vars} {a : Word}
  (h : Sight s M p lam z)

include h

theorem frame : s.Frame false M.r M.sat p z lam := CoverTheory.frame h.stop h.permit

omit [Through] [CoverTheory] in
theorem opening : s.Opening false M.r M.sat p z p :=
  ⟨le_rfl,h.stop.top.trans (by price []), .inr ⟨h.stop.visit, by simp⟩⟩

theorem fits : (cell s lam z).toBud.Fits (cell s lam z).can false p :=
  h.frame.bud h.opening

variable [Kinematics] [TubeTheory] [Pack.PolarTheory] [MomentTheory] [ArcTheory] [IntegrationTheory]
  [PayloadTheory]

theorem sense_daub (c i y φ) :
    sense c s.ell (s.β i) s.frm ((cell s lam z).X (Stem.car i)) y φ =
      daub false c s z i y φ := by
  have e : (cell s lam z).X (Stem.car i) = s.pack (s.atZ z) i := h.frame.view.waves_car i
  rw [e,Seat.pack]
  by_cases hi : s.Active i
  · exact sense_render ((h.frame.window h.opening).tuned hi) h.head.ell_pos
      (h.frame.view.amp i) c (s.β i) y φ

  · rw [h.off hi,h.daub_off hi,render_zero,sense_zero]

theorem sense_fleck (ha : Harm a) (c y φ) :
    sense c s.ell (s.β 1) s.frm ((cell s lam z).X a) y φ = fleck c s z a y φ := by
  have e : (cell s lam z).X a = s.packH (s.atZ z) a := h.frame.view.waves_harm ha
  rw [e,Menu.packH]
  by_cases hn : z.harm a = 0
  · rw [h.offH hn,h.fleck_off hn,render_zero,sense_zero]
  · obtain ⟨_,_,hp,hq⟩ := h.fit.shot hn
    exact sense_render ((h.frame.window h.opening).tunedH hp hq) h.head.ell_pos
      (h.frame.view.ampH a) c (s.β 1) y φ

end Sight

namespace Sight

variable [CoverTheory] {s : Seat} {M : Meter} {lam : K} {z : Vars}

omit [Through] [CoverTheory] in
private theorem sharp (h : Sight s M M.r lam z) (a : Word) :
    let V := s.venue M.r M.sat M.r
    0 ≤ -(V.pw a + M.r - 2 * V.ew a) := by
  simp only [Seat.venue,Venue.pw,Venue.ew]
  split <;> price [funds h.toLit]

theorem daub_sharp (h : Sight s M M.r lam z) {y} (hy : ¬Price 0 y) (ink c i φ) :
    daub ink c s z i y φ = 0 :=
  print_zero (fun j _ _ => (h.frame.view.amp i j).eq_zero _ fun hz =>
    hy ((hz 1).mono (sharp h _))) ..

theorem fleck_sharp (h : Sight s M M.r lam z) {y} (hy : ¬Price 0 y) (c a φ) :
    fleck c s z a y φ = 0 :=
  print_zero (fun j _ _ => (h.frame.view.ampH a j).eq_zero _ fun hz =>
    hy ((hz 1).mono (sharp h _))) ..

end Sight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Frame
