module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ray.Picard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ray.Amber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Nest.GeoNestOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchMinted
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.CatalystTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Conclusion of optical preparation

AdS launch (`gend`, initial optical normalization).

* Geometry: margins, cutoffs, and the seat.
* Validation: interpreting the optical iteration after restoring phases.
* Input: deriving data with the slow widths.
* Output: `Ray.Theory`, the optical solve up to the stipulated accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped FastAdd

open scoped KArith RealArith
open TS Tor Filter
open scoped Orb.Rapid

-- Keep common block hypotheses across the auxiliary steps.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block]
  [Aurora] [Aria] [Aurora.Sound] [Aria.Sound]
  [ArcTheory] [ElemTheory] [Silo.Warden.LowTheory]
  [Orb.Chart] [Actual] [Actual.OK]

/-!
## Support and slower widths in optical preparation

AdS launch. For data on the fixed optical window we cut off in
radius; for wave directions we will also cut off (homogeneously)
to a narrower phase-space band. Here we prepare this geometry and
verify that motion of the seat on our window fits the slow widths.
Also prepare the cutoff and wrap for storing optical amplitudes.
-/

section

open AxK
open Aria (booth)

variable {z y : TS K} {m : Motion}

abbrev seat := booth.seat

theorem fees : Fee plate echoRate Tor.lambda Aurora.width (fun z => z) := Fee.id

/-! ### Lower radial margin -/

def height (z : TS K) := (z.2.1 1 - 3) / booth.gap

def ledge : Set (TS K) := {z | Fog 9.54 (height z)}

def rail (e : K) (z : TS K) := guardLow 0.04 e (height z)

theorem fee_height : Light plate 0 height :=
  (fees.rad.sub (.const 3)).div_const
    (by rw [Aria.Sound.gap_eq]; exact (ExactPrice.mon _).low) (zero_add _).le

theorem still_ledge : plate.Still ledge :=
  fun _ h _ ht => let k := fee_height.change h ht
                  ⟨fun a => Fog.trans a (.near k),fun a => Fog.trans a (.near k.sub_symm)⟩

theorem hem_rail {e} (h : 9.54 ≤ e) : Hem plate ledge 0 (rail e) :=
  ⟨(fee_height.lower (low_coin (by karith)) e).fringe,fun _ hn =>
    not_ne_iff.mp fun hr => hn (Fog.of_le (h.trans (low_support (by karith) hr)))⟩

theorem even_rail (e) : Even (rail e) := by
  rintro _ z ⟨(_|_),-,-⟩
  · rw [Motion.act_shift, rail,height,(slide_drift ..).add_r]
    rfl
  rw [Motion.act_scale]; rfl

theorem radial (hz : table.Hole z) : z.2.1 1 ∈ Icc 2 (3.8) :=
  ⟨(table.box hz).r.1, by karith [(abs_le.mp (hz.radial' table.look)).2,table.look.small]⟩

theorem srad_eq (hz : table.Hole z) :
    srad (seat z) = booth.m * z.2.1 1 :=
  Ticks.srad_seat Aria.Sound.ticks.m_pos (by karith [(radial hz).1])

theorem small_seat (hz : table.Hole z) :
    srad (seat z) ≤ 3.8 * booth.m := by
  rw [srad_eq hz]; karith [Aria.Sound.ticks.m_pos * (radial hz).2]

theorem lane_iff (hz : table.Hole z) {e} :
    seat z ∈ booth.Lane e ↔ 10+e ≤ height z := by
  have h := Aria.Sound.ticks
  have s : srad (seat z) ≤ K.pi/2 := by karith [small_seat hz,h.m_le,pi_bounds.1]
  rw [Ticks.Lane,mem_ofPred, and_iff_left s, srad_eq hz, mul_le_mul_iff_right₀ h.m_pos,
    height,le_div_iff₀ h.gap_pos, le_sub_iff_add_le', add_comm 3]

theorem on_lane (hz : table.Hole z) (hl : z ∈ ledge) :
    seat z ∈ booth.Lane (-0.5) :=
  (lane_iff hz).mpr (by karith [Fog.rough hl])

theorem on_realm (hz : table.Hole z) (hl : z ∈ ledge) : seat z ∈ Aria.realm := by
  have h := Aria.Sound.ticks
  obtain ⟨a,b⟩ := on_lane hz hl
  exact ⟨by karith [a,h.m_pos*h.gap_pos], by karith [b,h.halo_pos]⟩

/-! ### Inclination and other band walls -/

open Caliper

def visor (w : Caliper) :=
  w.tint booth true 0.00001

def shade (e : K) (z : TS K) :=
  visor (fine e) z.west

/-- Visor regular even on the total space. -/
theorem fringe_visor (w) : Fringe table.total.pad 0 (visor w) :=
  fringe_tint w Fee.id.toSightline table.rates.nonneg (fun _ =>
      table.look.light.comp ((Fee.id.toSightline.restrict Pad.cut_le).y.map fun _ hz => Fog.of_le
        (by karith [hz.2.crown.lat,pi_bounds.2])))
    table.look.val.low table.look.price (low_coin (by karith))
    table.rates.nonneg ((zero_add _).le.trans spin_width)

theorem fringe_shade (e) : Fringe plate 0 (shade e) :=
  (fringe_visor _).comp ((fees.west table.rates table.well).map (mapsTo_univ ..))

theorem even_shade (e) : Even (shade e) := by
  rintro _ z ⟨(_|⟨p⟩),-,-⟩
  · rw [Motion.act_shift, shade, (slide_drift ..).west_add]
    exact tint_add _ _ _ _ (slide_drift ..) _
  rw [Motion.act_scale, shade, west_rise _ p.ne']; rfl

theorem shade_one {d e} (hz : table.Hole z) (g : d+0.01 ≤ e)
    (h : (fine e).Fits booth true z.west) :
    shade d z = 1 :=
  tint_one (by karith) ((fine_in (by karith [g])).mono (by karith [g]))
    (table.box (hz.west key.aperture)) h

/-- Cutoff for metric change and phase. -/
abbrev step := rail 9.55

/-- Cutoff for wave directions. -/
def mask (z : TS K) := rail 9.65 z * shade (-0.5) z

theorem hem_step : Hem plate ledge 0 step := hem_rail (by karith)

theorem hem_mask : Hem plate ledge 0 mask :=
  ((hem_rail (e := 9.65) (by karith)).mul (fringe_shade _)).mono (zero_add _).ge

theorem even_mask : Even mask := by
  intro m z p
  rw [mask,even_rail _ p,even_shade _ p]; rfl

def Opened (z : TS K) : Prop := 9.6 ≤ height z

theorem Opened.ledge (h : Opened z) : z ∈ ledge := Fog.of_le (le_trans (by karith) h)

theorem below {f : TS K → K} (h : HolAt f z) :
    ∀ᶠ y in nhdsZ z, |f y - f z| ≤ 0.00001 := by
  filter_upwards [h.contAtZ.tendsto (disc_mem_nhdsZ 0)] with y hy
  have k := (mem_disc.mp hy).abs_lt (low_coin (x := 0.00001) (by karith))
  rw [abs_of_pos (by karith : (0:K) < 0.00001)] at k
  exact k.le

theorem holAt_height : HolAt height z := by
  unfold height; simp only [div_eq_mul_inv]
  exact ((HolAt.id.snd.fst.apply 1).sub (.const 3)).mul (.const _)

theorem Opened.germ (h : Opened z) : ∀ᶠ y in nhdsZ z, step y = 1 :=
  (below holAt_height).mono fun _ hy => low_one (by karith)
    (by unfold Opened at h; karith [h,(abs_le.mp hy).1])

theorem Opened.step (h : Opened z) : step z = 1 :=
  low_one (by karith) (le_trans (by karith) h)

/-- A little margin even for germs. -/
theorem activated (hz : table.Hole z) :
    ∀ᶠ y in nhdsZ z, mask y ≠ 0 → Opened z ∧ z.west ∈ booth.Band (-1) := by
  have h := (fringe_shade (-1)).holAt table.cozy hz
  filter_upwards [below h,below holAt_height,table.cozy.around hz] with y d e hy n
  have a := low_support (by karith) (left_ne_zero_of_mul n)
  have b := tint_support (by karith) (right_ne_zero_of_mul n)
  rw [shade_one hy (by karith) b] at d
  have k : shade (-1) z ≠ 0 := by karith [(abs_le.mp d).2]
  exact ⟨by unfold Opened; karith [a,(abs_le.mp e).2],
    (Booth.band_iff Aria.scale_pos (by rw [abs_neg,abs_one]; karith)).mpr
      (tint_support (by karith) k)⟩

/-! ### Final window and storage -/

abbrev finale : Note := { key with e := 1, aperture := by rw [abs_one]; karith }

theorem reserve : Reserve (0 : K) 1 :=
  ⟨⟨by karith, low_coin (by karith)⟩,finale.aperture⟩

/-- Definitive region where we'll need the optical solution. -/
def Target (z : TS K) := z ∈ booth.Rink (-1/4)

theorem quarter_ok : |(-1/4:K)| ≤ 2 := abs_le.mpr ⟨by karith,by karith⟩

namespace Target
variable (h : Target z)
include h

theorem fits : (fine (-1/4)).Fits booth true z :=
  (Booth.band_iff Aria.scale_pos quarter_ok).mp h.1

theorem finale_ok : finale.desk.Hole z :=
  .of_fit (h.fits.mono (fine_broad (by karith) (by change 1 ≤ _; karith)) (by karith))

theorem hole : table.Hole z := h.finale_ok.mono reserve.le

theorem high : 9.75 ≤ height z :=
  le_trans (by karith) ((lane_iff h.hole).mp h.2)

theorem opened : Opened z := le_trans (by karith) h.high

theorem masked : mask z = 1 := by
  rw [mask,shade_one h.hole (by karith) (h.fits.west (fine_ok quarter_ok)),mul_one]
  exact low_one (by karith) (le_trans (by karith) h.high)

end Target

/-- Storing optical amplitudes. -/
def save (f : TS K → K) (z : TS K) :=
  visor (broad 0) (foldOpt z) * f (foldOpt z)

theorem save_eq (f) (hz : finale.desk.Hole z) : save f z = f z := by
  have b := finale.desk.box hz
  have room := reserve.toRoom.rear
  rw [save,b.fold,visor, tint_one (by karith)
    ((broad_in reserve.toRoom.front.lt.le).mono (by unfold halfway; karith))
    b (hz.at_fit room.lt room.low), one_mul]

private theorem comp_right {I I₀ : Type} [Reps I I₀] {P : Pad I} {p : ℝ}
    {Q : Pad (TS K)} {f : I → TS K → K} (h : Fringe (P.prod Q) p (Function.uncurry f))
    {g} (k : Q.Map Q g) :
    Fringe (P.prod Q) p (fun x => f x.1 (g x.2)) :=
  h.comp (Pad.Map.id.fst.pair (k.comp Pad.Map.id.snd))

theorem fringe_save {I I₀ : Type} [Reps I I₀] {P : Pad I} {p : ℝ}
    {f} (h : Fringe (P.prod plate) p (Function.uncurry f)) :
    Fringe (P.prod table.total.pad) p (fun x => save (f x.1) x.2) := by
  have c : Hem table.total.pad plate.s 0 (visor (broad 0)) :=
    ⟨fringe_visor _,fun _ hn => not_ne_iff.mp fun g =>
      hn (Booth.Thick.of_fit (tint_support (by karith) g))⟩
  have k : (P.prod table.total.pad).cut (Prod.snd ⁻¹' plate.s) ≤ P.prod plate :=
    fun _ hg => ⟨hg.plot, fun _ ht => ⟨(hg.maps ht).1.1,(hg.maps ht).2⟩⟩
  have a := (c.comp Pad.Map.id.snd).mul_cut (h.restrict k)
    (Desk.still.preimage Pad.Map.id.snd)
  have g : table.total.pad.Map table.total.pad foldOpt :=
    (Fee.id.fold table.rates.nonneg).map (mapsTo_univ ..)
  exact comp_right (f := fun i z => visor (broad 0) z * f i z)
    (a.toFringe.mono (zero_add _).ge) g

theorem save_tiles {f} (h : ∀ ⦃m z⦄, Pair m z → f (m.act z) = m.l * f z) :
    Tiles booth.optPer (save f) := by
  suffices s : ward.Sym (fun z => visor (broad 0) z * f z) from
    (s.tiles dawn.cover).wrap booth.wrap_opt
  intro t φ v z
  dsimp only
  have d := slide_drift t φ
  unfold visor
  rw [tint_add _ _ _ _ d]
  by_cases e : visor (broad 0) z = 0
  · unfold visor at e; rw [e,zero_mul,zero_mul]
  have hz : table.Hole z := .of_fit (tint_support (by karith) e)
  have eq := h ⟨.shift v,hz,by rw [Motion.act_shift]; exact hz.drift d⟩
  rw [Motion.act_shift, show (Motion.shift t φ).l = 1 from rfl, one_mul] at eq
  rw [eq]

/-! ### The seat and its motion -/

abbrev frame (z : TS K) := polarJac z.loc

theorem fringe_frame : Fringe plate 0 frame :=
  let p := (fees.lon.mono (by price [])).vector (fees.rad.mono width_pos.le)
    (fees.y.mono width_pos.le)
  ((Light.event (.const 0) p).polarJac le_rfl (fun _ hz => (table.well _ hz).r)).fringe

theorem as_deck {t φ} (h : ward t φ) : Slides booth.trueOpt (slide t φ) :=
  dawn.setup.ticks ▸ Ward.deck_slide h

theorem even_frame : Even frame := by
  rintro _ z ⟨(⟨h⟩|_),-,-⟩
  · rw [Motion.act_shift]; exact Ticks.jac_shift (as_deck h) _
  rw [Motion.act_scale]; rfl

theorem even_seat {X : Type} {f : KV 4 → X} (h : Tiles booth.trueSpace f) :
    Even (fun z => f (seat z)) := by
  rintro _ z ⟨(⟨g⟩|_),-,-⟩
  · dsimp only [seat]
    rw [Motion.act_shift,Ticks.seat_shift (as_deck g)]
    exact h (Ticks.space_shift (as_deck g)) _
  rw [Motion.act_scale]; rfl

def spot (v : K) (z : TS K) :=
  z.2.1 1 • unit v (z.2.1 2)

theorem seat_eq (z) :
    seat z = ktx (booth.m*z.1) (booth.m • spot (z.2.1 0) z) := by
  rw [ktx_smul]; rfl

def leap (z y : TS K) :=
  (booth.m * (y.1-z.1), y.2.1 0 - z.2.1 0,
    (z.2.1 1)⁻¹ • (spot (z.2.1 0) y - spot (z.2.1 0) z))

private theorem rot_spot (t r v w : K) (z : TS K) :
    rot w (ktx t (r • spot v z)) = ktx t (r • spot (w+v) z) := by
  funext i
  fin_cases i
  · exact Eq.refl t
  · change _ * (r * (_ * (_ * _))) - _ * (r * (_ * (_ * _))) = r * (_ * (_ * K.cos (w+v)))
    rw [K.cos_add]
    karith
  · change _ * (r * (_ * (_ * _))) + _ * (r * (_ * (_ * _))) = r * (_ * (_ * K.sin (w+v)))
    rw [K.sin_add]
    karith
  exact Eq.refl (r * (z.2.1 1 * K.sin (z.2.1 2)))

theorem leap_eq (hz : table.Hole z) (y) :
    Voice.path (seat z) (leap z y) = seat y := by
  have h : seat z 0 = booth.m*z.1 := rfl
  have n : z.2.1 1 ≠ 0 := by karith [(radial hz).1]
  rw [Voice.path,h,srad_eq hz,seat_eq,ksp_ktx,seat_eq]
  dsimp only [leap]
  rw [mul_sub,add_sub_cancel,smul_smul,mul_inv_cancel_right₀ n,smul_sub,
    add_sub_cancel,rot_spot,sub_add_cancel]

theorem size_value : ExactPrice (s 800) booth.m := by
  rw [Aria.Sound.m_eq]
  exact .mon _

theorem spot_star {v} {p : ℝ} (hp : 0 ≤ p) (h : p ≤ Aurora.width) (a : Light plate p v) :
    Star plate p (fun z => spot (v z) z) :=
  ((fees.rad.mono h).star (fun _ hz => (table.well _ hz).r)).scale
    (a.unit (fees.y.mono h) hp)

theorem leap_move {g} (h : plate.Path g) :
    Arc (fun t => leap (g 0) (g t)) ∧ MapsTo (fun t => leap (g 0) (g t)) delta Aria.motion := by
  have a := (spot_star width_pos.le le_rfl (.const ((g 0).2.1 0))).toLight
  refine ⟨((Arc.const _).mul ((fees.t.arc h).sub (.const _))).pair
    (((fees.lon.arc h).sub (.const _)).pair
      ((Arc.const _).smul ((a.arc h).sub (.const _)))),fun t ht =>
      ⟨size_value.price.mul_high (fees.t.change h ht), (fees.lon.change h ht).mono (by price []),
        ?_⟩⟩
  have l : Low 0 ((g 0).2.1 1) := low_coin (by karith [(radial h.zero).1])
  exact (l.inv.smul_high (a.change h ht)).mono (by rw [neg_zero,zero_add])

theorem slow_arc {B : Type} [Arcs B] {g} (h : plate.Path g) {f : KV 4 → B}
    (s : Hol (fun a => f (Voice.path (seat (g 0)) a)) Aria.motion) :
    Arc (fun t => f (seat (g t))) :=
  (s (leap_move h).1 (leap_move h).2).congr (fun _ _ => congrArg f (leap_eq h.zero _))

theorem seat_light : Light plate echoRate seat := by
  rw [funext seat_eq]
  have v := size_value.price.mono (show 0 ≤ (s 800:ℝ) by price [])
  exact (fees.t.const_mul v).event (((Star.const v).scale
    (spot_star le_rfl width_pos.le (fees.lon.mono (by price [])))).toLight.mono echo_sign.le)

theorem seat_hol (hz : table.Hole z) : HolAt seat z :=
  ⟨_,fun _ hg k => seat_light.arc (table.cozy.path hz hg (fun _ ht => table.cozy.disc hz (k ht)))⟩

abbrev rim := plate.cut ledge

/-- Transfer a family from its space-time cache to the rim. -/
theorem rim_stored {I I₀ B B₀ : Type} [Reps I I₀] [Reps B B₀] [Arcs B] [Prices B]
    {U : Set I} {p r period} {f : I → KV 4 → B}
    (h : StoredOn U p r period f)
    (s : ∀ i ∈ U, ∀ z ∈ rim.s, Hol (fun a => f i (Voice.path (seat z) a)) Aria.motion) :
    Fringe ((Pad.loose U).prod rim) p (fun x => f x.1 (seat x.2)) where
  lift :=
    h.lift.comp (LiftsOn.id.fst.pair (seat_light.lift.comp LiftsOn.id.snd (fun _ hx => hx.2.1)))
      (fun _ hx => ⟨hx.1,mem_univ _⟩)
  price hx := h.price _ hx.1 _
  arc {g} k :=
    let v : rim.Path (fun t => (g t).2) :=
      ⟨k.plot.2,fun _ ht => (k.maps ht).2⟩
    (slow_arc (Pad.cut_le v) (s _ k.zero.1 _ k.zero.2)).congr
      (fun _ ht => congrArg (f · _) (k.plot.1 _ ht).symm)

end

/-!
## Putting the phases back in

AdS launch: validity test for reading the optical residuals
of the preparation in seed/cache format. We work pointwise.
Assume the stored fields agree: at low frequency, phases,
and geometric and optical amplitudes (the last on a germ).
Then the soft residual agrees; the same holds on a line in
the imaginary or real wave direction, **rotated** by the phase.
This gives agreement of leg residuals up to rotation, and of
the means (the rotation cancels for the conjugate correction).
-/

section

variable [GenericTheory] [IntegrationTheory]

open scoped Matrix

/-! ### Two components -/

def slice {X Y : Type} [Tint X Y] (s : Bool) : X → Y :=
  bif s then Tint.im else Tint.re

def mix {X : Type} [AddCommGroup X] [Module K X] (s : Bool) (t : K) (x y : X) :=
  K.cos t • x - (quarter s * K.sin t) • y

theorem slice_turn {X Y : Type} [Tint X Y] [SMul KC X] [AddCommGroup Y] [Module K Y]
    [Tint.Turns X Y] (s : Bool) (t : K) (x : X) :
    slice s (KC.phase t • x) = mix s t (slice s x) (slice (!s) x) := by
  cases s <;> simp [slice,mix,Tint.im_cmul,Tint.re_cmul,quarter]

section
variable {z : TS K} {t : TS K → K} {f : Bool → TS K → K}
  (h : HolAt t z) (k : ∀ s, HolAt (f s) z)

def spin (s : Bool) (t : TS K → K) (f : Bool → TS K → K) (z : TS K) :=
  mix s (t z) (f s z) (f (!s) z)

include h k

theorem spin_grad (s : Bool) : gradTS (spin s t f) z =
    mix s (t z)
      (gradTS (f s) z - (quarter s * f (!s) z) • gradTS t z)
      (gradTS (f (!s)) z - (quarter (!s) * f s z) • gradTS t z) := by
  have a (u) : difZ (spin s t f) z u =
      mix s (t z)
        (difZ (f s) z u - (quarter s * f (!s) z) * difZ t z u)
        (difZ (f (!s)) z u - (quarter (!s) * f s z) * difZ t z u) := by
    refine ((((h.hasDifZ u).cos.mul ((k s).hasDifZ _)).sub
      (((HasDifZ.const (quarter s)).mul (h.hasDifZ _).sin).mul
        ((k (!s)).hasDifZ _))).difZ).trans ?_
    cases s <;> simp [mix,quarter] <;> karith
  exact Prod.ext (a _) (Prod.ext (funext fun _ => a _) (funext fun _ => a _))

theorem spin_hol (s) : HolAt (spin s t f) z :=
  ((HolAt.comp ⟨_,hol_cos _⟩ h).mul (k s)).sub
    (((HolAt.const _).mul (HolAt.comp ⟨_,hol_sin _⟩ h)).mul (k (!s)))

end

def projectM (z : TS K) : Sq 4 K →ₗ[K] Sq 4 K where
  toFun := Porch.polarForm z
  map_add' _ _ := by simp only [Porch.polarForm, mul_add, add_mul]
  map_smul' _ _ := by simp only [Porch.polarForm, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

theorem price_mix {p : ℝ} {x y : K} (h : Price p x) (k : Price p y) (s t) :
    Price p (mix s t x y) :=
  (((Price.cos t).mul h).mono (zero_add _).ge).sub
    ((((price_quarter s).mul (.sin t)).mul k).mono (by rarith))

/-! ### The definitive window -/

/-- Mapping to target variables here still goes to the definitive window. -/
theorem definitive {z} (hz : finale.desk.Hole z) {j} (hj : Price fee j) :
    finale.desk.Deep (there z j) := by
  have a := (Tor.now (a := finale) (room (by change _ ≤ 1; karith))).script.cast.maps hz
  have g : Price fee (dx j.2.2.2) := Price.zero.pair (hj.snd.snd.snd.pair .zero)
  exact finale.desk.cozy.sub a (finale.desk.cozy.disc a (mem_disc.mpr (by
    unfold there
    rw [add_sub_cancel_left]
    exact g.high fee_width)))

namespace Front

variable (d : Front (Label K)) (x : Trial (Label K)) (z : TS K)
  (t : Seed K) (w : Cache K KC)

/-- Validation at a point. -/
structure Valid : Prop where
  here : finale.desk.Hole z
  ready : d.Ready
  run : d.Try x
  metric : t.optMetric z = Aria.sky z.loc + d.change z
  gen : t.a =ᶠ[nhdsZ z] A₀+x.gen
  target : ∀ y, finale.desk.Deep y → t.target t.hi y = (H₀+x.target) y
  phase : ∀ l ∈ d.μ.set, ∀ b, ∀ᶠ y in nhdsZ z,
    2*K.pi * w.phase l (t.seat y) b = d.phase b l y
  geom : ∀ l ∈ d.μ.set, ∀ b s, Porch.polarForm z (slice s (evenM (w.geom l (t.seat z) b))) =
    d.geom b s l z
  amp : ∀ l ∈ d.μ.set, ∀ b s, ∀ᶠ y in nhdsZ z,
    slice s (w.light l y b) = x.amp b s l y

/-- Inputs, line, and directions as used in the cache. -/
abbrev Input := (KV 4 → Sq 4 K) × (TS K → K)
abbrev center : Input := (t.g,t.a)
abbrev op (u : Input) := t.kl u.1 u.2 t.hi z
abbrev dir (l : Label K) (b s : Bool) : Input := slice s (w.dg l b, w.da t.toTicks l b)
abbrev played (l : Label K) (b s : Bool) : J :=
  mix s (d.phase b l z) (d.strike x b s l z) (d.strike x b (!s) l z)

namespace Valid

variable {d x z t w} (v : d.Valid x z t w)
include v

theorem here₀ : table.Hole z := v.here.mono reserve.le

theorem jet_cost : Price fee (d.jet x z) := (v.ready.domain v.run).price v.here₀

theorem agree (u : Input) (j : J) (hj : Price fee j)
    (a : projectM z (u.1 (t.seat z)) = Aria.sky z.loc + j.1)
    (b : gradTS u.2 z = gradTS A₀ z + j.2) :
    op z t u = eval z x.target j := by
  have p : z.2.2 + (gradTS u.2 z).2.1 = physical A₀ z + j.2.2.1 := by
    rw [b,physical,add_assoc]; rfl
  have y : (z.1,z.2.1+(gradTS u.2 z).2.2,z.2.2) = there z j :=
    Prod.ext (add_zero _).symm (Prod.ext (by rw [b]; exact (add_assoc ..).symm) (add_zero _).symm)
  unfold op Booth.kl Booth.klAlg
  dsimp only
  rw [p,y,b,v.target _ (definitive v.here hj)]
  change OpticK.root (projectM z (u.1 (t.seat z))) _ + _ - _ = _
  rw [a]; rfl

theorem hol_old : HolAt A₀ z := dawn.script.hol (v.here₀.flat table.look)

theorem hol_gen : HolAt x.gen z := v.run.ribbon.holAt table.cozy v.here₀

theorem hol : HolAt t.a z := (v.hol_old.add v.hol_gen).congr v.gen.symm

theorem gradient : gradTS t.a z = gradTS A₀ z + (d.jet x z).2 :=
  (grad_congr v.gen).trans (gradTS_add v.hol_old v.hol_gen)

theorem opt : t.opt z = d.soft x z :=
  v.agree (center t) _ v.jet_cost v.metric v.gradient

theorem safe {r} (hr : 0 < r) : t.OptSafe (mon r) z := by
  have g : Gate (t.optMetric z) (z.2.2 + (gradTS t.a z).2.1) := by
    rw [v.metric,v.gradient]
    simp only [Prod.snd_add,Prod.fst_add]
    rw [← add_assoc]
    exact gate v.here₀ v.jet_cost
  have c := (definitive v.here v.jet_cost).crown
  have e : z.2.1 + (gradTS t.a z).2.2 = (there z (d.jet x z)).2.1 := by
    rw [v.gradient]; exact (add_assoc ..).symm
  have small {a : K} (l : Low 0 a) : mon r ≤ |a| :=
    (le_abs_self _).trans (((Price.mon _).high hr).abs_lt l).le
  refine ⟨small g.det.low, small g.upper.low, ?_, ?_⟩
  · rw [Seed.optCos,e]
    exact small c.cos_low
  · rw [← abs_of_pos (show 0 < t.discr z from g.pos)]
    exact small g.disc_price.low

section
variable {l} (hl : l ∈ d.μ.set) (b s : Bool)
include hl

theorem dir_metric :
    projectM z ((dir t w l b s).1 (t.seat z)) = (d.played x z l b s).1 := by
  have f j : projectM z (slice j (evenM (w.geom l (t.seat z) b))) = _ := v.geom l hl b j
  rw [show (dir t w l b s).1 (t.seat z) = slice s (w.dg l b (t.seat z)) by cases s <;> rfl]
  rw [Cache.dg,KC.wave,of_eventually_nhdsZ (v.phase l hl b),slice_turn,mix,map_sub,
    map_smul,map_smul,f,f]; rfl

theorem dir_mode : (dir t w l b s).2 =ᶠ[nhdsZ z] spin s (d.phase b l) (fun j => x.amp b j l) := by
  filter_upwards [v.amp l hl b s,v.amp l hl b (!s),v.phase l hl b] with y a c p
  rw [show (dir t w l b s).2 y = slice s (w.da t.toTicks l b y) by cases s <;> rfl]
  rw [Cache.da,KC.wave,p,← smul_eq_mul,slice_turn,a,c]; rfl

theorem wave_hol : HolAt (d.phase b l) z :=
  (v.ready.wave_at hl b).holAt table.cozy v.here₀

theorem amp_hol : HolAt (x.amp b s l) z :=
  (v.run.amp.ribbon hl b s).holAt table.cozy v.here₀

theorem dir_hol : HolAt (dir t w l b s).2 z :=
  (spin_hol (v.wave_hol hl b) (v.amp_hol hl b) s).congr (v.dir_mode hl b s).symm

theorem dir_grad : gradTS (dir t w l b s).2 z = (d.played x z l b s).2 := by
  rw [grad_congr (v.dir_mode hl b s),spin_grad (v.wave_hol hl b) (v.amp_hol hl b)]
  cases s <;> rfl

theorem line : ∀ᶠ a : K in nhdsZ 0,
    op z t (center t + a • dir t w l b s) =
    eval z x.target (d.jet x z + a • d.played x z l b s) := by
  filter_upwards [(limZ_line (d.jet x z) (d.played x z l b s)).tendsto.eventually
    (cozy.around v.jet_cost)] with a ha
  refine v.agree _ _ ha ?_ ?_
  · change projectM z (t.g (t.seat z) + a • (dir t w l b s).1 (t.seat z)) = _
    rw [map_add,map_smul, v.dir_metric hl]
    change t.optMetric z + _ = _
    rw [v.metric,add_assoc]; rfl
  · change gradTS (t.a + a • (dir t w l b s).2) z =
      _ + ((d.jet x z).2 + a • (d.played x z l b s).2)
    rw [gradTS_linear v.hol (v.dir_hol hl b s), v.gradient,v.dir_grad hl,add_assoc]

theorem single :
    slice s (w.optLeg t l b z) =
    mix s (d.phase b l z) (d.leg x b s l z) (d.leg x b (!s) l z) := by
  have e : slice s (w.optLeg t l b z) = difZ (op z t) (center t) (dir t w l b s) := by
    cases s
    · exact Tint.re_pack ..
    · exact Tint.im_pack ..
  have h := v.ready.regular v.run v.here₀
  rw [e,difZ_congr_line (v.line hl b s),played,mix,
    h.difZ_dir_sub,h.difZ_dir_smul,h.difZ_dir_smul]
  rfl

theorem double :
    difZ (fun y => difZ (op z t) y (dir t w l b s)) (center t) (dir t w l b s) =
    duo z x.target (d.jet x z) (d.played x z l b s) :=
  (dif2_congr ((v.line hl b s).mono (fun _ e => e.trans (one_mul _).symm))).trans (one_mul _)

theorem leg_price {p} (h : ∀ s, Price p (d.leg x b s l z)) :
    Price p (w.optLeg t l b z) := by
  have k s : Price p (slice s (w.optLeg t l b z)) := by
    rw [v.single hl]
    exact price_mix (h _) (h _) _ _
  exact Tint.price_iff.mpr ⟨k false,k true⟩

theorem sum_duo :
    duo z x.target (d.jet x z) (d.played x z l b false) +
    duo z x.target (d.jet x z) (d.played x z l b true) =
    d.cross x b false l z + d.cross x b true l z := by
  simp [played,mix,quarter]
  exact duo_turn (v.ready.regular v.run v.here₀) _ _ ((add_comm ..).trans (K.sin_sq_add_cos_sq _))

end

theorem optMean {c : Catalyst K} (e : c.labels t.beats = d.μ) :
    w.optMean t c z = d.mean x z := by
  rw [Cache.optMean, e]
  refine congrArg₂ (·+·) v.opt (integralZ_congr fun l hl =>
    Finset.sum_congr rfl fun b _ => ?_)
  exact (congrArg₂ (·+·) (v.double hl b false) (v.double hl b true)).trans (v.sum_duo hl b)

theorem off {l b} (hl : l ∈ d.μ.set) (g : d.Blank b l z) :
    w.da t.toTicks l b z = 0 := by
  have h s : slice s (w.light l z b) = 0 := (of_eventually_nhdsZ (v.amp _ hl b s)).trans
    (v.run.amp.off v.here₀ hl g s)
  rw [Cache.da,show w.light l z b = 0 by
    exact Tint.ext ((h false).trans Tint.re_zero.symm) ((h true).trans Tint.im_zero.symm),
    mul_zero]

end Valid
end Front

end

/-!
## Preparing the optical input

AdS launch. Transfer from the seed/cache data to slow fields
on the fixed window for optical Picard. Verify the approximate
phase divisor by the nominal ray controls:
a wave is supported where the phase gradient is close to frequency
times the pencil covector. The latter sees the optical velocity
with radial contribution small; in leading order only time contributes.
As a result a constant rate per label already gives the sign and
a good approximate divisor.
-/

section

variable [GenericTheory] [IntegrationTheory] [PorchTheory] [Catalyst.Theory]
  [Wave.Loom] [Wave.Pr.Dress] [Screen.Beacon] [Lens] [Wire]
  [Nest] [Foundry] [Foundry.Minted] [Nest.OK] [Aria.OK]

open scoped Matrix
open Aria (booth)

structure Quota (r : ℝ) (k : ℕ) : Prop where
  many : (1000:ℝ) ≤ k
  large : 10 ≤ r
  ample : 10*(fee+1) ≤ r
  loss : Basis.loss ≤ r
  rate : faceRate ≤ Check.rate true r
  beats : (s 885:ℝ) ≤ r*σG
  size : (s 800:ℝ) ≤ r/10

theorem plenty : ∀ᶠ k in atTop, ∀ᶠ r in atTop, Quota r k := by
  filter_upwards [eventually_ge_atTop 1000] with k hk
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop (10*(fee+1)),
    eventually_ge_atTop Basis.loss, eventually_ge_atTop (faceRate/(σG/2000)),
    eventually_ge_atTop ((s 885:ℝ)/σG),eventually_ge_atTop ((s 800:ℝ)*10)]
    with r a b c d e f
  exact ⟨by exact_mod_cast hk,a,b,c,(div_le_iff₀ (by positivity : 0 < σG/2000)).mp d,
    (div_le_iff₀ (by positivity)).mp e, by rarith [f]⟩

structure Session where
  r : ℝ
  k : ℕ
  t : Seed K
  w : Cache K KC
  c : Catalyst K
  amber : Amber t w c r k
  quota : Quota r k

variable {z : TS K} {l : Label K} {b : Bool}

namespace Session

variable (D : Session)

abbrev B := D.k * D.r / 100

def δ (z : TS K) : Sq 4 K :=
  Porch.polarForm z (D.t.g (seat z)) - Aria.sky z.loc

def front : Front (Label K) where
  r := D.r
  B := D.B
  μ := D.c.labels D.t.beats
  change z := step z • D.δ z
  phase b l z := step z * (2*K.pi * D.w.phase l (seat z) b)
  geom b s l z := mask z • Porch.polarForm z (slice s (evenM (D.w.geom l (seat z) b)))
  note l := (2*K.pi*booth.m * D.c.labelHz D.r l)⁻¹

abbrev labels := D.front.μ.set

theorem finite : D.front.μ.Finite := by
  change (gridBoxZ _ _).Finite
  infer_instance

theorem nest : D.t = { Nest.seed with
    cloth := D.t.cloth, charge := D.t.charge,
    ink := D.t.ink, pot := D.t.pot } := by
  have h := D.amber.fixed
  rw [Foundry.Minted.eq_stoke] at h
  exact h

theorem base : D.t.toBooth = Nest.seed.toBooth := by rw [D.nest]

theorem pact : D.t.pact = Actual.pact :=
  (congrArg Seed.pact D.nest).trans Nest.OK.pact

theorem pen : D.t.pen = Nest.seed.pen := by rw [D.nest]; rfl

theorem setup : SetUp D.t.toBooth := D.base.symm ▸ Nest.OK.booth

theorem ticks : D.t.toTicks = booth.toTicks := D.setup.ticks

theorem rink (h : z ∈ D.t.Rink (-1/4)) : Target z := by
  rw [show D.t.toBooth = _ from D.setup] at h
  exact h

theorem rim_here (h : z ∈ rim.s) : seat z ∈ ring D.t := by
  rw [ring,D.ticks]
  exact ⟨on_lane h.1 h.2,small_seat h.1⟩

theorem even {X : Type} {f : KV 4 → X} (h : Tiles D.t.spacePer f) :
    Even (fun z => f (seat z)) := by
  rw [D.ticks] at h
  exact even_seat (fun _ s => h (booth.space_true.trans s))

theorem pos : 0 < D.r := by rarith [D.quota.large]

theorem room : 10*D.r ≤ D.B := by unfold B; rarith [D.quota.many*D.pos]

theorem kit : D.c.Kit D.t.beats D.r := by
  apply Catalyst.Theory.kit D.amber.catalyst D.pos
  · rw [D.ticks]
    exact (Aria.Sound.frugal.data.apply 8).mono (neg_le_neg D.quota.beats)
  rw [D.ticks,show booth.beats = booth.beats/2+booth.beats/2 by ring]
  exact Aria.Sound.ticks.beats_int.add Aria.Sound.ticks.beats_int

theorem low_hz (hl : l ∈ D.labels) : Low (-D.r) (D.c.labelHz D.r l) :=
  (D.kit.label hl).slotFacts.hz_low l.leaf

end Session

theorem sky_here (h : z ∈ rim.s) :
    Aria.sky z.loc = Porch.polarForm z (Nest.seed.g (seat z)) := by
  rw [Nest.OK.metric _ (on_realm h.1 h.2)]
  have e := Aria.OK.agrees _ (Aria.yard key.aperture h.1)
  rw [← Aria.Sound.m_eq] at e
  exact e (on_realm h.1 h.2)

theorem lap_value : ExactPrice 0 (2*K.pi) :=
  ⟨(show Price 0 (10:K) from .ofNat 10).of_abs_le
    (by rw [abs_of_pos (by karith [pi_bounds.1]),abs_of_pos (by karith)]; karith [pi_bounds.2]),
    low_coin (by karith [pi_bounds.1])⟩

theorem half_price : Price 0 ((2:K)⁻¹) :=
  (low_coin (x := 2) (by karith)).inv.mono (neg_zero (G := ℝ)).ge

theorem even_fringe {I I₀ : Type} [Reps I I₀] {P : Pad I} {p : ℝ}
    {f : I → Sq 4 KC} (h : Fringe P p f) (s) :
    Fringe P p (fun i => slice s (evenM (f i))) := by
  have a : Price 0 ((2:KC)⁻¹) := by simpa using half_price.ofK
  have g : Fringe P p (fun i => evenM (f i)) :=
    ((Fringe.const a).smul (h.add h.transpose)).mono (zero_add _).ge
  cases s
  · exact .matrix fun i j => (g.entry i j).re
  exact .matrix fun i j => (g.entry i j).im

namespace Session
variable (D : Session)

theorem price_transpose {m : Sq 4 K} {p : ℝ} (h : Price p m) :
    Price p mᵀ := fun i j => h j i

theorem total : 90*D.B = 0.9*D.k*D.r := by unfold B; ring

theorem close_g (x) : Price (90*D.B) (D.t.g x - Nest.seed.g x) := by
  have h := D.amber.close.cloth x
  rw [Foundry.Minted.eq_stoke] at h
  rw [D.total,Seed.g,Seed.g,evenM,evenM,← smul_sub, add_sub_add_comm,
    ← Matrix.transpose_sub]
  exact (half_price.smul (h.add (price_transpose h))).mono (zero_add _).ge

/-! ### Fringe on the window -/

theorem fringe_g :
    Fringe rim (Check.softPrice true D.r) (fun z => D.t.g (seat z)) where
  lift := by
    have f := D.amber.ready.cloth.lift
    have t : LiftsOn (fun x => (D.t.cloth x)ᵀ) univ :=
      .matrix fun i j => f.entry j i
    exact ((LiftsOn.const _).smul (f.add t)).comp
      (seat_light.lift.mono (show rim.s ⊆ plate.s from fun _ h => h.1)) (mapsTo_univ ..)
  price {z} _ :=
    let h := D.amber.ready.cloth.price (seat z)
    (half_price.smul (h.add (price_transpose h))).mono (zero_add _).ge
  arc := fun g => slow_arc (Pad.cut_le g) (D.amber.slow _ (D.rim_here g.zero))

theorem soft_sign : Check.softPrice true D.r ≤ 0 := by
  unfold Check.softPrice; rw [Bool.cond_true]
  exact mul_nonpos_of_nonneg_of_nonpos D.pos.le (neg_nonpos.mpr (by positivity))

theorem delta_price (h : z ∈ rim.s) :
    Price (90*D.B) (D.δ z) := by
  rw [δ,sky_here h,Porch.polarForm,Porch.polarForm,← sub_mul,← mul_sub]
  have p := fringe_frame.price h.1
  exact (((price_transpose p).matMul (D.close_g _)).matMul p).mono (by rarith)

theorem delta_ok : Fringe rim (90*D.B) D.δ := by
  have j : Fringe rim 0 frame := fringe_frame.cut
  have a := (((j.transpose.matMul D.fringe_g).matMul j).mono
    (by rw [zero_add,add_zero])).sub ((key.sky.mono D.soft_sign).cut)
  exact ⟨a.lift,D.delta_price,a.arc⟩

theorem metric : Fringe plate (90*D.B) D.front.change :=
  (hem_step.smul_cut D.delta_ok still_ledge).toFringe.mono (zero_add _).ge

theorem even_g : Even (fun z => D.t.g (seat z)) :=
  D.even fun _ h x => congrArg evenM (D.amber.ready.cloth.tile h x)

theorem even_delta : Even D.δ := by
  intro m z p
  have e : D.t.g _ = _ := D.even_g p
  have j := even_frame p
  unfold frame at j
  rw [δ,Porch.polarForm,j,e,sky_act p.sails p.first]
  rfl

theorem even_metric : Even D.front.change :=
  fun _ _ p => congrArg₂ (· • ·) (even_rail 9.55 p) (D.even_delta p)

theorem cut :
    D.front.bank.cut (Prod.snd ⁻¹' ledge) ≤ D.front.tags.prod rim :=
  fun _ h => ⟨h.plot,fun _ ht => ⟨(h.maps ht).1.1,(h.maps ht).1.2,(h.maps ht).2⟩⟩

theorem phase (b) : Fringe D.front.bank (-2*D.r) (Function.uncurry (D.front.phase b)) :=
  let g := (rim_stored D.amber.phase (fun _ hl _ hz =>
    D.amber.phase_slow hl _ (D.rim_here hz))).apply b
  ((hem_step.comp .right).mul_cut (((Fringe.const lap_value.price).mul g).restrict D.cut)
    (still_ledge.preimage .right)).toFringe.mono
      (by unfold Check.phasePrice; rw [Bool.cond_true]; rarith [D.pos])

theorem geom (b s) : Fringe D.front.bank (98*D.B) (Function.uncurry (D.front.geom b s)) :=
  let g := (rim_stored D.amber.geom (fun _ hl _ hz =>
    D.amber.geom_slow hl _ (D.rim_here hz))).apply b
  let j : Fringe (D.front.tags.prod rim) 0 (fun x => frame x.2) := fringe_frame.cut.right
  let a := (j.transpose.matMul (even_fringe g s)).matMul j
  ((hem_mask.comp .right).smul_cut (a.restrict D.cut)
    (still_ledge.preimage .right)).toFringe.mono (le_of_eq (by unfold B; ring))

theorem even_phase (hl : l ∈ D.labels) (b) : Even (D.front.phase b l) := by
  intro m z p
  have e : D.w.phase _ _ = _ := D.even (D.amber.phase.tile l hl) p
  dsimp only [front,step]
  rw [even_rail _ p,e]

theorem even_geom (hl : l ∈ D.labels) (b s) : Even (D.front.geom b s l) := by
  intro m z p
  have e : D.w.geom _ _ = _ := D.even (D.amber.geom.tile l hl) p
  have j := even_frame p
  unfold frame at j
  dsimp only [front,Porch.polarForm]
  rw [even_mask p,e,j]

theorem divisor (hl : l ∈ D.labels) :
    Low (-(9/10*D.r)) (2*K.pi*booth.m * D.c.labelHz D.r l) :=
  ((lap_value.low.mul size_value.low).mul (D.low_hz hl)).mono (by rarith [D.quota.size])

theorem rate : Fringe D.front.tags (9/10*D.r) D.front.note where
  price h := ((D.divisor h).inv).mono (neg_neg _).ge
  lift := ((LiftsOn.const _).mul D.kit.hz).inv (fun _ hl => (D.divisor hl).ne_zero)
  arc {g} h := (Arc.const (D.front.note (g 0))).congr
    (fun _ ht => congrArg D.front.note (h.plot _ ht).symm)

theorem chord_int (hl : l ∈ D.labels) : IntK l.slot.chord :=
  (D.kit.label hl).slotFacts.chord.1 ()

end Session

/-! ### Nominal ray at a potential wave -/

theorem slack_price : Price 10 booth.slack := Aria.Sound.slack_eq.symm ▸ Price.mon _

theorem slack_bound : booth.slack ^ 10 ≤ booth.slack ^ 5 :=
  pow_le_pow_of_le_one Aria.Sound.ticks.slack_pos.le
    (by karith [Aria.Sound.ticks.slack_le]) (by decide)

theorem breeze : Porch.Breeze booth.toTicks := by
  refine ⟨Aria.Sound.ticks,Aria.Sound.tiny,?_⟩
  have l : Low 0 ((1/10:K) ^ (1000:ℕ)) :=
    (low_coin (x := 1/10) (by karith)).pow _ |>.mono (mul_zero _).le
  have v := (slack_price.high (by rarith)).abs_lt l
  rw [abs_of_pos Aria.Sound.ticks.slack_pos,abs_of_pos (by positivity)] at v
  exact v.le

theorem prism : Prism booth A₀ (-1) (booth.slack^5) := by
  have p := Actual.OK.prism
  rw [show Actual.pact.toBooth = _ from dawn.setup] at p
  exact ⟨fun _ h => (p.boost _ h).trans slack_bound,
    fun _ h => (p.time _ h).trans slack_bound,
    fun _ h i => (p.space _ h i).trans slack_bound,
    fun _ h i => (p.mom _ h i).trans slack_bound⟩

theorem safe (h : z ∈ rim.s) (e : z ∈ booth.Band (-1)) :
    Porch.Safe booth.toTicks z (Nest.seed.g (seat z)) (gradTS A₀ z) := by
  apply breeze.safe ⟨le_rfl,by karith⟩ prism e
  constructor
  · unfold Matrix.IsSymm Seed.g evenM
    rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose]
    exact congrArg _ (add_comm ..)
  have p := Nest.OK.poised
  rw [Nest.OK.booth] at p
  have a := p.ann _ (on_realm h.1 h.2) 0 (by decide) Fin.elim0
  rw [iterZ_zero] at a
  exact fun i j => (a i j).trans slack_bound

theorem flight (h : z ∈ rim.s) :
    Porch.Flight z (Nest.seed.g (seat z)) (gradTS A₀ z) (wind z) :=
  let e := dawn.edge key.canvas h.1
  ⟨e.arrow_t,fun i => by rw [← sky_here h]; exact e.arrow_x i⟩

theorem close {q j} (h : booth.Near j (Check.thin true) q) (k : IntK j) :
    booth.Close (-1) q := by
  obtain ⟨i,u,g⟩ := h
  have n := Aria.Sound.ticks
  have p : IntK booth.beats := by
    rw [show booth.beats = booth.beats/2+booth.beats/2 by ring]
    exact n.beats_int.add n.beats_int
  refine ⟨_, k.add (u.mul p),?_⟩
  rw [Ticks.center, add_mul, ← add_assoc, ← sub_sub, mul_assoc, Ticks.step,
    mul_div_cancel₀ _ (by karith [n.beats_ge])]
  exact g.trans (mul_le_mul_of_nonneg_right (by unfold Check.thin; rw [Bool.cond_true]; karith)
    n.pitch_pos.le)

namespace Session
variable (D : Session)

theorem pitch : 0 < D.t.pitch := D.ticks.symm ▸ Aria.Sound.ticks.pitch_pos

theorem q_hol (hz : table.Hole z) (b) :
    HolAt (fun y => D.t.pen.q b (seat y)) z :=
  ((HolAt.id.add
    ((show HolAt D.t.recv (seat z) from ⟨_,D.amber.ready.recv.hol _⟩).apply b)).apply 0).comp
      (seat_hol hz)

theorem near_dq (hl : l ∈ D.labels) (hr : z ∈ rim.s)
    (u : D.t.Here l b (Check.thin true) (seat z)) :
    Porch.NearDQ booth.toTicks (seat z) b (D.t.pen.dq b (seat z)) := by
  rw [Seed.Here,InWindow,D.ticks,D.pen] at u
  rw [D.pen]
  have p := Nest.OK.fair
  rw [Nest.OK.booth] at p
  exact fun i => (p.dq b _ (on_realm hr.1 hr.2)
    (close u (D.chord_int hl)) i).trans slack_bound

theorem widen (u : D.t.Here l b (Check.thin true) (seat z)) :
    D.t.Here l b (Check.wide true) (seat z) :=
  let ⟨_,a,c⟩ := u
  ⟨_,a,c.trans (mul_le_mul_of_nonneg_right
    (by unfold Check.thin Check.wide; simp only [Bool.cond_true]; karith) D.pitch.le)⟩

private theorem where_played (hl : l ∈ D.labels) (hz : table.Hole z) {s}
    (a : D.front.geom b s l z ≠ 0) :
    mask z ≠ 0 ∧ D.t.Here l b 0.5 (seat z) := by
  dsimp only [front] at a
  have e : mask z ≠ 0 := fun k => a (by rw [k,zero_smul])
  refine ⟨e,of_not_not fun u => a ?_⟩
  have hl' : z ∈ ledge := of_not_not fun g => e (hem_mask.vanish hz g)
  rw [D.amber.off hl b _ (D.rim_here ⟨hz,hl'⟩) u,evenM,Matrix.transpose_zero,
    add_zero,smul_zero,show slice s (0 : Sq 4 KC) = 0 by
      cases s
      exact Tint.re_zero
      exact Tint.im_zero,
    Porch.polarForm,mul_zero,zero_mul,smul_zero]

/-- Support controls on any wave germ. -/
theorem active (hl : l ∈ D.labels) (hz : table.Hole z) (g : ¬D.front.Blank b l z) :
    Opened z ∧ z.west ∈ booth.Band (-1) ∧ D.t.Here l b (Check.thin true) (seat z) := by
  by_contra n
  apply g
  filter_upwards [table.cozy.around hz,activated hz,
    below ((D.q_hol hz b).mul (.const D.t.pitch⁻¹))] with y hy h k
  intro s
  by_contra ne
  obtain ⟨m,i,a,u⟩ := D.where_played hl hy ne
  refine n ⟨(h m).1,(h m).2,i,a,?_⟩
  rw [← sub_mul,← div_eq_mul_inv,abs_div,abs_of_pos D.pitch,div_le_iff₀ D.pitch] at k
  rw [Check.thin,Bool.cond_true,abs_le]
  exact ⟨by karith [(abs_le.mp k).2,(abs_le.mp u).1,D.pitch],
    by karith [(abs_le.mp k).1,(abs_le.mp u).2,D.pitch]⟩

theorem dphase (hl : l ∈ D.labels) (hz : table.Hole z) (o : Opened z) (b v) :
    difZ (D.front.phase b l) z v =
    2*K.pi * (D.w.dphase l b (seat z) ⬝ᵥ difZ seat z v) := by
  let f x := D.w.phase l x b
  have k : D.front.phase b l =ᶠ[nhdsZ z] fun y => 2*K.pi * f (seat y) :=
    o.germ.mono fun y hy => by dsimp only [front]; rw [hy,one_mul]
  have h : HolAt f (seat z) :=
    (show HolAt (D.w.phase l) _ from ⟨_,D.amber.phase.hol l hl _⟩).apply b
  rw [difZ_congr k, difZ_times, (((seat_hol hz).hasDifZ v).comp h).difZ]
  congr 1
  conv => lhs; rw [← Finset.univ_sum_single (difZ seat z v),h.difZ_dir_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let a := difZ seat z v i
  change _ = _ * a
  rw [mul_comm,show (Pi.single i a : KV 4) = a • Pi.single i 1 by
    rw [← Pi.single_smul,smul_eq_mul,mul_one],h.difZ_dir_smul]
  rfl

theorem kick (hl : l ∈ D.labels) (hz : table.Hole z) (west : z.2.2 0 = -1)
    (g : ¬D.front.Blank b l z) :
    Price 1 (D.front.note l * difZ (D.front.phase b l) z (wind z) - 1) := by
  obtain ⟨o,e,u⟩ := D.active hl hz g
  rw [west_self west] at e
  have hr : z ∈ rim.s := ⟨hz,o.ledge⟩
  let V := booth.m⁻¹ • difZ seat z (wind z)
  let k := D.w.dphase l b (seat z)
  let a := D.c.labelHz D.r l
  let q := D.t.pen.dq b (seat z)
  have S := safe hr e
  have P : Price 0 V := S.seat (flight hr)
  have Q : Price 1 (q ⬝ᵥ V - 1) :=
    ((slack_price.pow 4).of_abs_le
      ((S.kick (flight hr) (D.near_dq hl hr u)).trans (le_abs_self _))).mono (by norm_num)
  have t : Price (D.r*(2/10)-D.r) (k - a • q) :=
    (D.amber.near hl b _ (D.rim_here hr) (D.widen u)).fst
  have t' : Price ((D.r*(2/10)-D.r)+0) ((k-a • q) ⬝ᵥ V) :=
    Price.sum fun i _ => (t.apply i).mul (P.apply i)
  have j : Price 1 (a⁻¹ * (k ⬝ᵥ V) - q ⬝ᵥ V) := by
    have r := (D.low_hz hl).inv.mul t'
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_sub,
      inv_mul_cancel_left₀ (D.low_hz hl).ne_zero] at r
    exact r.mono (by rarith [D.quota.large])
  rw [D.dphase hl hz o]
  have y := j.add Q
  rw [sub_add_sub_cancel] at y
  dsimp only [front]
  rw [mul_inv_rev,mul_inv_rev, mul_assoc,mul_assoc,
    inv_mul_cancel_left₀ lap_value.low.ne_zero, ← smul_eq_mul booth.m⁻¹,← dotProduct_smul]
  exact y

theorem ready : D.front.Ready where
  fee_le := D.quota.ample
  loss := D.quota.loss
  room := D.room
  count := D.kit.labels_mass.mono (by change -D.r ≤ _; rarith [D.pos])
  metric := D.metric
  geometry := D.geom
  wave := D.phase
  rate := D.rate
  even := D.even_metric
  even_geom b s _ hl := D.even_geom hl b s
  even_phase b _ hl := D.even_phase hl b
  kick hl hz u _ g := D.kick hl hz u g

end Session

end

/-!
## Storing optical solutions after prepayment

AdS launch: starting with a session on which to do optical
Picard, we can obtain on our definitive region a solution at the
stipulated checkpoint accuracy. This section handles storage in the
seed/cache format and final validations, and concludes
`Ray.Theory`.
-/

section

variable [GenericTheory] [IntegrationTheory] [PorchTheory] [Catalyst.Theory]
  [Wave.Loom] [Wave.Pr.Dress] [Screen.Beacon] [Lens] [Wire]
  [Nest] [Foundry] [Foundry.Minted] [Nest.OK] [Aria.OK]

open scoped Matrix
open Aria (booth)

namespace Session

variable (D : Session)

abbrev price := 87*D.B
abbrev rateOut := Check.rate true D.r
abbrev priceOut := Check.softPrice true D.r
abbrev cacheOut := Check.wavePrice true D.r D.k
abbrev proximity := D.r * (D.k / (5*HG))

theorem hefty : 1 ≤ D.B := by rarith [D.room,D.quota.large]

theorem enough : D.priceOut ≤ D.price :=
  D.soft_sign.trans (by unfold price; rarith [D.hefty])

theorem proximity_le : D.proximity ≤ D.price := by
  have e : D.proximity = (100/(5*HG))*D.B := by unfold proximity B; ring
  rw [e]; unfold price; rarith [D.hefty]

theorem cache_le : D.cacheOut ≤ 97*D.B := by
  have e : D.cacheOut = 96*D.B := by
    unfold cacheOut Check.wavePrice B; rw [Bool.cond_true]; ring
  rw [e]; rarith [D.hefty]

structure Solution where
  x : Trial (Label K)
  F : TS K → K
  L : TS K → K
  f : K × K → K
  score : D.front.Score (400*D.B) x
  packing : Packed key 1 ward D.price x.gen x.target F L f

theorem solve [KSeeGeometry] [KSee] : Nonempty D.Solution := by
  let := D.finite
  obtain ⟨n,h⟩ := exists_nat_gt (400*D.B)
  obtain ⟨x,s⟩ := D.ready.score n
  obtain ⟨F,L,f,p⟩ := pack reserve dawn.cover s.gen s.target
  exact ⟨⟨x,F,L,f,⟨s.toTry,
    fun hz => (s.low hz).mono (by rarith [h]),
    fun hz hl b t => (s.hard hz hl b t).mono (by rarith [h])⟩,p⟩⟩

variable {D}

private theorem add_storage {X X₀ : Type} [Deck X] [Add X] [Sub X] [Prices X] [Arcs X]
    [Reps X X₀] {b : X} {f g : X → K}
    (h : Stored D.priceOut D.rateOut b f) (k : Stored D.price faceRate b g) :
    Stored D.priceOut D.rateOut b (f+g) where
  price x := (h.price x).add ((k.price x).mono D.enough)
  hol x := (h.hol x).add ((k.hol x).mono (disc_anti D.quota.rate))
  tile _ s x := congrArg₂ (·+·) (h.tile s x) (k.tile s x)
  lift := h.lift.add k.lift

namespace Solution
variable (S : D.Solution)

def edit : Edit where
  face := D.t.face + S.F
  loft := D.t.loft + S.L
  freq := D.t.freq + S.f
  light l z b := KC.mk (save (S.x.amp b false l) z) (save (S.x.amp b true l) z)

abbrev result := S.edit.seed D.t
abbrev cache := S.edit.cache D.w

theorem ticks : S.result.toTicks = booth.toTicks := D.ticks

theorem ready : S.result.Ready D.priceOut D.rateOut := by
  have h := D.amber.ready
  exact { h with
    face := add_storage h.face (by rw [S.ticks]; exact S.packing.cargo.face)
    loft := add_storage h.loft (by rw [S.ticks]; exact S.packing.cargo.loft)
    freq := add_storage h.freq (by rw [S.ticks]; exact S.packing.cargo.freq) }

theorem close : S.result.CloseTo Foundry.model.seed D.proximity := by
  have h := D.amber.close
  have l : D.proximity ≤ 0.9*D.k*D.r := by
    rw [← D.total]
    exact D.proximity_le.trans (by unfold price; rarith [D.hefty])
  have k {x y z : K} (a : Price (0.9*D.k*D.r) (x-z)) (b : Price D.price y) :
      Price D.proximity (x+y-z) := (add_sub_right_comm x y z).symm ▸
        (a.mono l).add (b.mono D.proximity_le)
  exact ⟨h.ticks,h.charge.mono l,fun x => (h.wall x).mono l,fun x => (h.T x).mono l,
    fun x => (h.boost x).mono l,
    fun x => k (h.freq x) (S.packing.cargo.freq.price x),
    fun x => (h.ink x).mono l,fun x => (h.cloth x).mono l,
    fun x => (h.send x).mono l,fun x => (h.recv x).mono l,fun x => (h.pot x).mono l,
    fun x => k (h.face x) (S.packing.cargo.face.price x),
    fun x => k (h.loft x) (S.packing.cargo.loft.price x)⟩

theorem light : StoredOn D.labels D.cacheOut D.rateOut D.t.optPer S.cache.light := by
  rw [D.ticks]
  have h : Fringe (D.front.tags.prod table.total.pad) D.cacheOut (Function.uncurry S.cache.light) :=
    (Fringe.pi fun b => (fringe_save (S.score.amp.fringe b false)).mkKC
      (fringe_save (S.score.amp.fringe b true))).mono D.cache_le
  refine ⟨fun l hl z => h.price (x := (l,z)) ⟨hl,mem_univ _⟩,
    fun l hl z => ?_, ?_, h.lift⟩
  · exact ((h.comp (.pair (.const hl) .id)).hol table.cozy_total (mem_univ z)).mono
      (fun _ hy => table.cozy_total.disc (mem_univ z) (disc_anti (width_le.trans D.quota.rate) hy))
  intro l hl d g z
  funext b
  exact congrArg₂ KC.mk
    (save_tiles (fun _ _ p => S.score.amp.action p hl b false) g z)
    (save_tiles (fun _ _ p => S.score.amp.action p hl b true) g z)

variable {z : TS K}

theorem gen (hz : finale.desk.Hole z) :
    S.result.a z = (A₀+S.x.gen) z := by
  change rehom (D.t.face+S.F) _ = _
  rw [rehom_add,Pi.add_apply,S.packing.face (hz.flat finale.desk.look)]
  exact congrArg₂ (·+·) (congrArg (fun b => b.A z) D.pact) rfl

theorem target (hz : finale.desk.Deep z) :
    S.result.target S.result.hi z = (H₀+S.x.target) z := by
  have ne := hz.foot.crown.west.ne
  change z.I * (D.t.freq _ + S.f _) + clean (D.t.loft+S.L) z = _
  rw [mul_add,clean_add (holAt_rehom ne ⟨_,D.amber.ready.loft.hol _⟩)
    (holAt_rehom ne ⟨_,S.packing.cargo.loft.hol _⟩), add_add_add_comm, S.packing.target hz]
  exact congrArg₂ (·+·) (congrArg (fun b => b.H z) D.pact) rfl

theorem metric (h : Target z) :
    S.result.optMetric z = Aria.sky z.loc + D.front.change z := by
  change Porch.polarForm z (D.t.g (S.result.seat z)) = _ + step z • D.δ z
  rw [S.ticks,h.opened.step,one_smul,δ,add_sub_cancel]

theorem valid (hz : z ∈ S.result.Rink (-1/4)) :
    D.front.Valid S.x z S.result S.cache := by
  have h := D.rink hz
  have near := finale.desk.cozy.around h.finale_ok
  refine ⟨h.finale_ok,D.ready,S.score.toTry,S.metric h,
    near.mono (fun _ => S.gen),fun _ => S.target,?_,?_,?_⟩
  · intro l _ b
    filter_upwards [h.opened.germ] with y hy
    dsimp only [front]
    rw [S.ticks,hy,one_mul]; rfl
  · intro l _ b s
    dsimp only [front]
    rw [S.ticks,h.masked,one_smul]; rfl
  · intro l _ b s
    filter_upwards [near] with y hy
    rw [← save_eq (S.x.amp b s l) hy]
    cases s
    · exact Tint.re_pack ..
    · exact Tint.im_pack ..

/-- Stow the edited fields in the checkpoint. -/
theorem lit : Lit S.result S.cache D.c D.r D.k where
  ready := S.ready
  close := S.close
  light := S.light
  single hl b _ hz := by
    have h := S.valid hz
    refine (h.leg_price hl b (S.score.hard h.here₀ hl b)).mono ?_
    have e : Check.single true D.r D.k = 270*D.B := by
      unfold Check.single B; rw [Bool.cond_true]; ring
    rw [e]
    change _ ≤ 97*D.B+_
    rarith [D.hefty]
  a_off hl b z hz n := by
    have h := S.valid hz
    rw [S.ticks] at n
    rw [h.off hl (of_not_not fun g => n (D.active hl h.here₀ g).2.2)]
    exact .zero
  coarse z hz := by
    let := D.finite
    have h := S.valid hz
    have b : 0 ≤ D.front.B := (by rarith : (0:ℝ) ≤ 1).trans D.hefty
    have m : 180*D.front.B ≤ 88*D.front.B+400*D.front.B := by rarith [b]
    rw [h.opt]
    refine (D.ready.coarse S.score.toTry h.here₀ ((S.score.low h.here₀).mono m)).mono ?_
    have e : Check.coarse true D.r D.k = 120*D.B := by
      unfold Check.coarse B; rw [Bool.cond_true]; ring
    rw [e]
    change _ ≤ 180*D.B
    rarith [D.hefty]
  opt z hz := by
    have h := S.valid hz
    rw [h.optMean rfl]
    refine (S.score.low h.here₀).mono ?_
    have e : Check.mean true D.r D.k = 308*D.B := by
      unfold Check.mean B; rw [Bool.cond_true]; ring
    rw [e]
    change _ ≤ 88*D.B+_
    rarith [D.hefty]
  guard _ hz := (S.valid hz).safe D.pos

end Solution
end Session

variable [KmanTheory]

theorem complete : Theory where
  light := by
    filter_upwards [plenty] with k h
    filter_upwards [h] with r p
    intro t w c a
    let D : Session := ⟨_,_,_,_,_,a,p⟩
    obtain ⟨S⟩ := D.solve
    exact ⟨S.edit,S.lit⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Ray.complete

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ray
