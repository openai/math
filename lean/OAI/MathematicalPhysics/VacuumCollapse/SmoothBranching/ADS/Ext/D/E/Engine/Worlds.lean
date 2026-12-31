module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArrayMint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Horizontal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineSideways

/-!
# Weather on the screened spaces

Laying out the certification calculation (ADS dann; F.D). See
`Horizontal` for the sector strategy. The calculations here are
largely local to individual sectors, using pieces of the construction
as black boxes. At the end (`Ready`, `OnAir`, `Festival`) are
recipes for assembling the pieces.

* The core checks and splitting (under the hypotheses of the mint).
* Beeps: probe criteria for transmission on the hard sector through
  the screens.
* Pure yaw (at label zero): mode by mode in yaw. The condensed
  hypothesis `Polar` handles the weather.
* Hard kernel action from approved hops and a path representation.
  The same hypothesis contributes angle, seat formula, and slice
  checks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Worlds

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc Place Aurora Horizontal
open Horizontal renaming line → tone

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket]
variable {b : Book} {o : Office b} {s : Show o.toJar} {τ : Season}
  {G : Gate b.page} {l : Load} {f : Film b.page}

open scoped ArrayFast

variable {jo : Jar b} {sh : Show jo}

theorem translating (h : G.Tile s l) (t : (o.space s τ).Translating) :
    (o.booth s τ G).Translating := by
  obtain ⟨v,ht⟩ := t
  obtain ⟨w,hw⟩ := h.fixed
  refine ⟨max (max v w) (101 * b.d), ?_⟩
  intro f hf u hu
  have p := hu.mono (le_max_right ..)
  have m (a θ x) := hw (x := x) (y := x + u) (by
    rw [add_sub_cancel_left]; exact hu.mono ((le_max_right ..).trans (le_max_left ..))) a θ
  have e (x) : Price (101 * b.d) (x + u - x) := by rwa [add_sub_cancel_left]
  refine ⟨ht hf.1 u (hu.mono ((le_max_left ..).trans (le_max_left ..))), ?_, ?_,
    fun hx => hf.2.quiet (h.still (e _) hx)⟩
  · rintro ⟨a,θ,x⟩ k hk hn
    exact (m a θ x k).1.mpr (hf.2.ok hk hn)
  rintro ⟨a,θ,x⟩ k hk ha c
  refine (hf.2.axis hk (d := (a,θ,x+u))
    (h.axis.mpr (h.plate (e _) (h.axis.mp ha))) c).trans ?_
  change _ = _ * seat f (a,θ,x+u) k
  by_cases hz : seat f (a,θ,x+u) k = 0
  · rw [hz, mul_zero, mul_zero]
  rw [(m a θ x k).2 ha ((m a θ x k).1.mpr (hf.2.ok hk hz)) c]

variable [FourierTheory] [IntegrationTheory]

/-- Sky-shift invariance at fee sites. -/
def Level (G : Gate b.page) (z : Air → K4 → KC) : Prop :=
  ∀ ⦃x⦄, x ∈ G.focus → ∀ a u, z (a + Pi.single 1 u) x = z a x

theorem level (h : G.Tile sh l) {w} (hf : Band w f) (hg : G.Holds f) (η) :
    Level G (tone f (enc 0 0 η)) := by
  intro x hx a u
  dsimp only [Horizontal.line]
  rw [mode_enc hf.lifts, mode_enc hf.lifts]
  congr 1
  funext θ
  simpa only [PixelSite.shift, h.weight_zero (d := (a,θ,x)) (h.axis.mpr hx), one_mul] using!
    hg.axis CartInt.zero (d := (a,θ,x)) (h.axis.mpr hx) u

omit [IntegrationTheory] in
theorem gate_idle (h : G.Tile sh l) (z) : G.Holds (idle z) ↔ Level G z := by
  classical
  have val (a θ x L) (hi : CartInt L) :
      seat (idle (m := b.page) z) (a,θ,x) L = if L = 0 then z a x else 0 := by
    simp only [seat, idle]
    rw [fourierCoeffZ_const _ hi]
    congr
  refine ⟨fun hf x hx a u => ?_, fun ha => ?_⟩
  · have hd := h.axis (d := (a,0,x)) |>.mpr hx
    simpa only [PixelSite.shift, val _ _ _ 0 CartInt.zero, ite_true, h.weight_zero hd, one_mul]
      using hf.axis CartInt.zero hd u
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_,_,_⟩ L hi
    rw [val _ _ _ _ hi]
    split
    · subst L; exact fun _ => h.zero _
    · exact fun hn => (hn rfl).elim
  · rintro ⟨_,_,_⟩ L hi hx u
    simp only [PixelSite.shift, val _ _ _ L hi]
    split
    · subst L
      rw [h.weight_zero hx, one_mul, ha (h.axis.mp hx)]
    · exact (mul_zero _).symm
  intro x hx a k
  rfl

variable {m : Menu}

/-- Frequency with yaw only. Includes yaw zero (DC). -/
abbrev pitch (η : K) : Spool m := enc 0 0 η

section
omit [FourierTheory] [IntegrationTheory]

theorem int_pitch {η} (hi : IntK η) : CartInt (pitch (m := m) η) :=
  cartInt_enc.mpr ⟨.zero, .zero, hi⟩

theorem pitch_ne {η} (hn : η ≠ 0) : pitch (m := m) η ≠ 0 := by
  intro e
  exact hn (by simpa [pitch] using congrArg chi e)

theorem pitch_angle (η) : groupAngle (tag (pitch (m := m) η)) :=
  tag_enc (0 : Label m) _

theorem angle_pitch {k : Spool m} (hk : CartInt k) (ha : groupAngle (tag k)) :
    ∃ η, IntK η ∧ k = pitch η := by
  have e : eh k = 0 := congrArg Prod.fst ha
  have g : gh k = 0 := congrArg Prod.snd ha
  refine ⟨_, (cartInt_decode.mp hk).2.2, ?_⟩
  rw [pitch, ← e, ← g, enc_decode]

omit [Socket] in
theorem sound_dc (z) : sound (m := m) 0 z = idle z := by
  funext ⟨a,k,x⟩
  simp [sound, idle, waveZ]

end

variable [ArcTheory]

section
variable {z : Air → K4 → KC} (h : G.Tile s l) (p : o.Mint s τ)

include h p

theorem mean (hf : o.booth s τ G f) : o.booth s τ G (idle (tone f 0)) := by
  exact ⟨p.cool.mpr (p.cool_mean hf.1), (gate_idle h _).mpr (by
    simpa only [enc_zero] using level h hf.1.1.regular.band hf.2 0)⟩

theorem soft : o.booth s τ G (idle z) ↔
    Mild b (o.scopes s τ) o.wide z ∧ Level G z := by
  rw [Office.booth, gate_idle h]
  refine and_congr_left' ((p.cool (z := Function.uncurry z)).trans ?_)
  exact ⟨fun m => ⟨m.2,m.1⟩, fun m => ⟨m.width,m.test⟩⟩

end

/-! ## Splitting and readiness -/

open SectorMask

theorem project (p : o.Mint s τ)
    (hf : o.booth s τ G f) (q : SectorMask) : o.booth s τ G (q.project f) :=
  ⟨p.project hf.1 q, q.project_gate hf.1.1.regular hf.2⟩

theorem split (p : o.Mint s τ) (h : G.Tile s l) (stab : (o.booth s τ G).Stable) :
    Split o s τ G where
  mean := mean h p
  split {f U} hf hs := by
    have r := hf.1.1.regular
    let a := SectorMask.blank.project f
    let b := blankE.project f
    have supp (q : SectorMask) : Supported U (q.project f) :=
      fun _ _ _ hx => q.project_quiet r (fun _ => hs _ _ _ hx) _
    have sa : Supported U a := supp _
    have sb : Supported U b := supp _
    have ha : o.booth s τ G a := project p hf _
    have hb : o.booth s τ G b := project p hf _
    refine ⟨b - a, f - b, a, by abel,
      ⟨subIn stab hb ha, ?_, ?_⟩, ⟨subIn stab hf hb, ?_, ?_⟩, ha, ?_, sa⟩
    · intro d l hl
      rw [seat_sub, Pi.sub_apply, Pi.sub_apply,
        blankE.seat_project r d hl, SectorMask.blank.seat_project r d hl]
      by_cases h : l = 0
      · subst l
        simp only [allows_zero, ite_true, sub_self]
        exact fun n => (n rfl).elim
      have z : ¬ SectorMask.blank.allows l := h
      rw [ite_eq_right z, sub_zero]
      split
      · have e := (allows_blankE l).mp ‹_›
        exact fun _ => ⟨e, fun z => h (Prod.ext e z)⟩
      · exact fun n => (n rfl).elim
    · exact fun _ _ _ hx => sub_eq_zero.mpr ((sb _ _ _ hx).trans (sa _ _ _ hx).symm)
    · intro d l hl n z
      apply n
      rw [seat_sub, Pi.sub_apply, Pi.sub_apply, blankE.seat_project r d hl,
        ite_eq_left ((allows_blankE _).mpr z), sub_self]
    · exact fun _ _ _ hx => sub_eq_zero.mpr ((hs _ _ _ hx).trans (sb _ _ _ hx).symm)
    · intro d l hl n
      exact not_not.mp fun hn =>
        n ((SectorMask.blank.seat_project r d hl).trans (ite_eq_right hn))

theorem checked [HullTheory] [ScanTheory] {offers : Facing → Prop}
    (p : o.Mint s τ) (rig : o.rig.Sound) (tour : o.Tour) (h : G.Tile s l)
    (air : Airing b o.oracle (o.scopes s τ) o.wide offers) (w : o.oracle.w = o.wide)
    (t : (o.space s τ).Translating) : Checked o s τ G offers l := by
  have full : (o.booth s τ G).Full o.oracle.w := by
    rw [w]
    exact gate_full h.toValid p.full (fun _ hf => hf.1)
  refine ⟨rig,tour,h,full,translating h t, ?_, ?_, soft h p, air⟩
  · obtain ⟨v,hv⟩ := translating h t
    intro f hf _
    exact full.stable.dx_of_translations hf (full.width hf) v (hv hf) _
  · rw [w]
    exact fun hf => hf.1.1.regular

end

section

/-! ## Beeps and pips

Pulse tests over the **whole** stable space as called for by
`StripTheory`, using speeds and speed tests for one sector.

We set all other speeds to zero; this works as the projected probe
vanishes at speed zero.
-/

open ZoomCalc Place Aurora Horizontal Aurora.Weather
open Horizontal renaming line → tone
open scoped ArrayFast Classical

variable [Request] [Design] [Forecast] [Zoom] [Size] {m : Menu}

/-- Velocity field. `Wall` uses frequency rather than phase here! -/
abbrev Speed (m : Menu) := Wall m → K

def Grid (u : Speed m) : Prop := LiftsOn u {z | CartInt z.2.1}

structure Beep (p : Facing) (V : Panel m) (f : Film m)
    (r s : ℝ) (u : Speed m) : Prop where
  pace : Pace p r s
  grid : Grid u
  tests (k) : CartInt k → ∀ a,
    Tests p r s (fun v x => u (v,k,x)) (tone f k a)
  send (n ζ t) : UniformZ p.band ζ →
    (∀ x, ζ x ≠ 0 → x ∈ Set.Icc (1/2) 2) → t ≠ 0 → ∀ ⦃z⦄, V z →
    ∃ y, V y ∧ ∀ k, CartInt k → ∀ a x,
      tone y k a x = probe p n ζ t a x (u (a,k,x)) * tone z k a x

def Pips (p : Facing) (V : Panel m) (f : Film m) : Prop :=
  ∃ r s u, Beep p V f r s u

def Squelch (key : Spool m → Prop) : Prop :=
  Grid (fun z => if key z.2.1 then 1 else 0)

variable {key : Spool m → Prop}

section
variable [FourierTheory]

theorem squelch {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {g : Spool m → A}
    (lift : Lifts g) (int : ∀ k, CartInt k → CartInt (g k))
    (match_key : ∀ k, key k ↔ g k = 0) :
    Squelch key := by
  refine (liftsOn_fourierCoeffZ (f := fun _ _ => (1 : KC)) (.const _)
    (LiftsOn.id.snd.fst.post lift)).re.congr ?_
  intro z hz
  dsimp only
  simp only [fourierCoeffZ_const _ (int _ hz), match_key]
  split <;> simp

omit [FourierTheory] in
theorem Squelch.not (h : Squelch key) : Squelch (fun k => ¬ key k) := by
  refine ((LiftsOn.const 1).sub h).congr ?_
  intro z _
  by_cases b : key z.2.1 <;> simp [b]

theorem squelch_e [Socket] : Squelch (fun k : Spool m => groupE (tag k)) :=
  (squelch lifts_eh (fun _ h => (cartInt_decode.mp h).1)
    (key := (fun k => eh k = 0)) (fun _ => Iff.rfl)).not

end

theorem pips {p : Facing} {V : Panel m} {f : Film m} {u : Speed m} {r s}
    (pace : Pace p r s) (grid : Grid u) (squelch : Squelch key)
    (tests : ∀ k, CartInt k → tone f k ≠ 0 →
      key k ∧ ∀ a, Tests p r s (fun v x => u (v,k,x)) (tone f k a))
    (send : ∀ n ζ t, UniformZ p.band ζ →
      (∀ x, ζ x ≠ 0 → x ∈ Set.Icc (1/2) 2) → t ≠ 0 → ∀ ⦃z⦄, V z →
      ∃ y, V y ∧ ∀ k, CartInt k → ∀ a x, tone y k a x =
        if key k then probe p n ζ t a x (u (a,k,x)) * tone z k a x else 0) :
    Pips p V f := by
  refine ⟨_, _, _, pace, LiftsOn.mul squelch grid, ?_, ?_⟩
  · intro k hk a
    by_cases he : tone f k = 0
    · rw [he]
      exact fun _ _ _ _ _ => .inr (fun _ _ => mul_zero _)
    obtain ⟨h,t⟩ := tests _ hk he
    simpa only [ite_eq_left h, one_mul] using t a
  intro n ζ t hw hs ht z hz
  have zero : ζ 0 = 0 := not_ne_iff.mp fun hn => (by
    have := (hs 0 hn).1
    norm_num at this)
  obtain ⟨y,hy,h⟩ := send n ζ t hw hs ht hz
  refine ⟨y,hy,fun k hk a x => ?_⟩
  rw [h k hk]
  split
  · rw [one_mul]
  · rw [zero_mul, probe, zero_div, zero, mul_zero, zero_mul]

/-! ### Hard weather -/

variable [Socket]
variable {b : Book} (o : Office b) (s : Show o.toJar) (τ : Season) (G : Gate b.page)
  (M : Lightbox b (Code b.page K))

/-- Fresh amplitudes and hush multiplier compatibility. -/
structure Radio : Prop where
  law : Law o.a
  exposure : Exposure o.a M
  grid {e} : CartInt e → e ∈ M.grid
  fresh {f} : o.space s τ f → ∀ k, CartInt k → groupE (tag k) →
    ∀ a, FreshEH M (eh k) (tone f k a)
  hush {F} : Hush o.a M F → ∀ ⦃f⦄, o.booth s τ G f → Confined groupE f →
    ∃ y, o.booth s τ G y ∧ Confined groupE y ∧
      ∀ k, CartInt k → groupE (tag k) → ∀ a x,
        tone y k a x = F a x (eh k) * tone f k a x

variable {o s τ G M} {p : Facing} {l : Load} {f : Film b.page} {offers : Facing → Prop}

variable [FourierTheory] [IntegrationTheory]

theorem active {w : ℝ} {f : Film m} {reg k} (hb : Band w f) (hc : Confined reg f)
    (hk : CartInt k) (hne : tone f k ≠ 0) : reg (tag k) :=
  not_not.mp fun hn => hne (funext (hb.confined.mp hc _ hk hn))

omit [IntegrationTheory] in
theorem booth_band (hf : o.booth s τ G f) :
    Band o.wide f := hf.1.1.regular.band

/-! The echo uses pips concentrated on the hard sector. -/

omit [Socket] [FourierTheory] [IntegrationTheory] in
theorem tone_add (f g : Film m) (k a) :
    tone (f+g) k a = tone f k a + tone g k a :=
  congrFun (Clock.mode_add (fun t => f (a,t)) (fun t => g (a,t))) k

theorem Split.hard_part (hs : Split o s τ G) (hf : o.booth s τ G f) :
    ∃ e, o.booth s τ G e ∧ Confined groupE e ∧
      ∀ k, CartInt k → groupE (tag k) → ∀ a, tone f k a = tone e k a := by
  obtain ⟨g,e,z,rfl,⟨hg,cg,-⟩,⟨he,ce,-⟩,hz,cz,-⟩ := hs.split hf everywhere
  refine ⟨_,he,ce,fun k hk hn a => ?_⟩
  rw [tone_add, tone_add, (booth_band hg).confined.mp cg k hk (fun h => hn h.1),
    (booth_band hz).confined.mp cz k hk (fun h => hn (congrArg Prod.fst h)), add_zero, zero_add]

theorem Split.transition_part (hs : Split o s τ G) (hf : o.booth s τ G f) :
    ∃ g, o.booth s τ G g ∧ Confined groupG g ∧
      ∀ k, CartInt k → groupG (tag k) → ∀ a, tone f k a = tone g k a := by
  obtain ⟨g,e,z,rfl,⟨hg,cg,-⟩,⟨he,ce,-⟩,hz,cz,-⟩ := hs.split hf everywhere
  refine ⟨_,hg,cg,fun k hk hn a => ?_⟩
  rw [tone_add,tone_add,(booth_band he).confined.mp ce k hk (fun h => h hn.1),
    (booth_band hz).confined.mp cz k hk (fun h => hn.2 (congrArg Prod.snd h)), add_zero, add_zero]

theorem Radio.pips (h : Radio o s τ G M) (hs : Split o s τ G)
    (hp : Gust b p) (hf : o.booth s τ G f) (hc : Confined groupE f) :
    Pips p (o.booth s τ G) f := by
  obtain ⟨_,_,u,r⟩ := h.law.testsEH p M hp h.exposure
  have grid : Grid (m := b.page) (fun z => u z.1 z.2.2 (eh z.2.1)) :=
    r.lifts.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.snd.pair
      (LiftsOn.id.snd.fst.post lifts_eh))) (fun _ hk => h.grid (cartInt_decode.mp hk).1)
  refine Worlds.pips r.toPace grid squelch_e ?_ ?_
  · intro k hk hn
    have he := active (booth_band hf) hc hk hn
    exact ⟨he, fun _ => r.tests _ _ (h.fresh hf.1 k hk he _)⟩
  intro n ζ t hw hg ht z hz
  obtain ⟨e,he,ce,eq⟩ := hs.hard_part hz
  obtain ⟨y,hy,cy,send⟩ := h.hush (r.probe n ζ t hw hg ht) he ce
  refine ⟨y,hy,fun k hk a x => ?_⟩
  split
  · rw [eq k hk ‹_›]
    exact send k hk ‹_› a x
  · rw [(booth_band hy).confined.mp cy k hk ‹_›]; rfl

variable [ClockTheory]

theorem Radio.paint (h : Radio o s τ G M)
    (check : Checked o s τ G offers l)
    {F} (hF : Hush o.a M F)
    (per : ∀ k, CartInt k → groupE (tag k) → ∀ a x,
      o.rig.beacon.per k x = F a x (eh k))
    (hf : o.booth s τ G f) (hc : Confined groupE f) :
    o.booth s τ G (o.paint f) := by
  have op := validPaint check.rig.per
  obtain ⟨y,hy,cy,send⟩ := h.hush hF hf hc
  have eq : o.paint f = y := by
    refine (op.band (booth_band hf)).eq (booth_band hy) (fun k hk a => ?_)
    rw [op.mode (booth_band hf) hk]
    by_cases he : groupE (tag k)
    · funext x
      rw [send k hk he a x, ← per k hk he]
      rfl
    · rw [(booth_band hf).confined.mp hc k hk he, (op.row_linear hk _).map_zero,
        (booth_band hy).confined.mp cy k hk he]
  exact eq.symm ▸ hy

end

section

/-! ## Pure yaw

Ice-action bookkeeping; all-angle rest for the macroscopic keys.
-/

open ZoomCalc Place Aurora Horizontal Aurora.Weather Axis
open Horizontal renaming line → tone
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [Size]
variable {m : Menu}

abbrev Pier (m : Menu) := Dock (Fin (D.G.dim m))

/-- Use a component dock for a sector. -/
structure Knows (d u : Pier m) (k : Spool m) : Prop where
  has : d.plan.Has k ↔ u.plan.Has k
  face : d.plan.face k = u.plan.face k
  windows : d.plan.windows k = u.plan.windows k
  C : d.horn.C k = u.horn.C k
  T : d.horn.T k = u.horn.T k
  buzz (t) : d.buzz t k = u.buzz t k

namespace Knows
variable {d u : Pier m} {k : Spool m}

theorem raw (h : Knows d u k) (t j) :
    (keyRaw d t j).row k = (keyRaw u t j).row k := by
  cases j
  · exact h.buzz t
  · change (fun y => d.horn.C k y - d.buzz t k (d.horn.C k y)) = _
    rw [h.buzz, h.C]; rfl
  · change (fun y => d.horn.T k y - d.buzz t k (d.horn.T k y)) = _
    rw [h.buzz, h.T]; rfl

theorem row (h : Knows d u k) (t j) :
    (key d t j).row k = (key u t j).row k := by
  funext; rw [row_key,row_key,h.raw]

theorem point (h : Knows d u k) {t j} (p : Point u t j k) : Point d t j k := by
  unfold Point Plan.OnFace
  rw [h.has,h.face,h.raw]
  exact p

end Knows

/-- The keys for angle checks. No mean subtraction on buzz
(in use, inputs can be constrained separately). -/
def prism (d : Pier m) (date : Option ℕ) : Key → Device m
  | .buzz => keyRaw d (.mac date) .buzz
  | .C => key d (.mac date) .C
  | .T => key d (.mac date) .T

theorem validPrism [ClockTheory] [FourierTheory] {d : Pier m}
    (h : d.Safe) (date j) : (prism d date j).Valid := by
  cases j <;> unfold prism
  · exact validKeyRaw _ _ h _
  · exact validKey _ _ h _
  · exact validKey _ _ h _

/-- A criterion for stationary tools. -/
theorem of_value [ClockTheory] {d : Pier m} (h : d.Safe) {k : Spool m} {t j}
    (locality : d.plan.Has k → ∀ x F G, F x = G x →
      (keyRaw d t j).row k F x = (keyRaw d t j).row k G x) :
    Point d t j k := by
  intro hk x
  exact ⟨(LinearMap.proj x).comp ((((validKeyRaw _ t h j).row_linear hk.1).mk' _).comp
    LinearMap.const), fun F _ _ => locality hk x F (fun _ => F x) rfl⟩

variable [Socket] {b : Book}

/-- Ice as the yaw dock. -/
structure Disk (o : Office b) : Prop where
  ice : Ice o.a o.pureDock
  hail (η) : Weather.hail b η = pitch η
  knows (η) : Knows o.rig.dock o.pureDock (pitch η)
  sector : Dock.Sector o.pureDock o.rig.dock

namespace Disk
variable {o : Office b} (d : Disk o)
include d

private theorem buzz_other {t} (ht : t = .wall ∨ t = .full) :
    o.pureDock.buzz t = 0 := by
  rcases ht with rfl | rfl
  · exact d.ice.wall
  · exact d.ice.safe.full

theorem mac (date k) :
    (keyRaw o.pureDock (.mac date) .buzz).row k = id ∧
    (keyRaw o.pureDock (.mac date) .C).row k = 0 ∧
    (keyRaw o.pureDock (.mac date) .T).row k = 0 := by
  have trimmed (y) : y - o.pureDock.buzz (.mac date) k y = 0 := by
    rw [d.ice.mac, sub_self]
  exact ⟨funext (d.ice.mac date k), funext (fun _ => trimmed _), funext (fun _ => trimmed _)⟩

theorem row_cases (k t j) :
    let f := (keyRaw o.pureDock t j).row k
    f = 0 ∨ f = id ∨ ∃ u, Crystal (b := b) u ∧ f = u k := by
  rcases show (∃ n, t = .mac n) ∨ t = .wall ∨ t = .full by cases t <;> simp with ⟨n,rfl⟩ | ht
  · cases j
    · exact .inr (.inl (d.mac n k).1)
    · exact .inl (d.mac n k).2.1
    · exact .inl (d.mac n k).2.2
  have bz : o.pureDock.buzz t k = 0 := by rw [d.buzz_other ht]; rfl
  have trim (y) : y - o.pureDock.buzz t k y = y := by rw [bz, Pi.zero_apply, sub_zero]
  cases j
  · exact .inl bz
  · exact .inr (.inr ⟨_,d.ice.C,funext fun _ => trim _⟩)
  · exact .inr (.inr ⟨_,d.ice.T,funext fun _ => trim _⟩)

theorem point [ClockTheory] (η t j) :
    Point o.rig.dock t j (pitch η) := by
  refine (d.knows η).point (of_value d.ice.safe ?_)
  rcases d.row_cases (pitch η) t j with h | h | ⟨_,g,h⟩ <;> rw [h]
  · exact fun _ _ _ _ _ => rfl
  · exact fun _ _ _ _ h => h
  · exact fun _ => g.point _

theorem rest (date j) : (prism o.rig.dock date j).Rest := by
  have mac η := d.mac date (pitch η)
  intro c e
  cases j
  · refine ⟨Matrix.single c.1 c.2 (1 : KC) e.1 e.2, fun η a F => ?_⟩
    dsimp only [prism, Device.wire]
    rw [(d.knows η).raw, (mac η).1]
    funext x
    change Matrix.single c.1 c.2 (F x) e.1 e.2 = _ * F x
    rw [Matrix.single_apply, Matrix.single_apply]
    split
    · rw [one_mul]
    · rw [zero_mul]
  · refine ⟨0, fun η a F => ?_⟩
    dsimp only [prism, Device.wire]
    rw [row_key, (d.knows η).raw, (mac η).2.1, Pi.zero_apply, map_zero, zero_smul]
  · refine ⟨0, fun η a F => ?_⟩
    dsimp only [prism, Device.wire]
    rw [row_key, (d.knows η).raw, (mac η).2.2, Pi.zero_apply, map_zero, zero_smul]

omit d [Size] [Socket] in
theorem still_const (c : KC) : Still b (fun _ _ => c) :=
  ⟨.const _, fun _ _ => ⟨fun _ => rfl, fun _ _ _ _ => Arc.const _⟩⟩

theorem wire [ClockTheory] (t j) {η} (h : Snow b η) (c e) :
    ∃ F, Still b F ∧ ∀ a z,
      ((key o.rig.dock t j).wire c e).row (pitch η) a z = F a * z := by
  let k : Spool b.page := pitch η
  let op := (keyRaw o.pureDock t j).row k
  let pick := Matrix.entryLinearMap KC KC e.1 e.2
  let X : MF := fun _ => Matrix.single c.1 c.2 (1 : KC)
  have local_eq : ∀ x f g, f x = g x → op f x = op g x := by
    unfold op
    rcases d.row_cases k t j with r | r | ⟨_,g,r⟩ <;> rw [r]
    · exact fun _ _ _ _ => rfl
    · exact fun _ _ _ h => h
    · exact g.point _
  refine ⟨fun _ x => pick (op X x), ?_, ?_⟩
  · unfold op
    rcases d.row_cases k t j with r | r | ⟨_,g,r⟩ <;> rw [r]
    · exact still_const _
    · exact still_const _
    rw [show k = Weather.hail b η from (d.hail η).symm]
    exact g.still η h _ _ _
  intro a z
  dsimp only [Device.wire]
  rw [row_key, ite_eq_right (pitch_ne h.2.1), (d.knows η).raw]
  funext x
  change pick (op (plug c z) x) = pick (op X x) * z x
  have lin : IsLinearMap KC op :=
    (validKeyRaw _ t d.ice.safe j).row_linear (int_pitch h.1)
  rw [local_eq x _ (z x • X), lin.map_smul, Pi.smul_apply, map_smul, smul_eq_mul, mul_comm]
  change Matrix.single _ _ _ = z x • Matrix.single c.1 c.2 (1 : KC)
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

theorem at_pure {k} (hk : pureMode k) : Knows o.rig.dock o.pureDock k := by
  rw [← enc_decode k, hk.1, hk.2.1]
  exact d.knows _

theorem sleet : o.Sleet where
  virtual {k} hi hk w hw := by
    have n := d.at_pure hk
    have hw : w ∈ o.pureDock.plan.windows k := n.windows ▸ hw
    obtain ⟨_,hs,rfl⟩ := (d.ice.has _).mp (n.has.mp hi)
    have h := d.ice.window _ hs w hw
    exact ⟨h.secular,h.taper⟩
  wall _ hk := by rw [(d.at_pure hk).buzz, d.ice.wall]; rfl
  mac _ hk date := by rw [(d.at_pure hk).buzz]; exact funext (d.ice.mac _ _)
  point _ hk x f g e := by
    have n := d.at_pure hk
    rw [n.C,n.T]
    exact ⟨d.ice.C.point _ _ _ _ e, d.ice.T.point _ _ _ _ e⟩

end Disk

/-- Frequency-by-frequency ingredients (from the pure weather test).
The fresh-amplitude clause also applies to mixed input. -/
structure Polar (o : Office b) (s : Show o.toJar) (τ : Season)
    (G : Gate b.page) : Prop where
  fresh {f} : o.booth s τ G f → ∀ η, IntK η → η ≠ 0 → tone f (pitch η) ≠ 0 →
    Snow b η ∧ ∀ a, Fresh o.a η (tone f (pitch η) a)
  still {f} : o.booth s τ G f → ∀ η, IntK η → η ≠ 0 → ∀ F, Still b F →
    o.booth s τ G (sound (pitch η) (F * tone f (pitch η)))
  echo {f} : o.booth s τ G f → ∀ η, IntK η → η ≠ 0 →
    ∀ ⦃l E p m⦄, Report b o.oracle l E p m →
    o.booth s τ G (sound (pitch η) (fun a => E a (tone f (pitch η) a)))

variable {o : Office b} {s : Show o.toJar} {τ : Season} {G : Gate b.page}
  {offers : Facing → Prop} {l : Load} {f : Film b.page}

namespace Polar

variable (d : Disk o) (h : Polar o s τ G) (chk : Checked o s τ G offers l)
  (sp : Split o s τ G)

include chk sp in
theorem regular_osc (hf : o.booth s τ G f) (a) :
    let y := Clock.osc (fun t => f (a,t))
    UniformZ o.oracle.w y ∧ Clock.Periodic y := by
  have r := chk.regular (subIn chk.full.stable hf (sp.mean hf))
  dsimp only [Clock.osc]
  rw [← Clock.mode_DC]
  refine ⟨⟨((LiftsOn.const a).pair .id).post r.width.lifts, ?_⟩, r.loop a⟩
  intro x p hp hg
  exact r.width.hol (a,x) ((Arc.const a).pair hp) (by
    rw [disc_prod]; exact fun _ ht => ⟨mem_disc_self,hg ht⟩)

omit [Socket] [Size] in
private theorem fresh_zero {a : Atlas b} (η) : Fresh a η 0 where
  support _ hn := (hn rfl).elim
  box := by
    simp only [Pi.zero_apply, mul_zero]
    exact fun _ _ _ _ _ => Arc.const 0

variable [FourierTheory] [IntegrationTheory]
include d h chk sp

theorem fine (dark : ∀ x, ¬ lit b x → NearZ x {z | ¬ lit b z})
    (hf : o.booth s τ G f) (hc : Confined groupAngle f) :
    Fine o.rig.dock f := by
  intro a
  let y := Clock.osc (fun t => f (a,t))
  apply d.sector.fine
  have fresh {η} (hs : Snow b η) : Fresh o.a η (Clock.mode y (hail b η)) := by
    rw [d.hail]
    unfold y
    rw [mode_osc (int_pitch hs.1) (pitch_ne hs.2.1)]
    by_cases hn : tone f (pitch η) = 0
    · rw [hn]; exact fresh_zero _
    exact (h.fresh hf η hs.1 hs.2.1 hn).2 a
  obtain ⟨r,p⟩ := regular_osc chk sp hf a
  refine ⟨⟨r.lifts,p,?_⟩, ?_, ⟨_,r⟩, ?_, d.ice.extra _⟩
  · intro k hk ho
    by_cases hk0 : k = 0
    · rw [hk0, Clock.mode_DC, Clock.mean_osc]
    rw [mode_osc hk hk0]
    by_cases hz : tone f k = 0
    · rw [hz]; rfl
    obtain ⟨η,hi,rfl⟩ := angle_pitch hk (active (booth_band hf) hc hk hz)
    have hn : η ≠ 0 := by rintro rfl; exact hk0 enc_zero
    exact (ho ((d.ice.has _).mpr ⟨_,(h.fresh hf _ hi hn hz).1,(d.hail η).symm⟩).2).elim
  · intro k hk
    obtain ⟨_,hs,rfl⟩ := (d.ice.has k).mp hk
    intro x hx
    rw [d.ice.face] at hx
    exact (dark x hx).mono (fun z hz => not_ne_iff.mp fun hn => hz ((fresh hs).support z hn))
  intro k hk
  obtain ⟨_,hs,rfl⟩ := (d.ice.has k).mp hk
  exact fun _ hw => (d.ice.window _ hs _ hw).soft _ (fresh hs)

variable [ClockTheory]

omit d in
private theorem play {T : Op b.page} (v : T.Valid)
    (hf : o.booth s τ G f) (hc : Confined groupAngle f)
    (dc : ∀ z, o.booth s τ G (idle z) →
      o.booth s τ G (idle (fun a => T.row 0 a (z a))))
    (waves : ∀ η, Snow b η → o.booth s τ G
      (sound (pitch η) (fun a => T.row (pitch η) a (tone f (pitch η) a)))) :
    o.booth s τ G (T.run f) := by
  refine v.of_lines chk.full.stable (booth_band hf) ?_
  intro k hk hn
  by_cases hz : k = 0
  · subst k; rw [sound_dc]
    exact dc _ (sp.mean hf)
  obtain ⟨η,i,rfl⟩ := angle_pitch hk (active (booth_band hf) hc hk hn)
  have nz : η ≠ 0 := by rintro rfl; exact hz enc_zero
  exact waves _ (h.fresh hf _ i nz hn).1

theorem seatbelt (dark : ∀ x, ¬ lit b x → NearZ x {z | ¬ lit b z})
    (per : ∀ η, ∃ c, ∀ x, o.rig.beacon.per (pitch η) x = c) :
    Seatbelt o s τ G offers groupAngle where
  fine := fine d h chk sp dark
  echo ht _ hr _ hf hc :=
    play h chk sp hr.op hf hc (fun _ hz => chk.inert_echo ht hr.live hz)
      (fun _ hs => h.echo hf _ hs.1 hs.2.1 hr)
  act {r j _} _ _ hf hc _ c e := by
    have safe := chk.rig.safe
    refine play h chk sp ((validKey _ r safe j).wire c e) hf hc ?_ ?_
    · intro z _
      simp only [Device.wire, row_key, ite_true,
        ((validKeyRaw _ r safe j).row_linear CartInt.zero).map_zero, map_zero]
      exact zeroIn chk.full.stable
    intro η hs
    obtain ⟨_,sf,eq⟩ := d.wire r j hs c e
    simp only [eq]
    exact h.still hf _ hs.1 hs.2.1 _ sf
  paint hf hc := by
    have still η : Still b (fun _ => o.rig.beacon.per (pitch η)) := by
      obtain ⟨_,e⟩ := per η
      rw [funext e]
      exact Disk.still_const _
    refine play h chk sp (validPaint chk.rig.per) hf hc ?_
      (fun η hs => h.still hf _ hs.1 hs.2.1 _ (still η))
    intro z hz
    obtain ⟨c,e⟩ := per 0
    rw [pitch,enc_zero] at e
    simp only [paint, funext e]
    exact Hull.Stable.smul chk.full.stable c (f := fun _ => idle z) hz

end Polar
end

section

/-! ## The hard-seat kernel calculation

An approved hop transfers the hard slot tests. A playing device
admits a representation by paths making only approved hops.
Approval at `.mac none` means successful reads have zero displacement.
-/

open ZoomCalc Place Aurora Horizontal Aurora.Weather
open Horizontal renaming line → tone
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket]
variable {b : Book} (o : Office b) (s : Show o.toJar) (τ : Season)
  (invites : Ceremony b.page → Prop)

/-- A hop result. -/
def Ran (H : Hop b.page) (f g : Film b.page) : Prop :=
  ∀ d L, CartInt L → seat g d L = H.run (seat f) d L

/-- Transfer before gate screening or ceremonies. -/
structure Approved (t : Ret) (H : Hop b.page) : Prop where
  carries {d L} : CartInt L → H.mul d L ≠ 0 → s.Admits (H.back d L) L →
    s.Admits d L ∧ (d = H.back d L ∨ ∃ k, L = k.word ∧ Ride s t d (H.back d L) k)
  back (d L u) : H.back (d.shift u) L = (H.back d L).shift u
  sky {f} : o.space s τ f → Confined groupE f → ∀ d L, CartInt L →
    seat f (H.back d L) L ≠ 0 → ∀ u, H.mul (d.shift u) L = H.mul d L
  transfer {f} : o.space s τ f → Confined groupE f → ∃ g, o.space s τ g ∧ Ran H f g

structure ApprovedPlus (t : Ret) (H : Hop b.page) : Prop
    extends Approved o s τ t H where
  party {c} : invites c → ∀ p ∈ c.scans, H.Safe s.Admits p c.scans

/-- Hard slots at this device are processed by a family of paths.
The rows on all other slots are immaterial here. -/
def Playing (t : Ret) (D : Device b.page) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → Road b.page),
    D.Roads p ∧ ∀ i c e v, ApprovedPlus o s τ invites t (step (p i) c e v)

/-- Tag for nonlocality of a device. -/
def tagRet (t : Ret) : Key → Ret
  | .buzz => .mac none
  | .C | .T => t

/-- Suitability for hard slots. -/
structure Booking : Prop where
  disk : Disk o
  safe : o.rig.dock.Safe
  play (t j) : Playing o s τ invites (tagRet t j) (keyRaw o.rig.dock t j)
  fine {f} : o.space s τ f → Confined groupE f → Fine o.rig.dock f
  point (k j) : CartInt k → groupE (tag k) → Point o.rig.dock (.mac none) j k

variable {o s τ invites} {t : Ret} {D : Device b.page} {H : Hop b.page} {f : Film b.page}
  {G : Gate b.page} {l : Load}

theorem Ran.confined {g} (h : Ran H f g) {reg} (hc : Confined reg f) : Confined reg g := by
  intro d L hi
  rw [h d L hi, Hop.run]
  exact fun hn => hc hi (mul_ne_zero_iff.mp hn).2

theorem Approved.fixed (h : Approved o s τ (.mac none) H)
    (hf : o.space s τ f)
    {d L} (hi : CartInt L) (he : H.run (seat f) d L ≠ 0) :
    H.back d L = d := by
  obtain ⟨hm,ha⟩ := mul_ne_zero_iff.mp he
  rcases (h.carries hi hm (hf.1.carries hi ha)).2 with e | ⟨_,_,r⟩
  · exact e.symm
  · exact False.elim r.release

theorem Approved.screen [FourierTheory] (h : Approved o s τ t H)
    (tile : G.Tile s l) {U} (rail : G.Rail s t U)
    (hf : o.booth s τ G f) (hc : Confined groupE f) (hs : Supported U f) :
    ∃ g, o.booth s τ G g ∧ Ran H f g := by
  obtain ⟨g,hg,r⟩ := h.transfer hf.1 hc
  refine ⟨g,⟨hg,hop_gate hg.1.regular.band r hf.2 ?_ (fun _ => tile.axis) h.back ?_⟩,r⟩
  · exact fun _ => not_ne_iff.mp fun he => r.confined hc CartInt.zero he rfl
  intro d L hi hm ha
  refine ⟨?_, h.sky hf.1 hc d L hi ha⟩
  have q := hf.1.1.carries hi ha
  have ok := hf.2.ok hi ha
  obtain ⟨p,e|⟨_,rfl,ride⟩⟩ := h.carries hi hm q
  · rw [← e] at ok ⊢
    exact ⟨ok,fun hx => ⟨hx,fun _ => rfl⟩,id⟩
  exact rail.ride ride (hs.mem ha) hi p q ok

theorem Booking.key (h : Booking o s τ invites) (t j) :
    Playing o s τ invites (tagRet t j) (Horizontal.key o.rig.dock t j) := by
  obtain ⟨I,fin,p,r,u⟩ := h.play t j
  refine ⟨I,fin,p,?_,u⟩
  intro L hi he η hη F hf
  rw [row_key, ite_eq_right, r _ hi he _ hη _ hf]
  exact fun e => he (by simpa using congrArg eh e)

theorem Booking.mac (h : Booking o s τ invites) (date j) :
    Playing o s τ invites (tagRet (.mac date) j) (prism o.rig.dock date j) := by
  cases j
  · exact h.play _ _
  · exact h.key _ _
  · exact h.key _ _

/-! ### Multiplier hops -/

/-- The hard multiplier response in one hop. Assume it agrees with
the multiplier on all hard labels. -/
theorem Approved.hush [FourierTheory] [IntegrationTheory]
    (h : Approved o s τ (.mac none) H)
    (tile : G.Tile s l)
    (hf : o.booth s τ G f) (hc : Confined groupE f)
    (F : Air → K4 → Code b.page K → KC)
    (eq : ∀ d L, CartInt L → groupE L →
      H.back d L = d ∧ H.mul d L = F d.1 d.2.2 L.1) :
    ∃ y, o.booth s τ G y ∧ Confined groupE y ∧
      ∀ k, CartInt k → groupE (tag k) → ∀ a x,
        tone y k a x = F a x (eh k) * tone f k a x := by
  obtain ⟨y,hy,r⟩ := h.screen tile .mac_none hf hc everywhere
  refine ⟨y,hy,r.confined hc, fun k hk he a x => ?_⟩
  have slot θ : seat y (a,θ,x) (eh k,gh k) =
      F a x (eh k) • seat f (a,θ,x) (eh k,gh k) := by
    obtain ⟨e,m⟩ := eq (a,θ,x) _ (int_tag hk) he
    rw [r _ _ (int_tag hk), Hop.run, e, m]; rfl
  rw [tone, tone, mode_seat (booth_band hy).lifts, mode_seat (booth_band hf).lifts,
    funext slot, fourierCoeffZ_smul]
  rfl

variable [ClockTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]

/-! ### Device action -/

theorem Booking.act (h : Booking o s τ invites) {offers}
    (chk : Checked o s τ G offers l) {t j U} (call : Called o s G t j U)
    (hf : o.booth s τ G f) (hc : Confined groupE f) (hs : Supported U f) (c e) :
    o.booth s τ G (((Horizontal.key o.rig.dock t j).wire c e).run f) := by
  obtain ⟨_,_,_,r,u⟩ := h.key t j
  have rail : G.Rail s (tagRet t j) U := by
    cases j
    · exact .mac_none
    · exact (call.resolve_left (by intro e; cases e)).2
    · exact (call.resolve_left (by intro e; cases e)).2
  exact r.stable (validKey _ _ h.safe _) chk.full.stable chk.regular
    (chk.regular hf).band hc c e
    (fun i v => (u i c e v).screen chk.tile rail hf hc hs)

omit [ClockTheory] [IntegrationTheory] [GenericTheory] in
theorem band_packet {y}
    (hy : (o.house s τ).Has y) :
    (Band o.wide).Matrix (Function.uncurry y) :=
  fun i j => (hy i j).1.regular.band

theorem Booking.key_pin (h : Booking o s τ invites) (t j) {y}
    (hy : (o.house s τ).Has y)
    (a θ) {L} (hi : CartInt L) (he : groupE L) :
    still a θ L
        (Function.curry ((Horizontal.key o.rig.dock t j).run (Function.uncurry y))) =
      (keyRaw o.rig.dock t j).row (nail L) (still a θ L y) := by
  obtain ⟨_,_,_,r,-⟩ := h.key t j
  refine (r.pin (validKey _ _ h.safe _) (band_packet hy) hi he a θ).trans ?_
  rw [row_key, ite_eq_right]
  · rfl
  · exact fun e => he (by simpa [nail] using congrArg eh e)

theorem Booking.pins (h : Booking o s τ invites) : o.Pins s τ where
  C t _ _ hy _ _ _ := h.key_pin t .C hy _ _
  T t _ _ hy _ _ _ := h.key_pin t .T hy _ _
  buzz t _ hy _ _ _ := h.key_pin t .buzz hy _ _

/-! ### Mac slice -/

theorem Booking.slice (h : Booking o s τ invites)
    (date j) (rest : tagRet (.mac date) j = .mac none)
    {y y'} (hy : (o.house s τ).Has y) (hh : Hushed y)
    (hy' : (o.house s τ).Has y') (hh' : Hushed y')
    {U a a' θ θ' z} (e : Slice U a a' θ θ' z y y') :
    Slice U a a' θ θ' z
      (Function.curry ((prism o.rig.dock date j).run (Function.uncurry y)))
      (Function.curry ((prism o.rig.dock date j).run (Function.uncurry y'))) := by
  have m := h.mac date j
  rw [rest] at m
  obtain ⟨_,_,p,r,u⟩ := m
  have spot {Y} (h : (o.house s τ).Has Y) (hh : Hushed Y) :
      (Spot p).Matrix (Function.uncurry Y) :=
    fun _ _ => ⟨hh _ _, fun i c e v _ _ => (u i c e v).fixed (h _ _)⟩
  exact r.slice (validPrism h.safe _ _) (h.disk.rest _ _)
    (band_packet hy) (band_packet hy') (spot hy hh) (spot hy' hh') e

omit [FourierTheory] [IntegrationTheory] [GenericTheory] in
theorem Booking.point_stationary (h : Booking o s τ invites)
    (pg : PointG o.rig.dock) (k j) (hi : CartInt k) :
    Point o.rig.dock (.mac none) j k := by
  by_cases he : (tag k).1 = 0
  · by_cases hg : (tag k).2 = 0
    · obtain ⟨η,_,rfl⟩ := angle_pitch hi (Prod.ext he hg)
      exact h.disk.point _ _ _
    · exact pg _ _ (by intro e; cases e) k ⟨he,hg⟩
  exact h.point k j hi he

theorem Booking.shunt (h : Booking o s τ invites)
    (pg : PointG o.rig.dock)
    (fine : ∀ ⦃f⦄, o.space s τ f → Fine o.rig.dock f) :
    o.Shunt s τ where
  buzz date := by
    intro _ _ hy hh _ hy' hh' _
    exact h.slice date .buzz rfl hy hh hy' hh'
  CT hy hh hy' hh' _ _ _ _ _ _ e :=
    ⟨h.slice none .C rfl hy hh hy' hh' e, h.slice none .T rfl hy hh hy' hh' e⟩
  mode k x hi hn := by
    have row j := (h.point_stationary pg k j hi).matrix h.safe hi hn x
    obtain ⟨C,c⟩ := row .C
    obtain ⟨T,t⟩ := row .T
    refine ⟨C,T,fun y hy a => ?_⟩
    have f : Space.Matrix (Fine o.rig.dock) (Function.uncurry y) :=
      fun i j => fine (hy i j)
    exact ⟨c _ _ (band_packet hy) f a, t _ _ (band_packet hy) f a⟩

/-! ### Mac ceremonies -/

variable [ArcTheory] [RailTheory]

theorem Booking.angled (h : Booking o s τ invites) {c}
    (valid : c.Valid s) (invite : invites c) : o.Angled s τ c := by
  suffices play : ∀ date j, ∀ ⦃y : K → packet b.page⦄,
      (∀ t ∈ c.wash.set, (o.house s τ).Has (y t) ∧ Hushed (y t)) →
      c.matrix y → c.matrix (fun t =>
        Function.curry ((prism o.rig.dock date j).run (Function.uncurry (y t)))) by
    exact
      ⟨fun _ _ hy => play _ .buzz (fun t ht => ⟨(hy t ht).1,(hy t ht).2.1⟩),
       fun _ _ hy => play _ .C hy, fun _ _ hy => play _ .T hy⟩
  intro date j y hy tune i j' p hp
  obtain ⟨_,_,_,r,u⟩ := h.mac date j
  rw [← valid.wash hp] at hy
  refine r.tunes (validPrism h.safe _ _) (h.disk.rest _ _)
    (valid.valid.scans hp) (fun t ht => band_packet (hy t ht).1)
    (fun t ht => (hy t ht).2)
    (fun _ => tune _ _ p hp) ?_ (i,j')
  intro k a e v
  exact ((u k a e v).party invite p hp).tunes
    (fun t ht _ _ => ((hy t ht).1 a.1 a.2).1.carries)
    (fun q hq _ => tune _ _ q hq)

end

/-! ## Starting the engine

Here is how the calculations fit together. Do the sector
verifications before the last optical pass: we may use all-sector
admission (`Fine`) in verifying that pass.
-/

open ZoomCalc Place Aurora Horizontal Aurora.Weather
open Horizontal renaming line → tone
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket] {b : Book}
  (o : Office b) (s : Show o.toJar) (τ : Season)
  (M : Lightbox b (Code b.page K))
  (offers : Facing → Prop)
  (invites : Ceremony b.page → Prop)

/-- Echo via pips (strip theorem). -/
def Receives : Prop :=
  ∀ ⦃G l⦄, Checked o s τ G offers l →
    ∀ ⦃l' E p m⦄, Report b o.oracle l' E p m →
    ∀ ⦃f⦄, o.booth s τ G f → Pips p (o.booth s τ G) f →
      o.booth s τ G ((echo E).run f)

/-- Setup before the final optical pass. -/
structure Ready : Prop where
  mint : o.Mint s τ
  checked {G l} : G.Tile s l → Checked o s τ G offers l
  receives : Receives o s τ offers
  polar {G l} : G.Tile s l → Polar o s τ G
  dark : ∀ x, ¬ lit b x → NearZ x {z | ¬ lit b z}
  per (η) : ∃ c, ∀ x, o.rig.beacon.per (pitch η) x = c
  booking : Booking o s τ invites
  radio {G l} : G.Tile s l → Radio o s τ G M
  hush : ∃ F, Hush o.a M F ∧
    ∀ k, CartInt k → groupE (tag k) → ∀ a x, o.rig.beacon.per k x = F a x (eh k)
  sold : o.Sold s τ (s.program.stage ≠ .late) offers
  point : PointG o.rig.dock

/-- Ready for optical pass; and pass valid. -/
structure OnAir : Prop extends Ready o s τ M offers invites where
  optical : Optical o s τ

variable {o s τ M offers invites} {G : Gate b.page} {l : Load}
variable [FourierTheory] [IntegrationTheory] [ArcTheory]

namespace Ready
variable (h : Ready o s τ M offers invites) (tile : G.Tile s l)
include h tile

theorem split : Split o s τ G :=
  Worlds.split h.mint tile (h.checked tile).full.stable

variable [ClockTheory]

theorem yaw : Seatbelt o s τ G offers groupAngle :=
  (h.polar tile).seatbelt h.booking.disk (h.checked tile) (h.split tile) h.dark h.per

omit [ArcTheory] in
theorem transition : Seatbelt o s τ G offers groupG :=
  (h.checked tile).transition h.sold h.point

variable [GenericTheory]

theorem hard : Seatbelt o s τ G offers groupE where
  fine hf := h.booking.fine hf.1
  paint := by
    obtain ⟨_,hush,per⟩ := h.hush
    exact (h.radio tile).paint (h.checked tile) hush per
  echo _ _ hr _ hf hc := h.receives (h.checked tile) hr hf
    ((h.radio tile).pips (h.split tile) hr.gust hf hc)
  act call := h.booking.act (h.checked tile) call

variable [Axis.Theory]
omit tile

theorem fine {f} (hf : o.space s τ f) : Fine o.rig.dock f :=
  let t : Gate.blank.Tile s .bare := Gate.blank_tile
  (h.checked t).join_fine (h.split t) (h.transition t) (h.hard t) (h.yaw t)
    ⟨hf,Gate.blank_holds _⟩

theorem shunt : o.Shunt s τ :=
  h.booking.shunt h.point (fun _ hf => h.fine hf)

end Ready

variable [ClockTheory] [GenericTheory] [Axis.Theory]

theorem OnAir.corner (h : OnAir o s τ M offers invites)
    (t : G.Tile s l) : o.Corner s τ G l :=
  (h.checked t).join h.optical (h.split t) (h.transition t) (h.hard t) (h.yaw t)

/-- Full era (before checking the seeds). -/
structure Festival (o : Office b)
    (M : Lightbox b (Code b.page K))
    (offers : Facing → Prop)
    (invites : Show o.toJar → Ceremony b.page → Prop) : Prop where
  program {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid → OnAir o s τ M offers (invites s)
  sound : o.rig.Sound
  disk : Disk o
  ether {c} : o.ether c → ∀ a u z, Fuzzy |b.ann.level z.1| (2 * b.dial.Hdiam) →
    c (a + Pi.single 1 u) z = c a z
  imports {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid →
    s.program.stage = .idle → o.good s τ ≤ o.space s τ
  season_mono {s : Show o.toJar} {τ τ' : Season} :
    s.Valid → τ.Valid → τ'.Valid → τ.Widens τ' → o.space s τ ≤ o.space s τ'
  projection {s : Show o.toJar} {τ : Season} : s.Valid → τ.Valid → ∀ {y},
    o.space s τ y → ∃ z, o.good s τ z ∧
      ∀ a k, CartInt k → eh k = 0 → chi k = 0 →
        Clock.mode (fun p => z (a,p)) k = Clock.mode (fun p => y (a,p)) k

namespace Festival
variable {inv : Show o.toJar → Ceremony b.page → Prop} (h : Festival o M offers inv)
include h

theorem guarded : o.Guarded where
  ether := h.ether
  corner hs ht := (h.program hs ht).corner

theorem hot : o.Hot where
  sound := h.sound
  imports := h.imports
  season_mono := h.season_mono
  soft hs ht f := ((h.program hs ht).mint.cool (z := Function.uncurry f)).trans and_comm
  baseWage hs ht y hy sc hm d hp := by
    have m := (h.program hs ht).mint
    simpa only [m.dye, m.dyeE, one_mul] using! m.wage hy CartInt.zero hm hp
  projection := h.projection
  place hs ht l t u := by
    rw [← Office.booth_blank]
    exact (h.guarded.corner hs ht Gate.blank_tile).place u Gate.blank_rail
  buzz hs ht := by
    rw [← Office.booth_blank]
    exact (h.guarded.corner hs ht (l := .bare) Gate.blank_tile).buzz

end Festival

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Worlds
