module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadArms

/-!
# Junction test boxes and their change of chart

Move between

* `Patch` test boxes: as in `Brink`, but here present throughout
  a sleeve, and without depth tilt;
* `Mouth` test boxes: on a Penrose section, adjusted radius and angle.

The boxes survive the change of chart. In particular the angular
fee is exactly `bandN`; no fee from distorting the angle or from
its effect on adjusted radius needs to be added. We give the argument
once (`Wick`, in **unscaled** transverse coordinates), using

* placement accuracy that increases toward the center;
* analytic prices: even where the mismatch itself is large compared
  to the box, its variation is estimated on the whole box.

Used to load junctions in both directions (ADS jbelt; cf. dstations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false

-- Throughout this internal implementation, work with a common set
-- of hypotheses or theories even when a lemma uses just a few.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped XPay KArith

open ZoomCalc D

variable [Request] [Design] [Forecast] [Zoom]

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest}
variable {x y : K × K} {q z u : K4} {t h r : ℝ} {Z : Set K}
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]

/-- Box in the two transverse coordinates: normal, angular. Here
and below the normal variable is adjusted to agree (approximately)
between charts. -/
abbrev transverse (s : Stage) (h : ℝ) (x : K × K) :=
  disc h x.1 ×ˢ disc s.bandN x.2

/-- Radial tests in unscaled normal units. -/
structure Wick (s : Stage) (Z : Set K) (h : ℝ) (x : K × K) : Prop where
  ring : Price (garthFee s) x.1
  rad : s.Rad Z (x.1 / s.α) (h - s.peel)

/-- Minimal unscaled fee. -/
abbrev radialMin (s : Stage) := s.bandN + s.fy (0.095*s.w)

structure Fat (s : Stage) (x : K × K) (t : ℝ) : Prop where
  lo : garthFee s ≤ t
  size : ExactPrice t (s.α + |x.1|)

theorem exists_fat (hx : Price (garthFee s) x.1) : ∃ t, Fat s x t := by
  obtain ⟨t,e⟩ := exists_exact (add_pos_of_pos_of_nonneg (alpha_pos s) (abs_nonneg x.1)).ne'
  exact ⟨t, ((alpha_exact s).price.mono (by xpay s.weight_pos []) |>.add hx.abs).le e.low,e⟩

namespace Fat
variable (f : Fat s x t)
include f

theorem hi : t ≤ s.peel :=
  (f.size.price.of_le (alpha_pos s).le (le_add_of_nonneg_right (abs_nonneg _))).le
    (alpha_exact s).low

theorem slot : garthFee s ≤ t ∧ t ≤ s.peel := ⟨f.lo,f.hi⟩

theorem normal : Price t x.1 :=
  f.size.price.of_abs_le ((le_add_of_nonneg_left (alpha_pos s).le).trans (le_abs_self _))

theorem adjusted : ExactPrice (t - s.peel) (1 + |x.1 / s.α|) := by
  simpa only [abs_div,abs_of_pos (alpha_pos _),add_div,div_self (alpha_pos s).ne']
    using f.size.div (alpha_exact s)

theorem move (e : High t (y.1 - x.1)) : Fat s y t := by
  have p : High t (|y.1| - |x.1|) := e.of_abs_le (abs_abs_sub_abs_le_abs_sub _ _)
  refine ⟨f.lo, ?_⟩
  simpa only [add_assoc,add_sub_cancel] using f.size.add p

theorem near (hx : Price (-s.pitchR) (x.1 / s.α)) : s.fy 0.4 ≤ t := by
  have g := ((Price.one.mono (by xpay s.weight_pos [])).add hx.abs).le f.adjusted.low
  exact le_trans (by xpay s.weight_pos []) (le_sub_iff_add_le.mp g)

end Fat

namespace Wick
variable (w : Wick s Z h x)
include w

theorem mono (le : h ≤ r) : Wick s Z r x :=
  ⟨w.ring, rad_mono w.rad (sub_le_sub_right le _)⟩

theorem floor : radialMin s ≤ h := (sub_le_sub_iff_right s.peel).mp w.rad.sill

theorem angular : s.bandN ≤ h :=
  le_trans (by xpay s.weight_pos []) w.floor

theorem fat (f : Fat s x t) : t ≤ h := by
  have g := f.adjusted.price.le w.rad.far
  karith [g, show 0 ≤ s.fy (0.05*s.w) by xpay s.weight_pos []]

theorem move (hs : s.Valid) (e : High h (y.1 - x.1)) : Wick s Z h y := by
  have p := w.ring.add (e.price.mono (le_trans (by xpay s.weight_pos []) w.floor))
  rw [add_sub_cancel] at p
  refine ⟨p, hs.bark.nudge w.rad ?_⟩
  rw [← sub_div]
  exact (e.price.div (alpha_exact s).low).mono
    (sub_le_self _ (by xpay s.weight_pos []))

end Wick

/-- A cap on the radial fee. -/
abbrev clamp (s : Stage) (t : ℝ) :=
  max (radialMin s) (2*t - 2*s.fee)

namespace Fat
variable (f : Fat s x t)
include f

theorem sturdy : t + s.fy (0.05*s.w) < 2*t - 2*s.fee := by
  have g : 2*s.fee + s.fy (0.05*s.w) < t :=
    lt_of_lt_of_le (by xpay s.weight_pos []) f.lo
  karith [g]

theorem gain : t < 2*t - s.fee := by
  have g : s.fee < t := lt_of_lt_of_le (by xpay s.weight_pos []) f.lo
  karith [g]

theorem wick (hs : s.Valid) : Wick s Z (clamp s t) x := by
  refine ⟨f.normal.mono f.lo, ?_⟩
  by_cases hx : Price (-s.pitchR) (x.1 / s.α)
  · exact rad_mono (hs.bark.wide ..) (by xpay s.weight_pos [And.intro (f.near hx) f.hi])
  refine ⟨?_, f.adjusted.low.mono ?_, fun g => (hx g).elim⟩
  · exact sub_le_sub_right (le_max_left _ _) _
  · have e := lt_of_lt_of_le f.sturdy (le_max_right (radialMin s) _)
    unfold clamp
    karith [e]

/-- A quadratic error preserves radial tests. -/
theorem shift (hs : s.Valid) (w : Wick s Z h x)
    (e : Price (2*t-s.fee) (y.1 - x.1)) : Wick s Z h y := by
  have g := f.move (e.high f.gain)
  rcases le_total h (2*t-2*s.fee) with hl|hl
  · have p : 0 < s.fee := by xpay s.weight_pos []
    exact w.move hs (e.high (by karith [hl,p]))
  · exact (g.wick hs).mono (max_le w.floor hl)

end Fat

/-- A change in transverse coordinates satisfying the placement
estimates we need. -/
structure Curl (s : Stage) (p : K × K → K × K) : Prop where
  hol {x : K × K} : Price (garthFee s) x.1 → Hol p (disc (garthFee s) x)
  mismatch {x : K × K} {t : ℝ} : Fat s x t →
    Price (2*t-s.fee) ((p x).1 - x.1) ∧ Price t ((p x).2 - x.2)

namespace Curl
variable {p : K × K → K × K} (P : Curl s p)
include P

theorem wick (hs : s.Valid) (w : Wick s Z h x) : Wick s Z h (p x) :=
  let ⟨_,f⟩ := exists_fat w.ring
  f.shift hs w (P.mismatch f).1

/-- Key variation estimate: at a capped test fee, increments
preserve both fees sharply. -/
theorem change (f : Fat s x t) (w : Wick s Z h x) (hc : h ≤ clamp s t)
    (hy : y ∈ transverse s h x) :
    p y ∈ transverse s h (p x) := by
  have dp := mem_disc.mp hy.1
  have dn := mem_disc.mp hy.2
  suffices High h ((p y).1 - y.1 - ((p x).1 - x.1)) ∧
      High s.bandN ((p y).2 - y.2 - ((p x).2 - x.2)) from
    ⟨mem_disc.mpr (by
       simpa only [sub_sub_sub_comm (p y).1 y.1,sub_add_cancel] using this.1.add dp),
     mem_disc.mpr (by
       simpa only [sub_sub_sub_comm (p y).2 y.2,sub_add_cancel] using this.2.add dn)⟩
  rcases lt_or_ge s.bandN t with near|far
  · -- Placement alone suffices here, on the whole box.
    have g := f.move (dp.mono (w.fat f))
    have m := P.mismatch f
    have n := P.mismatch g
    refine ⟨(n.1.sub m.1).high (lt_of_le_of_lt hc (max_lt ?_ ?_)), (n.2.sub m.2).high near⟩
    · xpay s.weight_pos [And.intro near.le f.hi]
    · have b : 0 < s.fee := by xpay s.weight_pos []
      karith [b]
  · -- Here use Schwarz on disc t: gain exactly N−t.
    have d : High s.bandN (y - x) := (dp.mono w.angular).pair dn
    have e := mem_disc.mpr (d.mono far)
    have m := (P.hol w.ring).mono (disc_anti f.lo)
    have a := (m.fst.sub (.fst .id)).high_sub_disc
      (fun _ gz => (P.mismatch (f.move (mem_disc.mp gz).fst)).1) e mem_disc_self d
    have b := (m.snd.sub (.snd .id)).high_sub_disc
      (fun _ gz => (P.mismatch (f.move (mem_disc.mp gz).fst)).2) e mem_disc_self d
    refine ⟨a.mono (hc.trans (max_le ?_ ?_)), b.mono (by karith)⟩
    · have g : radialMin s ≤ s.bandN + t - s.fee := by xpay s.weight_pos [f.slot]
      karith [g]
    · have g : 0 ≤ s.fee := by xpay s.weight_pos []
      karith [g,far]

theorem maps (hs : s.Valid) (w : Wick s Z h x) :
    ∃ k, Wick s Z k (p x) ∧ Set.MapsTo p (transverse s h x) (transverse s k (p x)) := by
  obtain ⟨j,f⟩ := exists_fat w.ring
  rcases le_total h (clamp s j) with hl|hl
  · exact ⟨_,P.wick hs w,fun _ => P.change f w hl⟩
  · exact ⟨_,P.wick hs (f.wick hs),fun _ hy =>
      P.change f (f.wick (Z := Z) hs) le_rfl ⟨disc_anti hl hy.1,hy.2⟩⟩

end Curl

/-! ## Patches and mouths -/

/-- The Penrose transverse coordinates. -/
def neck (s : Stage) (u : K4) := (s.overlapCoord u,u 3)

/-- Projection onto the Penrose section. -/
def channel (c : Chamber) (s : Stage) (q : K4) := neck s (c.upChart s q)

/-- From the Penrose section to the chart. -/
def paint (c : Chamber) (s : Stage) (x) := c.downChart s (s.nook x)

def letter (c : Chamber) (q : K4) := (c.pJ - q 2, q 3)

def plumb (s : Stage) (x : K × K) := (s.α * x.1,x.2)
def unplumb (s : Stage) (x : K × K) := (x.1 / s.α,x.2)

theorem un_plumb : unplumb s (plumb s x) = x :=
  Prod.ext (mul_div_cancel_left₀ _ (alpha_pos s).ne') rfl
theorem plumb_un : plumb s (unplumb s x) = x := Prod.ext (mul_div_cancel₀ _ (alpha_pos s).ne') rfl

/-- A chart test, even required away from wake, and without depth tilt. -/
structure Patch (c : Chamber) (s : Stage) (Z : Set K) (h : ℝ) (q : K4) : Prop
    extends Wick s Z h (c.letter q)

/-- On the section, a test with **scaled** fee. -/
structure Mouth (s : Stage) (Z : Set K) (r : ℝ) (x : K × K) : Prop where
  garth : x.1 ∈ s.garth
  rad : s.Rad Z x.1 r

theorem Mouth.wick (m : Mouth s Z r x) : Wick s Z (r+s.peel) (plumb s x) :=
  ⟨m.garth, by simpa [plumb,mul_div_cancel_left₀ _ (alpha_pos s).ne'] using m.rad⟩

theorem mouth (w : Wick s Z h (plumb s x)) : Mouth s Z (h-s.peel) x :=
  ⟨w.ring, by simpa only [plumb,mul_div_cancel_left₀ _ (alpha_pos s).ne'] using w.rad⟩

theorem plumb_move (m : y ∈ transverse s r x) :
    plumb s y ∈ transverse s (r+s.peel) (plumb s x) :=
  ⟨mem_disc.mpr (by
    dsimp only [plumb]; rw [← mul_sub,add_comm]
    exact (alpha_exact s).price.mul_high (mem_disc.mp m.1)),m.2⟩

theorem of_plumb_move (m : plumb s y ∈ transverse s h (plumb s x)) :
    y ∈ transverse s (h-s.peel) x :=
  ⟨mem_disc.mpr (by
    have g := (mem_disc.mp m.1).div (alpha_exact s).low
    simpa only [plumb,← mul_sub,mul_div_cancel_left₀ _ (alpha_pos s).ne'] using g),m.2⟩

theorem letter_motion : (c.letter z).1 - (c.letter q).1 = -(z 2 - q 2) := by
  dsimp only [letter]; abel

theorem letter_move (m : z ∈ rindBox s h q) :
    c.letter z ∈ transverse s h (c.letter q) :=
  ⟨mem_disc.mpr (letter_motion.symm ▸ (mem_disc.mp (m 2)).neg),m 3⟩

theorem of_letter_move (m : c.letter z ∈ transverse s h (c.letter q))
    (mz : z ∈ disc s.rindTurn q) : z ∈ rindBox s h q := by
  rw [mem_box]; intro i; fin_cases i
  · exact (mem_disc.mp mz).apply 0
  · exact (mem_disc.mp mz).apply 1
  · change High h (z 2 - q 2)
    simpa only [letter_motion,neg_neg] using (mem_disc.mp m.1).neg
  · exact mem_disc.mp m.2

theorem Wick.coarse (w : Wick s Z h x) : transverse s h x ⊆ disc s.bandN x :=
  fun _ m => mem_disc.mpr (((mem_disc.mp m.1).mono w.angular).pair (mem_disc.mp m.2))

namespace Patch
variable (p : c.Patch s Z h q)
include p

theorem coarse : rindBox s h q ⊆ disc s.rindTurn q := by
  have a : s.rindTurn ≤ s.bandN := by xpay s.weight_pos []
  intro z m
  rw [mem_disc,high_pi_iff]; intro i; fin_cases i
  · exact mem_disc.mp (m 0)
  · exact mem_disc.mp (m 1)
  · exact (mem_disc.mp (m 2)).mono (a.trans p.angular)
  · exact (mem_disc.mp (m 3)).mono a

theorem through : rindBox s h q ⊆ disc s.fee q :=
  p.coarse.trans (disc_anti (by xpay s.weight_pos []))

theorem mem : q ∈ c.Q s := by
  rw [Room.Q,Set.mem_ofPred,← neg_sub (c.pJ) (q 2)]
  exact (p.ring.high (by xpay s.weight_pos [])).neg

theorem move (hs : s.Valid) (mz : z ∈ rindBox s h q) : c.Patch s Z h z :=
  ⟨p.toWick.move hs (mem_disc.mp (letter_move mz).1)⟩

variable (a : c.Quay s d G)
include a

theorem haze : c.Haze (garthFee s) (c.ann.x (q 2)) :=
  (a.haze_pitch (by xpay s.weight_pos [])).mpr p.ring

theorem mist : Mist s (garthFee s) (c.upChart s q) :=
  (a.price_axis (a.up_mem p.mem) (by xpay s.weight_pos [])).mp (by
    rw [a.down_up p.mem]; exact p.ring)

theorem fold : Hol c.fold (rindBox s h q) :=
  (a.proper.kit.fold_cheap.rate.hol _ p.mem).mono (p.through)

omit a in
theorem brink (hw : c.Wake s (c.ann.x (q 2)))
    (hf : s.front / 2 ≤ c.ann.x (q 2)) : c.Brink s Z h q :=
  ⟨hw, Quay.husk_above hf p.rad⟩

end Patch

theorem Brink.patch (b : c.Brink s Z h q) (a : c.Quay s d G) :
    c.Patch s Z h q :=
  ⟨⟨(a.haze_pitch (by xpay s.weight_pos [])).mp
    (haze_mono (a.wake_haze b.wake) (by xpay s.weight_pos [])), b.husk.wand⟩⟩

/-- A default patch through the sleeve. -/
abbrev patchMax (s : Stage) := s.bandN + s.peel

namespace Quay
variable (a : c.Quay s d G)
include a

theorem pitch_patch (p : Price (garthFee s) (c.pJ - q 2)) :
    c.Patch s Z (patchMax s) q := by
  refine ⟨⟨p, ?_⟩⟩
  rw [patchMax,add_sub_cancel_right]
  exact a.proper.valid.bark.wide ..

theorem mist_patch (p : Mist s (garthFee s) u) :
    c.Patch s Z (patchMax s) (c.downChart s u) :=
  a.pitch_patch ((a.price_axis (mist_pen p) (by xpay s.weight_pos [])).mpr p)

/-! ## Common coordinates -/

theorem ξ_exact (t) : ExactPrice 0 (s.ξ t) :=
  (a.proper.valid.frame.plane.bounds.ξ_unit _).exactPrice

theorem ξ_grade : Leveled s s.ξ :=
  let b := a.proper.valid.frame.plane
  ⟨⟨b.ξ_reg.lifts,b.ξ_reg.hol⟩,fun _ => (b.bounds.ξ.dif _).price⟩

theorem neck_nook (x) : neck s (s.nook x) = x :=
  Prod.ext (mul_div_cancel_right₀ _ (a.ξ_exact _).ne_zero) rfl

theorem mist_nook (hx : Price t (s.α * x.1)) : Mist s t (s.nook x) := by
  change Price t (s.α * (x.1 * s.ξ x.2))
  rw [← mul_assoc]
  simpa only [add_zero] using hx.mul (a.ξ_exact x.2).price

theorem overlap_price : Price t (s.overlapCoord u) ↔ Price t (u 2) := by
  constructor
  · intro h
    simpa only [Stage.overlapCoord, div_mul_cancel₀ _ (a.ξ_exact _).ne_zero, add_zero] using
      h.mul (a.ξ_exact (u 3)).price
  · intro h
    simpa only [Stage.overlapCoord, sub_zero] using h.div (a.ξ_exact (u 3)).low

theorem plumb_price : Price t (plumb s (neck s u)).1 ↔ Mist s t u := by
  change Price t (s.α * (_ / _)) ↔ Price _ _
  rw [← mul_div_assoc]
  constructor
  · intro h
    simpa only [div_mul_cancel₀ _ (a.ξ_exact _).ne_zero, add_zero] using
      h.mul (a.ξ_exact (u 3)).price
  · intro h
    simpa only [sub_zero] using h.div (a.ξ_exact (u 3)).low

/-- Transverse placement estimates at once in both directions. -/
theorem match_neck (hu : u ∈ s.U) (hp : Mist s t u)
    (ht : t ≤ s.peel) :
    let x := plumb s (neck s u)
    let y := c.letter (c.downChart s u)
    Price (2*t-s.fee) (y.1 - x.1) ∧ Price t (y.2 - x.2) := by
  refine ⟨?_,a.axis_angle hu (ht.trans (by xpay s.weight_pos [])) hp⟩
  have g := a.proper.deploy_ξ (y := dil s.α u) hu hp
  have h : 2*t - s.fee ≤ s.fy (s.cost / 2) := by
    have j : 2*s.peel - s.fee ≤ s.fy (s.cost / 2) := by xpay s.weight_pos []
    karith [ht,j]
  have r : dil s.α u 3 = u 3 := one_mul _
  rw [min_eq_right h,r] at g
  dsimp only [letter,plumb,neck,Stage.overlapCoord]
  rw [← mul_div_assoc]
  exact g

theorem up_hol_fee (hq : q ∈ c.Q s) :
    Hol (c.upChart s) (disc s.fee q) :=
  hol_pi_iff.mpr fun i => .mul (.const _) ((a.proper.kit.fold_cheap.rate.hol _ hq).apply i)

theorem up_angle (hq : q ∈ c.Q s) (h : z ∈ disc s.rindTurn q) :
    c.upChart s z 3 ∈ disc (s.fy s.geom) (c.upChart s q 3) := by
  change 1 * c.fold z 3 ∈ disc _ (1 * c.fold q 3)
  rw [one_mul,one_mul,mem_disc]
  exact (mem_disc.mp (a.proper.kit.fold_cheap.lip hq (by xpay s.weight_pos [])
    (disc_anti (by xpay s.weight_pos []) h))).apply 3

theorem overlap_lifts : Lifts s.overlapCoord :=
  (.div (.apply .id 2) (.post (.apply .id 3) a.ξ_grade.lifts) fun _ _ => (a.ξ_exact _).ne_zero)

theorem overlap_hol {T : Type} [Arcs T] {U : Set T} {f : T → K4} (z : K) (hf : Hol f U)
    (hp : ∀ y ∈ U, f y 3 ∈ disc (s.fy s.geom) z) :
    Hol (fun y => s.overlapCoord (f y)) U :=
  (hf.apply 2).div ((a.ξ_grade.hol z).comp (hf.apply 3) hp)
    (fun _ _ => a.ξ_exact _)

theorem channel_hol (hq : q ∈ c.Q s) :
    Hol (c.channel s) (disc s.rindTurn q) :=
  have hf := (a.up_hol_fee hq).mono (disc_anti
    (show s.fee ≤ s.rindTurn by xpay s.weight_pos []))
  (a.overlap_hol _ hf (fun _ hy => a.up_angle hq hy)).pair (hf.apply 3)

open T.Glide in
/-- Independence from the first two coordinates. -/
theorem up_tail (hq : q ∈ c.Q s) (he : z 2 = q 2) (ht : z 3 = q 3) :
    c.upChart s z 2 = c.upChart s q 2 ∧ c.upChart s z 3 = c.upChart s q 3 := by
  have g : (z-q) 2 = 0 := sub_eq_zero.mpr he
  have d : (z-q) 3 = 0 := sub_eq_zero.mpr ht
  have p := a.up_shift hq g (by rw [d,Turn,zero_div]; exact IntK.zero)
  rw [add_sub_cancel] at p
  rw [p]
  exact ⟨add_eq_left.mpr (show (z-q) 2 / _ = 0 by rw [g,zero_div]), add_eq_left.mpr d⟩

end Quay

/-! ## From patches to mouths -/

def stick (c : Chamber) (x : K × K) : K4 := ![0,0,c.pJ-x.1,x.2]
def rise (c : Chamber) (s : Stage) (x) := plumb s (c.channel s (c.stick x))

theorem letter_stick : c.letter (c.stick x) = x :=
  Prod.ext (sub_sub_cancel ..) rfl

theorem stick_in (hx : Price (garthFee s) x.1) : c.stick x ∈ c.Q s := by
  change High _ (c.pJ - x.1 - c.pJ)
  rw [sub_right_comm,sub_self,zero_sub]
  exact (hx.high (by xpay s.weight_pos [])).neg

theorem stick_hol (U) : Hol c.stick U := by
  rw [hol_pi_iff]; intro i; fin_cases i
  · exact .const _
  · exact .const _
  · exact .sub (.const _) (.fst .id)
  · exact .snd .id

theorem stick_move (m : y ∈ disc h x) : c.stick y ∈ disc h (c.stick x) := by
  rw [mem_disc,high_pi_iff]; intro i; fin_cases i
  · change High h (0 - (0 : K)); rw [sub_self]; exact .zero
  · change High h (0 - (0 : K)); rw [sub_self]; exact .zero
  · change High h (c.pJ - y.1 - (c.pJ - x.1))
    rw [sub_sub_sub_cancel_left,← neg_sub y.1]
    exact (mem_disc.mp m).fst.neg
  · exact (mem_disc.mp m).snd

namespace Quay
variable (a : c.Quay s d G)
include a

theorem rise_letter (hq : q ∈ c.Q s) :
    c.rise s (c.letter q) = plumb s (c.channel s q) := by
  obtain ⟨d₁,d₂⟩ := a.up_tail hq (z := c.stick (c.letter q)) (sub_sub_cancel ..) rfl
  unfold rise channel neck Stage.overlapCoord
  rw [d₁,d₂]

theorem rise_curl : Curl s (c.rise s) where
  hol {x} hx :=
    have p := (a.channel_hol (stick_in hx)).comp (stick_hol (disc (garthFee s) x))
      (fun _ hy => stick_move (disc_anti (by xpay s.weight_pos []) hy))
    ((Hol.const _).mul p.fst).pair p.snd
  mismatch {x t} f := by
    have h : c.stick x ∈ c.Q s := stick_in (f.normal.mono f.lo)
    have m := a.match_neck (a.up_mem h) ((a.price_axis (a.up_mem h)
      (f.hi.trans (by xpay s.weight_pos []))).mp (by
        rw [a.down_up h]
        change Price _ (c.letter _).1
        rw [letter_stick]; exact f.normal)) f.hi
    rw [a.down_up h,letter_stick] at m
    rw [← neg_sub x.1, ← neg_sub x.2]
    exact ⟨m.1.neg,m.2.neg⟩

end Quay

namespace Patch
variable (p : c.Patch s Z h q) (a : c.Quay s d G)
include p a

theorem mouth_here : Mouth s Z (h-s.peel) (c.channel s q) := by
  apply mouth
  rw [← a.rise_letter p.mem]
  exact a.rise_curl.wick a.proper.valid p.toWick

/-- Hence when testing a patch we may use section estimates. -/
theorem channel_map :
    ∃ r, Mouth s Z r (c.channel s q) ∧
      Set.MapsTo (c.channel s) (rindBox s h q) (transverse s r (c.channel s q)) := by
  obtain ⟨k,w,e⟩ := a.rise_curl.maps a.proper.valid p.toWick
  rw [a.rise_letter p.mem] at w e
  refine ⟨_,mouth w,fun z mz => of_plumb_move ?_⟩
  rw [← a.rise_letter (p.move a.proper.valid mz).mem]
  exact e (letter_move mz)

theorem hol_channel : Hol (c.channel s) (rindBox s h q) :=
  (a.channel_hol p.mem).mono p.coarse

end Patch

/-! ## From mouths to patches -/

def fall (c : Chamber) (s : Stage) (x) := c.letter (c.paint s (unplumb s x))

theorem fall_plumb : c.fall s (plumb s x) = c.letter (c.paint s x) := by
  rw [fall,un_plumb]

/-- Unscaled nook point. -/
def shoal (s : Stage) (x : K × K) : K4 := ![0,0,x.1*s.ξ x.2,x.2]

theorem shoal_plumb : shoal s (plumb s x) = dil s.α (s.nook x) := by
  funext i
  fin_cases i
  · exact (mul_zero _).symm
  · exact (mul_zero _).symm
  · exact mul_assoc ..
  · exact (one_mul _).symm

namespace Quay
variable (a : c.Quay s d G)
include a

theorem shoal_hol (x) : Hol (shoal s) (disc (s.fy s.geom) x) := by
  rw [hol_pi_iff]; intro i; fin_cases i
  · exact .const _
  · exact .const _
  · exact .mul (.fst .id) ((a.ξ_grade.hol x.2).comp (.snd .id)
      (fun _ hy => mem_disc.mpr (mem_disc.mp hy).snd))
  · exact .snd .id

theorem shoal_move (hx : Price 0 x.1) (ht : s.fy s.geom ≤ t) (hy : y ∈ disc t x) :
    shoal s y ∈ disc t (shoal s x) := by
  rw [mem_disc,high_pi_iff]; intro i; fin_cases i
  · change High t (0 - (0 : K)); rw [sub_self]; exact .zero
  · change High t (0 - (0 : K)); rw [sub_self]; exact .zero
  · have d₁ := (mem_disc.mp hy).fst.mul_price (a.ξ_exact y.2).price
    have d₂ := hx.mul_high (a.ξ_grade.shift ht (mem_disc.mp hy).snd)
    rw [add_zero] at d₁
    rw [zero_add] at d₂
    change High t (y.1 * s.ξ y.2 - x.1 * s.ξ x.2)
    have u : High t ((y.1-x.1) * s.ξ y.2 + x.1 * (s.ξ y.2 - s.ξ x.2)) := d₁.add d₂
    rwa [sub_mul,mul_sub,sub_add_sub_cancel] at u
  · exact (mem_disc.mp hy).snd

theorem shoal_mem (hx : Price (garthFee s) x.1) : shoal s x ∈ s.Y :=
  (hx.mul (a.ξ_exact _).price).high (by xpay s.weight_pos [])

theorem shoal_deploy (hx : Price (garthFee s) x.1) :
    Hol (fun y => c.deploy (shoal s y)) (disc (garthFee s) x) :=
  (a.proper.deploy_rate.hol _ (a.shoal_mem hx)).comp
    ((a.shoal_hol _).mono (disc_anti (by xpay s.weight_pos [])))
    (fun _ hy => disc_anti (by xpay s.weight_pos []) (a.shoal_move
      (hx.mono (by xpay s.weight_pos [])) (by xpay s.weight_pos []) hy))

private theorem fall_mismatch (f : Fat s (plumb s x) t) :
    let p := c.fall s (plumb s x)
    Price (2*t-s.fee) (p.1 - (plumb s x).1) ∧ Price t (p.2 - (plumb s x).2) := by
  have g := a.mist_nook (x := x) f.normal
  have e := a.match_neck (mist_pen (mist_mono g f.lo)) g f.hi
  rw [a.neck_nook] at e
  rw [fall_plumb]
  exact e

theorem fall_curl : Curl s (c.fall s) where
  mismatch {x} := by rw [← plumb_un (s := s) (x := x)]; exact a.fall_mismatch
  hol {x} hx := by
    have eq : c.fall s = fun y => c.letter (c.deploy (shoal s y)) := by
      funext y
      rw [← plumb_un (s := s) (x := y), fall_plumb, shoal_plumb]; rfl
    rw [eq]
    have p := a.shoal_deploy hx
    exact .pair (.sub (.const _) (p.apply 2)) (p.apply 3)

end Quay

namespace Mouth
variable (m : Mouth s Z r x) (a : c.Quay s d G)
include m a

theorem mist : Mist s (garthFee s) (s.nook x) := a.mist_nook m.garth

theorem pen : s.nook x ∈ s.U := Quay.mist_pen (m.mist a)

theorem move (my : y ∈ transverse s r x) : Mouth s Z r y := by
  have g := m.wick.move a.proper.valid (mem_disc.mp (plumb_move my).1)
  simpa only [add_sub_cancel_right] using mouth g

theorem patch_here : c.Patch s Z (r+s.peel) (c.paint s x) :=
  ⟨fall_plumb ▸ a.fall_curl.wick a.proper.valid m.wick⟩

/-- When testing a mouth we may use patch estimates. -/
theorem paint_map :
    ∃ h, c.Patch s Z h (c.paint s x) ∧
      Set.MapsTo (c.paint s) (transverse s r x) (rindBox s h (c.paint s x)) := by
  obtain ⟨h,w,e⟩ := a.fall_curl.maps a.proper.valid m.wick
  rw [fall_plumb] at w e
  refine ⟨h,⟨w⟩, fun y my => of_letter_move (c := c) ?_ ?_⟩
  · rw [← fall_plumb (x := y)]
    exact e (plumb_move my)
  · unfold paint downChart
    rw [← shoal_plumb,← shoal_plumb]
    refine a.proper.kit.deploy_cheap.lip (a.shoal_mem m.wick.ring)
      (by xpay s.weight_pos []) ?_
    exact disc_anti (by xpay s.weight_pos [])
      (a.shoal_move (m.wick.ring.mono (by xpay s.weight_pos []))
        (by xpay s.weight_pos []) (m.wick.coarse (plumb_move my)))

theorem hol_paint : Hol (c.paint s) (transverse s r x) := by
  have hp : Hol (plumb s) (transverse s r x) :=
    .pair (.mul (.const _) (.fst .id)) (.snd .id)
  refine ((a.shoal_deploy m.wick.ring).comp hp (fun _ my =>
    disc_anti (by xpay s.weight_pos []) (m.wick.coarse (plumb_move my)))).congr ?_
  intro y _
  change c.deploy (shoal s _) = _
  rw [shoal_plumb]; rfl

end Mouth

/-! ## A further box: for reading quiet geometry -/

namespace Patch
variable (p : c.Patch s Z h q) (a : c.Quay s d G)
include p a

theorem hush (mz : z ∈ rindBox s h q) :
    c.fold z ∈ box (Room.hushWidth s) (c.fold q) := by
  have hz := (p.move a.proper.valid mz).mem
  have tall (q : K4) (hq : q ∈ c.Q s) : c.fold (c.stick (c.letter q)) 2 = c.fold q 2 := by
    rw [← up_scaled (s := s), ← up_scaled (q := q) (s := s)]
    have e := a.up_tail hq (z := c.stick (c.letter q)) (sub_sub_cancel ..) rfl
    exact congrArg (fun y => s.α*y) e.1
  have cheap := a.proper.kit.fold_cheap
  rw [mem_box]
  intro i
  dsimp only [Room.hushWidth]
  split
  · next e =>
      subst i
      rw [← tall _ hz,← tall _ p.mem]
      exact (mem_disc.mp (cheap.lip (stick_in p.ring) (by xpay s.weight_pos [])
        (disc_anti (by xpay s.weight_pos [])
          (stick_move (p.toWick.coarse (letter_move mz)))))).apply 2
  · exact (mem_disc.mp (cheap.lip p.mem (by xpay s.weight_pos [])
      (disc_anti (by xpay s.weight_pos []) (p.coarse mz)))).apply i

theorem depth (mz : z ∈ rindBox s h q) :
    High s.frontCost (c.ann.x (z 2) - c.ann.x (q 2)) := by
  rw [depth_diff]
  exact ((mem_box.mp mz 2).mul_price a.a_price).mono (by
    change _ ≤ h + 0; rw [add_zero]
    exact le_trans (by unfold Params.frontCost; xpay s.weight_pos []) p.floor)

end Patch

/-! ## Penrose cutoffs -/

structure Selvedge (g : K → K) : Prop extends UniformZ 0 g where
  price : Price 0 g
  lo (d : K) : d ≤ -3 → g d = g (-3)
  hi (d : K) : 3 ≤ d → g d = g 3

variable {g : K → K}

namespace Selvedge

theorem shade_lo {d : K} (h : d ≤ -3) : shade d = 0 :=
  K.smoothTransition.zero_of_nonpos (by karith [h])

theorem shade_hi {d : K} (h : -2 ≤ d) : shade d = 1 :=
  K.smoothTransition.one_of_one_le (by karith [h])

theorem snap_lo {d : K} (h : d ≤ -1) : snap d = 0 :=
  K.smoothTransition.zero_of_nonpos (by karith [h])

theorem snap_hi {d : K} (h : 1 ≤ d) : snap d = 1 :=
  K.smoothTransition.one_of_one_le (by karith [h])

theorem shade_pos : Selvedge shade where
  lifts := .smoothTransition (.add .id (.const _))
  hol x :=
    (hol_smoothTransition (x+3)).comp (.add .id (.const _))
      (fun _ hy => mem_disc.mpr (by rw [add_sub_add_right_eq_sub]; exact mem_disc.mp hy))
  price _ := Price.smoothTransition _
  lo d h := (shade_lo h).trans (shade_lo le_rfl).symm
  hi d h := (shade_hi (by karith [h])).trans (shade_hi (by norm_num)).symm

theorem neg_in (e : Selvedge g) : Selvedge (fun x => g (-x)) where
  lifts := .post (.neg .id) e.lifts
  hol x := (e.hol (-x)).comp (.neg .id) (fun y hy => mem_disc.mpr (by
    simpa only [neg_sub,neg_sub_neg] using (mem_disc.mp hy).neg))
  price _ := e.price _
  lo _ h := by rw [neg_neg]; exact e.hi _ (by karith [h])
  hi _ h := e.lo _ (by karith [h])

theorem snap_pos : Selvedge snap where
  lifts := .smoothTransition (.div (.add .id (.const _)) (.const _) (by norm_num))
  hol x :=
    (hol_smoothTransition ((x+1)/2)).comp
      (.div (.add .id (.const _)) (.const _) (fun _ _ => show ExactPrice 0 _ by zprice []))
      (fun _ hy => mem_disc.mpr (by
        rw [← sub_div,add_sub_add_right_eq_sub]
        simpa using (mem_disc.mp hy).div (show Low 0 (2 : K) by zprice [])))
  price _ := Price.smoothTransition _
  lo d h := (snap_lo (by karith [h])).trans (snap_lo (by norm_num)).symm
  hi d h := (snap_hi (by karith [h])).trans (snap_hi (by norm_num)).symm

variable (e : Selvedge g)
include e

theorem radial {d : K} (hl : Low r (1+|d|)) :
    Hol g (disc r d) := by
  rcases le_or_gt 0 r with hr|hr
  · exact (e.hol d).mono (disc_anti hr)
  have lim (z : K) (hz : z ∈ disc r d) : |z-d| + 3 ≤ |d| := by
    have m := ((mem_disc.mp hz).abs.add
      ((show Price 0 (4 : K) by zprice []).high hr)).abs_lt hl
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (add_nonneg zero_le_one (abs_nonneg d))] at m
    karith [m]
  rcases le_total 0 d with h|h
  · refine (Hol.const (g 3)).congr fun z hz => (e.hi _ ?_).symm
    have m := lim z hz
    rw [abs_of_nonneg h] at m
    karith [m, neg_le_abs (z-d)]
  · refine (Hol.const (g (-3))).congr fun z hz => (e.lo _ ?_).symm
    have m := lim z hz
    rw [abs_of_nonpos h] at m
    karith [m, le_abs_self (z-d)]

theorem patch (p : c.Patch s Z h q) (a : c.Quay s d G) :
    Hol (fun z => g (s.overlapCoord (c.upChart s z))) (rindBox s h q) := by
  obtain ⟨r,m,w⟩ := p.channel_map a
  exact (e.radial (a.proper.valid.bark.easing m.rad).2).comp (p.hol_channel a).fst
    (fun _ mz => (w mz).1)

theorem overlap (a : c.Quay s d G) :
    Lifts (fun u => g (s.overlapCoord u)) :=
  a.overlap_lifts.post e.lifts

end Selvedge

/-! ## Side and depth -/

def ActiveLip (s : Stage) (u : K4) := s.overlapCoord u ≤ 3
def QuietLip (s : Stage) (u : K4) := -3 ≤ s.overlapCoord u

theorem half_active (h : s.half (-1) u) : s.overlapCoord u ≤ 2 := by
  simpa [Stage.half] using h

theorem half_quiet (h : s.half 1 u) : -2 ≤ s.overlapCoord u := by
  simpa [Stage.half] using h

theorem ActiveLip.half (h : s.half (-1) u) : ActiveLip s u :=
  (half_active h).trans (by norm_num)

theorem QuietLip.half (h : s.half 1 u) : QuietLip s u :=
  le_trans (by norm_num) (half_quiet h)

theorem ActiveLip.shade (h : shade (-s.overlapCoord u) ≠ 0) : ActiveLip s u := by
  unfold ActiveLip
  by_contra! e
  exact h (Selvedge.shade_lo (by karith [e]))

theorem QuietLip.shade (h : shade (s.overlapCoord u) ≠ 0) : QuietLip s u := by
  unfold QuietLip
  by_contra! e
  exact h (Selvedge.shade_lo e.le)

theorem QuietLip.hush (h : s.hush u ≠ 0) : QuietLip s u := by
  unfold QuietLip
  by_contra! e
  exact h (Selvedge.snap_lo (by karith [e]))

namespace Quay
variable (a : c.Quay s d G)
include a

theorem depth_anti (hu : u ∈ s.U) (hz : z ∈ s.U)
    (e : ∀ i, i ≠ 2 → u i = z i) (he : u 2 ≤ z 2) :
    c.depth s z ≤ c.depth s u := by
  rw [a.depth_down hu,a.depth_down hz,← sub_nonpos,depth_diff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (a.proper.deploy_anti hu hz (fun i h => by unfold dil; rw [e i h])
      (mul_le_mul_of_nonneg_left he (alpha_pos s).le))) a.a_pos.le

private theorem neighbor (u : K4) {r : K} (hr : Price 0 r) :
    ∃ z ∈ s.U, (∀ i, i ≠ 2 → z i = u i) ∧ z 2 = r * s.ξ (u 3) ∧
      0.99 * c.xJ ≤ c.depth s z ∧ c.Haze (clearFee s) (c.depth s z) := by
  let z := Function.update u 2 (r * s.ξ (u 3))
  have e : z 2 = r * s.ξ (u 3) := Function.update_self ..
  have h : Price 0 (z 2) := by
    rw [e]; simpa using hr.mul (a.ξ_exact _).price
  have p : Mist s (clearFee s) z :=
    ((alpha_exact s).price.mul h).mono (by xpay s.weight_pos [])
  have g := mist_pen (mist_mono p (by xpay s.weight_pos []))
  refine ⟨z,g,fun i hi => Function.update_of_ne hi ..,e, ?_,
    (a.haze_depth g le_rfl).mpr p⟩
  rw [a.depth_down g]
  exact (a.at_hard ((a.price_wand g (by xpay s.weight_pos [])).mpr
    (h.mono (by xpay s.weight_pos [])))).2.1

theorem active_lip (hu : u ∈ s.U) (h : ActiveLip s u) :
    0.99 * c.xJ ≤ c.depth s u := by
  obtain ⟨z,g,e,n,r,_⟩ := a.neighbor u (r := 3) (by zprice [])
  refine r.trans (a.depth_anti hu g (fun i hi => (e i hi).symm) ?_)
  rw [n]
  exact (div_le_iff₀ (a.proper.valid.frame.plane.ξ_pos _)).mp h

theorem quiet_lip (hu : u ∈ s.U) (h : QuietLip s u) (ht : -2*s.front ≤ c.depth s u) :
    c.Haze (clearFee s) (c.depth s u) := by
  rcases le_total 0 (c.depth s u) with lo|lo
  · obtain ⟨z,g,e,n,_,w⟩ := a.neighbor u (r := -3) (by zprice [])
    refine w.of_le lo (a.depth_anti g hu e ?_)
    rw [n]
    exact (le_div_iff₀ (a.proper.valid.frame.plane.ξ_pos _)).mp h
  · exact a.haze_shallow ht (lo.trans a.center_pos.le)

theorem front_small : 0.9 * c.xJ ≥ s.front := by
  have h : Low (s.fy s.w) (0.9 * c.xJ) := by zprice [a.center_exact]
  have g := (front_val s).price.high
    (show s.fy s.w < _ by unfold Params.frontCost; xpay s.weight_pos [])
  simpa only [abs_of_pos (front_sign _),
    abs_of_pos (mul_pos (by norm_num : (0:K) < 0.9) a.center_pos)] using (g.abs_lt h).le

theorem active (hu : u ∈ s.U) (h : s.half (-1) u) :
    0.9*c.xJ ≤ c.depth s u := by
  karith [a.active_lip hu (.half h),a.center_pos]

theorem quiet (hu : u ∈ s.U) (h : s.half 1 u) (ht : 0 ≤ c.depth s u) :
    Mist s (s.fy (0.98*s.w)) u :=
  mist_mono ((a.haze_depth hu le_rfl).mp
    (a.quiet_lip hu (.half h) (by karith [ht,front_sign s]))) (by xpay s.weight_pos [])

end Quay

/-! ## Access to the wake -/

/-- Depth for accessing wake information. At such depth all
coordinate tests are available, including without tilt. -/
structure Beacon (c : Chamber) (s : Stage) (x : K) : Prop where
  wake : c.Wake s x
  front : s.front / 2 ≤ x

theorem Quay.beacon (a : c.Quay s d G) {v : K}
    (ha : c.Haze (s.fy (0.322*s.w)) v) (hb : s.front/2 ≤ v) :
    c.Beacon s v :=
  ⟨a.haze_wake ha ((half_pos (front_sign _)).le.trans hb), hb⟩

/-- Given access anywhere on a patch, it is a wake test box. -/
theorem Patch.beacon (p : c.Patch s Z h q) (a : c.Quay s d G)
    (mz : z ∈ rindBox s h q) (b : c.Beacon s (c.ann.x (z 2))) :
    c.Brink s Z h q :=
  ((p.move a.proper.valid mz).brink b.wake b.front).move a (by
    unfold rindBox
    rw [box_eq mz]; exact mem_box_self)

/-! ## Rough regularity

From box regularity read global uniform widths in
Cartesian or Penrose coordinates. Includes sky variables.
-/

abbrev chaff (s : Stage) := s.fy 19
abbrev corn (s : Stage) := s.fy 20

theorem chaff_box : disc (chaff s) q ⊆ rindBox s (patchMax s) q :=
  close_box (by xpay s.weight_pos [])

namespace Quay
variable (a : c.Quay s d G)
include a

omit a in
theorem dil_price (s : Stage) (i) : Price 0 (dilWeight s.α i) := by
  have h := (alpha_exact s).price.mono (show 0 ≤ _ by xpay s.weight_pos [])
  fin_cases i
  · exact h
  · change Price 0 (s.α ^ 2)
    zprice [h]
  · exact h
  · exact Price.one

omit a in
theorem dil_disc (hu : z ∈ disc h u) :
    dil s.α z ∈ disc h (dil s.α u) := by
  rw [mem_disc,high_pi_iff]
  intro i
  rw [Pi.sub_apply,dil,dil, ← mul_sub]
  simpa only [zero_add,Pi.sub_apply] using (dil_price s i).mul_high ((mem_disc.mp hu).apply i)

theorem dilates : Set.MapsTo (dil s.α) s.U s.Y := fun _ => id

theorem down_lifts : LiftsOn (c.downChart s) s.U :=
  a.proper.deploy_rate.lifts.comp
    (.pi fun _ => .mul (.const _) (.apply .id _)) a.dilates

theorem down_hol (hu : u ∈ s.U) :
    Hol (c.downChart s) (disc s.shirt u) :=
  (a.proper.deploy_rate.hol _ (a.dilates hu)).comp
    (hol_pi_iff.mpr fun _ => .mul (.const _) (.apply .id _))
    (fun _ mz => dil_disc mz)

theorem corn_pen (hu : u ∈ s.U) (mz : z ∈ disc (corn s) u) :
    z ∈ s.U := a.proper.kit.disc_U hu (disc_anti (by xpay s.weight_pos []) mz)

theorem down_corn (hu : u ∈ s.U) (mz : z ∈ disc (corn s) u) :
    c.downChart s z ∈ disc (chaff s) (c.downChart s u) :=
  a.proper.kit.deploy_cheap.lip (a.dilates hu) (by xpay s.weight_pos [])
    (dil_disc (disc_anti (by xpay s.weight_pos []) mz))

variable {T B R S : Type} [Arcs T] [Arcs B] [Reps T R] [Reps B S] [Zero B]
variable [AddCommGroup T] [Prices T] [PriceGroup T] {f : T × K4 → B}

omit a in
private theorem via_support (hl : Lifts f)
    (hh : ∀ x z, f (x,z) ≠ 0 → Hol f (disc h x ×ˢ disc h z)) :
    UniformZ h f := by
  refine ⟨hl, fun z => ?_⟩
  by_cases e : ∀ w ∈ disc h z, f w = 0
  · exact (Hol.const 0).congr (fun w hz => (e w hz).symm)
  push Not at e
  obtain ⟨w,m,n⟩ := e
  rw [← disc_eq m]
  exact (hh _ _ n).mono (fun _ mz =>
    ⟨mem_disc.mpr (mem_disc.mp mz).fst, mem_disc.mpr (mem_disc.mp mz).snd⟩)

theorem corn_uniform_pen (hl : Lifts f)
    (hs : ∀ x z, f (x,z) ≠ 0 → Mist s (garthFee s) z)
    (hh : ∀ x q, c.Patch s Z (patchMax s) q →
      Hol (fun z => f (z.1,c.upChart s z.2)) (disc (corn s) x ×ˢ disc (chaff s) q)) :
    UniformZ (corn s) f := by
  refine via_support hl (fun x z n => ?_)
  have p := hs x z n
  have m := mist_pen p
  refine ((hh x _ (a.mist_patch p)).comp
    (.pair (.fst .id) ((a.down_hol m).comp (.snd .id)
      (fun _ mz => disc_anti (by xpay s.weight_pos []) mz.2)))
    (fun _ mz => ⟨mz.1, a.down_corn m mz.2⟩)).congr ?_
  intro w mw
  exact congrArg (fun y => f (w.1,y)) (a.up_down (a.corn_pen m mw.2))

theorem corn_uniform (hl : Lifts f)
    (hs : ∀ x z, f (x,z) ≠ 0 → c.Haze (garthFee s) (c.ann.level z))
    (hh : ∀ x q, c.Patch s Z (patchMax s) q →
      Hol (fun z => f (z.1,c.ann.chart z.2)) (disc (corn s) x ×ˢ disc (chaff s) q)) :
    UniformZ (corn s) f := by
  refine via_support hl (fun x z n => ?_)
  have p := hs x z n
  obtain ⟨q,m,rfl⟩ := a.chart_onto (a.range_sleeve (a.haze_range p))
  rw [a.level_chart m] at p
  refine ((hh x q (a.pitch_patch ((a.haze_pitch (by xpay s.weight_pos [])).mp p))).comp
    (.pair (.fst .id) ((a.perch_hol m).comp (.snd .id)
      (fun _ mz => disc_anti (by xpay s.weight_pos []) mz.2)))
    (fun _ mz => ⟨mz.1,(a.perched m mz.2).2⟩)).congr ?_
  intro w mw
  exact congrArg (fun y => f (w.1,y)) (a.perched m mw.2).1

end Quay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
