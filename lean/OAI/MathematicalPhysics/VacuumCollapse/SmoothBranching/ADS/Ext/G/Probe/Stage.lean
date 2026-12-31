module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Widen

/-!
# Probes of the activation stage

Apply extraction to its concrete inputs.

* `Setting` results: settings for current-library and guest waves;
  application of extraction to get book entries, with soft terms
  given by projections of whole variations.
* `Setting.same`: the normalized cubic soft term is independent of
  copy number. This uses a symmetry (angle shear) between dictionaries.
* Harmonic expansion of actual slot waves; link to the corresponding
  quadratic and cubic book entries.
* Main results `Invited.guest`, `Setting.solo`, `Setting.trio`.
  These use also a widening property (`Invited`, `Bridge`).
* Last step: Probe contract provider.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith
section

open ZoomCalc Respond Profile Bell Metre
open scoped FastAdd Metre.Quick

variable [Zoom]

attribute [local irreducible] var1 var2 var3 amp

variable {I I₀ : Type} [Reps I I₀] {P : Pad I}

/-! ## Settings -/

structure Setting (d : Day) : Prop where
  day : d.Sound
  big : 10^200 ≤ d.k
  cat : d.Catalog
  singles : d.Singles
  boxes : Catalyst.BoxRules d.now d.booth.beats

theorem Setting.of_day [Bell.Theory] [Catalyst.Theory] {d : Day}
    (h : d.Sound) (k : 10^200 ≤ d.k) : Setting d :=
  ⟨h,k,Bell.Theory.catalog h, Bell.Theory.singles h, Catalyst.Theory.boxes ..⟩

/-- Label in the solo dictionary selecting only a slot. -/
abbrev tag (m : WSlot K) : Label K := (m,0,0)

abbrev broad (d : Day) (m : WSlot K) :=
  board d .solo (tag m) 0

abbrev invite (d : Day) (W : Cmd K) (l) :=
  board d .guest l W

variable {d : Day} {c : Scope} {J : I → Label K} {l : Label K} {m : WSlot K}

theorem valid_slot (hm : m ∈ d.nowGrid.set) (w) : d.Valid (.solo w) (tag m) :=
  ⟨trivial, by rintro ⟨⟩, fun _ => hm⟩

theorem valid_top (d) : Day.Valid d (.top false) 0 :=
  ⟨trivial, by rintro ⟨⟩, by rintro ⟨⟩⟩

theorem valid_guest (hl : l ∈ d.guestGrid.set) : d.Valid (.top true) l :=
  ⟨trivial, fun _ => hl, by rintro ⟨⟩⟩

theorem visible_slot {m : I → WSlot K} (f : Bell.Discrete P m)
    (k : ∀ i ∈ P.s, m i ∈ d.nowGrid.set) :
    d.Visible (.solo true) P (fun i => tag (m i)) :=
  ⟨trivial, fun _ hi => valid_slot (k _ hi) _, f.pair (.const _)⟩

theorem visible_guest (d : Day) :
    d.Visible (.top true) (.loose d.guestGrid.set) (fun i => i) :=
  ⟨trivial, fun _ => valid_guest, .id⟩

namespace Setting

variable (s : Setting d)
include s

theorem retreat : d.ret ∈ Set.Icc d.ret 1 := ⟨le_rfl,s.day.ground.mem.2⟩

theorem console (v : d.Visible c.concert P J) :
    Console d c P J :=
  let a := s.cat.sound v
  ⟨a.yard,a.ice s.retreat,a.reel s.retreat⟩

theorem bank (v : d.Visible c.concert P J) {W}
    (base : Order d c.concert P J d.tickCost W) :
    Bank d c P J W :=
  ⟨s.day,s.big,s.console v,v,base⟩

theorem wall (v : d.Valid c.concert l) :
    (d.wallPrism c.concert l).Good (yardM c.concert) :=
  (s.cat.sound v.visible).wall

variable [ArcTheory] [ElemTheory]

theorem clear (v : d.Valid c.concert l) : Clear d c l := by
  have a := s.console (v.visible (P := soloPad))
  refine ⟨a.yard,a.ice,a.reel,?_⟩
  have h : |d.ret| ≤ 1 := (abs_of_nonneg s.day.ground.mem.1).symm ▸ s.retreat.2
  exact ((Booth.plain_of_stage s.day.good s.day.hues).seat_light h
    (by cases c <;> dsimp [Scope.band,Band.rate] <;> positivity)).map Booth.reel_ice

theorem mount [Respond.Theory] (hm : m ∈ d.nowGrid.set) :
    Mounted (broad d m) :=
  have v : d.Valid Scope.solo.concert _ := valid_slot hm true
  ⟨s.day,s.big,v,s.clear v,s.wall v,.zero,Cmd.wired_tiled.zero,
   fun _ => ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩,
   fun _ => ((Respond.Theory.works s.day s.big v).soft .zero
     (fun _ _ _ => rfl)).invariant _⟩

end Setting

/-! ## Wall inputs -/

abbrev part (d : Day) (l : Label K) : Cmd KC := wallCmd (d.chordPart l)

abbrev raw (d : Day) (l : Label K) : Cmd KC := wallCmd (d.chordRaw l)

abbrev chordPrice (d : Day) := 0.98 * (d.k : ℝ)
abbrev rawPrice (d : Day) := -2 * d.tickCost
abbrev guestPrice (d : Day) := 0.98 * (HG * d.height)

theorem order_wall {b : Concert} {p} {μ : I → Ang → KV 4 → Potential KC}
    (k : Stitch P (yardM b) (fun i => d.wallPrism b (J i)) p μ) :
    Order d b P J p (fun i => wallCmd (μ i)) :=
  ⟨k,.zero,.zero,.zero,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem atWall_eq {x : KV 4} (hx : z x = 0) : atWall x = x :=
  show setZ 0 x = x from hx ▸ setZ_self x

theorem tiled_wall {μ : Ang → KV 4 → Potential KC}
    (k : ∀ θ, Tiles d.booth.trueSpace (μ θ)) :
    (wallCmd μ).Tiled d :=
  let a : Cmd.Tiled d (0 : Cmd KC) := Cmd.wired_tiled.zero
  ⟨fun θ => (k θ).on,a.β,a.a,a.q⟩

theorem sings_wall {p : Panel} {μ : Ang → KV 4 → Potential KC} {t : Bool → Tone}
    (k : ∀ s q θ x,
      μ (θ + p.c.shift (echo s q)) x = KC.wave (t s q) • μ θ x) :
    p.Sings t (wallCmd μ) :=
  fun s q => Prod.ext (funext fun θ => funext fun x => k s q θ x) (smul_zero _).symm

theorem chordPrice_le (d : Day) (i) :
    chordPrice d + d.tickCost ≤ stake d.k i :=
  le_trans (by
    unfold chordPrice Day.tickCost
    norm_num
    rarith [Nat.cast_nonneg (α := ℝ) d.k]) (le_stake ..)

namespace Setting

variable (s : Setting d)
include s

theorem slot (hl : l ∈ labelSet d) : l.slot ∈ d.nowGrid.set :=
  (s.cat.now.label hl).slot

theorem pitch_mem (hm : m ∈ d.nowGrid.set) (i) {j} (hj : j ∈ d.now.harmonics.set) :
    pitch m i j ∈ labelSet d :=
  s.boxes.label.mpr ⟨hm,⟨i,rfl⟩,hj⟩

theorem pitch_leaf (m i j) : (pitch m i j).leaf = i :=
  s.boxes.leaf rfl

theorem guestPrice_le (i) :
    guestPrice d + d.tickCost ≤ HG * stake d.height i := by
  have a := (Nat.cast_le (α := ℝ)).mpr s.day.le_height
  have b := le_stake d.height i
  unfold guestPrice Day.tickCost
  norm_num; rarith [a,b,Nat.cast_nonneg (α := ℝ) d.height]

theorem visible (h : Bell.Discrete P J) (k : ∀ i ∈ P.s, J i ∈ labelSet d) :
    d.Visible (.solo true) P (fun i => tag (J i).slot) :=
  visible_slot h.fst fun _ hi => s.slot (k _ hi)

theorem part_order (h : Bell.Discrete P J) (k : ∀ i ∈ P.s, J i ∈ labelSet d) :
    Order d (.solo true) P (fun i => tag (J i).slot)
      (chordPrice d + d.tickCost) (fun i => part d (J i)) :=
  order_wall ((s.cat.tunes (s.visible h k)).part rfl h k
    (fun _ _ => rfl) (fun _ _ => chordPrice_le ..))

theorem raw_order (h : Bell.Discrete P J) (k : ∀ i ∈ P.s, J i ∈ labelSet d) :
    Order d (.solo true) P (fun i => tag (J i).slot)
      (rawPrice d + d.tickCost) (fun i => raw d (J i)) :=
  (order_wall ((s.cat.tunes (s.visible h k)).raw rfl h k (fun _ _ => rfl))).mono (by
    unfold rawPrice Day.tickCost
    rarith [Nat.cast_nonneg (α := ℝ) d.k])

theorem guest_order (v : d.Visible (.top true) P J) :
    Order d (.top true) P J (guestPrice d + d.tickCost) (fun i => d.guestCmd (J i)) :=
  order_wall ((s.cat.tunes v).guest rfl (fun _ _ => s.guestPrice_le _))

/-- Full note, also available even in the narrow concert. -/
theorem chord (hm : m ∈ d.nowGrid.set) (b) (i) :
    Allowed d (.solo b) (tag m) (chordPrice d + d.tickCost) (d.chordCmd m i) :=
  order_wall ((s.cat.tunes (valid_slot hm b).visible).note (.const _)
    (fun _ _ => hm) (fun _ _ => rfl) (fun _ _ => chordPrice_le ..))

/-! ## Leaves -/

theorem wash (hl : l ∈ labelSet d) (a) :
    Wash d .solo (tag l.slot) (Scope.solo.tones d l a) (d.currentPhase l a) := by
  unfold Wash
  simp_rw [Wash.offset d (a := l) (j := tag l.slot) rfl, ← sub_eq_add_neg]
  have h := s.singles.solo (P := soloPad) (.const l) (fun _ _ => hl) a
  have v := h.comp ((Pad.Map.const (Q := soloPad) (b := 0) trivial).pair .id)
  simpa only [Day.soloChime, Scope.band, Band.rate] using v

theorem part_leaf (hl : l ∈ labelSet d) :
    Leaf (broad d l.slot) (chordPrice d) l.leaf (part d l)
      (Scope.solo.tones d l) (d.currentPhase l) (d.booth.wavelet d.now 1 d.k l) where
  allowed := s.part_order (.const l) fun _ _ => hl
  tiled := tiled_wall (s.cat.part_period l)
  wall := rfl
  sings := sings_wall fun _ _ _ _ => d.part_add ..
  tuned := Scope.solo.tuned ..
  plain _ := Scope.solo.plain ..
  wash := s.wash hl
  same := ⟨fun x hx => by
    change d.chordPart l 0 x = _
    rw [Day.chordPart, map_zero, KC.wave_zero, one_smul, atWall_eq hx],
    fun _ => s.cat.hol _ _ _ _⟩

theorem guest_leaf (hl : l ∈ d.guestGrid.set) (W) :
    Leaf (invite d W l) (guestPrice d) 0 (d.guestCmd l)
      (Scope.guest.tones d l) (d.guestPhase l) (d.booth.wavelet d.soon HG d.height l) where
  allowed := s.guest_order (valid_guest hl).visible
  tiled := tiled_wall (s.cat.guest_period l)
  wall := rfl
  sings := sings_wall fun a q θ x => by
    rw [Day.guest_add, Scope.visitor_shift]
    rfl
  tuned := Scope.guest.tuned ..
  plain _ := Scope.guest.plain ..
  wash := Wash.guest d l
  same := ⟨fun x hx => by
    change d.guestNote l 0 x = _
    rw [Day.guestNote, map_zero, KC.wave_zero, one_smul, atWall_eq hx],
    fun _ => s.cat.hol _ _ _ _⟩

theorem raw_leaf [Profile.Theory] (hl : l ∈ labelSet d) :
    Leaf (broad d l.slot) (rawPrice d) l.leaf (raw d l)
      (Scope.solo.tones d l) (d.currentPhase l) (d.chordRaw l 0) := by
  have h := s.raw_order (P := soloPad) (.const l) fun _ _ => hl
  exact {
    allowed := h
    tiled := tiled_wall (s.cat.raw_period l)
    wall := rfl
    sings := sings_wall fun _ _ _ _ => d.raw_add ..
    tuned := Scope.solo.tuned ..
    plain := Scope.solo.plain d l
    wash := s.wash hl
    same := ⟨fun _ _ => rfl, fun _ hx => ⟨_,h.μ.hol
      (s.wall (c := .solo) (valid_slot (s.slot hl) _))
      (Set.mem_univ 0) 0 (yard_wall hx)⟩⟩ }

end Setting

/-! ## Entries -/

def current (d : Day) (l : Label K) : Doublet :=
  (broad d l.slot).duo l.leaf (part d l)

def visitorPair (d : Day) (W : Cmd K) (l : Label K) : Doublet :=
  (invite d W l).duo 0 (d.guestCmd l)

abbrev pitchAt (m : WSlot K) (J : Clocks) (i : Fin 3) := pitch m i (clocks J i)

abbrev pitches (d : Day) (m : WSlot K) (J : Clocks) (i) :=
  raw d (pitchAt m J i)

def triad (d : Day) (m : WSlot K) (J : Clocks) : Triad :=
  (broad d m).triad (pitches d m J)

variable {J : Clocks}

theorem Setting.resonance [Profile.Theory] (s : Setting d)
    (hm : m ∈ d.nowGrid.set) (j : J ∈ resonant d) :
    Resonance (broad d m) (rawPrice d) (pitches d m J)
      (fun i => Scope.solo.tones d (pitchAt m J i))
      (fun i => d.currentPhase (pitchAt m J i))
      (fun i => d.chordRaw (pitchAt m J i) 0) where
  solo := rfl
  zero := rfl
  chord := Scope.chord d m _ (fun _ => rfl) (fun _ => s.pitch_leaf ..) j.2
  leaf i := by
    have g := s.raw_leaf (s.pitch_mem hm i (j.1 i))
    rw [s.pitch_leaf] at g
    exact g

theorem discrete_pitch {m : I → WSlot K} {j : I → K}
    (h : Bell.Discrete P m) (k : Bell.Discrete P j) (i) :
    Bell.Discrete P (fun t => pitch (m t) i (j t)) :=
  h.pair ((Bell.Discrete.const _).pair k)

theorem discrete_clocks {j : I → Clocks} (h : Bell.Discrete P j) (i) :
    Bell.Discrete P (fun t => clocks (j t) i) := by
  fin_cases i
  · exact h.fst
  · exact h.snd.fst
  · exact h.snd.snd

namespace Setting

variable [Profile.Theory] [Respond.Theory] [ArcTheory] (s : Setting d)
include s

theorem lift_current : Doublet.Lift d (labelSet d) (current d) :=
  have h : Bell.Discrete (.loose (labelSet d)) (fun i => i) := .id
  (s.bank (c := .solo) (s.visible h (fun _ => id)) .zero).duo
    (.loose (s.boxes.via_leaf.lift id))
    (s.part_order h (fun _ => id))

theorem lift_triad :
    Triad.Lift d (d.nowGrid.set ×ˢ resonant d) (Function.uncurry (triad d)) :=
  have h : Bell.Discrete (.loose (d.nowGrid.set ×ˢ resonant d)) (fun i => i) := .id
  (s.bank (c := .solo) (visible_slot h.fst (fun _ k => k.1)) .zero).triad
    (u := Function.uncurry (pitches d)) fun i =>
      s.raw_order (discrete_pitch h.fst (discrete_clocks h.snd i) i)
        (fun _ k => s.pitch_mem k.1 _ (k.2.1 i))

end Setting

/-! ## Guest mounting

Work about a command that's allowed in the top concert
without guest, and then allowed with any guest, retaining
the same response. It's also automatically dormant for the
visitor shift.
-/

theorem dormant (d : Day) (q θ x) :
    (d.stagePrism (.top false) 0).MatchHere x (θ + Scope.guest.shift q) θ :=
  .of_coords (fun _ _ => by simp [Scope.guest_shift])
    (fun _ h => by cases h.1)

variable {W : Cmd K}

theorem dormant_input (h : Ordered d (.top false) 0 W) (q) :
    (W.shift (Scope.guest.shift q)).Same d W :=
  ⟨fun _ _ hx => h.μ.permission 0 trivial _ hx _ _ (match_wall (dormant ..)),
   fun _ _ => rfl,fun _ _ => rfl,rfl⟩

theorem dormant_home [Respond.Theory] (s : Setting d)
    (h : Ordered d (.top false) 0 W) (q) :
    (d.topAct W).shift (Scope.guest.shift q) = d.topAct W := by
  have r := ((Respond.Theory.works s.day s.big (valid_top d)).reply h).hem
  have n := d.act_neutral (.top false) 0 W
  refine Report.Neutral.eq ⟨fun _ => n.yard _,fun _ => n.ice _,fun _ => n.reel _⟩ n ?_
  exact ⟨fun _ _ hx => r.yard.permission 0 trivial _ hx _ _ (dormant ..),
         fun _ _ hx => r.ice.permission 0 trivial _ hx _ _ (dormant ..),
         fun _ _ hx => r.reel.permission 0 trivial _ hx _ _ (match_pull (dormant ..))⟩

structure Invited (d : Day) (W : Cmd K) : Prop extends Setting d where
  order : Ordered d (.top false) 0 W
  tiled : W.Tiled d
  invited : Order d (.top true) (.loose d.guestGrid.set) (fun i => i) d.tickCost (fun _ => W)
  same : ∀ l ∈ d.guestGrid.set, d.guestAct l W = d.topAct W

namespace Invited

variable (s : Invited d W)
include s

theorem anchor (hl : l ∈ d.guestGrid.set) : (invite d W l).Anchor 0 (active d W) := by
  unfold active
  rw [← s.same l hl]
  exact Panel.anchor ..

variable [Respond.Theory] [ArcTheory]

theorem mount [ElemTheory] (hl : l ∈ d.guestGrid.set) :
    Mounted (invite d W l) :=
  have v : d.Valid Scope.guest.concert l := valid_guest hl
  ⟨s.day,s.big,v,s.clear v,s.wall v,s.invited.at_param hl,s.tiled,dormant_input s.order,fun q => by
    change (d.guestAct l W).shift (Scope.guest.shift q) = d.guestAct l W
    rw [s.same l hl]
    exact dormant_home s.toSetting s.order q⟩

theorem lift [Profile.Theory] : Doublet.Lift d d.guestGrid.set (visitorPair d W) :=
  (s.bank (c := .guest) (visible_guest d) s.invited).duo (.const _)
    (s.guest_order (visible_guest d))

end Invited

/-! ## Two conversions of the faint part -/

theorem faint_batch (c) (R : Report KC) :
    faint c R = ∫ᴮ θ, view R (c.shift θ) ∂unitZ :=
  Prod.ext (funext fun x => (batch_integral _ (fun θ => R.1 (c.shift θ) x)).symm)
    (Prod.ext (funext fun x => (batch_integral _ (fun θ => R.2.1 (c.shift θ) x)).symm)
      (funext fun x => (batch_integral _ (fun θ => R.2.2 (c.shift θ) x)).symm))

theorem faint_mean (R : Report KC) : faint .solo R = mean R :=
  faint_batch _ _

theorem re_faint_mean (R : Report KC) : Tint.re (faint .solo R) = mean (Tint.re R) := by
  rw [faint_mean, mean, re_batch]
  rfl

private theorem proj_eq {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Batched B]
    [Arcs B] [Cart B] (f : Ang → B) :
    batch unitZ (fun θ => f (Scope.guest.shift θ)) = Profile.proj visitors f 0 := by
  rw [batch_integral, proj_apply]
  simp only [zero_add]
  rfl

theorem blur_batch (R : Report K) :
    (∫ᴮ θ, view R (Scope.guest.shift θ) ∂unitZ) = view (blur R) 0 :=
  Prod.ext (funext fun x => proj_eq (fun θ => R.1 θ x))
    (Prod.ext (funext fun x => proj_eq (fun θ => R.2.1 θ x))
      (funext fun x => proj_eq (fun θ => R.2.2 θ x)))

theorem re_faint_guest (R : Report KC) :
    Tint.re (faint .guest R) = view (blur (Tint.re R)) 0 := by
  rw [faint_batch, re_batch]
  exact blur_batch (Tint.re R)

/-! ## Direct links -/

variable [Profile.Theory] [Respond.Theory] [ArcTheory] [ElemTheory]
  [Letter.Theory] [SurfTheory] [IntegrationTheory] [GenericTheory]

theorem Setting.part_link (s : Setting d) (hl : l ∈ labelSet d) :
    Tint.re (faint .solo ((broad d l.slot).gram (part d l))) = (current d l).soft :=
  (congrArg Tint.re ((s.part_leaf hl).duo_link (s.mount (s.slot hl)))).trans
    (Tint.re_wash _)

theorem Setting.triad_link (s : Setting d) (hm : m ∈ d.nowGrid.set) (j : J ∈ resonant d) :
    faint .solo ((broad d m).third (pitches d m J)) = (triad d m J).soft :=
  (s.resonance hm j).link (s.mount hm)

theorem Invited.link (s : Invited d W) (hl : l ∈ d.guestGrid.set) :
    (visitorPair d W l).soft = view (d.guestDebt W l) 0 :=
  (Tint.re_wash _).symm.trans
    ((congrArg Tint.re ((s.guest_leaf hl W).duo_link (s.mount hl))).symm.trans
      (re_faint_guest _))

variable [Drums.FrameTheory] [Silk.Ward]

theorem Invited.guest (s : Invited d W) : Guest d W (visitorPair d W) where
  book _ hl := (s.guest_leaf hl W).duo (s.mount hl) (s.anchor hl)
  leg l _ a _ _ h :=
    price_component_E .guest (R := d.guestHead W l) h (notes 0 a) 0
  lift := s.lift
  link _ := s.link

end

/-! ## Change of copy

Changing the copy number of a slot changes its marker. We
identify responses via an angle shear. Shift the key coordinate
by (new marker − old marker) times the tag coordinate.
In particular:

* `shear_air`: the profile widths allow exactly this kind of shear.
* `sectionOf_shear`: each signal projection commutes.
* `Retag`: the change in the permission criterion will allow
  profiles after the shear. Here we work in broad solo concerts
  and exploit that only the one slot is permitted.
* `Mounted.switch_shear`: this suffices to transport responses;
  hence, via Metre, also their variations.
* Apply to a triad and take means for `Setting.same`.
-/

section

open ZoomCalc Respond Profile Bell Metre
open scoped FastAdd Metre.Quick

variable [Zoom]

attribute [local irreducible] avg var1 var2 var3 amp

def shear (z : K) : Ang →ₗ[K] Ang :=
  LinearMap.pi fun i =>
    match i with
    | .key p n => LinearMap.proj (.key p n) + z • LinearMap.proj (.tag p n)
    | _ => LinearMap.proj i

section
variable (z : K) (θ : Ang)

@[simp] theorem clk_shear (p) : clk p (shear z θ) = clk p θ := rfl

@[simp] theorem visitor_shear (s) : visitor s (shear z θ) = visitor s θ := rfl

@[simp] theorem key_shear (p) :
    key p (shear z θ) = key p θ + z • tagAng p θ := rfl

@[simp] theorem tagAng_shear (p) : tagAng p (shear z θ) = tagAng p θ := rfl

theorem double_shear : double (shear z θ) = shear z (double θ) := by
  apply ang_ext <;> simp

theorem shear_surjective : Function.Surjective (shear z) :=
  fun θ => ⟨shear (-z) θ, by apply ang_ext <;> simp⟩

theorem shear_keep (s : Signal) :
    shear z (keep s.tail θ) = keep s.tail (shear z θ) := by
  funext i
  cases i with
  | key p n =>
    change keep _ θ _ + z * keep _ θ _ = _
    simp only [keep_apply, Signal.tail, Set.mem_ofPred_eq, Pin.leg, Pin.layer]
    split
    · rfl
    · simp
  | _ =>
    change keep _ θ _ = _
    rw [keep_apply, keep_apply]
    rfl

theorem thin_shear {B : Type} [AddCommGroup B] [Module K B] {f : Ang → B} (h : Thin f) :
    Thin (fun θ => f (shear z θ)) := by
  intro θ v hv
  have e : shear z v = v := by apply ang_ext <;> simp [hv.tag]
  simp only [map_add, map_smul, e]
  exact h _ hv

end

variable {z : K}

theorem shear_int (h : IntK z) (k) (hk : CartInt k) : CartInt (shear z k) := by
  rw [cartInt_ang] at hk ⊢
  intro i
  cases i with
  | key p n => exact (hk _).add (h.mul (hk _))
  | _ => exact hk _

theorem shear_air (h : Price (-μG) z) : air.pad.Map air.pad (shear z) where
  lift := LiftsOn.id.linear _
  path {g} a := by
    refine ⟨⟨a.plot.1.linear _, ?_⟩, fun _ _ => trivial⟩
    intro t ht i
    have k := a.plot.2 ht
    cases i with
    | key p n =>
      change High 0 ((g _ _ + z * _) - (g _ _ + z * _))
      rw [add_sub_add_comm, ← mul_sub]
      exact (k (.key p n)).add ((h.mul_high (k (.tag p n))).mono (neg_add_cancel μG).ge)
    | _ => exact k _

section

variable {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [IntegrationTheory] [GenericTheory]
  (k : IntK z)
include k

/-- Haar invariance under shear, by averaging translates on both sides. -/
@[elab_without_expected_type]
theorem avg_shear {f : Ang → B} (h : Torus f) :
    avg (fun θ => f (shear z θ)) = avg f := by
  have u v : avg (fun θ => f (v + shear z θ)) = avg (fun θ => f (shear z θ)) := by
    obtain ⟨t,rfl⟩ := shear_surjective z v
    simpa only [map_add, add_comm _ (shear z t)] using
      (h.pull _ (shear_int k)).avg_translate t
  have s : avg (fun v => avg (fun θ => f (v + shear z θ))) =
      avg (fun θ => avg (fun v => f (v + shear z θ))) := by
    simp only [avg_apply]
    exact integralZ_swap_finite
      (h.lift.comp (.add LiftsOn.id.fst (.linear LiftsOn.id.snd _)) (fun _ _ => trivial))
  simpa only [u,h.avg_translate,avg_const] using s

variable {X : Type} (f : Ang → X → B) (x : X) (h : Torus (fun θ => f θ x))
include h

@[elab_without_expected_type]
theorem average_shear :
    average (fun θ => f (shear z θ)) x = average f x :=
  avg_shear k h

@[elab_without_expected_type]
theorem sectionOf_shear (s θ) :
    sectionOf s (fun ρ => f (shear z ρ)) θ x =
      sectionOf s f (shear z θ) x := by
  simp only [sectionOf_apply]
  refine Signal.of_sums (g := fun t => slice t (fun ρ => f (shear z ρ) x) θ)
    (h := fun t => slice t _ (shear z θ)) (fun t => ?_) s
  rw [sum_slice_le_apply, sum_slice_le_apply]
  simp only [proj_apply, map_add, shear_keep]
  exact avg_shear k (h.keep _ _)

end

variable {X : Type}

/-- Change of marker: from the original prism to the copy. -/
structure Retag (z : K) (a b : Profile.Prism X) : Prop where
  int : IntK z
  price : Price (-μG) z
  lit (p) : a.lit p ⊆ b.lit p
  hosting (s) : a.hosting s ⊆ b.hosting s
  mask (p k t) : t ∈ a.mask p k →
    t ∈ b.mask p (z+k) ∧ a.locks p k = b.locks p (z+k)
  clk : a.C = b.C
  psi : a.Ψ = b.Ψ
  paint : a.paint = b.paint

namespace Retag

variable {a b : Profile.Prism X} (g : Retag z a b)
include g

theorem pull {Y} (j : Y → X) : Retag z (a.pull j) (b.pull j) where
  int := g.int
  price := g.price
  lit p _ h := g.lit p h
  hosting s _ h := g.hosting s h
  mask := g.mask
  clk := by funext p x; exact congrFun (congrFun g.clk p) _
  psi := by funext p x; exact congrFun (congrFun g.psi p) _
  paint := by simp [Profile.Prism.pull, g.paint]

theorem wall (w) : Retag z (a.wall w) (b.wall w) :=
  { g.pull w with
    lit := fun p _ h => ⟨h.1, g.lit p h.2⟩
    hosting := fun s _ h => ⟨h.1, g.hosting s h.2⟩ }

theorem off (x θ) : shear z (b.off x θ) = a.off x (shear z θ) := by
  apply ang_ext <;> simp [Profile.Prism.off,g.clk,g.paint,g.psi,add_sub_right_comm]

theorem matchHere {x θ ρ} (h : b.MatchHere x θ ρ) :
    a.MatchHere x (shear z θ) (shear z ρ) where
  clk_eq p hx := h.clk_eq p (g.lit p hx)
  visitor_eq s hx := h.visitor_eq s (g.hosting s hx)
  lock p hx k hk := by
    rw [g.clk,clk_shear] at hk
    obtain ⟨t,v⟩ := g.mask p k _ hk
    rw [← map_sub,key_shear,tagAng_shear,add_assoc,← add_smul,Profile.Prism.Shut,v]
    exact h.lock p (g.lit p hx) _ t

variable {X₀ : Type} [Reps X X₀] [Arcs X]
variable {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Reps B B₀]

theorem pat {M p} {f : Ang → X → B} (h : Pat M a p f) :
    Pat M b p (fun θ => f (shear z θ)) where
  strip :=
    (h.strip.comp (.pair .left (.pair ((shear_air g.price).comp Pad.Map.right.fst)
      Pad.Map.right.snd))).congr
      (fun _ _ => by simp only [Profile.Prism.strip,g.off])
  periodic i hi x hx θ k hk := by
    simp only [map_add]
    exact h.periodic i hi x hx _ _ (shear_int g.int k hk)
  permission i hi x hx _ _ m := h.permission i hi x hx _ _ (g.matchHere m)
  thin i hi x hx := thin_shear z (h.thin i hi x hx)

end Retag

abbrev difTag (d : Day) (m : WSlot K) (c) := d.tag (copy m c) - d.tag m

variable {d : Day} {m : WSlot K} {c : K}

theorem Setting.retag (s : Setting d) (hm : m ∈ d.nowGrid.set)
    (hc : copy m c ∈ d.nowGrid.set) :
    Retag (difTag d m c) (d.stagePrism (.solo true) (tag m))
      (d.stagePrism (.solo true) (tag (copy m c))) := by
  obtain ⟨b,ht,hr⟩ := s.cat.badge
  refine ⟨?_,?_,fun _ _ => id,fun _ _ => id,?_,rfl,rfl,rfl⟩
  · rw [difTag, ← ht]
    exact (b.tag_int hc).sub (b.tag_int hm)
  · rw [difTag, ← ht]
    have a x (k : x ∈ d.nowGrid.set) : Price (-μG) (b.tag x) :=
      (b.bound_price.mono (by rarith)).of_le (zero_le_one.trans (b.tag_mem k).1) (b.tag_mem k).2
    exact (a _ hc).sub (a _ hm)
  · rintro p _ t ⟨n,_,rfl,hp,⟨_,k⟩,_⟩
    change n = m at k
    subst n
    rw [difTag, sub_add_cancel]
    refine ⟨⟨_,hc,rfl,hp,⟨0,rfl⟩,.inl rfl⟩,?_⟩
    change d.keyLocks (.solo true) _ = d.keyLocks (.solo true) _
    rw [Day.keyLocks, Day.keyLocks, ← hr, ← ht, b.read_tag hm, b.read_tag hc]
    rfl

def shearCmd {F} (z : K) (U : Cmd F) : Cmd F :=
  ((fun θ => U.μ (shear z θ)), U.2)

def shearReport {F} (z : K) (R : Report F) : Report F :=
  ((fun θ => R.1 (shear z θ)),
   (fun θ => R.2.1 (shear z θ)),
   (fun θ => R.2.2 (shear z θ)))

theorem strike_shear (d : Day) (m c i j θ) :
    d.strike (pitch m i j) (shear (difTag d m c) θ) =
      d.strike (pitch (copy m c) i j) θ := by
  have v : difTag d m c + d.tag (pitch m i j).slot = d.tag (copy m c) :=
    sub_add_cancel _ _
  rw [Day.strike_apply, Day.pulse_apply, key_shear, tagAng_shear,
    add_assoc, ← add_smul, v]
  rfl

theorem shear_raw (d : Day) (m c i j) :
    shearCmd (difTag d m c) (raw d (pitch m i j)) =
      raw d (pitch (copy m c) i j) := by
  refine Prod.ext (funext fun θ => funext fun x => ?_) rfl
  change d.chordRaw (pitch m i j) (shear (difTag d m c) θ) x =
    d.chordRaw (pitch (copy m c) i j) θ x
  rw [Day.chordRaw,strike_shear]
  rfl

abbrev deviation (d : Day) (R : Report K) :=
  R.g - stencil d R.m

namespace Mounted

variable [Profile.Theory] {p : Panel} (h : Mounted p)
include h

theorem deviation_torus {R} (k : R ∈ p.roll) (x) :
    Torus (fun θ => deviation p.d R θ x) :=
  let a := Torus.const (p.d.g x)
  ((h.g x).torus k).sub (a.add ((((h.m x).torus k).sub a).linear
    (yardCurtain x • LinearMap.id)))

theorem shear_laws [IntegrationTheory] [GenericTheory] (hz : IntK z)
    {R W} (e : Laws p.d W R) (k : R ∈ p.roll) :
    Laws p.d (shearCmd z W) (shearReport z R) where
  collar := ⟨fun _ => e.collar.skew _,fun _ => e.collar.wave _,fun θ => by
    have a := e.collar.wall (shear z θ)
    rw [double_shear] at a
    exact a⟩
  fabric _ := e.fabric _
  symm _ := e.symm _
  ein _ := e.ein _
  avg_g x hx :=
    (average_shear hz _ x (h.deviation_torus k x)).trans (e.avg_g x hx)
  gauge s hs θ x hx := by
    have a := sectionOf_shear hz (deviation p.d R) x (h.deviation_torus k x) s θ
    exact (congrArg (fun v => Matrix.mulVec v (p.d.stem s x)) a).trans
      (e.gauge s hs _ x hx)
  sliced := ⟨
    fun x hx => (average_shear hz R.ξ x ((h.ξ x).torus k)).trans (e.sliced.zero x hx),
    fun s hs θ x hx => by
      have a := e.sliced.jump s hs (shear z θ) x hx
      rw [← sectionOf_shear hz R.ξ x ((h.ξ x).torus k),
        ← sectionOf_shear hz R.E x ((h.E x).torus k)] at a
      exact a⟩
  through := ⟨fun _ => e.through.g _,fun _ => e.through.E _,fun _ => e.through.ξ _⟩
  avg_a x hx :=
    (average_shear hz R.a x ((h.a x).torus k)).trans (e.avg_a x hx)
  opt _ := e.opt _
  soft _ x hx :=
    (e.soft _ x hx).trans (average_shear hz R.O x ((h.O x).torus k)).symm

theorem switch_shear [Respond.Theory] [IntegrationTheory] [GenericTheory] {l}
    (v : p.d.Valid p.concert l)
    (g : Retag z (p.d.stagePrism p.concert p.j) (p.d.stagePrism p.concert l)) :
    Switch p.d p.concert p.j p.concert l (shearCmd z) (shearReport z)
      (shearCmd z) (shearReport z) :=
  have allows {r W} (e : Allowed p.d p.concert p.j r (W : Cmd K)) :
      Allowed p.d p.concert l r (shearCmd z W) :=
    ⟨(g.wall _).pat e.μ,e.β,e.a,e.q,e.symm,e.foam⟩
  {
    canvas := (h.day.act_scroll h.big h.valid).toCanvas
    input := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    output := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    price := fun k => ⟨fun _ => k.1 _,fun _ => k.2.1 _,fun _ => k.2.2 _⟩
    upstairs := funext fun _ => (Tint.pack_both _).symm
    downstairs := funext fun _ => (Tint.pack_both _).symm
    allows := allows
    forward := fun {U} k =>
      have r := h.works.reply k
      have n := p.d.act_neutral p.concert p.j U
      (Respond.Theory.works h.day h.big v).eq (allows k)
        ⟨h.shear_laws g.int r.toLaws (h.spun k).roll,
         ⟨fun _ => r.small.y _,fun _ => r.small.g _,fun _ => r.small.a _⟩,
         ⟨g.pat r.hem.yard,g.pat r.hem.ice,(g.pull _).pat r.hem.reel⟩⟩
        ⟨fun _ => n.yard _,fun _ => n.ice _,fun _ => n.reel _⟩ }

end Mounted

theorem faint_shear [IntegrationTheory] [GenericTheory] (hz : IntK z)
    {R} (h : Toroidal R) :
    faint .solo (shearReport z R) = faint .solo R :=
  Prod.ext (funext fun x => avg_shear hz (h.yard x))
    (Prod.ext (funext fun x => avg_shear hz (h.ice x)) (funext fun x => avg_shear hz (h.reel x)))

variable [Profile.Theory] [Respond.Theory] [ArcTheory] [ElemTheory]
  [Letter.Theory] [SurfTheory] [IntegrationTheory] [GenericTheory]

theorem Setting.same (s : Setting d) (hm : m ∈ d.nowGrid.set) {J} (j : J ∈ resonant d)
    (hc : copy m c ∈ d.nowGrid.set) :
    (triad d (copy m c) J).soft = (triad d m J).soft := by
  have h := s.mount hm
  have r := s.resonance hm j
  have μ i := (r.leaf i).mem
  have g := s.retag hm hc
  have e := (h.switch_shear (valid_slot hc true) g).v3 .zero (μ 0) (μ 1) (μ 2)
  have k i : shearCmd (difTag d m c) (pitches d m J i) = pitches d (copy m c) J i :=
    shear_raw ..
  rw [k,k,k] at e
  rw [← s.triad_link hc j, ← s.triad_link hm j]
  exact (congrArg (faint .solo) e).symm.trans (faint_shear g.int
    (h.toroidal (r.triple h).mem))

end

/-! ## Harmonic expansion

Expand into the harmonics of the mask; a hyperfinite sum.
Between the broad concert and the top concert, compare through
their common narrow subconcert. Under broad coverage we
may vary the harmonics independently and use clock rotation
to retain only resonant terms.

To justify expanding, we first record linearity and
internality of the soft second/third responses on the relevant
inputs. This is set up for `LinOn.cmd_expand`: we then automatically
have internality on partial sums.
-/

section

open ZoomCalc Respond Profile Bell Metre
open scoped FastAdd Metre.Quick

variable [Zoom]

attribute [local irreducible] avg var1 var2 var3 amp

-- Instance shortcuts, as in Metre.Quick

namespace FastReply
variable {F : Type} [Prices F]

@[reducible] scoped instance : Prices (Reply F) := inferInstance

variable [AddCommGroup F] {R : Type} [Semiring R]

@[reducible] scoped instance group : AddCommGroup (Reply F) := inferInstance
@[reducible] scoped instance : AddCommMonoid (Reply F) := group.toAddCommMonoid
@[reducible] scoped instance : Zero (Reply F) := group.toZero
@[reducible] scoped instance : Add (Reply F) := group.toAdd
@[reducible] scoped instance mod [Module R F] : Module R (Reply F) := inferInstance
@[reducible] scoped instance [Module R F] : SMul R (Reply F) := mod.toSMul
@[reducible] scoped instance [Module K F] [Batched F] : Batched (Reply F) := inferInstance

end FastReply

open scoped FastReply

variable {d : Day} {m : WSlot K}

def second (d : Day) (m : WSlot K) (u v) :=
  faint .solo ((broad d m).pair u v)

def third (d : Day) (m : WSlot K) (u v w) :=
  faint .solo (var3 (broad d m).F 0 u v w)

structure Slot (d : Day) (m : WSlot K) : Prop extends Setting d where
  slot_mem : m ∈ d.nowGrid.set

variable {I T : Type} [Reps I T] {s : Set I}

/-- Jointly regular family of inputs in this concert. -/
def Pool (d : Day) (m : WSlot K) (s : Set I) (u : I → Cmd KC) :=
  ∃ r, Order d (.solo true) (.loose s) (fun _ => tag m) r u

theorem Pool.bar {u} : Pool d m s u → Pool d m s (fun i => Tint.bar (u i)) :=
  fun ⟨_,h⟩ => ⟨_,bar_order h⟩

section

variable [Profile.Theory]

abbrev rowSpace (d : Day) (m) := (broad d m).palette

theorem Pool.const {u} (h : u ∈ rowSpace d m) : Pool d m s (fun _ => u) :=
  let ⟨_,k⟩ := Order.of_pigment h
  ⟨_,k.family⟩

structure SerialMap (d : Day) (m : WSlot K) (f : Cmd KC → Reply KC) : Prop
    extends LinOn (rowSpace d m) f where
  lace {I T : Type} [Reps I T] {s : Set I} {u} :
    Pool d m s u → Laced (fun i => f (u i)) s

theorem SerialMap.expand [IntegrationTheory] [GenericTheory] {μ : MeasureZ I}
    [μ.Finite] {f u} (h : SerialMap d m f) (σ : Serial μ) (k : Pool d m μ.set u) :
    f (batch μ u) = ∫ᴮ i, f (u i) ∂μ :=
  let ⟨_,a⟩ := k
  h.toLinOn.cmd_expand (fun v => h.lace ⟨_,v⟩) σ a

private theorem lin_faint {f : Cmd KC → Report KC} (h : LinOn (rowSpace d m) f) :
    LinOn (rowSpace d m) (fun u => faint .solo (f u)) where
  add a b := by rw [h.add a b, (faint_lin _).map_add]
  smul _ a := by rw [h.smul _ a, (faint_lin _).map_smul]

variable [IntegrationTheory]

private theorem lace_average
    {X X₀ B B₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Batched B]
    [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    {M a p} {f : I → Ang → X → B}
    (h : Stitch (.loose s) M a p f)
    (g : Profile.Sound (.loose s) M a)
    (k : ∀ i ∈ s, ∀ θ x, x ∉ M.s → f i θ x = 0) :
    Laced (fun i => average (f i)) s := by
  refine Laced.pi_iff.mpr fun x => ?_
  by_cases hx : x ∈ M.s
  · exact Laced.lifts_iff.mpr ((h.average g).fixRight hx).lift
  · refine (Laced.const 0).congr fun i hi => ?_
    rw [average_apply,funext (fun θ => k i hi θ x hx),avg_const]

namespace Slot

variable (h : Slot d m)
include h

omit [Profile.Theory] [IntegrationTheory] in
theorem valid : d.Valid (.solo true) (tag m) := valid_slot h.slot_mem _

theorem lace {p R}
    (k : Skein d (.solo true) (.loose s) (fun _ => tag m) p R) :
    Laced (fun i => faint .solo (R i)) s :=
  let v := h.console (c := .solo) (P := .loose s) h.valid.visible
  Laced.prod_iff.mpr
    ⟨lace_average k.yard v.yard (fun _ i => (k.neutral _ i).yard),
     Laced.prod_iff.mpr
       ⟨lace_average k.ice v.ice (fun _ i => (k.neutral _ i).ice),
        lace_average k.reel v.reel (fun _ i => (k.neutral _ i).reel)⟩⟩

variable [Respond.Theory] [ArcTheory]

theorem lace2 {u v} (a : Pool d m s u) (b : Pool d m s v) :
    Laced (fun i => second d m (u i) (v i)) s :=
  let ⟨_,j⟩ := a
  let ⟨_,k⟩ := b
  h.lace (h.day.skein_v2 h.big h.valid.visible .zero j k)

theorem lace3 {u v w} (a : Pool d m s u) (b : Pool d m s v) (c : Pool d m s w) :
    Laced (fun i => third d m (u i) (v i) (w i)) s :=
  let ⟨_,j⟩ := a
  let ⟨_,k⟩ := b
  let ⟨_,g⟩ := c
  h.lace (h.day.skein_v3 h.big h.valid.visible .zero j k g)

omit [IntegrationTheory] in
theorem forms :
    Triadic (broad d m).F 0 (broad d m).scale.space :=
  h.day.triad h.big h.valid .zero

variable {u v w : Cmd KC}

theorem left2 (hv : v ∈ rowSpace d m) :
    SerialMap d m (fun u => second d m u v) :=
  ⟨lin_faint (h.forms.v2.left hv), fun a => h.lace2 a (.const hv)⟩

theorem right2 (hu : u ∈ rowSpace d m) :
    SerialMap d m (fun v => second d m u v) :=
  ⟨lin_faint (h.forms.v2.right hu), fun a => h.lace2 (.const hu) a⟩

theorem left3 (hv : v ∈ rowSpace d m) (hw : w ∈ rowSpace d m) :
    SerialMap d m (fun u => third d m u v w) :=
  ⟨lin_faint (h.forms.v3.left hv hw), fun a => h.lace3 a (.const hv) (.const hw)⟩

theorem middle3 (hu : u ∈ rowSpace d m) (hw : w ∈ rowSpace d m) :
    SerialMap d m (fun v => third d m u v w) :=
  ⟨lin_faint (h.forms.v3.middle hu hw), fun a => h.lace3 (.const hu) a (.const hw)⟩

theorem right3 (hu : u ∈ rowSpace d m) (hv : v ∈ rowSpace d m) :
    SerialMap d m (fun w => third d m u v w) :=
  ⟨lin_faint (h.forms.v3.right hu hv), fun a => h.lace3 (.const hu) (.const hv) a⟩

end Slot
end

/-! ## Expanding the inputs -/

def offset (m : WSlot K) (j : K) := KC.wave (-(j * m.mark 1))

def carrier (d : Day) (m) (i) (j) :=
  offset m j • part d (pitch m i j)

open Tint (bar)

theorem serial [IntegrationTheory] (d : Day) : Serial d.now.harmonics :=
  serial_k ..

local instance finite [IntegrationTheory] (c : Catalyst K) : c.harmonics.Finite :=
  IntegrationTheory.finite_gridBoxZ ..

namespace Slot

variable (h : Slot d m)
include h

theorem expand_chord (i) :
    d.chordCmd m i = batch d.now.harmonics (carrier d m i) := by
  refine Prod.ext (funext fun θ => funext fun x =>
    (h.cat.sum h.slot_mem i θ x).trans (batch_integral _ _).symm) ?_
  refine (batch_vanish (μ := d.now.harmonics)
    (f := fun j => (carrier d m i j).2) (fun _ _ => smul_zero _)).symm

variable [Profile.Theory]

theorem chord_mem (i) : d.chordCmd m i ∈ rowSpace d m :=
  Order.pigment (h.chord h.slot_mem true i)

theorem pool_carrier {j : I → K} (l : LiftsOn j s)
    (k : ∀ t ∈ s, j t ∈ d.now.harmonics.set) (i) :
    Pool d m s (fun t => carrier d m i (j t)) := by
  have a := h.part_order (discrete_pitch (.const m) (.loose l) i)
    (fun _ u => h.pitch_mem h.slot_mem i (k _ u))
  have b : Fringe (.loose s) 0 (fun t => offset m (j t)) :=
    .loose (l.mul (.const _)).neg.wave (fun _ _ => .wave _)
  exact ⟨_,a.smulFam b⟩

theorem pool_unary (i) : Pool d m d.now.harmonics.set (carrier d m i) :=
  h.pool_carrier .id (fun _ => id) i

theorem mem (i) {j} (k : j ∈ d.now.harmonics.set) :
    carrier d m i j ∈ rowSpace d m :=
  let ⟨_,a⟩ := h.pool_unary i
  Order.pigment (a.at_param k)

variable [IntegrationTheory] [GenericTheory] {f : Cmd KC → Reply KC}

@[elab_without_expected_type]
theorem expand (i) (k : SerialMap d m f) :
    f (d.chordCmd m i) = ∫ᴮ j, f (carrier d m i j) ∂d.now.harmonics := by
  rw [h.expand_chord]
  exact k.expand (serial d) (h.pool_unary i)

@[elab_without_expected_type]
theorem expand_bar (i) (k : SerialMap d m f) :
    f (bar (d.chordCmd m i)) = ∫ᴮ j, f (bar (carrier d m i j)) ∂d.now.harmonics := by
  rw [h.expand_chord, bar_batch]
  exact k.expand (serial d) (h.pool_unary i).bar

end Slot

/-- Contribution of a pair of clock harmonics. -/
def interaction (d : Day) (m) (i j k) :=
  second d m (carrier d m i j) (bar (carrier d m i k))

def term (d : Day) (m) (J : Clocks) :=
  third d m (carrier d m 0 J.1) (carrier d m 1 J.2.1) (carrier d m 2 J.2.2)

theorem box_set (d : Day) :
    (clockBox d).set =
      d.now.harmonics.set ×ˢ d.now.harmonics.set ×ˢ d.now.harmonics.set := by
  simp [clockBox,Catalyst.harmonics,gridBoxZ_set_prod]

theorem clock_mem {J} (k : J ∈ (clockBox d).set) (i) :
    clocks J i ∈ d.now.harmonics.set := by
  rw [box_set] at k
  fin_cases i
  · exact k.1
  · exact k.2.1
  · exact k.2.2

/-- Fubini for clock sums. -/
theorem box_batch [IntegrationTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Batched A] {f : Clocks → A} (h : Laced f (clockBox d).set) :
    batch (clockBox d) f =
      ∫ᴮ x, (∫ᴮ y, (∫ᴮ z, f (x,y,z) ∂d.now.harmonics) ∂d.now.harmonics)
        ∂d.now.harmonics := by
  refine Batched.ext fun i => ?_
  simp only [Batched.map]
  refine (gridBoxZ_prod (h i)).trans (integralZ_congr' fun x hx => gridBoxZ_prod ?_)
  exact (h i).comp (.pair (.const x) .id) (fun y hy => by
    rw [clockBox,gridBoxZ_set_prod]
    exact ⟨hx,hy⟩)

namespace Slot

variable [Profile.Theory] [Respond.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  (h : Slot d m)
include h

theorem gram_expansion (i) :
    second d m (d.chordCmd m i) (bar (d.chordCmd m i)) =
      ∫ᴮ j, (∫ᴮ k, interaction d m i j k ∂d.now.harmonics) ∂d.now.harmonics :=
  (h.expand i (h.left2 (bar_mem_pigment (h.chord_mem i)))).trans
    (batch_congr fun _ hj => h.expand_bar i (h.right2 (h.mem i hj)))

omit [GenericTheory] in
theorem lace_term : Laced (term d m) (clockBox d).set := by
  rw [box_set]
  exact h.lace3
    (h.pool_carrier LiftsOn.id.fst (fun _ k => k.1) 0)
    (h.pool_carrier LiftsOn.id.snd.fst (fun _ k => k.2.1) 1)
    (h.pool_carrier LiftsOn.id.snd.snd (fun _ k => k.2.2) 2)

theorem third_expansion :
    third d m (d.chordCmd m 0) (d.chordCmd m 1) (d.chordCmd m 2) =
      batch (clockBox d) (term d m) := by
  rw [box_batch h.lace_term]
  refine (h.expand 0 (h.left3 (h.chord_mem 1) (h.chord_mem 2))).trans
    (batch_congr fun _ a => ?_)
  exact (h.expand 1 (h.middle3 (h.mem 0 a) (h.chord_mem 2))).trans
    (batch_congr fun _ b => h.expand 2 (h.right3 (h.mem 0 a) (h.mem 1 b)))

end Slot

/-! ## Rotation test -/

/-- Rotation of the clock on both legs. -/
def wind (z : K) : Ang :=
  build (fun _ => z) 0 0 0

theorem tones_wind (d m i j s z) :
    Scope.solo.tones d (pitch m i j) s (wind z) = j * z := by
  have e (t : WSlot K) (v) : t.soloKey v 0 = 0 := dotProduct_zero _
  simp only [Scope.solo_tones,wind,key_build,tagAng_build,Pi.zero_apply,
    clk_build,smul_zero,add_zero,e,zero_add]

@[elab_without_expected_type]
theorem faint_wind [IntegrationTheory] {c t R}
    (h : Toroidal R) (e : Diagonal c t R) {j : K} (k : ∀ z, t true (wind z) = j * z)
    (ne : j ≠ 0) : faint c R = 0 := by
  refine h.faint_cancel (e true (wind ((1/7)/j))) ?_
  rw [k, mul_div_cancel₀ _ ne]
  simpa using wave_ne (n := 1) (by omega) (by omega) (by omega)

/-- Product weight including the centering factors. -/
def total (d : Day) (m : WSlot K) (J : Clocks) :=
  ∏ i, offset m (clocks J i) * weight d m i (clocks J i)

theorem total_eq (d : Day) (m : WSlot K) (J : Clocks) (e : ∑ i, clocks J i = 0) :
    total d m J = ∏ i, weight d m i (clocks J i) := by
  rw [total, Finset.prod_mul_distrib]
  convert one_mul _ using 2
  rw [Fin.sum_univ_three] at e
  simp only [Fin.prod_univ_three,offset,← KC.wave_add,← neg_add,← add_mul,e,zero_mul,
    neg_zero,KC.wave_zero]

theorem Setting.part_eq (h : Setting d) (m i j) :
    part d (pitch m i j) = weight d m i j • raw d (pitch m i j) := by
  refine Prod.ext (funext fun θ => funext fun x => ?_) (smul_zero _).symm
  change d.chordPart _ θ x = weight d m i j • d.chordRaw (pitch m i j) θ x
  rw [Day.part_eq_raw,h.pitch_leaf, mul_assoc, mul_comm (maskHat _ _)]
  rfl

theorem Setting.carrier_eq (h : Setting d) (m i J) :
    carrier d m i (clocks J i) =
      (offset m (clocks J i) * weight d m i (clocks J i)) • pitches d m J i := by
  rw [carrier,h.part_eq,mul_smul]

namespace Slot
open scoped ComplexConjugate

variable (h : Slot d m)
include h

variable [Profile.Theory] [Respond.Theory] [ArcTheory] [IntegrationTheory]

theorem interaction_eq (i) {j k} (a : j ∈ d.now.harmonics.set)
    (b : k ∈ d.now.harmonics.set) :
    interaction d m i j k = (offset m j * conj (offset m k)) •
      second d m (part d (pitch m i j)) (bar (part d (pitch m i k))) := by
  have g := (h.part_leaf (h.pitch_mem h.slot_mem i a)).mem
  have l := (h.part_leaf (h.pitch_mem h.slot_mem i b)).mem
  rw [interaction, carrier, (h.left2 (bar_mem_pigment (h.mem i b))).smul _ g]
  rw [carrier,bar_cmul,(h.right2 g).smul _ (bar_mem_pigment l),mul_smul]

theorem self (i) {j} (a : j ∈ d.now.harmonics.set) :
    interaction d m i j j = second d m (part d (pitch m i j)) (bar (part d (pitch m i j))) := by
  rw [h.interaction_eq i a a, offset, KC.conj_wave, ← KC.wave_add,
    add_neg_cancel, KC.wave_zero, one_smul]

variable {J : Clocks}

theorem term_eq (a : J ∈ (clockBox d).set) :
    term d m J = total d m J • third d m (pitches d m J 0) (pitches d m J 1) (pitches d m J 2) := by
  have u i : pitches d m J i ∈ rowSpace d m :=
    (h.raw_leaf (h.pitch_mem h.slot_mem i (clock_mem a i))).mem
  have v i := h.mem i (clock_mem a i)
  change third d m (carrier d m 0 (clocks J 0))
    (carrier d m 1 (clocks J 1)) (carrier d m 2 (clocks J 2)) = _
  rw [h.carrier_eq,(h.left3 (v 1) (v 2)).smul _ (u 0)]
  rw [h.carrier_eq,(h.middle3 (u 0) (v 2)).smul _ (u 1)]
  rw [h.carrier_eq,(h.right3 (u 0) (u 1)).smul _ (u 2)]
  rw [total,Fin.prod_univ_three,smul_smul,smul_smul]

variable [ElemTheory]

theorem apart (i) {j k} (a : j ∈ d.now.harmonics.set)
    (b : k ∈ d.now.harmonics.set) (ne : j ≠ k) :
    interaction d m i j k = 0 := by
  have p := h.mount h.slot_mem
  have g := h.part_leaf (h.pitch_mem h.slot_mem i a)
  have l := h.part_leaf (h.pitch_mem h.slot_mem i b)
  rw [h.interaction_eq i a b]
  apply smul_eq_zero_of_right
  have s := p.toroidal (Panel.spun_mem (p.v2 g.allowed (bar_order l.allowed)))
  have t := p.diagonal_two g.sings l.sings.bar g.mem (bar_mem_pigment l.mem)
  refine faint_wind s t ?_ (sub_ne_zero.mpr ne)
  simp [tones_wind,add_mul,sub_eq_add_neg]

theorem off_chord (a : J ∈ (clockBox d).set) (ne : ∑ i, clocks J i ≠ 0) :
    term d m J = 0 := by
  have p := h.mount h.slot_mem
  have l i := h.raw_leaf (h.pitch_mem h.slot_mem i (clock_mem a i))
  rw [h.term_eq a]
  apply smul_eq_zero_of_right
  have s := p.toroidal (Panel.spun_mem (p.v3 (l 0).allowed (l 1).allowed (l 2).allowed))
  have t := p.diagonal_three (l 0).sings (l 1).sings (l 2).sings (l 0).mem (l 1).mem (l 2).mem
  refine faint_wind s t ?_ ne
  simp [tones_wind,Fin.sum_univ_three,add_mul]

variable [Letter.Theory] [SurfTheory] [GenericTheory]

theorem quadratic (i) :
    Tint.re (second d m (d.chordCmd m i) (bar (d.chordCmd m i))) =
      ∫ᴮ j, (current d (pitch m i j)).soft ∂d.now.harmonics := by
  rw [h.gram_expansion,re_batch]
  refine batch_congr fun j a => ?_
  rw [(serial d).1.atom a (fun _ b ne => h.apart i a b ne.symm),h.self i a]
  exact h.part_link (h.pitch_mem h.slot_mem i a)

theorem cubic :
    third d m (d.chordCmd m 0) (d.chordCmd m 1) (d.chordCmd m 2) =
      ∫ᴮ J, if ∑ i, clocks J i = 0 then
        (∏ i, weight d m i (clocks J i)) • (triad d m J).soft else 0 ∂clockBox d := by
  rw [h.third_expansion]
  refine batch_congr fun J a => ?_
  by_cases e : ∑ i, clocks J i = 0
  · rw [ite_eq_left e,h.term_eq a,total_eq d m J e,
      ← h.triad_link h.slot_mem ⟨clock_mem a,e⟩]
    rfl
  · rw [ite_eq_right e,h.off_chord a e]

end Slot

/-! ## Comparing the broad concert with the top one -/

variable [Profile.Theory] [Respond.Theory] [ArcTheory] [ElemTheory]
  [Letter.Theory] [SurfTheory] [IntegrationTheory] [GenericTheory]

structure Bridge (d : Day) (m : WSlot K) : Prop extends Slot d m where
  narrow : Inclusion d (.solo false) (tag m) (.solo true) (tag m)
  top : Inclusion d (.solo false) (tag m) (.top false) 0

namespace Bridge
variable (h : Bridge d m)
include h

omit [Respond.Theory] [ArcTheory] [ElemTheory]
  [Letter.Theory] [SurfTheory] [IntegrationTheory] [GenericTheory] in
theorem mem (i) : d.chordCmd m i ∈ d.palette (.solo false) (tag m) :=
  Order.pigment (h.chord h.slot_mem false i)

theorem solo_link (i) :
    mean (debt d.topAct 0 (d.chordCmd m i)) =
      ∫ᴮ j, (current d (pitch m i j)).soft ∂d.now.harmonics :=
  (congrArg mean ((h.top.carries_debt .zero (h.mem i)).symm.trans
    (h.narrow.carries_debt .zero (h.mem i)))).trans
    ((re_faint_mean _).symm.trans (h.quadratic i))

theorem trio_link :
    mean (var3 d.topAct 0 (d.chordCmd m 0) (d.chordCmd m 1) (d.chordCmd m 2)) =
      ∫ᴮ J, if ∑ i, clocks J i = 0 then
        (∏ i, weight d m i (clocks J i)) • (triad d m J).soft else 0 ∂clockBox d :=
  (congrArg mean ((h.top.v3 .zero (h.mem 0) (h.mem 1) (h.mem 2)).symm.trans
    (h.narrow.v3 .zero (h.mem 0) (h.mem 1) (h.mem 2)))).trans
    ((faint_mean _).symm.trans h.cubic)

end Bridge

namespace Setting

variable [Drums.FrameTheory] [Silk.Ward]
variable (h : Setting d) (b : ∀ m ∈ d.nowGrid.set, Bridge d m)
include h b

theorem solo : Solo d (current d) where
  book _ hl :=
    have a := h.mount (h.slot hl)
    (h.part_leaf hl).duo a (a.nominal rfl 0)
  calm _ hl := (h.part_leaf hl).duo_calm (h.mount (h.slot hl)) rfl
  lift := h.lift_current
  link m hm := (b m hm).solo_link

theorem trio [Drums.Theory] : Trio d (triad d) where
  book _ hm _ j := (h.resonance hm j).book (h.mount hm)
  foam _ hm _ j _ hx := (h.resonance hm j).foam (h.mount hm) hx
  lift := h.lift_triad
  same _ hm _ j _ := h.same hm j
  link m hm := (b m hm).trio_link

end Setting
end

/-!
# Probe provider

Last step: compatibility of Taylor coefficients and the guest reconstruction
when we widen a dictionary.
-/

open ZoomCalc Respond Profile Bell Metre
open scoped FastAdd Metre.Quick
variable [Profile.Theory] [Respond.Theory]

namespace Setting

variable [Zoom] {d : Day} (h : Setting d)
include h

theorem inclusion {c c' : Concert} {l l' : Label K}
    (h₁ : d.Valid c l) (h₂ : d.Valid c' l') (e : Unfold c l c' l') :
    Inclusion d c l c' l' :=
  h.day.inclusion h.big h₁ (fun _ _ w => w.widen_one h.cat h₁ h₂ e)
    (fun _ => act_compat h.day h.big h.cat h₁ h₂ e)

theorem bridge (m) (hm : m ∈ d.nowGrid.set) : Bridge d m :=
  ⟨⟨h,hm⟩, h.inclusion (valid_slot hm _) (valid_slot hm _) .broaden,
    h.inclusion (valid_slot hm _) (valid_top d) .solo_top⟩

theorem invited {W} (o : Ordered d (.top false) 0 W) (t : W.Tiled d) :
    Invited d W :=
  ⟨h,o,t,o.family.widen h.cat (valid_top d).visible (visible_guest d) (fun _ _ => .invite_top),
    fun _ hl => (act_compat h.day h.big h.cat (valid_top d) (valid_guest hl) .invite_top o).symm⟩

end Setting

theorem makeTheory [Bell.Theory] [SurfTheory] [Catalyst.Theory] [Letter.Theory] [Silk.Ward]
    [Drums.FrameTheory] [Drums.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    [GenericTheory] :
    Probe.Theory where
  solo h k := have s := Setting.of_day h k; ⟨_, s.solo s.bridge⟩
  guest h k o t := ⟨_, ((Setting.of_day h k).invited o t).guest⟩
  trio h k := have s := Setting.of_day h k; ⟨_, s.trio s.bridge⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Probe.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe
