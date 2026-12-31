module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellUI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Theory

/-!
# API of the day phase dictionaries

See `Bell.UI` for the dictionary definitions.

We collect in `Day.Catalog` properties such as:

* soundness of entire dictionaries, on the chosen apertures;
* inclusion in bigger concert regimes (`Bell.Unfold`);
* the periods;
* concrete profiles to put in at the wall.

This is part of the larger API (`Bell.Theory`), stated at this
level since it doesn't yet concern e.g. the wave symbol tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Profile

variable [Zoom]

namespace Bell

/-- Enlarge the dictionary and possibly also advance the rate.
The catalog guarantees passage to the larger profile classes
via `Prism.Widens` at the new mesh. -/
inductive Unfold : Concert → Label K → Concert → Label K → Prop
  | fine_top {n w v l} : Unfold (.fine n w v) l (.top v) l
  | invite_top {l l'} : Unfold (.top false) l (.top true) l'
  | invite_fine {n l l'} : Unfold (.fine n none false) l (.fine n none true) l'
  | solo_top {l l'} : Unfold (.solo false) l (.top false) l'
  | broaden {l} : Unfold (.solo false) l (.solo true) l
  | grow {n n' l w' v' l'} :
      n ≤ n' → Unfold (.fine n none false) l (.fine n' w' v') l'
  | same {c l l'} :
      (c.guest = true → l = l') → (c.isSolo = true → l.slot = l'.slot) →
      Unfold c l c l'

theorem Unfold.rate {c c' l l'} (h : Unfold c l c' l') (ok : c.Ok) :
    c.rate ≤ c'.rate := by
  cases h with
  | fine_top => exact ok.rate.2
  | grow hn => exact pace_strict.monotone hn
  | _ => exact le_rfl

/-- Switch off the guest. -/
def Concert.hush : Concert → Concert
  | .top _ => .top false
  | .fine n w _ => .fine n w false
  | .solo b => .solo b

end Bell

namespace Day

open Bell

variable (d : Day)

structure Orchestra (c : Concert) {I I₀ : Type} [Reps I I₀]
    (P : Pad I) (l : I → Label K) : Prop where
  mirror : Mirror P (Mesh.wall c.rate Yard) (fun i => d.stagePrism c (l i)) atWall
  yard : Profile.Sound P (Mesh.wall c.rate Yard) (fun i => d.stagePrism c (l i))
  wall : Profile.Sound P (Mesh.wall c.rate Yard) (fun i => d.wallPrism c (l i))
  ice {e} : e ∈ Set.Icc d.ret 1 →
    Profile.Sound P (Mesh.wall c.rate (d.booth.Ice e)) (fun i => d.stagePrism c (l i))
  sea {e} : e ∈ Set.Icc d.ret 1 →
    Profile.Sound P (Mesh.wall c.rate (d.booth.Sea e)) (fun i => d.stagePrism c (l i))
  reel {e} : e ∈ Set.Icc d.ret 1 →
    Profile.Sound P (Mesh.disc c.rate (d.booth.Reel e)) (fun i => d.optPrism c (l i))

/-- Prism widening certificates. These work also on smaller
meshes, such as on narrower spatial apertures. -/
structure Expansion (c : Concert) (l : Label K) (c' : Concert) (l' : Label K) : Prop where
  yard : (d.stagePrism c l).Widens (d.stagePrism c' l') (Mesh.wall c'.rate Yard)
  wall : (d.wallPrism c l).Widens (d.wallPrism c' l') (Mesh.wall c'.rate Yard)
  ice : (d.stagePrism c l).Widens (d.stagePrism c' l')
    (Mesh.wall c'.rate (d.booth.Ice d.ret))
  reel : (d.optPrism c l).Widens (d.optPrism c' l')
    (Mesh.disc c'.rate (d.booth.Reel d.ret))

/-- Bounds on the actual wall inputs: profiles at the
required fine rates or, for monochromatic current inputs, in
the broad solo. Jointly in all parameters (important e.g. when
summing waves). -/
structure Tunes (c : Concert) {I I₀ : Type} [Reps I I₀]
    (P : Pad I) (l : I → Label K) : Prop where
  note {p} {m : I → WSlot K} {i} :
    Discrete P m →
    (∀ t ∈ P.s, m t ∈ (d.now.slots d.booth.beats).set) →
    (∀ t ∈ P.s, c.Admit (l t) (m t) i) →
    (∀ t ∈ P.s, p ≤ stake d.k (m t).index) →
    Stitch P (Mesh.wall c.rate Yard) (fun t => d.wallPrism c (l t))
      p (fun t => d.chordNote (m t) i)
  guest {p} :
    c.guest = true →
    (∀ t ∈ P.s, p ≤ HG * stake d.height (l t).slot.index) →
    Stitch P (Mesh.wall c.rate Yard) (fun t => d.wallPrism c (l t))
      p (fun t => d.guestNote (l t))
  part {p} {k : I → Label K} :
    c = .solo true →
    Discrete P k →
    (∀ t ∈ P.s, k t ∈ (d.now.labels d.booth.beats).set) →
    (∀ t ∈ P.s, (k t).slot = (l t).slot) →
    (∀ t ∈ P.s, p ≤ stake d.k (k t).slot.index) →
    Stitch P (Mesh.wall c.rate Yard) (fun t => d.wallPrism c (l t))
      p (fun t => d.chordPart (k t))
  raw {k : I → Label K} :
    c = .solo true →
    Discrete P k →
    (∀ t ∈ P.s, k t ∈ (d.now.labels d.booth.beats).set) →
    (∀ t ∈ P.s, (k t).slot = (l t).slot) →
    Stitch P (Mesh.wall c.rate Yard) (fun t => d.wallPrism c (l t))
      1 (fun t => d.chordRaw (k t))

structure Catalog : Prop where
  hol (c r k l) {x} : z x = 0 → HolAt (d.booth.wavelet c r k l) x
  sound {c I I₀} [Reps I I₀] {P : Pad I} {l} :
    d.Visible c P l → d.Orchestra c P l
  wider {c l c' l'} :
    d.Valid c l → d.Valid c' l' → Unfold c l c' l' →
    d.Expansion c l c' l'
  tunes {c I I₀} [Reps I I₀] {P : Pad I} {l} :
    d.Visible c P l → d.Tunes c P l

  now : Catalyst.Kit d.now d.booth.beats 1
  soon : Catalyst.Kit d.soon d.booth.beats HG
  badge : ∃ b : Catalyst.Badge (d.now.slots d.booth.beats).set (-(1 * (200*σG))),
    b.tag = d.tag ∧ b.read = d.readTag
  slot (p : Bool) : ∃ m ∈ (d.now.slots d.booth.beats).set, color m.chord = p

  /-- Fourier decomposition of a note. -/
  sum {m} (hm : m ∈ (d.now.slots d.booth.beats).set) (i : Fin 3) (θ x) :
    d.chordNote m i θ x =
      ∫ᶻ j, KC.wave (- (j * m.mark 1)) • d.chordPart (m, i.val, j) θ x
      ∂d.now.harmonics

  stem (s) :
    Fringe (Mesh.wall σG (d.booth.Ice d.ret)).pad 0 (d.stem s)

  -- True periods
  stage_period (c l) {v} : Deck.Slides d.booth.trueSpace v →
    (d.stagePrism c l).pull (· + v) = d.stagePrism c l
  wall_period (c l) {v} : Deck.Slides d.booth.trueSpace v →
    (d.wallPrism c l).pull (· + v) = d.wallPrism c l
  opt_period (c l) {v} : Deck.Slides d.booth.trueOpt v →
    (d.optPrism c l).pull (· + v) = d.optPrism c l
  stem_period (s) : Tiles d.booth.trueSpace (d.stem s)
  note_period (m i θ) : Tiles d.booth.trueSpace (d.chordNote m i θ)
  part_period (l θ) : Tiles d.booth.trueSpace (d.chordPart l θ)
  raw_period (l θ) : Tiles d.booth.trueSpace (d.chordRaw l θ)
  guest_period (l θ) : Tiles d.booth.trueSpace (d.guestNote l θ)

/-! ## Waveform algebra -/

theorem part_eq_raw (l θ x) :
    d.chordPart l θ x =
      (maskHat 1 l.clock *
        (mon (stake d.k l.slot.index) : KC) *
        (d.now.amp l.slot.z l.leaf : KC)) • d.chordRaw l θ x := by
  unfold chordPart Booth.wavelet chordRaw Catalyst.labelWeight Catalyst.strength
  apply Prod.ext
  · simp
  simp only [Prod.smul_snd, KC.wave_add, smul_smul,
    KC.ofK_mul, KC.ofK_pow, one_mul]
  apply congrArg (· • _)
  ring

theorem note_add (m i θ δ x) (h : clk (m.plane true) δ = 0) :
    d.chordNote m i (θ + δ) x =
      KC.wave (d.pulse m i δ) • d.chordNote m i θ x := by
  rw [add_comm]
  unfold chordNote
  simp only [map_add, h, zero_add]
  rw [add_assoc, KC.wave_add]
  apply Prod.ext
  · simp
  simp only [Prod.smul_snd, smul_smul]
  apply congrArg (· • _)
  ring

theorem part_add (l θ δ x) :
    d.chordPart l (θ + δ) x = KC.wave (d.strike l δ) • d.chordPart l θ x := by
  rw [add_comm, chordPart, map_add, KC.wave_add, mul_smul, chordPart]

theorem raw_add (l θ δ x) :
    d.chordRaw l (θ + δ) x = KC.wave (d.strike l δ) • d.chordRaw l θ x := by
  rw [add_comm]
  unfold chordRaw
  simp only [map_add]
  rw [add_assoc, KC.wave_add]
  apply Prod.ext
  · simp
  simp only [Prod.smul_snd, smul_smul]
  apply congrArg (· • _)
  ring

theorem guest_add (l θ δ x) :
    d.guestNote l (θ + δ) x = KC.wave (visitor true δ) • d.guestNote l θ x := by
  rw [add_comm, guestNote, map_add, KC.wave_add, mul_smul, guestNote]

/-! ## Guest erasure -/

theorem stage_hush (c : Concert) (l) :
    d.stagePrism c.hush l = (d.stagePrism c l).noGuest := by
  have h : c.hush.guest = false := by cases c <;> rfl
  have hw : d.welcome c.hush l = fun _ => ∅ := by
    funext; simp [welcome, h]
  unfold stagePrism Profile.Prism.noGuest
  rw [hw, ite_eq_right (by simp [h])]
  cases c <;> rfl

theorem opt_hush (c : Concert) (l) :
    d.optPrism c.hush l = (d.optPrism c l).noGuest := by
  rw [optPrism, stage_hush]
  rfl

theorem wall_hush (c : Concert) (l) :
    d.wallPrism c.hush l = (d.wallPrism c l).noGuest := by
  rw [wallPrism, stage_hush, wallPrism]
  set a := d.stagePrism c l
  simp [Profile.Prism.wall, Profile.Prism.noGuest, Profile.Prism.pull]

/-! ## Some angle freedoms -/

/-- Broad solos allow translation by any clock angle.
The statements for wall and optics are definitionally equal. -/
theorem shift_broad (l δ) :
    (d.stagePrism (.solo true) l).CanShift δ := by
  intro p m t
  change t + _ ∈ d.keyMask _ l p m ↔ t ∈ d.keyMask _ l p m
  simp [keyMask, Concert.broad]

namespace Catalog

variable {d}

/-- At a fine stage with no sheltered leaf, angle shifts
in the newer groups are invisible, as are the visitor angles
when guests are disabled. -/
theorem fine_match {n v} (b : d.Catalog)
    (δ : Ang) (cl : ∀ p, clk p δ = 0)
    (ke : ∀ p i, i.1.val < n → key p δ i = 0)
    (ta : ∀ p i, i.1.val < n → tagAng p δ i = 0)
    (vi : v = true → ∀ s, visitor s δ = 0)
    (l x θ) :
    (d.stagePrism (.fine n none v) l).MatchHere x (θ + δ) θ where
  clk_eq p _ := by simp [cl]
  visitor_eq s hs := by rw [map_add, vi hs.1, add_zero]
  lock p _ a ha := by
    obtain ⟨m, hm, rfl, _, ⟨i, h⟩, _⟩ := ha
    have sm : m.index < n := h.resolve_right (by simp)
    have sa : m.act.val < n := by rwa [WSlot.act_val (b.now.slot hm).index_lt]
    rw [add_sub_cancel_left]
    refine .inr ⟨1, _, ?_, (one_smul K _).symm⟩
    obtain ⟨badge, ht, hr⟩ := b.badge
    change _ ∈ d.keyLocks _ _
    rw [keyLocks, ← hr, ← ht, badge.read_tag hm]
    rw [Concert.shelter, ite_eq_left sm]
    change m.pair _ = 0
    funext j
    simp only [WSlot.pair, Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
    rw [ke _ _ sa, ta _ _ sa, smul_zero, add_zero]

end Catalog

end Day

namespace Bell

variable {I X B I₀ X₀ B₀ : Type}

theorem match_pull {a : Profile.Prism X} {j : I → X} {x θ ρ}
    (h : a.MatchHere (j x) θ ρ) : (a.pull j).MatchHere x θ ρ :=
  ⟨h.clk_eq, h.visitor_eq, h.lock⟩

theorem match_wall {a : Profile.Prism X} {w : X → X} {x θ ρ}
    (h : a.MatchHere (w x) θ ρ) : (a.wall w).MatchHere x θ ρ :=
  ⟨fun p hp => h.clk_eq p hp.2, fun s hs => h.visitor_eq s hs.2,
    fun p hp => h.lock p hp.2⟩

/-! ## Helps passing profiles to a larger concert -/

variable {M M' : Mesh X}

theorem narrower {a b : Profile.Prism X} (h : a.Widens b M)
    (k : M' ≤ M) : a.Widens b M' where
  lit _ hx := h.lit _ (k.1 hx)
  hosting _ hx := h.hosting _ (k.1 hx)
  mask := h.mask
  locks := h.locks
  C _ hx := h.C _ (k.1 hx)
  psi _ hx := h.psi _ (k.1 hx)
  ink p m hm _ hx _ hy := h.ink p m hm _ (k.1 hx) _ (k.2 hx hy)

variable [Reps I I₀] [Reps X X₀] [Reps B B₀]
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

/-- Restrict and widen. -/
theorem grow [Profile.Theory] {P : Pad I} {a b : I → Profile.Prism X}
    {p : ℝ} {f : I → Ang → X → B}
    (h : Stitch P M a p f) (ha : Profile.Sound P M a) (hb : Profile.Sound P M' b)
    (k : M' ≤ M) (w : ∀ i ∈ P.s, (a i).Widens (b i) M') :
    Stitch P M' b p f :=
  (h.restrict k).widen (ha.restrict k hb.cozy hb.cost) hb w

end Bell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
