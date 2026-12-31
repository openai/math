module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.RespondCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Slice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.Split

/-!
# Angle probes

The shifts to be used for separation are shifts of **all** angle
coordinates when probing solo responses, and of just the visitor
coordinates when probing guest responses. A `Tone` acts on the shift
parameter, defining a frequency.

* We arrange that the same specific shift (`knock true`) works
  as the probe shift for all our tests (current, guest, triadic).
* Moreover the knocks detect activity on a leg: they give a
  nontrivial phase, but outside the aperture for that leg they are
  imperceptible shifts (`match_knock`).
* We show how an eigencondition forces vanishing of certain
  signal projections. Conversely, knowing an eigencondition only
  for diagonal shifts (as supplied by covariance) will let us
  predict the orbit of one-sided projections; this will be useful
  for the separation argument.
* When a report has a definite tone we can decode its physical
  phase and recover regularity after stripping the latter
  (`Sung.strip`).
* We address also the dependence of the components on parameters,
  and the projection to the soft sector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped FastAdd
open ZoomCalc Respond Profile Bell

variable [Zoom]

inductive Scope | solo | guest

abbrev Tone := Ang →+ K

namespace Scope

def band : Scope → Band
  | .solo => .solo
  | .guest => .guest

def concert : Scope → Concert
  | .solo => .solo true
  | .guest => .top true

def pins : Scope → Set Pin
  | .solo => Set.univ
  | .guest => visitors

def shift : Scope → (Ang →ₗ[K] Ang)
  | .solo => LinearMap.id
  | .guest => keep visitors

variable (c : Scope)

@[simp] theorem solo_shift (q : Ang) : solo.shift q = q := rfl

theorem shift_keep (q : Ang) : c.shift q = keep c.pins q := by
  cases c
  · funext i
    simp [keep_apply, pins]
  · rfl

theorem guest_shift (q : Ang) : guest.shift q = build 0 0 0 (fun s => visitor s q) := by
  funext i
  rw [guest.shift_keep, keep_apply]
  cases i <;> simp [pins, visitors, Pin.layer] <;> rfl

theorem held_shift (q) : Held c.pins (c.shift q) := by
  intro i hi
  rw [shift_keep, keep_apply, ite_eq_right hi]

theorem shift_of_held {q} (h : Held c.pins q) : c.shift q = q := by
  funext i
  rw [shift_keep, keep_apply]
  split
  · rfl
  · exact (h i ‹_›).symm

@[simp] theorem visitor_shift (s) (q) : visitor s (c.shift q) = visitor s q := by
  cases c <;> simp [guest_shift]

@[simp] theorem clk_shift_guest (p) (q) : clk p (guest.shift q) = 0 := by
  simp [guest_shift]

theorem broad_shift (q) :
    (∀ p, clk p (c.shift q) = 0) ∨ c.concert.broad = true := by
  cases c
  · right; rfl
  · left; exact fun p => clk_shift_guest p q

-- Same proof as Spin.can.

theorem can_shift {d : Day} {l} (q) :
    (d.stagePrism c.concert l).CanShift (c.shift q) := by
  intro p m t
  rcases c.broad_shift q with z|b
  · rw [z, add_zero]
  · change _ ∈ d.keyMask c.concert l p m ↔ _ ∈ d.keyMask c.concert l p m
    simp only [Day.keyMask, Set.mem_ofPred_eq, b, true_or, and_true]

end Scope

/-- Copy a shift on one leg to both legs. -/
def echo (s : Bool) : Ang →ₗ[K] Ang := rewire (fun _ => s)

omit [Zoom] in
private theorem useLeg_self (i : Pin) : i.useLeg i.leg = i := by cases i <;> rfl

theorem echo_pin (s) (q) (i : Pin) : echo s q i = q (i.useLeg s) := rfl

namespace Scope
variable (c : Scope)

theorem echo_shift (s q) : echo s (c.shift q) = c.shift (echo s q) := by
  cases c
  · rfl
  · apply ang_ext <;> simp [echo, guest_shift]

theorem spin (s q) : Spin c.concert (c.shift (echo s q)) where
  diag := by rw [← echo_shift]; apply ang_ext <;> simp [echo]
  clk := c.broad_shift _

theorem echo_agrees (s q) {i : Pin} (hi : i.leg = s) :
    c.shift (echo s q) i = c.shift q i := by
  rw [← echo_shift, echo_pin, ← hi, useLeg_self]

end Scope

/-! ## Knocks -/

def keyKnock : Palm := fun i => ![1/7,2/7] i.2

def knock (s : Bool) : Ang :=
  build 0 (fun p => if p.1 = s then keyKnock else 0) 0 (fun t => if t = s then 1/7 else 0)

/-- A tone is active on a leg. -/
def Blare (l : Tone) (s : Bool) : Prop := KC.wave (l (knock s)) ≠ 1

theorem held_knock (s) : Held (side s) (knock s) := by
  intro i hi
  change i.leg ≠ s at hi
  cases i <;> simp only [Pin.leg] at hi <;> simp [knock, build, hi]

theorem Scope.held_knock (c : Scope) (s) : Held (side s) (c.shift (knock s)) := by
  intro i hi
  rw [c.shift_keep, keep_apply]
  split
  · exact Probe.held_knock s i hi
  · rfl

/-- When outside a window, no profile field can detect a knock. -/
theorem match_knock {d : Day} {l : Label K} {x s} (c : Scope)
    (hx : ¬ d.playing s l.slot.chord x) :
    (d.stagePrism c.concert l).MatchHere x (c.shift (knock s)) 0 := by
  refine .of_coords ?_ ?_
  · intro p hp
    cases c with
    | guest => simp [Scope.guest_shift]
    | solo =>
      have h : p.1 ≠ s := by
        intro e
        obtain ⟨j,_,_,hj,h⟩ := hp
        rw [e, h rfl] at hj
        exact hx hj
      simp [knock, h]
  · intro t ht
    have h : t ≠ s := by rintro rfl; exact hx ht.2
    simp [knock,h]

theorem match_knock_opt {d : Day} {l : Label K} {x s} (c : Scope)
    (hx : ¬ d.playing s l.slot.chord (d.booth.seat x)) :
    (d.optPrism c.concert l).MatchHere x (c.shift (knock s)) 0 :=
  let h := match_knock c hx
  ⟨h.clk_eq,h.visitor_eq,h.lock⟩

/-- Pure activity on one leg. -/
structure Plain (l : Tone) (s : Bool) : Prop where
  blare : Blare l s
  silent {q} : Held (side (!s)) q → l q = 0

section
variable {l r : Tone} {s : Bool} (hl : Plain l s)
include hl

theorem Plain.neg : Plain (-l) s where
  blare := by
    simpa only [Blare, AddMonoidHom.neg_apply, KC.wave_neg, Ne, inv_eq_one] using hl.blare
  silent h := by rw [AddMonoidHom.neg_apply, hl.silent h, neg_zero]

theorem Plain.add_left (hr : Plain r (!s)) : Blare (l + r) s := by
  have h := held_knock s
  have e : r (knock s) = 0 := hr.silent (by rwa [Bool.not_not])
  simpa [Blare, e] using hl.blare

theorem Plain.add (hr : Plain r (!s)) (t) : Blare (l + r) t := by
  by_cases e : t = s
  · exact e ▸ hl.add_left hr
  · have : t = !s := by cases s <;> cases t <;> simp_all
    rw [this, add_comm]
    exact hr.add_left (by rwa [Bool.not_not])

theorem Plain.sub (hr : Plain r (!s)) (t) : Blare (l - r) t := by
  rw [sub_eq_add_neg]
  exact hl.add hr.neg t

end

namespace Scope

/-- Frequency number index, choosing the first digit for guests. -/
def leaf : Scope → Label K → Fin 3
  | .solo, l => l.leaf
  | .guest, _ => 0

/-- Tones of a leaf. -/
def tones (c : Scope) (d : Day) (l : Label K) (s : Bool) : Tone :=
  match c with
  | .solo => ((d.strike l).comp (echo s)).toAddMonoidHom
  | .guest => (visitor s).toAddMonoidHom

/-- Physical counterparts. -/
def phases (c : Scope) (d : Day) (l : Label K) : Bool → KV 4 → K :=
  match c with
  | .solo => d.currentPhase l
  | .guest => d.guestPhase l

variable (c : Scope) (d : Day) (l : Label K)

theorem solo_tones (s q) :
    solo.tones d l s q =
      l.slot.soloKey l.leaf
        (key (l.slot.plane s) q + d.tag l.slot • tagAng (l.slot.plane s) q) +
      l.clock * clk (l.slot.plane s) q := rfl

theorem guest_tones (s q) : guest.tones d l s q = visitor s q := rfl

private theorem knock_val (m : WSlot K) (i : Fin 3) :
    m.soloKey i keyKnock = (digit i : K) / 7 := by
  have e : m.pair keyKnock = ![1/7,2/7] := rfl
  rw [WSlot.soloKey, e]
  fin_cases i <;> norm_num [Bell.charge, digit, dotProduct, Fin.sum_univ_two]

theorem tones_knock (s) :
    c.tones d l s (knock s) = (digit (c.leaf l) : K) / 7 := by
  cases c with
  | solo => simp [solo_tones, knock, WSlot.plane, knock_val, leaf]
  | guest => simp [guest_tones, knock, leaf, digit]

theorem plain (s) : Plain (c.tones d l s) s where
  blare := by
    obtain ⟨h₁,h₂,h₃⟩ := digit_range (c.leaf l)
    rw [Blare, tones_knock]
    exact wave_ne (by omega) (by omega) h₃
  silent {q} h := by
    have k : echo s q = 0 := by
      funext i
      rw [echo_pin, h]
      · rfl
      change (i.useLeg s).leg ≠ !s
      cases i <;> simp [Pin.useLeg, Pin.leg]
    cases c with
    | solo =>
      change d.strike l (echo s q) = 0
      rw [k, map_zero]
    | guest =>
      change visitor true (echo s q) = 0
      rw [k, map_zero]

theorem tuned :
    Tuned (knock true) (c.tones d l) (notes (c.leaf l)) := by
  apply tune
  rintro (_|_)
  · simpa [notes] using (c.plain d l false).silent (Probe.held_knock true)
  · exact tones_knock c d l true

private theorem sum_keys (m : WSlot K) (v : Palm) : ∑ i, m.soloKey i v = 0 := by
  have e : Bell.charge 0 + Bell.charge 1 + Bell.charge 2 = 0 := by
    funext i; fin_cases i <;> simp [Bell.charge]
  rw [Fin.sum_univ_three, WSlot.soloKey, WSlot.soloKey, WSlot.soloKey, ← add_dotProduct,
    ← add_dotProduct, e, zero_dotProduct]

theorem chord (m : WSlot K) (ls : Fin 3 → Label K) (hm : ∀ i, (ls i).slot = m)
    (hi : ∀ i, (ls i).leaf = i) (hz : ∑ i, (ls i).clock = 0) :
    Chord (fun i => solo.tones d (ls i)) := by
  intro s
  apply AddMonoidHom.ext
  intro q
  simp only [AddMonoidHom.finsetSum_apply, solo_tones, hm, hi, Finset.sum_add_distrib, sum_keys,
    ← Finset.sum_mul, hz, zero_mul, add_zero, AddMonoidHom.zero_apply]

end Scope

/-! ## Signals of a tone -/

namespace Scope

private def gate : Scope → Layer
  | .solo => .low
  | .guest => .hard

private def mute (c : Scope) (s : Bool) : Signal :=
  fun t => if t = s then c.gate else ⊤

section
omit [Zoom]
variable (c : Scope)

private theorem mem_pins (i : Pin) : i ∈ c.pins ↔ c.gate < i.layer := by
  cases c with
  | solo =>
    apply iff_of_true trivial
    cases i <;> simp only [gate, Pin.layer] <;> decide
  | guest =>
    change i.layer = .visit ↔ Layer.hard < i.layer
    cases i.layer <;> decide

private theorem tail_mute (s) : (c.mute s).tail = side s ∩ c.pins := by
  ext i
  simp only [Set.mem_inter_iff, side, Signal.tail, Set.mem_ofPred, mute, mem_pins]
  split
  · exact (and_iff_right ‹_›).symm
  · simp [*]

private theorem tail_wide {s : Signal} (e : s true = s false) {t}
    (h : s ≤ c.mute t) : c.pins ⊆ s.tail := by
  have k : s t ≤ c.gate := by simpa [mute] using h t
  intro i hi
  have m : s i.leg = s t := by cases i.leg <;> cases t <;> simp [e]
  exact (m.le.trans k).trans_lt ((c.mem_pins i).mp hi)

end

end Scope

section
variable {X : Type}

/-- A profile is monochromatic under shifts. -/
def Note [SMul KC X] (c : Scope) (l : Tone) (f : Ang → X) : Prop :=
  ∀ q θ, f (θ + c.shift q) = KC.wave (l q) • f θ

variable [AddCommGroup X] [Module KC X]
variable {c : Scope} {l : Tone} {f : Ang → X}

theorem wave_fix {t : K} (ht : KC.wave t ≠ 1) {x : X}
    (e : KC.wave t • x = x) : x = 0 :=
  (smul_eq_zero.mp (show (KC.wave t - 1) • x = 0 by rw [sub_smul, e, one_smul, sub_self])).resolve_left
    (sub_ne_zero.mpr ht)

theorem Note.shift (h : Note c l f) (q) : f (c.shift q) = KC.wave (l q) • f 0 :=
  zero_add (c.shift q) ▸ h q 0

theorem Note.zero {s} (h : Note c l f) (hs : Blare l s)
    (hi : f (c.shift (knock s)) = f 0) : f 0 = 0 :=
  wave_fix hs ((h.shift _).symm.trans hi)

theorem Note.ignores (h : Note c 0 f) : Ignores c.pins f := by
  intro θ δ e
  simpa only [c.shift_of_held e, AddMonoidHom.zero_apply, KC.wave_zero, one_smul] using h δ θ

theorem Note.invariant (h : Note .solo 0 f) (θ) : f θ = f 0 := by
  simpa using h.shift θ

variable [Module K X] [SMulCommClass K KC X]

def rotate (a : KC) : X →ₗ[K] X where
  toFun x := a • x
  map_add' _ _ := smul_add ..
  map_smul' _ _ := (smul_comm _ a _).symm

variable [Prices X] [Arcs X] [Cart X]

theorem slice_cmul (s) (a : KC) (f : Ang → X) (θ) :
    slice s (fun ρ => a • f ρ) θ = a • slice s f θ :=
  (map_slice (rotate a) s f θ).symm

theorem eigen_slice {δ} {a : KC} (h : ∀ θ, f (θ + δ) = a • f θ) (s θ) :
    slice s f (θ + δ) = a • slice s f θ := by
  rw [← slice_translate, funext h, slice_cmul]

theorem Note.sliced (h : Note c l f) (s) : Note c l (slice s f) :=
  fun q => eigen_slice (h q) s

theorem Note.projected (h : Note c l f) (s) : Note c l (Profile.proj s f) := by
  intro q θ
  rw [← proj_translate, funext (h q)]
  exact (map_proj (rotate _) s f θ).symm

variable {X₀ : Type} [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
variable [IntegrationTheory]

theorem avg_cancel (hf : Torus f) {δ t}
    (h : ∀ θ, f (θ + δ) = KC.wave t • f θ) (ht : KC.wave t ≠ 1) : avg f = 0 := by
  have e := hf.avg_translate δ
  rw [funext h] at e
  exact wave_fix ht ((map_avg (rotate _) f).trans e)

theorem Note.avg_zero (h : Note c l f) (hf : Torus f) {s} (hs : Blare l s) : avg f = 0 :=
  avg_cancel hf (h (knock s)) hs

theorem Note.proj_zero (h : Note c l f) (hf : Torus f) {s} (hs : Blare l s) :
    Profile.proj c.pins f = 0 :=
  funext fun θ => wave_fix hs (((h.projected _ (knock s) θ).symm.trans
    (hf.ignores_proj _ θ _ (c.held_shift _))))

variable [GenericTheory]

/-- A pure tone can have signal only at unequal layers. -/
theorem Note.same_layer (h : Note c l f) (hf : Torus f) {t} (hl : Plain l t)
    {s : Signal} (hs : s true = s false) : slice s f = 0 := by
  have ig : Ignores (c.mute (!t)).tail f := by
    rw [c.tail_mute]
    intro θ q hq
    have silent : l q = 0 := hl.silent fun _ hi => hq _ (fun e => hi e.1)
    have e := c.shift_of_held (q := q) (fun _ hi => hq _ (fun e => hi e.2))
    simpa only [e, silent, KC.wave_zero, one_smul] using h q θ
  by_cases hs' : s ≤ c.mute (!t)
  · have stop : Ignores c.pins (slice s f) :=
      (hf.ignores_slice s).mono (c.tail_wide hs hs')
    exact funext fun θ => wave_fix hl.blare ((h.sliced s (knock t) θ).symm.trans
      (stop θ _ (c.held_shift _)))
  · exact (hf.ignores_iff _).mp ig _ hs'

/-- Though the field itself may not yet have split, the behavior
of its one-sided signals is determined by diagonal shifts. -/
theorem slice_one_side (hf : Torus f) {s : Signal} {t} (hs : s (!t) = .low)
    (c : Scope) (q : Ang) {a : KC}
    (e : ∀ θ, f (θ + c.shift (echo t q)) = a • f θ) (θ) :
    slice s (fun ρ => f (ρ + c.shift q)) θ = a • slice s f θ := by
  rw [slice_translate, ← eigen_slice e]
  apply (hf.ignores_side hs).eq
  intro i hi
  have h : i.leg = t := by
    change i.leg ≠ !t at hi
    cases t <;> simp_all only [Bool.not_true, Bool.not_false, Ne, Bool.not_eq_true,
      Bool.not_eq_false]
  rw [Pi.add_apply, Pi.add_apply, c.echo_agrees t q h]

end

/-! ## Report orbits -/

def orbit (c : Scope) (R : Report KC) (q : Ang) : Report KC :=
  R.shift (c.shift q)

def Diagonal (c : Scope) (l : Bool → Tone) (R : Report KC) : Prop :=
  ∀ s q, orbit c R (echo s q) = KC.wave (l s q) • R

/-- Monochromatic report. -/
def Sung (c : Scope) (l : Tone) (R : Report KC) : Prop :=
  ∀ q, orbit c R q = KC.wave (l q) • R

theorem orbit_zero (c) (R) : orbit c R 0 = R := by
  simp only [orbit, map_zero, Report.shift, add_zero]

theorem orbit_orbit (c) (R) (q r) :
    orbit c (orbit c R q) r = orbit c R (q + r) := by
  simp only [orbit, Report.shift, map_add, add_assoc, add_comm (c.shift q)]

theorem orbit_lin (c q) : IsLinearMap KC (fun R => orbit c R q) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {c : Scope} {l : Tone} {R : Report KC}

theorem Plays.sung {I : Type} [Fintype I] {t : I → Tone} {a} {n}
    (h : Plays t (orbit c R) a)
    (ht : Tuned (knock true) t n) (i) : Sung c (t i) (a i) :=
  fun q => h.eigen ht q (orbit_lin c q) (fun _ => orbit_orbit ..) i

namespace Sung
variable (h : Sung c l R)
include h

theorem yard (x) : Note c l (fun θ => R.1 θ x) :=
  fun q θ => congrArg (fun v => v.1 θ x) (h q)

theorem ice (x) : Note c l (fun θ => R.2.1 θ x) :=
  fun q θ => congrArg (fun v => v.2.1 θ x) (h q)

theorem reel (x) : Note c l (fun θ => R.2.2 θ x) :=
  fun q θ => congrArg (fun v => v.2.2 θ x) (h q)

end Sung

/-- Only mixed signals in `y`. -/
def CrossOnly (R : Report KC) : Prop :=
  ∀ s : Signal, ¬ s.both → ∀ θ, ∀ x ∈ Yard, sectionOf s R.y θ x = 0

private theorem sliceY_lin (M : Submodule KC (Report KC)) (s θ x) :
    LinOn M (fun R => sectionOf s R.y θ x) where
  add {u v} _ _ :=
    congrFun (map_add (slice s) (fun ρ => u.y ρ x) (fun ρ => v.y ρ x)) θ
  smul {u} a _ := slice_cmul s a (fun ρ => u.y ρ x) θ

/-- Use the kernel criterion knowing diagonal frequencies
(they have to be on our list). -/
theorem Diagonal.ready {D : Type} (f : Flow D Ang (Report KC))
    [IntegrationTheory] [GenericTheory]
    {l : Bool → Tone} (e : Diagonal c l R)
    (tor : ∀ x ∈ Yard, Torus (fun θ => R.y θ x))
    (space : ∀ q, orbit c R q ∈ f.space)
    (kernel : ∀ v, f.Rule v .none → CrossOnly v → v = 0)
    {I : Type} [Fintype I] {r : I → Tone} (hr : ∀ s, ∃ i, r i = l s) :
    f.Ready r (orbit c R) where
  mem := space
  kernel v h hv := by
    apply kernel v h
    intro s hs θ x hx
    unfold Signal.both at hs
    push Not at hs
    obtain ⟨t,ht⟩ := hs
    obtain ⟨i,hi⟩ := hr (!t)
    apply hv.one (sliceY_lin _ s θ x) i (sectionOf s R.y θ x)
    intro q
    exact slice_one_side (tor x hx) (t := !t) (s := s) (by rwa [Bool.not_not])
      c q (fun ρ => congrArg (fun v => v.y ρ x)
        (show orbit c R (echo (!t) q) = KC.wave (r i q) • R by rw [hi]; exact e _ _)) θ

/-! ## Removing the carrier phase -/

/-- Compatibility between an angle frequency and a physical phase.
At angle zero, stripping uses a shift by `off`, or its visitor part.
This should furnish the desired demodulation up to a regular factor. -/
def Wash (d : Day) (c : Scope) (j : Label K) (l : Tone) (φ : KV 4 → K) : Prop :=
  Fringe (Mesh.disc c.band.rate (d.booth.Ice d.ret)).pad 0
    (fun x => KC.wave (φ x + l ((d.stagePrism c.concert j).off x 0)))

variable {d : Day} {j : Label K} {φ : KV 4 → K}

namespace Wash

theorem zero : Wash d c j 0 0 := by
  unfold Wash
  simp only [Pi.zero_apply, AddMonoidHom.zero_apply, add_zero, KC.wave_zero]
  exact .const .one

theorem add (h : Wash d c j l φ) {r ψ} (k : Wash d c j r ψ) :
    Wash d c j (l+r) (φ+ψ) := by
  have t := Fringe.mul h k
  rw [add_zero] at t
  refine t.congr fun x _ => ?_
  simp only [Pi.add_apply, AddMonoidHom.add_apply]
  rw [← KC.wave_add, add_add_add_comm]

theorem neg (h : Wash d c j l φ) : Wash d c j (-l) (-φ) := by
  refine (Fringe.conj h).congr fun x _ => ?_
  simp only [Pi.neg_apply, AddMonoidHom.neg_apply, KC.conj_wave, neg_add]

theorem sub (h : Wash d c j l φ) {r ψ} (k : Wash d c j r ψ) :
    Wash d c j (l-r) (φ-ψ) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem guest (d) (j) (s) :
    Wash d .guest j (Scope.guest.tones d j s) (Scope.guest.phases d j s) := by
  unfold Wash
  have h (x) : Scope.guest.phases d j s x + Scope.guest.tones d j s
      ((d.stagePrism Scope.guest.concert j).off x 0) = 0 := by
    change _ + (visitor s 0 - Scope.guest.phases d j s x) = 0
    rw [map_zero, zero_sub, add_neg_cancel]
  simp only [h, KC.wave_zero]
  exact .const .one

/-- Formula used to obtain the corresponding compatibility in
the solo case (right side is minus the solo chime). -/
theorem offset (d : Day) {a : Label K} (hj : j.slot = a.slot) (s x) :
    Scope.solo.tones d a s ((d.stagePrism Scope.solo.concert j).off x 0) =
      -(a.slot.soloKey a.leaf (d.mural (.solo true) s a.slot x) +
        a.clock * d.clockPhase (a.slot.plane s) x) := by
  let p := a.slot.plane s
  rw [Scope.solo_tones]
  change a.slot.soloKey a.leaf
      ((key p 0 - d.mural (.solo true) s j.slot x) + d.tag a.slot • tagAng p 0) +
    a.clock * (clk p 0 - d.clockPhase (a.slot.plane s) x) = _
  rw [hj, map_zero, map_zero, smul_zero, add_zero, map_zero, zero_sub, zero_sub,
    mul_neg, neg_add]
  congr 1
  exact dotProduct_neg _ _

end Wash

section
variable [Profile.Theory]
variable {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  {B B₀ : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B B₀] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {a : Profile.Prism X} {M : Mesh X} {p : ℝ} {v : Ang → X → B}

/-- Unified output aperture in stripping. -/
private def trim (c : Scope) (M : Mesh X) : Mesh X :=
  match c with
  | .solo => M
  | .guest => Mesh.disc 100 M.s

private theorem pat_off (hv : Pat M a p v) (ha : a.Good M) (c : Scope) :
    Fringe (trim c M).pad p (fun x => v (c.shift (a.off x 0)) x) := by
  cases c with
  | solo =>
    exact (hv.strip.fixLeft (x := 0) trivial).fixLeft (x := 0) trivial
  | guest =>
    refine (((hv.afterGuest ha).fixLeft (x := 0) trivial).fixLeft (x := 0) trivial).congr ?_
    intro x _
    change v (0 - build 0 0 0 (fun l => a.Ψ l x)) x = v _ x
    apply congrArg (fun q => v q x)
    rw [Scope.guest_shift]
    funext i
    rw [Pi.sub_apply]
    cases i with
    | clk | key | tag => exact sub_zero _
    | visitor => rfl

variable [Module KC B] [IsScalarTower K KC B] [SMulCommClass K KC B] [PriceSMul KC B]

private theorem demodulate (hv : Pat M a p v) (ha : a.Good M)
    (hn : ∀ x, Note c l (fun θ => v θ x)) {φ : X → K}
    (hw : Fringe (trim c M).pad 0 (fun x => KC.wave (φ x + l (a.off x 0)))) :
    Fringe (trim c M).pad p (fun x => KC.wave (-φ x) • v 0 x) := by
  have h := hw.conj.smul (pat_off hv ha c)
  rw [zero_add] at h
  refine h.congr ?_
  intro x _
  have e : v (c.shift (a.off x 0)) x = _ := (hn x).shift _
  dsimp only
  rw [e, smul_smul, KC.conj_wave, ← KC.wave_add, neg_add, neg_add_cancel_right]

end

private theorem trim_space (c : Scope) (D : Set (KV 4)) :
    trim c (Mesh.wall c.concert.rate D) = c.band.space D := by
  cases c <;> rfl

private theorem trim_le (c : Scope) (D : Set (KV 4)) :
    trim c (Mesh.wall c.concert.rate D) ≤ Mesh.disc c.band.rate D := by
  cases c
  · exact Mesh.cord_le_disc
  · exact le_rfl

private theorem trim_time (c : Scope) (D : Set (TS K)) :
    trim c (Mesh.disc c.concert.rate D) = Mesh.disc c.band.rate D := by
  cases c <;> rfl

/-- Dictionary conditions needed for decoding phases. -/
structure Clear (d : Day) (c : Scope) (j : Label K) : Prop where
  yard : (d.stagePrism c.concert j).Good (yardM c.concert)
  ice : (d.stagePrism c.concert j).Good (iceM d c.concert)
  reel : (d.optPrism c.concert j).Good (reelM d c.concert)
  seat : (Mesh.disc c.band.rate (d.booth.Reel d.ret)).pad.Map
    (Mesh.disc c.band.rate (d.booth.Ice d.ret)).pad d.booth.seat

/-- `view` at zero (using the later API terminology). -/
abbrev center {F : Type} (R : Report F) : Reply F := (R.1 0,R.2.1 0,R.2.2 0)

variable {p : ℝ}

theorem Sung.strip [Profile.Theory] (h : Sung c l R) (g : Clear d c j)
    (hp : Hemmed d c.concert j p R) (w : Wash d c j l φ) :
    Rolls d c.band p (strip d φ (center R)) where
  wall := by
    rw [← trim_space]
    exact demodulate hp.yard g.yard h.yard (φ := φ)
      (Fringe.restrict w (Mesh.pad_mono
        ((trim_le c Yard).trans (Mesh.disc_mono le_rfl yard_subset_ice))))
  ice := by
    rw [← trim_space]
    exact demodulate hp.ice g.ice h.ice (φ := φ)
      (Fringe.restrict w (Mesh.pad_mono (trim_le c _)))
  reel := by
    rw [← trim_time]
    apply demodulate hp.reel g.reel h.reel (φ := φ ∘ d.booth.seat)
    rw [reelM, trim_time]
    have e := Fringe.comp w g.seat
    exact e

variable {b : Base} {w : Feed}

theorem Sung.hard [Profile.Theory] (h : Sung c l R) (g : Clear d c j)
    (hp : Hemmed d c.concert j p R)
    (hd : Decent d p (center R)) (hr : Rows d b (center R) w)
    {legs} (blare : ∀ s ∈ legs, Blare l s)
    (wash : Wash d c j l φ) :
    Hard d b c.band j.slot.chord p legs φ (center R) w where
  decent := hd
  rows := hr
  stripped := h.strip g hp wash
  wall x hx off := by
    unfold Window at off
    push Not at off
    obtain ⟨s,hs,no⟩ := off
    exact (h.yard x).zero (blare _ hs) (hp.yard.permission 0 trivial x hx _ _
      (match_knock c no))
  ice x hx off := by
    unfold Window at off
    push Not at off
    obtain ⟨s,hs,no⟩ := off
    exact (h.ice x).zero (blare _ hs) (hp.ice.permission 0 trivial x hx _ _
      (match_knock c no))
  reel x hx off := by
    unfold Window at off
    push Not at off
    obtain ⟨s,hs,no⟩ := off
    exact (h.reel x).zero (blare _ hs) (hp.reel.permission 0 trivial x hx _ _
      (match_knock_opt c no))

theorem Sung.soft [Profile.Theory] (h : Sung c 0 R) (g : Clear d c j)
    (hp : Hemmed d c.concert j p R)
    (hd : Decent d p (center R)) (hr : Rows d b (center R) w) :
    Soft d b c.band p (center R) w where
  decent := hd
  rows := hr
  regular := by
    have e (u : Reply KC) : Probe.strip d 0 u = u := by
      simp only [Probe.strip, Pi.zero_apply, neg_zero, KC.wave_zero, one_smul]
    exact e (center R) ▸ h.strip g hp Wash.zero

/-! ## Regularity through the probe averages -/

abbrev component (c : Scope) (n : ℤ) (R : Report KC) : Report KC :=
  amp (knock true) n (orbit c R)

variable {I I₀ : Type} [Reps I I₀] {P : Pad I}

structure Console (d : Day) (c : Scope) (P : Pad I) (J : I → Label K) : Prop where
  yard : Sound P (yardM c.concert) (fun i => d.stagePrism c.concert (J i))
  ice : Sound P (iceM d c.concert) (fun i => d.stagePrism c.concert (J i))
  reel : Sound P (reelM d c.concert) (fun i => d.optPrism c.concert (J i))

theorem Clear.console (g : Clear d c j) : Console d c soloPad (fun _ => j) :=
  ⟨g.yard,g.ice,g.reel⟩

def Broadcast (P : Pad I) (n : I → ℤ) : Prop :=
  ∀ f : ℤ → KC, Bell.Discrete P (fun i => f (n i))

theorem Broadcast.const (n : ℤ) : Broadcast P (fun _ => n) :=
  fun _ => .const _

theorem broadcast_leaf {m : I → Fin 3} (h : Bell.Discrete P m) (n : Fin 3 → ℤ) :
    Broadcast P (fun i => n (m i)) :=
  fun f => ⟨(LiftsOn.const (fun a => f (n a))).index h.lifts,
    fun _ hg _ ht => congrArg (fun a => f (n a)) (h.rigid hg _ ht)⟩

private theorem price_coeff (x) : Price 0 (KC.wave x / 7) := by
  have h : Low 0 (7 : KC) := by
    rw [← map_ofNat KC.complex]
    exact (ExactPrice.complex (by norm_num)).low
  simpa only [sub_zero] using (Price.wave x).div h

namespace Console
variable {J : I → Label K}

private theorem hemline_sum {G : ℕ → I → Report KC}
    (h : ∀ k, Hemline d c.concert P J p (G k)) (N : ℕ) :
    Hemline d c.concert P J p (fun i => ∑ k ∈ Finset.range N, G k i) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact .zero
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h _)

variable [Profile.Theory] (g : Console d c P J)
include g

variable {F F₀ : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
  [Reps F F₀] [AddCommGroup F₀] [Module ℝ F₀] [RepsCart F F₀]
  {V : I → Report F}

theorem shift (h : Hemline d c.concert P J p V) (q) :
    Hemline d c.concert P J p (fun i => (V i).shift (c.shift q)) where
  yard := h.yard.translate g.yard (.const trivial) (fun _ _ => c.can_shift q)
  ice := h.ice.translate g.ice (.const trivial) (fun _ _ => c.can_shift q)
  reel := h.reel.translate g.reel (.const trivial) (fun i _ =>
    c.can_shift (d := d) (l := J i) q)

theorem hem_component {H} (h : Hemline d c.concert P J p H)
    {n} (hn : Broadcast P n) :
    Hemline d c.concert P J p (fun i => component c (n i) (H i)) := by
  unfold component amp
  apply hemline_sum
  intro k
  exact ((g.shift h _).smulFam ((hn (fun m => KC.wave (-(k • ((m : K) / 7))) / 7)).fringe
    (fun _ _ => price_coeff _))).mono (zero_add _).ge

theorem lift (h : Hemline d c.concert P J p V) :
    Reply.Lift d P.s (fun i => center (V i)) where
  wall := (h.yard.lift g.yard).comp (.pair (.fst .id) (.pair (.const 0) (.snd .id)))
    (fun _ hx => ⟨hx.1,trivial,hx.2⟩)
  ice := (h.ice.lift g.ice).comp (.pair (.fst .id) (.pair (.const 0) (.snd .id)))
    (fun _ hx => ⟨hx.1,trivial,hx.2⟩)
  reel := (h.reel.lift g.reel).comp (.pair (.fst .id) (.pair (.const 0) (.snd .id)))
    (fun _ hx => ⟨hx.1,trivial,hx.2⟩)

end Console

theorem Clear.component_hem [Profile.Theory] (g : Clear d c j)
    (h : Hemmed d c.concert j p R) (n : ℤ) :
    Hemmed d c.concert j p (component c n R) :=
  g.console.hem_component h (.const _)

/-- A price improvement on E passes to individual pieces. -/
theorem price_component_E (c : Scope) {x}
    (h : ∀ θ, Price p (R.E θ x)) (n : ℤ) (θ) :
    Price p ((component c n R).E θ x) := by
  let L : Report KC →ₗ[KC] Sq 4 KC :=
    ⟨⟨fun v => v.E θ x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change Price p (L (component c n R))
  rw [component, amp, map_sum]
  apply Price.sum
  intro k _
  rw [map_smul]
  exact ((price_coeff _).smul (h _)).mono (zero_add _).ge

theorem Clear.raw [Profile.Theory] (g : Clear d c j) (h : Hemmed d c.concert j p R) :
    Rolls d .raw p (center R) where
  wall := ((h.yard.physical g.yard).fixLeft (x := 0) trivial).fixLeft (x := 0) trivial
  ice := ((h.ice.physical g.ice).fixLeft (x := 0) trivial).fixLeft (x := 0) trivial
  reel := ((h.reel.physical g.reel).fixLeft (x := 0) trivial).fixLeft (x := 0) trivial

/-! ## Soft projections -/

attribute [local irreducible] avg

structure Toroidal (R : Report KC) : Prop where
  yard (x) : Torus (fun θ => R.1 θ x)
  ice (x) : Torus (fun θ => R.2.1 θ x)
  reel (x) : Torus (fun θ => R.2.2 θ x)

theorem Clear.toroidal [Profile.Theory] (g : Clear d c j) (h : Hemmed d c.concert j p R)
    (n : R.Neutral d) : Toroidal R where
  yard x := by
    by_cases hx : x ∈ Yard
    · exact h.yard.torus g.yard (i := 0) trivial hx
    · simp_rw [fun θ => n.yard θ x hx]
      exact .const _
  ice x := by
    by_cases hx : x ∈ d.booth.Ice d.ret
    · exact h.ice.torus g.ice (i := 0) trivial hx
    · simp_rw [fun θ => n.ice θ x hx]
      exact .const _
  reel x := by
    by_cases hx : x ∈ d.booth.Reel d.ret
    · exact h.reel.torus g.reel (i := 0) trivial hx
    · simp_rw [fun θ => n.reel θ x hx]
      exact .const _

theorem Toroidal.y (h : Toroidal R) (x) : Torus (fun θ => R.y θ x) :=
  (h.yard x).linear (LinearMap.fst ..)

section
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

private theorem avg_shift [IntegrationTheory] {X₀} [Reps X X₀] [AddCommGroup X₀]
    [Module ℝ X₀] [RepsCart X X₀] {f : Ang → X} (hf : Torus f) (c : Scope) (q) :
    avg (fun θ => f (c.shift θ + c.shift q)) = avg (fun θ => f (c.shift θ)) := by
  have t : Torus (fun θ => f (c.shift θ)) := by
    simp_rw [c.shift_keep]
    exact hf.pull _ (fun _ hk => cartInt_keep hk _)
  simp_rw [← map_add]
  exact t.avg_translate q

variable [Module KC X]

@[elab_without_expected_type] private theorem avg_soft {f : Ang → X} (hf : Note c 0 f) :
    avg (fun θ => f (c.shift θ)) = f 0 := by
  have e θ : f (c.shift θ) = f 0 := by simpa using hf.shift θ
  rw [funext e, avg_const]

private theorem avg_cmul [SMulCommClass K KC X] (a : KC) (f : Ang → X) :
    avg (fun θ => a • f θ) = a • avg f :=
  (map_avg (rotate a) f).symm

end

/-- Projection to the soft sector at zero, relative to scope. -/
def faint (c : Scope) (v : Report KC) : Reply KC :=
  (fun x => avg (fun θ => v.1 (c.shift θ) x),
   fun x => avg (fun θ => v.2.1 (c.shift θ) x),
   fun x => avg (fun θ => v.2.2 (c.shift θ) x))

theorem faint_lin (c) : IsLinearMap KC (faint c) where
  map_add v w :=
    Prod.ext (funext fun x => map_add avg (fun θ => v.1 (c.shift θ) x)
      (fun θ => w.1 (c.shift θ) x))
      (Prod.ext (funext fun x => map_add avg (fun θ => v.2.1 (c.shift θ) x)
        (fun θ => w.2.1 (c.shift θ) x))
        (funext fun x => map_add avg (fun θ => v.2.2 (c.shift θ) x) (fun θ => w.2.2 (c.shift θ) x)))
  map_smul a v :=
    Prod.ext (funext fun x => avg_cmul a (fun θ => v.1 (c.shift θ) x))
      (Prod.ext (funext fun x => avg_cmul a (fun θ => v.2.1 (c.shift θ) x))
        (funext fun x => avg_cmul a (fun θ => v.2.2 (c.shift θ) x)))

theorem Sung.faint_eq (h : Sung c 0 R) :
    faint c R = center R :=
  Prod.ext (funext fun x => avg_soft (h.yard x))
    (Prod.ext (funext fun x => avg_soft (h.ice x)) (funext fun x => avg_soft (h.reel x)))

variable [IntegrationTheory]

theorem Toroidal.faint_orbit (h : Toroidal R) (c q) :
    faint c (orbit c R q) = faint c R :=
  Prod.ext (funext fun x => avg_shift (h.yard x) c q)
    (Prod.ext (funext fun x => avg_shift (h.ice x) c q)
      (funext fun x => avg_shift (h.reel x) c q))

omit [IntegrationTheory] in
private theorem amp_invariant {X Y : Type} [AddCommGroup X] [Module KC X]
    [AddCommGroup Y] [Module KC Y] {f : X → Y} (hf : IsLinearMap KC f)
    {v : Ang → X} {y} (h : ∀ q, f (v q) = y) :
    f (amp (knock true) 0 v) = y := by
  change (hf.mk' f) _ = _
  rw [amp, map_sum]
  simp only [Int.cast_zero, zero_div, smul_zero, neg_zero, KC.wave_zero, one_div, map_smul,
    IsLinearMap.mk'_apply, h, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul KC, Nat.cast_ofNat, smul_smul, mul_inv_cancel₀ (by norm_num),
    one_smul]

theorem Toroidal.soft_link (h : Toroidal R)
    (h0 : Sung c 0 (component c 0 R)) : faint c R = center (component c 0 R) :=
  (amp_invariant (faint_lin c) (h.faint_orbit c)).symm.trans h0.faint_eq

theorem Toroidal.faint_cancel (h : Toroidal R) {q t}
    (e : orbit c R q = KC.wave t • R) (ht : KC.wave t ≠ 1) :
    faint c R = 0 :=
  wave_fix ht (((faint_lin c).map_smul _ R).symm.trans ((congrArg (faint c) e.symm).trans
    (h.faint_orbit c q)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe
