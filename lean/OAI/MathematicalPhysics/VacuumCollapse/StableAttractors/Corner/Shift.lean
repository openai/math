module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coil.Builder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Device
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys.PhysLow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Stage -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Test

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

-- internal

set_option autoImplicit false

noncomputable section

/-!
# Shifting a test variation

The test variation ([V] K5) solves a homogeneous system through three steps.
We package the operation of adding such a variation at a shift in orders
([V] K7.1), rather than specify all the changes separately. The shift is
internal, for use also on echoes.

This file also gives the local API for the circular wave insertion, to ensure
no outer second harmonic at order two.

Organization:

* Definitions, ending at `Jump`.
* Open states for short test steps, and the `cutTwo` lemma.
* Propagation by `finish`: scattering consequence `finish_second`; and
  `test_spec`, the three-step test over a circular primal.
* Its insertion via `Resonance` (`shift_spec`).
-/

open ER Veil Focus Focus.Rows

-- begin internal

open scoped Accelerate
set_option synthInstance.maxSize 512

namespace Test
open Coil

/-- The actual test algorithm. -/
def test (h : Hub) (k : ℝ) (p : Coil) (y : Pt → ℝ) : Coil × Tip :=
  let c := finish h k (kick h p y) ⟨1, true⟩
  let c := finish h k c ⟨2, true⟩
  (finish h k c ⟨3, true⟩, finishTip h k c ⟨3, true⟩)

def extendTip (a : Tip) (k : ℤ) : Trace :=
  if Tone.Admits 3 k then a k else 0

end Test

-- end internal

namespace Coil

public section
@[expose] section

/-- Leading wave of the circular type. -/
structure Round (h : Hub) (K : Scale) (c : ℋ Coil) (T : ℋ Tip) : Prop where
  tip : Tip.OK h K ⟨1, false⟩ T
  start : Starts h c ⟨1, false⟩ T
  spin : Ev (∀ y ∈ h.unit, Quartic.Circular (h.g (h.ax.pos (y 0))) (X.tail y) (T 1 y))

/-- Outer fast amplitudes absent in second row of primal. -/
def NoTwo (h : Hub) (c : ℋ Coil) : Prop :=
  ∀ i : Tone, i.tick = ⟨2, false⟩ → ∀ l : IdS, Ev (Vanishes h.punct (c.amp .outer l) i)

def cutTwo (c : Coil) : Coil :=
  editFace c ⟨2, false⟩ .outer fun
    | .amp l => fun i => -coef i (c.amp .outer l)
    | _ => 0

end

def burst (h : Hub) (k : ℝ) (c : Coil) (y : Pt → ℝ) (N : ℕ) :
    Tip := /-impl-/
  -- N is unused (one tip suitable for every even shift index).
  let _ := N
  Test.extendTip (Test.test h k c y).2

def innerBurst (h : Hub) (k : ℝ) (c : Coil) (y : Pt → ℝ) (N : ℕ) :
    Front → Tone → W := /-impl-/
  fun l i => coef i (Test.push (N - 4) ((Test.test h k c y).1 (.front .inner l)))

/-- Insert shifted test variation. `y` given on vertex labels (time and
direction). `N` is the row index that will see its emission source. Thus
the shift is `N−4`. -/
@[expose] def shift (h : Hub) (k : ℝ) (c : Coil) (y : Pt → ℝ) (N : ℕ) : Coil :=
  let d : Coil := tune h c ⟨N-1, true⟩ .outgoing (burst h k c y N)
  fun
  | .front .inner l =>
    ⟨fun i => coef i (d (.front .inner l)) +
      if i.δ = true ∧ N - 4 ≤ i.n ∧ i.n < N then innerBurst h k c y N l i else 0⟩
  | s => d s

@[expose] section
open MeasureTheory

/-- Burst is an outgoing amplitude profile; its harmonic-one part also
obeys the intensity law. -/
structure Burst (h : Hub) (K : Scale) (N : ℕ) (T : ℋ Tip) (y : ℋ (Pt → ℝ)) (A : ℋ Tip) : Prop where
  tip : Tip.OK h K ⟨N-1, true⟩ A
  gauge : Ev (∀ u ∈ h.unit, Quartic.Czero (h.g (h.ax.pos (u 0))) (X.tail u) (A 1 u))
  flux : Ev (∀ t ∈ h.times, ∀ z, COn ⊤ z (shell 3) →
    let g := h.g (h.ax.pos t)
    let H := (T 1) ∘ X.cons t
    Quartic.device g H (y ∘ X.cons t) z =
      ∫ d, z d * Quartic.intensity g (-H d) (A 1 (X.cons t d)) ∂area 3)

/-- Information when comparing two prospective new rows (before and after
shifting). The singular change in the mean is polyhomogeneous starting at
power zero. The phase change is the transport of y with remainder of
positive order. -/
structure Jump (h : Hub) (K : Scale) (N : ℕ) (y : ℋ (Pt → ℝ)) (p q : ℋ Coil) : Prop where
  sing (l : IdS) : PH K.g h .outer 0
    (cell N 0 true (q.sing .outer l) - cell N 0 true (p.sing .outer l))
  chi (B : Branch) : PH K.g h .outer 0 (fun x =>
    cell N 0 true (q.chi .outer B) x - cell N 0 true (p.chi .outer B) x -
      (rad x)⁻¹ * y (h.label B x))

end

end
end Coil

-- begin internal

namespace Test
open Coil Phys

variable {h : Hub} {K : Scale} {z : Tick} {c : ℋ Coil} {i : Tone}

/-! ## Low steps -/

/-- Matching a lower index is automatic, by parity. -/
theorem lower_cross {u v : ℋ W} {n j : ℕ} {G : Gauge} (a : ℋ ℝ) (hn : n ≤ 3) (hj : j < n)
    (p : PH G h .outer n u) (q : PH G h .inner j v) :
    Ev (Cross h a n j u v) := by
  evt [p.plain, q.plain] with p q
  simp [Cross, parity p j (by omega), parity q n (by omega)]

theorem open_low (p : Before h K c z) (hz : z.n ≤ 3)
    (bg : ∀ i : Tone, i.tick = z → Background h K c i)
    (outer : ∀ i : Tone, i.tick = z → OuterGood h K c i) :
    Open h K c z where
  bg i hi := (show i.tick ≤ z from hi).lt_or_eq.elim (p.bg i) (bg i)
  outer i hi := (show i.tick ≤ z from hi).lt_or_eq.elim (p.outer i) (outer i)
  mean := p.mean
  inner := p.inner
  matching n j δ hn hj l k := by
    rcases (show Tick.mk n δ ≤ z from hn).lt_or_eq with h | rfl
    · exact p.matching n j δ h hj l k
    change Tick.mk j δ < _ at hj
    have lt : j < n := lt_of_not_ge fun a => hj.not_ge ⟨a, le_rfl⟩
    exact lower_cross _ hz lt
      (stamps_cell (z := ⟨n, δ⟩) (fun _ e => (outer _ e).stamps) k l)
      (stamps_cell (z := ⟨j, δ⟩) (fun _ e => (p.inner _ (e.trans_lt hj)).stamps) k l)

/-! ## Dropping the second wave -/

variable {B : Branch}

section
variable {w : Coil}

theorem clip_bg (l : BG) : cutTwo w (.bg l) = w (.bg l) :=
  Rows.ext fun _ => editFace_bg l

theorem clip_chi :
    cutTwo w (.front .outer (.chi B)) = w (.front .outer (.chi B)) :=
  Rows.ext fun _ => by simp [cutTwo, editFace_fr]

theorem clip_sing (l : IdS) :
    cutTwo w (.front .outer (.sing l)) = w (.front .outer (.sing l)) :=
  Rows.ext fun _ => by simp [cutTwo, editFace_fr]

theorem clip_amp (l : IdS) (e : i.tick = ⟨2, false⟩) :
    coef i (cutTwo w (.front .outer (.amp l))) = 0 := by
  simp [cutTwo, editFace_fr, e, Coil.amp]

theorem clip_eik : (cutTwo w).eik h .outer B = w.eik h .outer B := by
  have eq (c : Coil) : c.eik h .outer B =
      Raw.quad (Raw.adj (c.slow .outer))
        (axisQ (Face.outer.D h) (Face.outer.ds h) (c.chi .outer B)) := rfl
  rw [eq, eq]
  unfold Coil.slow
  simp only [Coil.chi, Coil.bulk, Coil.sing, clip_chi, clip_bg, clip_sing]

theorem clip_slot (e : i.tick = ⟨2, false⟩) (l : Front)
    (p : SlotLaw h w (.front .outer l) i) :
    SlotLaw h (cutTwo w) (.front .outer l) i := by
  unfold SlotLaw
  cases l with
  | amp =>
    constructor
    · intro x _
      rw [clip_amp _ e, clip_amp _ (i.tick_opp.trans e)]
      simp
    · intro _ x _
      rw [clip_amp _ e]
      rfl
  | chi => rw [clip_chi]; exact p
  | sing => rw [clip_sing]; exact p

end

theorem clip_outer (p : OuterGood h K c i) (e : i.tick = ⟨2, false⟩)
    (wave : i.k ≠ 0 → ∀ l, Ev (Vanishes h.punct ((cutTwo c).outerWave h l) i)) :
    OuterGood h K (cutTwo c) i where
  slot l := (p.slot l).mono fun a => clip_slot e l a
  ph l := by
    cases l with
    | amp => simp only [clip_amp _ e]; exact .zero
    | chi => simp only [clip_chi]; exact p.ph _
    | sing => simp only [clip_sing]; exact p.ph _
  sing l _ he := by simp only [Coil.sing, clip_sing]; exact p.sing l _ he
  base l a := by simp only [Coil.sing, clip_sing]; exact p.base l a
  localized l _ he := by simp only [Coil.sing, clip_sing]; exact p.localized l _ he
  rays _ _ _ := Ev.all (by simp [Coil.amp, clip_amp _ e])
  phase B a := by simp only [Coil.chi, clip_chi]; exact p.phase B a
  eik B := by simp only [clip_eik]; exact p.eik B
  fast l k := wave k l

end Test

-- end internal

namespace Coil

variable {h : Hub} {K : Scale} {c : ℋ Coil}
open Test -- internal

/-- Dropping the outer fast amplitude in row two is allowed provided that row's
fast equation is still solved — a test the caller can make in unit scale, from
circularity. -/
public theorem Open.cutTwo_spec (hc : Open h K c ⟨2, false⟩) (hh : h.Good)
    (fast : ∀ i : Tone, i.tick = ⟨2, false⟩ → i.k ≠ 0 →
      ∀ l : IdS, Ev (Vanishes h.punct (c.cutTwo.outerWave h l) i)) :
    Open h K c.cutTwo ⟨2, false⟩ := /-impl-/ by
  have b : Before h K c.cutTwo ⟨2, false⟩ :=
    ((open_before hc).scene.congr hh editFace_lower).spec
  apply open_low b (by decide)
  · intro i e
    apply (hc.bg i e.le).congr <;> exact fun _ => Ev.all (by intro _ x _; simp [clip_bg])
  · exact fun i e => clip_outer (hc.outer i e.le) e (fast i e)

end Coil

-- begin internal

namespace Test
open Coil Phys

/-! ## One outgoing wave edit -/

def emission (h : Hub) (A : Tip) : Edit
  | .amp l => fun i => liftArray h .outgoing (A i.k) l
  | _ => 0

theorem tune_emit (h : Hub) (c : Coil) (z : Tick) (a : Tip) :
    tune h c z .outgoing a = c.editFace z .outer (emission h a) := rfl

section
variable {h : Hub} {z : Tick} {i : Tone} {p q : Coil} {T : Trace}

/-- The wave update etc in `finish`. -/
structure Cut (h : Hub) (z : Tick) (p q : Coil) (tip : Tip) : Prop where
  away (s : Strand) (i : Tone) : i.tick ≠ z → coef i (q s) = coef i (p s)
  bg (l : BG) : q (.bg l) = p (.bg l)
  outer (l : Front) (i : Tone) :
    coef i (q (.front .outer l)) = coef i (p (.front .outer l)) +
      if i.tick = z then emission h tip l i else 0

theorem cut (h : Hub) (k : ℝ) (p : Coil) (z : Tick) :
    Cut h z p (finish h k p z) (finishTip h k p z) where
  away s i ne := by simp [finish, tune, editFace, coef_edit, ne]
  bg l := Rows.ext fun _ => by simp [finish, tune, editFace_bg]
  outer l i := by simp [finish, tune_emit, editFace_fr]

theorem pair_mute (hh : h.Good) (r : Pair h p i 0 T)
    (eq : Set.EqOn T 0 h.unit) : Mute h p i := by
  intro l x hx
  rw [r.waves l hx]
  simp [liftArray, liftTip_eq, eq (hh.label_unit _ hx)]

theorem source_congr (r : Source h p T)
    (eq : ∀ l, coef (peak 1 false) (q.amp .outer l) =
      coef (peak 1 false) (p.amp .outer l)) :
    Source h q T :=
  ⟨⟨r.first.incoming, r.first.outgoing, fun l => by rw [eq]; exact r.first.waves l⟩, r.spin⟩

theorem mute_of_peak {c : Coil} (f : Film h z c) (nz : z.n ≤ 2)
    (a : Mute h c (peak z.n z.δ)) (hi : i.tick = z) :
    Mute h c i := by
  subst z
  intro l
  have law := f.slot (.front .outer (.amp l)) i le_rfl
  by_cases hk : i.k = 0
  · exact law.2 (fun used => used hk)
  have sign : i.k = i.n ∨ -i.k = i.n := by
    obtain ⟨_, _, _⟩ := i.admits; rw [Tone.tick_n] at nz; omega
  have k : (peak i.n i.δ).k = i.n := by simp [peak, Tone.k]
  rcases sign with e | e
  · have eq : i = peak i.n i.δ := Tone.ext' rfl (e.trans k.symm) rfl
    rw [eq]
    exact a l
  have eq : i.opp = peak i.n i.δ := Tone.ext' i.n_opp (by rw [Tone.k_opp, e, k]) rfl
  intro x hx
  have b : coef i.opp (c.amp .outer l) x = star (coef i (c.amp .outer l) x) := law.1 x hx
  rw [Tone.tick_n, Tone.tick_δ] at a
  rw [eq, a l x hx] at b
  exact star_eq_zero.mp b.symm

end
end Test

-- end internal

namespace Coil

open Phys Test -- internal

variable {h : Hub} {K : Scale} {c : ℋ Coil} {T : ℋ Tip}

-- begin internal

theorem Round.as_source (hh : h.Good) (r : Round h K c T) :
    Ev (Source h c (T 1)) := by
  obtain ⟨tip, start, spin⟩ := r
  evt [spin, tip_cap hh (tip.good (peak 1 false) rfl),
    Ev.forall_finite.mpr fun l => start.wave l (peak 1 false) rfl] with spin p wave
  exact ⟨pair_sub p p wave, spin⟩

theorem NoTwo.mute (no : NoTwo h c) : Ev (Mute h c (peak 2 false)) :=
  Ev.forall_finite.mpr (no _ rfl)

-- end internal

/-- No need for final outgoing adjustment in `finish` in this special case. -/
public theorem Open.finish_second (hc : Open h K c ⟨2, false⟩) (hh : h.Good) (hb : h.b = 0)
    (mean : Mean h c ⟨2, false⟩) (round : Round h K c T) (no : NoTwo h c) :
    NoTwo h (finish h K.val c ⟨2, false⟩) := /-impl-/ by
  obtain ⟨tip, p⟩ := hc.finish_spec hh (by decide) mean (.inl hb)
  intro i hi l
  let b := peak 2 false
  evt [film hh p, round.as_source hh, tip_cap hh (tip.good b rfl), no.mute] with f r u m
  have a := cut h K.val c ⟨2, false⟩
  have src := source_congr r (fun _ => a.away _ _ (by decide))
  refine mute_of_peak f (by decide) ?_ hi l
  have v : Pair h (finish h K.val c ⟨2, false⟩) b 0 (finishTip h K.val c ⟨2, false⟩ b.k) := by
    apply pair_out u
    intro j x hx
    unfold amp
    rw [a.outer, ite_eq_left (by rfl), Pi.add_apply]
    exact add_eq_right.mpr (m j x hx)
  exact pair_mute hh v (step_two_f f src v)

end Coil

-- begin internal

namespace Test
open Coil Phys

/-! ## Three steps of test variation

Before each step, outer variations are zero. Thus by low-order parity
we can already open the next row without changing anything. We just run
`finish`, then read the scattering result on that solution.
-/

/-- Our test `c` shares its primal with `p`, has no background
variation, and is resonant in column zero. -/
structure Trill (h : Hub) (p : Coil) (y : Pt → ℝ) (c : Coil) : Prop extends Targets p c where
  echo (l : Front) : coef (still true) (c (.front .inner l)) = knot h y .inner l

/-- No outer variation either. -/
def Silent (h : Hub) (c : Coil) :=
  ∀ (l : Front) (i : Tone), i.δ = true → Vanishes h.punct (c (.front .outer l)) i

/-- The only outer variation: emission from step n. -/
def Sends (h : Hub) (c : Coil) (n : ℕ) (A : Tip) :=
  ∀ (l : Front) (i : Tone), i.δ = true →
    Set.EqOn (coef i (c (.front .outer l)))
      (if i.n = n then emission h A l i else 0) h.punct

theorem first_test (h : Hub) (p : Coil) (y : Pt → ℝ) :
    Trill h p y (kick h p y) ∧ Silent h (kick h p y) := by
  refine ⟨⟨kick_targets .., fun l => kick_cell 0 0 .inner l⟩, ?_⟩
  intro l i hd x _
  simp [kick, injectIn, editFace_fr, primal, hd]

variable {h : Hub} {K : Scale} {z : Tick} {n : ℕ} {i : Tone}

theorem agree_primal (s : Strand) (c : Coil)
    (a : ∀ i : Tone, i.δ = true → Vanishes (s.zone h) (c s) i) :
    Same (s.zone h) z (c.primal s) (c s) := by
  intro i _ x hx
  rw [primal, coef_mk]
  split
  · exact (a i (by assumption) x hx).symm
  · rfl

theorem open_run {p c : ℋ Coil} (hh : h.Good) (hp : Works h K p ⟨3, false⟩)
    (w : Works h K c ⟨n, true⟩) (tr : Ev (Targets p c)) (s : Ev (Silent h c))
    (hn : n+1 ≤ 3) :
    Open h K c ⟨n+1, true⟩ ∧ Mean h c ⟨n+1, true⟩ := by
  have q : Works h K c ⟨n+1, false⟩ :=
    Works.congr (works_sub hp ⟨hn, le_rfl⟩) hh fun _ i hi =>
      tr.mono fun a _ _ => congrFun (a.base _ i (pure_left _ hi rfl)) _
  have v := q.primal_spec hh
  let z : Tick := ⟨n+1, true⟩
  have a : Ev (Alike h .outer z c.primal c) := by
    evt [tr, s]
    exact ⟨fun l => agree_primal (.bg l) c (fun i hd x _ => congrFun (tr.bg i hd l) x),
      fun l => agree_primal (.front _ l) c (s l)⟩
  have rows : Spec h K c {x | x ≤ z} ∅ := by
    refine (v.mono Set.Subset.rfl (Set.empty_subset _)).replace hh
      (Set.empty_subset _) (fun _ _ => le_trans) (by simp) ?_
    rintro (l | ⟨_ | _, l⟩) i t
    · exact a.mono fun b => b.bg l i t
    · exact a.mono fun b => b.front l i t
    · exact t.elim
  refine ⟨open_low (before_next w q) hn
    (fun i e => rows.bg i e.le) (fun i e => rows.outer i e.le), ?_⟩
  intro i hi k l
  evt [a, v.mean z (le_refl z) i hi k l] with b u
  exact u.congr (b.read (Face.outer.live l) i hi.le)

section
variable {p q c : Coil} {y : Pt → ℝ} {T : Trace} {A : Tip}

/-- One `finish` takes silent to sending. -/
theorem Cut.test (a : Cut h ⟨n, true⟩ q c A) (hn : 1 ≤ n)
    (t : Trill h p y q) (s : Silent h q) :
    Trill h p y c ∧ Sends h c n A := by
  refine ⟨⟨⟨?_, fun i hd l => by rw [a.bg, t.bg i hd]⟩, ?_⟩, ?_⟩
  · intro l i e
    rw [a.away l i (fun hi => Bool.false_ne_true (e.symm.trans (congrArg Tick.δ hi)))]
    exact t.base l i e
  · intro l
    exact (a.away _ (still true) (fun hi => Nat.ne_of_lt hn (congrArg Tick.n hi))).trans (t.echo l)
  · intro l i hd x hx
    rw [a.outer, Pi.add_apply, s l i hd x hx, zero_add]
    simp only [Tone.tick, hd, Tick.mk.injEq, and_true]

theorem Sends.fresh (s : Sends h c n A) (hi : i.tick = ⟨n, true⟩) (u : TipCap h (A i.k)) :
    Pair h c i 0 (A i.k) :=
  pair_out u (by
    intro l
    have e := s (.amp l) i (congrArg Tick.δ hi)
    rw [ite_eq_left (show i.n = n from congrArg Tick.n hi)] at e
    exact fun x hx => e hx)

theorem Sends.mute (s : Sends h c n A) {j : ℕ} (ne : j ≠ n) :
    Mute h c (peak j true) := by
  intro l
  have e := s (.amp l) (peak j true) rfl
  rw [ite_eq_right (show (peak j true).n ≠ n from ne)] at e
  exact fun x hx => e hx

theorem Sends.silent (s : Sends h c n A) (m : ∀ i : Tone, i.tick = ⟨n, true⟩ → Mute h c i) :
    Silent h c := by
  intro l i hd x hx
  have e := s l i hd
  split at e
  next eq =>
    cases l with
    | amp l => exact m i (Tick.ext eq hd) l x hx
    | _ => exact e hx
  next => exact e hx

theorem Trill.play (t : Trill h p y c) (hh : h.Good)
    (hy : Regular ordinary h.unit y) : Play h z c y where
  reg := hy
  germ B x _ hx near := by
    have cut := (cut_germ hx.2).trans (hh.selector_germ B (Face.pos hx)
      (near.trans_lt (by norm_num)))
    filter_upwards [cut, (continuous_rad.continuousAt (x := x)).eventually
      (lt_mem_nhds ((by norm_num : (3/4 : ℝ) < 1).trans_le hx.2))] with u e p
    have n := rho_pos u
    rw [rho_eq p.le] at n
    cases B <;>
      simp [beat, offset, mix, sub_mul, Face.const, coef_C_mul, rho_eq p.le, Coil.chi,
        t.echo, knot, note, drop, awaken_one p.le, e, ← mul_assoc, n.ne']

/-- Physical response at steps one, two and three from the low scattering results. -/
theorem response (f : Film h ⟨n, true⟩ c)
    (t : Trill h p y c) (s : Sends h c n A)
    (cap : ∀ i : Tone, i.tick = ⟨n, true⟩ → TipCap h (A i.k))
    (src : Source h p T) (no : Mute h p (peak 2 false))
    (hy : Regular ordinary h.unit y) (pos : 1 ≤ n) :
    (n ≤ 2 → Silent h c) ∧ (n = 3 → BurstLaw h T y (A 1)) := by
  have play : Play h ⟨n, true⟩ c y := t.play f.good hy
  have first := source_congr (q := c) src fun _ => (t.base _ _ rfl).symm
  have two : Mute h c (peak 2 false) := by
    intro l
    unfold amp Vanishes
    rw [← t.base _ (peak 2 false) rfl]
    exact no l
  have event (ne : 1 ≠ n) : Event h ⟨n, true⟩ c T y :=
    ⟨f, first, pos, play, fun _ => s.mute ne⟩
  constructor
  · intro hn
    have new := s.fresh rfl (cap (peak n true) rfl)
    suffices m : Mute h c (peak n true) from s.silent (fun _ => mute_of_peak f hn m)
    apply pair_mute f.good new
    rcases show n = 1 ∨ n = 2 by omega with rfl | rfl
    · exact f.step_one play le_rfl first.first new
    exact step_two_t (event (by decide)) two new
  · rintro rfl
    refine Response.reaction (c := c)
      ⟨event (by decide), fun | false => two | true => s.mute (by decide),
        ?_, s.fresh rfl (cap _ rfl)⟩
    exact ⟨fun l x _ => congrFun (t.bg _ rfl l) x, fun l x hx => s l (mid true) rfl hx⟩

end

structure Run (h : Hub) (K : Scale) (p : ℋ Coil) (y : ℋ (Pt → ℝ)) (n : ℕ) (c : ℋ Coil) : Prop where
  works : Works h K c ⟨n, true⟩
  trill : Ev (Trill h p y c)
  silent : Ev (Silent h c)

/-- Complete the test. -/
theorem test_spec (hh : h.Good) (pin : h.b = 0) {p : ℋ Coil} {T : ℋ Tip}
    (hp : Works h K p ⟨3, false⟩) (round : Round h K p T) (no : NoTwo h p)
    {y : ℋ (Pt → ℝ)} (hy : Regular K.g h.unit y) :
    let c : ℋ Coil := (test h K.val p y).1
    let A : ℋ Tip := (test h K.val p y).2
    Tip.OK h K ⟨3, true⟩ A ∧ Works h K c ⟨3, true⟩ ∧ Ev (Trill h p y c) ∧
      Ev (Sends h c 3 A) ∧ Ev (BurstLaw h (T 1) y (A 1)) := by
  have step {m : ℕ} {q : ℋ Coil} (r : Run h K p y m q) (hm : m+1 ≤ 3) :
      let z : Tick := ⟨m+1, true⟩
      let c : ℋ Coil := finish h K.val q z
      let A : ℋ Tip := finishTip h K.val q z
      Tip.OK h K z A ∧ Works h K c z ∧
      Ev (Trill h p y c ∧ Sends h c (m+1) A ∧
        (m+1 ≤ 2 → Silent h c) ∧ (m+1 = 3 → BurstLaw h (T 1) y (A 1))) := by
    intro z c A
    obtain ⟨op, mean⟩ := open_run hh hp r.works (r.trill.mono (·.toTargets)) r.silent hm
    obtain ⟨a, w⟩ := op.finish_spec hh (Nat.zero_lt_succ _) mean (.inl pin)
    refine ⟨a, w, ?_⟩
    let ticks : Set Tone := {i | i.tick = z}
    have small : ticks.Finite :=
      z.tones.finite_toSet.subset fun _ hi => Tick.mem_tones.mpr hi
    have caps : Ev (∀ i ∈ ticks, TipCap h (A i.k)) :=
      gather_set small (fun i hi => tip_cap hh (a.good i hi))
    evt [r.trill, r.silent, film hh w, caps, round.as_source hh, no.mute, hy.smooth]
      with t s f cap src mute reg
    have pos := Nat.zero_lt_succ m
    obtain ⟨t', e⟩ := (cut h K.val q z).test pos t s
    exact ⟨t', e, response f t' e cap src mute reg.regular pos⟩
  have start : Run h K p y 0 (kick h p y) :=
    ⟨kick_works hh hy (works_sub hp bot_le) (by decide) (by simp),
      Ev.all (first_test ..).1, Ev.all (first_test ..).2⟩
  have next {m : ℕ} {q : ℋ Coil} (r : Run h K p y m q) (hm : m+1 ≤ 2) :
      Run h K p y (m+1) (finish h K.val q ⟨m+1, true⟩) := by
    obtain ⟨_, w, b⟩ := step r (by omega)
    exact ⟨w, b.mono And.left, b.mono fun x => x.2.2.1 hm⟩
  obtain ⟨a, w, b⟩ := step (next (next start (by decide)) le_rfl) le_rfl
  exact ⟨a, w, b.mono And.left, b.mono (·.2.1), b.mono (·.2.2.2 rfl)⟩

variable {d : ℕ}

/-! ## Inserting the variation

We use superposition through the ticks before the emission row. On the
outer side this is just a tuning, extending the emitting tip by zero
at any additional harmonics.
-/

theorem extendTip_ok {a : ℋ Tip} (p : Tip.OK h K ⟨3, true⟩ a) (z : Tick) :
    Tip.OK h K z (extendTip a) := by
  have both (k : ℤ) : Trace.OK h K (extendTip a k) ∧
      Ev (∀ x ∈ h.unit, extendTip a (-k) x = star (extendTip a k x)) := by
    have neg : Tone.Admits 3 (-k) ↔ Tone.Admits 3 k := by unfold Tone.Admits; omega
    rcases scheduled 3 k true with ⟨j, e, rfl, d⟩ | bad
    · have pos : Tone.Admits 3 j.k := e.symm ▸ j.admits
      have tick : j.tick = ⟨3, true⟩ := Tick.ext e.symm d.symm
      simp only [extendTip, ite_eq_left pos, ite_eq_left (neg.mpr pos)]
      exact ⟨p.good j tick, p.real j tick⟩
    · simp only [extendTip, ite_eq_right bad, ite_eq_right (neg.not.mpr bad)]
      exact ⟨⟨.zero, fun _ _ => Ev.all fun _ _ n => (n rfl).elim⟩, Ev.all (by simp)⟩
  exact ⟨fun _ _ => (both _).1, fun _ _ => (both _).2, fun _ _ _ => Ev.all fun _ _ => rfl⟩

theorem Sends.shifted {r : Coil} {A : Tip} (s : Sends h r 3 A)
    (he : Even d) (l : Front) (i : Tone) :
    Set.EqOn (coef i (push d (r (.front .outer l))))
      (if i.tick = topTick d then emission h (extendTip A) l i else 0) h.punct := by
  intro x hx
  rw [push_coef he]
  by_cases e : i.tick = topTick d
  · have en : i.n = 3 + d := congrArg Tick.n e
    rw [ite_eq_left ⟨congrArg Tick.δ e, by omega⟩, ite_eq_left e, en, Nat.add_sub_cancel]
    unfold cell
    split
    next m =>
      rw [s l _ rfl hx, ite_eq_left (Tone.n_ofNK m true)]
      cases l <;> simp [emission, extendTip, ite_eq_left m, Tone.k_ofNK m]
    next m =>
      cases l <;> simp [emission, extendTip, m, liftArray, liftTip_eq]
  rw [ite_eq_right e]
  split
  next m =>
    have ne : i.n - d ≠ 3 := fun a => e (Tick.ext (show i.n = 3 + d by omega) m.1)
    unfold cell
    split
    next k => rw [s l _ rfl hx, Tone.n_ofNK k, ite_eq_right ne]
    rfl
  rfl

theorem Sends.insertion {p : Coil} {k : ℝ} {y : Pt → ℝ}
    (s : Sends h (test h k p y).1 3 (test h k p y).2) (he : Even d)
    (hi : i.tick < ⟨4 + d, true⟩) (l : Strand) :
    Set.EqOn (coef i (super d p (test h k p y).1 l))
      (coef i (shift h k p y (4 + d) l)) (l.zone h) := by
  intro x hx
  simp only [shift, tune_emit, burst, show 4+d-1 = 3+d by omega]
  match l with
  | .bg l =>
    dsimp only [super]
    rw [editFace_bg]
  | .front .outer l =>
    dsimp only [super, mixin]
    rw [coef_add, editFace_fr, Pi.add_apply, s.shifted he l i hx]
    simp only [and_true]
    rfl
  | .front .inner l =>
    simp only [super, mixin, coef_add, coef_mk, editFace_fr, reduceCtorEq, and_false,
      ↓reduceIte, add_zero, innerBurst, show 4 + d - 4 = d by omega]
    split
    · rfl
    next ne =>
      rw [push_coef he, ite_eq_right]
      exact fun ⟨t, b⟩ => ne ⟨t, b, lt_of_not_ge (fun a => hi.not_ge ⟨a, t.ge⟩)⟩
/-! ## Comparison at row 4+d (d even)

Matching through column d already pins down a field modulo terms
of nonnegative power, since powers are integral. To compare two
candidate rows (before and after inserting a test) we therefore
only need to know how the inner columns changed through d.

Guide: unlike the test, **directly** add the phase resonances,
which already have a term in row 4+d and are known to match. Then
there remains no discrepancy with the test through column d.
-/

variable {j : ℕ}

theorem joint_sub {u v u' v' : W} {a : ℝ} (p : Joint h a n j u v)
    (q : Joint h a n j u' v') :
    Joint h a n j (u - u') (v - v') := by
  simpa [sub_eq_add_neg] using p.add (q.rsmul (-1))

theorem term_clear {u v : W} {a : ℝ} (p : Joint h a n j u v) (ha : 0 < a)
    (e : Set.EqOn v 0 h.cyl) :
    term h .outer n u j = 0 := by
  have q := p.congr (fun _ _ => rfl) e
  exact (q.cross.zero_iff ha).mpr (by rw [term_zero]; rfl)

abbrev box (c : Coil) (l : Front) (f : Face) (j : ℕ) :=
  cell j 0 true (c (.front f l))

theorem box_ph {p : ℋ Coil} (w : Layout h K (middle ⟨n, true⟩) p) (l : Front) :
    PH K.g h .outer n (box p l .outer n) :=
  stamps_cell (z := ⟨n, true⟩) (fun i e => w.stamps .outer i e.le) 0 l

theorem box_low {p q : ℋ Coil} (w : Coincide h (prior ⟨4+d, true⟩) p q)
    (l : Front) (hj : j ≤ d) :
    Ev (Set.EqOn (box p l .inner j) (box q l .inner j) h.cyl) := by
  have lt : Tick.mk j true < ⟨4+d, true⟩ :=
    lt_of_le_of_lt (full (by omega)) (topTick_lt d)
  exact (w.alike (f := .inner) lt).mono fun a => (a.front l).cellwise le_rfl

theorem compare (hh : h.Good) {p q : ℋ Coil}
    (a : Layout h K (middle ⟨4+d, true⟩) p)
    (b : Layout h K (middle ⟨4+d, true⟩) q)
    (l : Front)
    (eq : ∀ j ≤ d, Ev (Set.EqOn (box p l .inner j) (box q l .inner j) h.cyl)) :
    PH K.g h .outer 0 (box q l .outer (4+d) - box p l .outer (4+d)) := by
  have diff := (box_ph b l).sub (box_ph a l)
  refine (diff.early_series hh ?_).ph
  apply gather_set (Set.finite_Iio (4 + d))
  intro j hj
  change j < 4 + d at hj
  by_cases e : j ≤ d
  swap
  · exact (diff.allowed j).parity (by omega)
  have lt : Tick.mk j true < ⟨4+d, true⟩ :=
    lt_of_le_of_lt (full (by omega)) (topTick_lt d)
  have le := le_refl (Tick.mk (4 + d) true)
  evt [a.seam _ _ _ le lt 0 l, b.seam _ _ _ le lt 0 l, eq _ e] with r s u
  exact term_clear (joint_sub s r) (step_pos K) (fun _ hx => sub_eq_zero.mpr (u hx).symm)

theorem jump (hh : h.Good) {p q c r : ℋ Coil} {y : ℋ (Pt → ℝ)}
    (hy : Regular K.g h.unit y) (he : Even d) (tr : Ev (Trill h c y r))
    (op : Open h K p ⟨4+d, true⟩) (oq : Open h K q ⟨4+d, true⟩)
    (pre : Coincide h (prior ⟨4+d, true⟩) c p)
    (post : Coincide h (prior ⟨4+d, true⟩) (super d c r) q) :
    Jump h K (4+d) y p q := by
  have room : Room h K (middle ⟨4+d, true⟩) d p y :=
    ⟨he, fun _ _ => id, hh, hy, op.scene⟩
  have u (l : Front) : PH K.g h .outer 0
      (box q l .outer (4+d) - box p l .outer (4+d) - knot h y .outer l) := by
    suffices eq : ∀ j ≤ d, Ev (Set.EqOn (box (inject h d p y) l .inner j)
        (box q l .inner j) h.cyl) by
      have ph := compare hh room.layout oq.scene.toLayout l eq
      simpa only [box, inject_cell he, toneMark, true_and, ↓reduceIte, ← sub_sub] using ph
    intro j hj
    evt [box_low pre l hj, box_low post l hj, tr] with a b t
    intro x hx
    rw [← b hx]
    unfold box at a ⊢
    rw [inject_cell he, super, mixin, cell_add, push_cell he]
    simp only [toneMark, true_and, Pi.add_apply, a hx]
    rcases hj.eq_or_lt with rfl | lt
    · rw [ite_eq_left rfl, ite_eq_left le_rfl, Nat.sub_self]
      exact congrArg (_ + ·) (congrFun (t.echo l).symm _)
    · rw [ite_eq_right lt.ne, ite_eq_right lt.not_ge]
  exact ⟨fun l => by simpa only [knot, sub_zero] using! u (.sing l),
    fun B => u (.chi B)⟩

theorem prior_of {p q : ℋ Coil} (e : ∀ l i, i.tick < z → Agrees h p q l i) :
    Coincide h (prior z) p q :=
  ⟨fun _ t _ => e _ _ t, fun _ _ t _ => e _ _ t⟩

end Test

-- end internal

namespace Coil
open Test -- internal

variable {h : Hub} {K : Scale} {c : ℋ Coil} {T : ℋ Tip}

/-- API for shifting at the resonance comparison step. -/
public theorem shift_spec (hh : h.Good) (hb : h.b = 0)
    {N : ℕ} (he : Even N) (hn : 4 ≤ N) (before : Before h K c ⟨N, true⟩)
    (round : Round h K c T) (no : NoTwo h c)
    {y : ℋ (Pt → ℝ)} (hy : Regular K.g h.unit y) :
    Burst h K N T y (burst h K.val c y N) ∧
    Before h K (shift h K.val c y N) ⟨N, true⟩ ∧
    ∀ {p q : ℋ Coil}, Open h K p ⟨N, true⟩ → Open h K q ⟨N, true⟩ →
      (∀ l i, i.tick < ⟨N, true⟩ → Agrees h c p l i) →
      (∀ l i, i.tick < ⟨N, true⟩ → Agrees h (shift h K.val c y N) q l i) →
      Jump h K N y p q := /-impl-/ by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have ed : Even d := (even_accent .outer).mp he
  obtain ⟨tip, works, tr, sends, law⟩ := test_spec hh hb (down_three before) round no hy
  let z : Tick := ⟨4+d, true⟩
  have same : Coincide h (prior z)
      (super d c (test h K.val c y).1) (shift h K.val c y (4+d)) :=
    prior_of fun _ _ hi => sends.mono fun s => s.insertion ed hi _
  have added := super_before hh ed (tr.mono (·.toTargets)) before works
  refine ⟨⟨extendTip_ok tip _, law.mono And.left, law.mono And.right⟩,
    (added.scene.congr hh same).spec, ?_⟩
  intro p q op oq pre post
  exact jump hh hy ed tr op oq (prior_of pre) (same.trans (prior_of post))

end Coil

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
