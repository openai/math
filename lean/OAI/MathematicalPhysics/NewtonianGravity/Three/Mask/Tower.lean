module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Digital
import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Traversal
import OAI.MathematicalPhysics.NewtonianGravity.Three.ProgramNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.Index.IndexOps
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.Setting

/-!
# Iterating the digital construction

Given the single-layer theorem of secure snapshots, compile the
recurrent program all the way down to bottom pulses. Includes the
rates and allocation of memory for iteration in §CG.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
open NC Filter

/-! ## Width and rate plans

Use the same number of segments at every layer, and geometrically
space the widths. Top can still host the promised memory. There is
room for hiding on the way down: we can afford many times `privacy k`
segments. And there is room for enumerating on the way back up: choose
segment count so large that extensive hidden role enumeration — whose
log-length is only linear in the privacy threshold times segment width —
still has tiny exponent.
-/

namespace Plan

def width (k : Knobs) (j n : ℕ) := k.segWidth n / stretch ^ j

structure Good (k : Knobs) : Prop where
  layers_pos : 0 < layers k
  segments : 100 * (privacy k + 1) ≤ k.segments
  high : k.mem * stretch ^ layers k < k.lo 14500
  run : (stretch : ℝ) * ((privacy k : ℝ) + 1) * k.lo 14500 <
    k.lo 37000 * k.segments
  path : layers k * k.lo 37000 < k.lo 36000

theorem eventually_good : ∀ᶠ k in hierarchy, Good k := by
  suffices he : ∀ᶠ k in hierarchy,
      0 < layers k ∧ 100 * (privacy k + 1) ≤ k.segments ∧
      k.mem * stretch ^ layers k < k.lo 14500 ∧
      (stretch : ℝ) * ((privacy k : ℝ) + 1) * k.lo 14500 <
        k.lo 37000 * k.segments ∧
      layers k * k.lo 37000 < k.lo 36000 by
    filter_upwards [he] with k ⟨ha, hb, hc, hd, he⟩
    exact ⟨ha, hb, hc, hd, he⟩
  unfold stretch layers privacy Knobs.segments
  push_cast
  knobs

variable (k : Knobs)

def target := k.lo 14500 / k.segments

theorem segments_pos : (0 : ℝ) < k.segments := by positivity

theorem target_pos : 0 < target k :=
  div_pos (k.lo_pos _) (segments_pos k)

theorem scale (n : ℕ) : k.segWidth n = ⌈target k * n⌉₊ := by
  unfold Knobs.segWidth target
  rw [div_mul_eq_mul_div]

theorem width_zero (n) : width k 0 n = k.segWidth n := by
  rw [width, pow_zero, Nat.div_one]

theorem room (j n) : stretch * width k (j + 1) n ≤ width k j n := by
  rw [width, pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le ..

variable {ι : Type} {l : Filter ι} {n : ι → ℕ}

theorem width_rate (j) : RateBound l n (target k) (fun i => width k j (n i)) :=
  (RateBound.ceil_mul (target_pos k).le).mono (Eventually.of_forall fun i => by
    rw [← scale]
    exact Nat.div_le_self ..)

theorem width_dominates (hn : Tendsto n l atTop) {j : ℕ} {r : ℝ}
    {f} (hf : RateBound l n r f) (hr : (stretch : ℝ) ^ j * r < target k) :
    ∀ᶠ i in l, f i ≤ width k j (n i) := by
  rw [← Nat.cast_pow] at hr
  refine ((hf.nsmul _).eventually_lt_mul hn hr).mono fun i hi => ?_
  have hp : 0 < stretch ^ j := Nat.pow_pos (by decide)
  rw [width, Nat.le_div_iff_mul_le hp, mul_comm, scale]
  exact Nat.cast_le.mp (hi.le.trans (Nat.le_ceil _))

theorem width_polylog (j) (hn : Tendsto n l atTop) {f} (hf : Polylog l n f) :
    ∀ᶠ i in l, f i ≤ width k j (n i) :=
  width_dominates k hn hf.rate (by rw [mul_zero]; exact target_pos k)

theorem width_wide (j) (hn : Tendsto n l atTop) :
    Tendsto (fun i => width k j (n i)) l atTop :=
  tendsto_atTop.mpr fun _ => width_polylog k j hn (IsPoly.const _)

theorem runs_width (j) (C : Ctx ι) : Runs .nc C (fun i => width k j (C.n i)) :=
  (k.runs_segWidth .n).div (.const _)

theorem poly_width (j) (C : Ctx ι) : C.Poly (fun i => width k j (C.n i)) :=
  (k.poly_segWidth .self).mono (Eventually.of_forall fun _ => Nat.div_le_self ..)

variable {k} (good : Good k)
include good

theorem top (hn : Tendsto n l atTop) :
    ∀ᶠ i in l, ⌈k.mem * n i⌉₊ ≤ k.segments * width k (layers k) (n i) := by
  have hp := segments_pos k
  have h : (stretch : ℝ) ^ layers k * (k.mem / k.segments) < target k := by
    rw [← mul_div_assoc, target, div_lt_div_iff_of_pos_right hp, mul_comm]
    exact good.high
  refine (width_dominates k hn (RateBound.ceil_mul (by positivity)) h).mono fun i hi => ?_
  rw [div_mul_eq_mul_div, Nat.ceil_le, div_le_iff₀' hp] at hi
  rwa [Nat.ceil_le, Nat.cast_mul]

theorem enum_rate {A : Type} {d j : ℕ} {E : ι → Emulation d A}
    (hp : Polylog l n (fun i => (E i).period.size))
    (hq : ∀ᶠ i in l,
      (E i).rotor.q.size ≤ stretch * (privacy k + 1) * width k j (n i)) :
    RateBound l n (k.lo 37000) (fun i => (E i).len.size) := by
  have hr := ((width_rate k j).nsmul _).mono hq
  refine (hr.size_mul hp.rate).of_le ?_
  rw [add_zero, target, ← mul_div_assoc, div_le_iff₀ (segments_pos k)]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact good.run.le

theorem short (hn : Tendsto n l atTop) {j : ℕ} (hj : j ≤ layers k) {len : ι → ℕ}
    (hr : RateBound l n (j * k.lo 37000) (fun i => (len i).size)) :
    ∀ᶠ i in l, Short k (n i) (len i) :=
  (hr.eventually_lt_mul hn (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (k.lo_pos _).le) good.path)).mono
      fun _ h => h.le

theorem short_one (hn : Tendsto n l atTop) {len : ι → ℕ}
    (hr : RateBound l n (k.lo 37000) (fun i => (len i).size)) :
    ∀ᶠ i in l, Short k (n i) (len i) :=
  short good hn (j := 1) good.layers_pos (by rwa [Nat.cast_one, one_mul])

end Plan

variable {A ι κ : Type} {K d : ℕ} {C : Ctx ι} {D : Ctx κ} {p : κ → ι}

/-! ## NC indexing of traversals

All path data can be computed at arbitrary times in NC; in
particular we needn't simulate a long traversal just to find the
pins or the snapshots there.
-/

theorem poly_add {l : Filter ι} {n x y : ι → ℕ}
    (hx : IsPoly l n (fun i => (x i).size)) (hy : IsPoly l n (fun i => (y i).size)) :
    IsPoly l n (fun i => (x i + y i).size) :=
  ((hx.max hy).add (.const 1)).mono (Eventually.of_forall fun _ => size_add ..)

namespace Emulation.Easy
variable [Finite A] {E : ι → Emulation d A} (h : Emulation.Easy C E) {a i : ι → ℕ}
include h

theorem lift (e : Ext C D p) : Emulation.Easy D (fun r => E (p r)) where
  q := h.q.lift e
  hop := h.hop.lift e
  stage k :=
    { prog := (h.stage k).prog.lift e
      hit := (h.stage k).hit.lift e
      snap := fun e' => (h.stage k).snap (e.trans e') }

theorem program : Program.Easy C (fun r => (E r).program) where
  index := by
    have hs k := (h.stage k).prog.index
    exact (((hs _).append (hs _)).append (hs _)).append (hs _)
  short := by
    change Polylog _ _ (fun r => (E r).period.size)
    simp only [period_eq]
    have hs k := (h.stage k).prog.short
    exact poly_add (poly_add (poly_add (hs _) (hs _)) (hs _)) (hs _)

theorem period : Runs .nc C (fun r => (E r).period) := h.program.len

theorem len : Runs .nc C (fun r => (E r).len) := h.q.mul h.period

theorem off (k : Leg) : Runs .nc C (fun r => (E r).off k) := by
  have hs k : Runs .nc C (fun r => ((E r).stage k).len) := (h.stage k).prog.len
  cases k <;> simp only [Emulation.off] <;> nc

theorem locate {X : Type} [Encode X] {t} (ht : Runs .nc C t) {f : ι → ℕ → Leg → ℕ → X}
    (hf : ∀ a k i, Runs .nc C a → Runs .nc C i → Runs .nc C (fun r => f r (a r) k (i r))) :
    Runs .nc C (fun r => (E r).locate (t r) (f r)) := by
  let z r := t r % (E r).period
  have hz : Runs .nc C z := ht.mod h.period
  have hk : Runs .nc C (fun r => (E r).leg (z r)) := by unfold leg; nc [h.off]
  exact hk.finite_bind (g := fun r k => f r (t r / (E r).period) k (z r - (E r).off k))
    (fun k => hf _ _ _ (ht.div h.period) (hz.sub (h.off k)))

theorem role (k : Leg) (ha : Runs .nc C a) :
    Runs .nc C (fun r => (E r).rotor.role (a r) k) := by
  cases k <;> simp only [Rotor.role, Rotor.both, Rotor.up, Rotor.down, Rotor.jump] <;>
    nc [h.q, h.hop]

theorem up (ha : Runs .nc C a) :
    Runs .nc C (fun r => (E r).rotor.crossesUp (a r)) := by
  unfold Rotor.crossesUp
  apply Runs.decide
  exact h.q.le (ha.add (h.hop.add (.const 1)))

theorem finalTurn (ha : Runs .nc C a) :
    Runs .nc C (fun r => (E r).rotor.finalTurn (a r)) := by
  unfold Rotor.finalTurn
  nc [h.q]

theorem crossing (k : Leg) (ha : Runs .nc C a) :
    Runs .nc C (fun r => (E r).crossing (a r) k) := by
  have hr := h.role k ha
  cases k with
  | plus => exact h.up hr
  | minus =>
    simp only [Emulation.crossing, Leg.cross, Rotor.crossesDown]
    nc [h.hop]
  | toMinus | toPlus => exact Runs.const false

theorem src (k : Leg) (ha : Runs .nc C a) :
    Runs .nc C (fun r => (E r).rotor.src (a r) k) := by
  cases k with
  | plus => exact Runs.const false
  | toMinus | minus => exact h.up ha
  | toPlus => exact h.finalTurn ha

theorem dst (k : Leg) (ha : Runs .nc C a) :
    Runs .nc C (fun r => (E r).rotor.dst (a r) k) := by
  cases k with
  | plus | toMinus => exact h.up ha
  | minus | toPlus => exact h.finalTurn ha

theorem side (k : Leg) (ha : Runs .nc C a) (hi : Runs .nc C i) :
    Runs .nc C (fun r => (E r).side (a r) k (i r)) := by
  unfold Emulation.side
  nc [(h.stage k).hit, h.src k ha, h.dst k ha]

theorem first : Runs .nc C (fun r => (E r).first) := by
  unfold Emulation.first bar Rotor.jump time pc
  nc [h.q, h.hop, h.period, (h.stage .plus).hit, h.off]

theorem last : Runs .nc C (fun r => (E r).last) := by
  unfold Emulation.last bar time pc
  nc [h.q, h.period, (h.stage .plus).hit, h.off]

variable [Encode A] {M : ι → Mealy K A} (hm : Mealy.Easy C M)
include hm

theorem state (k : Leg) (ha : Runs .nc C a) (hi : Runs .nc C i)
    {b x} (hb : Runs .nc C b) (hx : Runs .nc C x) :
    Runs .nc C (fun r => (E r).state (M r) (a r) k (i r) (b r) (x r)) := by
  unfold Emulation.state pc
  refine Runs.pair (((h.off k).add hi).mod h.period)
    ((h.stage k).snap (.refl _) ?_ (h.role k ha) hi)
  nc [hm.step.eval hx]

theorem bridge : Bridge.Easy C (fun r => (E r).bridge (M r)) where
  len := h.len
  snap := by
    intro _ _ _ e z hz
    have h' := h.lift e
    have hm' := hm.lift e
    dsimp only [Emulation.bridge]
    apply Runs.ite (hz.fst.eq h'.len) (h'.state hm' _ (.const _) (.const _) (.const _) hz.snd)
    apply h'.locate hz.fst
    exact fun a k i ha hi => h'.state hm' k ha hi (h'.src k ha) hz.snd
  flip := by
    intro _ _ _ e t ht
    have h' := h.lift e
    dsimp only [Emulation.bridge]
    apply Runs.ite (ht.eq h'.len) (.const _)
    apply h'.locate ht
    exact fun a k i ha hi => h'.side k ha hi
  across := by
    intro _ _ _ e t ht
    have h' := h.lift e
    dsimp only [Emulation.bridge]
    apply h'.locate ht
    intro a k i ha hi
    nc [h'.src k ha, h'.crossing k ha]
  charge := by
    intro _ _ _ e z hz
    have h' := h.lift e
    dsimp only [Emulation.bridge]
    apply h'.locate hz.fst
    intro a k i ha hi
    have hd := (h'.crossing k ha).finite (fun b => k.down b)
    exact h'.state (hm.lift e) k ha hi hd hz.snd

theorem expand {J} (hj : Journal.Easy C J) :
    Journal.Easy C (fun r => (E r).expand (M r) (J r)) where
  len := hj.len.mul h.len
  first := (hj.first.mul h.len).add h.first
  last := (hj.last.mul h.len).add h.last
  snap := by
    intro _ _ _ e t ht
    have hl := h.len.lift e
    exact (h.bridge hm).snap e ((ht.mod hl).pair (hj.snap e (ht.div hl)))

end Emulation.Easy

/-! ## Change of context -/

section
variable [Encode A] {k : Knobs} {L : Symbols A} {j : ℕ}
  {M B : ι → Mealy k.segments A} {f : ι → Front}

theorem NodeOK.lift (h : NodeOK C k j M f) (e : Ext C D p) :
    NodeOK D k j (M ∘ p) (f ∘ p) where
  le := h.le
  easy := h.easy.lift e
  ok := e.tendsto.eventually h.ok
  pos := e.tendsto.eventually h.pos
  short := (e.tendsto.eventually h.short).mono fun r hr => e.n r ▸ hr

theorem Tower.lift (t : Tower C k L B j M f) (e : Ext C D p) :
    Nonempty (Tower D k L (B ∘ p) j (M ∘ p) (f ∘ p)) := by
  induction t with
  | nil h => exact ⟨.nil (h.lift e)⟩
  | step _ b hb hok hs hn ih =>
    obtain ⟨t⟩ := ih
    refine ⟨.step t (b ∘ p) (hb.lift e) (e.tendsto.eventually hok) ?_ (hn.lift e)⟩
    exact (e.tendsto.eventually hs).mono fun r hr => e.n r ▸ hr

theorem HasTower.lift {R c} (h : HasTower C k L R c) (e : Ext C D p) :
    HasTower D k L (R ∘ p) (c ∘ p) := by
  obtain ⟨m, f, ⟨t⟩, ht⟩ := h
  refine ⟨m ∘ p, f ∘ p, ?_, (e.tendsto.eventually ht).mono fun r hr => e.n r ▸ hr⟩
  rw [← funext e.n]
  exact t.lift e

end

/-! ## Down and up the layers

Top-down, the machine at each new layer emulates the previous one.
Layer number j means we have j emulations still to build;
layer 0 is to be the bottom, hence must be an actual pulse program.
Also carry the hatch journal along (expanding with each emulation).

The solution starting at any layer consists of a bottom output together
with a whole tower to that layer. In particular we know the "front":
length of emulation in bottom ticks, and how states at this layer are
encoded at bottom. Require agreement between these data and the
journal at both ends. -/

namespace Plan
variable [Finite A] [Encode A]

section
variable (C) (k : Knobs) (L : Symbols A) (j : ℕ)
  (M : ι → Mealy k.segments A) (J : ι → Journal)

structure Start : Prop where
  le : j ≤ layers k
  widthEq : ∀ i, (M i).width = width k j (C.n i)
  easy : Mealy.Easy C M
  ok : ∀ᶠ i in C.l, (M i).OK (deps A k j)
  journal : Journal.Easy C J
  journal_ok : ∀ᶠ i in C.l, (J i).OK (M i) L.blank L.hatch
  impl : j = 0 → ∃ P : ι → Program (arity A) A,
    Program.Easy C P ∧
    M = (fun i => (P i).toMealy k.segments (width k j (C.n i)) L.blank) ∧
    ∀ᶠ i in C.l, (P i).OK (k.segments * width k j (C.n i))

structure Solution (c : ι → Controller A) (f : ι → Front) : Prop where
  easy : Controller.Easy C c
  prog : ∀ᶠ i in C.l, (c i).prog.OK (k.segments * k.segWidth (C.n i))
  journal : ∀ᶠ i in C.l,
    (c i).journal.OK ((c i).machine k (C.n i) L.blank) L.blank L.hatch
  pos : ∀ᶠ i in C.l, 0 < (f i).len
  rate : RateBound C.l C.n (j * k.lo 37000) (fun i => (f i).len.size)
  tower : Nonempty (Tower C k L (fun i => (c i).machine k (C.n i) L.blank) j M f)
  ends : ∀ᶠ i in C.l,
    (J i).len * (f i).len = (c i).journal.len ∧
    (f i).encode ((J i).snap 0) = (c i).journal.snap 0 ∧
    (f i).encode ((J i).snap (J i).len) = (c i).journal.snap (c i).journal.len

def Solvable : Prop :=
  ∀ M J, Start C k L j M J → ∃ c f, Solution C k L j M J c f
end

variable (emu : EmulationTheorem) {k : Knobs} {L : Symbols A}
  (good : Good k) (hL : L.OK) (hn : Tendsto C.n C.l atTop)
  {j : ℕ} {M : ι → Mealy k.segments A} {J : ι → Journal}
include good hn

theorem base : Solvable C k L 0 := by
  intro M J s
  obtain ⟨P, hP, e, ok⟩ := s.impl rfl
  simp only [width_zero] at e ok
  subst M
  have pos : ∀ᶠ i in C.l, 0 < Front.id.len := Eventually.of_forall fun _ => Nat.one_pos
  have rate : RateBound C.l C.n ((0 : ℕ) * k.lo 37000) (fun _ => Front.id.len.size) := by
    rw [Nat.cast_zero, zero_mul]
    exact RateBound.const _
  refine ⟨fun i => ⟨P i, J i⟩, fun _ => .id,
    ⟨hP, s.journal⟩, ok, s.journal_ok, pos, rate, ?_, ?_⟩
  · exact ⟨.nil ⟨s.le, s.easy, s.ok, pos, short good hn s.le rate⟩⟩
  · exact Eventually.of_forall fun _ => ⟨mul_one _, rfl, rfl⟩

theorem inputs (s : Start C k L (j + 1) M J) :
    EmulationInput C (arity A) (privacy k) (deps A k (j + 1)) M
      (fun i => width k j (C.n i)) where
  tends := hn
  arity_le := le_rfl
  segments := good.segments
  easy := s.easy
  wide := (width_wide k (j + 1) hn).congr fun i => (s.widthEq i).symm
  ok := s.ok
  fits := by
    filter_upwards [width_polylog k (j + 1) hn s.easy.short] with i hi
    rw [s.widthEq]
    exact hi
  room := Eventually.of_forall fun i => by
    rw [s.widthEq]
    exact room ..
  width := runs_width ..
  small := poly_width ..

include emu hL

theorem step (ih : Solvable C k L j) : Solvable C k L (j + 1) := by
  intro M J s
  obtain ⟨E, easy, ok⟩ := emu (inputs good hn s) L.blank L.rev
  let m i := width k j (C.n i)
  have sound : ∀ᶠ i in C.l, (E i).Sound (M i) (m i) L (privacy k) (deps A k (j + 1)) :=
    (s.ok.and ok).mono fun _ h => ⟨h.1, h.2.1⟩
  have prog : ∀ᶠ i in C.l, (E i).program.OK (k.segments * m i) :=
    sound.mono fun _ h => h.program_ok

  -- One layer down
  let P i := (E i).parent L k.segments (m i)
  let J' i := (E i).expand (M i) (J i)
  have s' : Start C k L j P J' := {
    le := le_of_lt s.le
    widthEq := fun _ => rfl
    easy := easy.program.toMealy _ (runs_width ..) (poly_width ..) prog
    ok := by
      rw [deps, ite_eq_left (show j < layers k from s.le)]
      exact prog.mono fun _ h => h.toMealy _
    journal := easy.expand s.easy s.journal
    journal_ok := (sound.and s.journal_ok).mono fun _ h => h.1.expand_ok hL h.2
    impl := fun _ => ⟨_, easy.program, rfl, prog⟩ }
  obtain ⟨c, f, w⟩ := ih P J' s'

  -- Extend solution with this bridge
  let b i := (E i).bridge (M i)
  have rate : RateBound C.l C.n (k.lo 37000) (fun i => (b i).len.size) :=
    enum_rate good (j := j + 1) easy.program.short (ok.mono fun i h => by
      rw [← s.widthEq]
      exact h.2)
  let g i := (f i).via (b i)
  have pos : ∀ᶠ i in C.l, 0 < (g i).len :=
    (sound.and w.pos).mono fun _ h => Nat.mul_pos h.1.len_pos h.2
  have total : RateBound C.l C.n ((j + 1 : ℕ) * k.lo 37000) (fun i => (g i).len.size) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact rate.size_mul w.rate
  refine ⟨c, g, w.easy, w.prog, w.journal, pos, total, ?_, ?_⟩
  · obtain ⟨t⟩ := w.tower
    exact ⟨.step t b (easy.bridge s.easy) (sound.mono fun _ h => h.bridge_ok)
      (short_one good hn rate) ⟨s.le, s.easy, s.ok, pos, short good hn s.le total⟩⟩
  · filter_upwards [sound, w.ends] with i h ⟨len, left, right⟩
    unfold J' at left right
    rw [h.expand_start] at left
    rw [h.expand_end] at right
    exact ⟨(mul_assoc ..).symm.trans len, left, right⟩

theorem solve (j : ℕ) : Solvable C k L j := by
  induction j with
  | zero => exact base good hn
  | succ _ ih => exact step emu good hL hn ih

end Plan

/-! ## Full tower -/

namespace Recurrent

/-- The reset journal is just one step. -/
def journal (R : Recurrent A) : Journal :=
  ⟨1, (fun t => (0, if t = 0 then 0 else R.fwd 0)), 0, 0⟩

theorem Easy.journal [Encode A] {R : ι → Recurrent A} (h : Recurrent.Easy C R) :
    Journal.Easy C (fun i => (R i).journal) where
  len := Runs.const 1
  first := Runs.const 0
  last := Runs.const 0
  snap := by
    dsimp only [Recurrent.journal]
    nc [h.fwd]

theorem OK.journal {R : Recurrent A} {m} (h : R.OK (K * m)) {hatch} (e : R.emit 0 = hatch)
    (blank : A) : R.journal.OK (R.toMealy K m) blank hatch where
  valid t _ := by
    refine ⟨Nat.one_pos, ?_⟩
    dsimp only [Recurrent.journal]
    split
    · exact Nat.zero_le _
    · exact h.size_fwd (Nat.zero_le _)
  next t ht := by rw [Nat.lt_one_iff.mp ht]; rfl
  first_le := Nat.le_refl 0
  last_lt := Nat.one_pos
  at_first := e
  at_last := e
  before _ ht := (Nat.not_lt_zero _ ht).elim
  after _ h₁ h₂ := (Nat.not_lt_of_ge h₁ h₂).elim

end Recurrent

open Plan in
public theorem towerTheorem (emu : EmulationTheorem) : TowerTheorem := by
  intro A _ _ L hL
  filter_upwards [eventually_good] with k good ι C R hR
  let m i := width k (layers k) (C.n i)
  let M i := (R i).toMealy k.segments (m i)
  let J i := (R i).journal
  have cap := top good hR.tends
  have ok : ∀ᶠ i in C.l, (R i).OK (k.segments * m i) :=
    (hR.ok.and cap).mono fun _ h => h.1 _ h.2
  have s : Start C k L (layers k) M J := {
    le := le_rfl
    widthEq := fun _ => rfl
    easy := hR.easy.toMealy _ (runs_width ..) (poly_width ..)
    ok := by
      rw [deps, ite_eq_right (lt_irrefl _)]
      exact ok.mono fun _ h => h.toMealy
    journal := hR.easy.journal
    journal_ok := (ok.and hR.reset).mono fun _ h => h.1.journal h.2 _
    impl := fun h => (good.layers_pos.ne' h).elim }
  obtain ⟨c, f, w⟩ := solve emu good hL hR.tends _ M J s
  have ht : HasTower C k L R c := by
    refine ⟨m, f, w.tower, ?_⟩
    filter_upwards [cap, w.ends] with i hi he
    exact ⟨hi, (one_mul _).symm.trans he.1, he.2⟩
  refine ⟨c, ⟨w.easy, ?_⟩, fun e => ht.lift e⟩
  filter_upwards [w.prog, w.journal, w.ends, short good hR.tends le_rfl w.rate] with i hp hj he hs
  refine ⟨hp, hj, ?_⟩
  rw [← he.1, show (J i).len = 1 from rfl, one_mul]
  exact hs

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
