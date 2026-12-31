module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.World
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The health invariant

Linear algebra of the unconditional estimates (`Healthy`) in the
focused recurrence. We need this invariant for:

* manipulation of the coefficient equations (e.g. via plots) —
  so they're well-defined and a low equation depends only on low
  coefficients (under the working hypotheses);
* eventual saturation and evaluation to high orders.

The invariant is used even on *provisional* states between
solving ticks; we show closure properties of its pieces for
finite linear combinations (sometimes affine), with subpower
scalars.

* `Disk` calculus, used up through `Leaf.Safe.disk` (each tick)
  and `Pool.disk` (world, except zeroth tick normalizations)
* Apply: `Healthy.sum`, `Healthy.modify`, `Healthy.change`
* Consequences of `Healthy`, `Atlas` — properties of scroll
  and coils.

Elaboration note: `(… :)` (or `elab_without_expected_type`)
to block the expected type from
propagating in — particularly useful in applying the facts on
the pieces (defeqs like projecting a sum).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

open scoped Accelerate FastAdditive
set_option autoImplicit false

public section
noncomputable section

open scoped EvRW
open Veil ER
open Corner hiding Pt
open Set Filter Topology

/-! ### Simultaneous assertions through a standard tick -/

section
variable {z : Tick}

lemma ev_ticks_le {p : ℋ (Tick → Prop)} (h : ∀ t ≤ z, Ev (p t)) :
    Ev (∀ t ≤ z, p t) :=
  (eventually_all_finite (finite_Iic z)).mpr h

lemma ev_ticks_lt {p : ℋ (Tick → Prop)} (h : ∀ t < z, Ev (p t)) :
    Ev (∀ t < z, p t) :=
  (eventually_all_finite (finite_Iio z)).mpr h

variable {p : ℋ (Tone → Prop)}

lemma ev_tones_le (h : ∀ t : Tone, t.tick ≤ z → Ev (p t)) :
    Ev (∀ t : Tone, t.tick ≤ z → p t) := by
  simp only [← Tick.mem_through] at h ⊢
  exact (z.through.eventually_all).mpr h

lemma ev_tones_lt (h : ∀ t : Tone, t.tick < z → Ev (p t)) :
    Ev (∀ t : Tone, t.tick < z → p t) := by
  simp only [← Tick.mem_before] at h ⊢
  exact (z.before.eventually_all).mpr h

lemma ev_tones (h : ∀ t : Tone, t.tick = z → Ev (p t)) :
    Ev (∀ t : Tone, t.tick = z → p t) := by
  simp only [← Tick.mem_tones] at h ⊢
  exact (z.tones.eventually_all).mpr h

end

/-! ### Eventual congruence -/

derive_ev Tail.PureTail, Tail.CoveSplit, Tail.WSmooth
derive_ev Chord.Tame, Chord.Apt, Chord.Suitable, Ink.Apt, Ink.Suitable
derive_ev Scroll.Bounds, Job.Venue.RigPhase, Job.Venue.IncPhase
derive_ev ClearPhase, SuitablePhase, Aim, FineAmp, Notes.Suitable
derive_ev Leaf.Safe, World.Healthy

/-! ### Predicates closed under bounded linear combinations -/

variable {G : Gauge} {K : Scale}

section disk

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Closed under bounded finite linear combinations. -/
structure Disk (G : Gauge) (P : (ℋ E) → Prop) : Prop where
  zero : P 0
  step {x y : ℋ E} {a : ℋ ℝ} : P x → P y → G.Dom a 1 → P (x + a • y)

variable {P : (ℋ E) → Prop} {x y : ℋ E}

theorem Disk.add (h : Disk G P) (hx : P x) (hy : P y) : P (x + y) := by
  simpa only [one_smul] using h.step hx hy Gauge.Dom.refl

theorem Disk.sub (h : Disk G P) (hx : P x) (hy : P y) : P (x - y) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.step hx hy Gauge.Dom.refl.neg

theorem Disk.smul (h : Disk G P) (hx : P x) {a : ℋ ℝ} (ha : G.Dom a 1) : P (a • x) := by
  simpa only [zero_add] using h.step h.zero hx ha

theorem Disk.sum (h : Disk G P) {ι : Type*} (s : Finset ι) {f : ℋ (ι → E)}
    (hf : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, f i) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ P (fun _ _ => h.add) h.zero hf

theorem Both.disk {Q : Gauge → Set ℝ → (ℋ E) → Prop}
    (h : ∀ {G I}, Disk G (Q G I)) :
    Disk K.g (Both K Q) where
  zero := ⟨h.zero, Ev.all (fun _ => h.zero)⟩
  step {x y a} hx hy ha := by
    refine ⟨h.step hx.now hy.now ha, ?_⟩
    evt [hx.classic, hy.classic] with hx hy
    exact fun l => h.step (hx l) (hy l) (Gauge.Dom.const a)

end disk

section sym

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem symDisk [Axes E ι] {x : ℋ E} {k : ℕ∞} {c : ℋ (ι → ℝ)} {b : ℋ ℝ} :
    Disk G (fun f : ℋ (E → F) => G.Sym k f x c b) where
  zero := Gauge.Sym.zero
  step hf hg ha := by
    apply hf.add
    simpa only [one_mul] using! (Gauge.Sym.const ha).smul hg

theorem smoothDisk {D : ℋ (Set E)} :
    Disk G (fun f : ℋ (E → F) => Ev (COn ⊤ f D)) where
  zero := Ev.all fun _ _ => contDiffAt_const
  step hf hg _ := by
    evt [hf, hg]
    exact fun x hx => (hf x hx).add (contDiffAt_const.smul (hg x hx))

end sym

variable {c : Source.Config} {j : Job c} {v : j.Venue}
variable {b : ℝ} {pin : Bool} {z : ℋ Tick} {I : Set ℝ}

/-! ### Leaf estimates -/

theorem Chord.Tame.disk : Disk G (Tame j G I) where
  zero := by
    refine ⟨?_, fun _ => Gauge.Sym.zero, fun _ _ => Gauge.Sym.zero, Tail.WSmooth.zero⟩
    apply Ev.all
    intro
    change tsupport (0 : Source.Profile) ⊆ _
    rw [tsupport_zero]
    exact empty_subset _
  step {x y a} hx hy ha := by
    refine ⟨?_, fun z => (symDisk.step (hx.profile z) (hy.profile z) ha :),
      fun t ht => (symDisk.step (hx.slots t ht) (hy.slots t ht) ha :),
      (hx.metric.add (hy.metric.smul ha) :)⟩
    evt [hx.support, hy.support] with hx hy
    have hu := union_subset hx ((tsupport_smul_subset_right (fun _ => a) _).trans hy)
    exact ((tsupport_add _ _).trans hu :)

theorem Chord.Apt.disk : Disk K.g (Apt j K) where
  zero := ⟨(Both.disk Tame.disk).zero, Ev.all fun _ _ => contDiffAt_const,
    Ev.all fun _ _ => contDiffAt_const, Ev.all fun _ _ => contDiffAt_const⟩
  step hx hy ha :=
    ⟨(Both.disk Tame.disk).step hx.tame hy.tame ha,
      (smoothDisk.step hx.smooth hy.smooth ha :),
      (smoothDisk.step hx.profile hy.profile ha :),
      (smoothDisk.step hx.slots hy.slots ha :)⟩

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

@[elab_without_expected_type]
private theorem combo_zero (a : ℝ) {x y : E} (hx : x = 0) (hy : y = 0) :
    x + a • y = 0 := by
  rw [hx, hy, smul_zero, add_zero]

@[elab_without_expected_type]
private theorem combo_eq (a : ℝ) {x y u v : E} (hx : x = u) (hy : y = v) :
    x + a • y = u + a • v :=
  congrArg₂ (fun x y => x + a • y) hx hy

private theorem zero_if {p : ℋ Prop} {x y : ℋ E} (hx : Ev (p → x = 0))
    (hy : Ev (p → y = 0)) (a : ℋ ℝ) :
    Ev (p → x + a • y = 0) := by
  evt [hx, hy]
  exact fun hp => combo_zero a (hx hp) (hy hp)

theorem Rhythm.step {late : Bool} {x y : Pt → E}
    (hx : Rhythm j late x) (hy : Rhythm j late y) (a : ℝ) :
    Rhythm j late (x + a • y) := by
  cases late
  · exact fun p => combo_eq a (hx p) (hy p)
  · exact fun p hp => combo_zero a (hx p hp) (hy p hp)

theorem Scroll.Repeat.step {late : Bool} {x y : Pt → E}
    (hx : Repeat v late x) (hy : Repeat v late y) (a : ℝ) :
    Repeat v late (x + a • y) := by
  cases late
  · exact fun p pe n => combo_eq a (hx p pe n) (hy p pe n)
  · exact fun p pe hp => combo_zero a (hx p pe hp) (hy p pe hp)

omit [Module ℝ E] in
theorem Scroll.Repeat.zero {late : Bool} : Repeat v late (0 : Pt → E) := by
  cases late <;> intro p hp h <;> rfl

end

theorem Chord.Beat.step {late : Bool} {x y : Chord c}
    (hx : Beat j late x) (hy : Beat j late y) (a : ℝ) :
    Beat j late (x + a • y) := by
  cases late
  · change x.Periodic j at hx
    change y.Periodic j at hy
    exact ⟨fun p => combo_eq a (hx.metric p) (hy.metric p),
      fun t => combo_eq a (hx.slots t) (hy.slots t)⟩
  · change x.Late at hx
    change y.Late at hy
    exact ⟨fun p hp => combo_zero a (hx.metric p hp) (hy.metric p hp),
      fun t ht => combo_zero a (hx.slots t ht) (hy.slots t ht),
      combo_zero a hx.profile hy.profile⟩

theorem Chord.Suitable.disk : Disk K.g (Suitable j K pin z) where
  zero := {
    toApt := Apt.disk.zero
    odd := Ev.all fun _ => rfl
    carve _ := Ev.all fun _ => rfl
    beat := Ev.all (by
      intro
      cases pin && z.δ
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩)
  }
  step {x y a} hx hy ha := {
    toApt := Apt.disk.step hx.toApt hy.toApt ha
    odd := zero_if hx.odd hy.odd a
    carve h := (zero_if (hx.carve h) (hy.carve h) a :)
    beat := by
      evt [hx.beat, hy.beat] with hx hy
      exact hx.step hy a
  }

theorem Ink.Apt.disk : Disk K.g (Apt j K) where
  zero := ⟨Ev.all fun _ _ => contDiffAt_const, fun _ _ => Gauge.Sym.zero⟩
  step hx hy ha := ⟨smoothDisk.step hx.smooth hy.smooth ha,
    fun p hp => symDisk.step (hx.bound p hp) (hy.bound p hp) ha⟩

theorem Ink.Suitable.disk : Disk K.g (Suitable j K pin z) where
  zero := ⟨Apt.disk.zero, Ev.all fun _ => rfl, Ev.all (by
    intro
    cases pin && z.δ
    · exact fun _ => rfl
    · exact fun _ _ => rfl)⟩
  step {x y a} hx hy ha :=
    ⟨Apt.disk.step hx.toApt hy.toApt ha, zero_if hx.odd hy.odd a, by
      evt [hx.beat, hy.beat] with hx hy
      exact hx.step hy a⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Scroll.Bounds.disk {d : Pt → ℝ} : Disk G (Bounds (E := E) v d G I) where
  zero _ _ := Gauge.Sym.zero
  step hx hy ha p hp := symDisk.step (hx p hp) (hy p hp) ha

theorem pd_step {x y : Pt → E} {p : Pt}
    (hx : CAt 1 x p) (hy : CAt 1 y p) (a : ℝ) (l : Fin 4) :
    pd l (x + a • y) =ᶠ[𝓝 p] pd l x + a • pd l y := by
  filter_upwards [hx.eventually (by decide), hy.eventually (by decide)] with q hq kq
  have hx' := hq.differentiableAt (by simp)
  have hy' := kq.differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (fun _ => a) q := differentiableAt_const _
  change pd l (fun p => x p + a • y p) q = _
  rw [pd_add (g := fun p => a • y p) l hx' (ha.smul hy'),
    pd_smul l ha hy', pd_const, zero_smul, zero_add]
  rfl

end

namespace Job.Venue

theorem RigPhase.disk {i : j.Id} {n : ℋ ℤ} {a : ℝ} :
    Disk G (RigPhase v G I i n a) where
  zero := by
    refine ⟨fun _ _ => Gauge.Sym.zero, fun p _ => Gauge.Sym.zero.congr ?_⟩
    exact Ev.all (Eventually.of_forall fun _ => pd_const _ _)
  step {x y c} hx hy hc := by
    refine ⟨fun p hp => (symDisk.step (hx.all p hp) (hy.all p hp) hc :), ?_⟩
    intro p hp
    apply (symDisk.step (hx.time p hp) (hy.time p hp) hc).congr
    have h := (hx.all p hp).uc.ev_one le_top
    have h' := (hy.all p hp).uc.ev_one le_top
    evt [h, h']
    exact pd_step h h' c 0

theorem IncPhase.disk : Disk G (IncPhase v G I) where
  zero _ _ := RigPhase.disk.zero
  step hx hy ha i n := (RigPhase.disk.step (hx i n) (hy i n) ha :)

end Job.Venue

theorem ClearPhase.disk : Disk K.g (ClearPhase v K) where
  zero := ⟨Ev.all fun _ _ => contDiffAt_const,
    (Both.disk Scroll.Bounds.disk).zero, (Both.disk Job.Venue.IncPhase.disk).zero⟩
  step hx hy ha :=
    ⟨smoothDisk.step hx.smooth hy.smooth ha,
      (Both.disk Scroll.Bounds.disk).step hx.bounds hy.bounds ha,
      (Both.disk Job.Venue.IncPhase.disk).step hx.inc hy.inc ha⟩

theorem SuitablePhase.disk : Disk K.g (SuitablePhase v K pin z) where
  zero := ⟨ClearPhase.disk.zero, Ev.all fun _ => rfl, Ev.all Scroll.Repeat.zero⟩
  step {x y a} hx hy ha :=
    ⟨ClearPhase.disk.step hx.toClearPhase hy.toClearPhase ha, zero_if hx.odd hy.odd a, by
      evt [hx.beat, hy.beat] with hx hy
      exact hx.step hy a⟩

theorem Aim.disk {E : Type} [AddCommGroup E] [Module ℝ E] :
    Disk G (Aim (E := E) v b) where
  zero _ _ := Ev.all fun _ _ _ => EventuallyEq.refl _ _
  step {x y a} hx hy _ e he := by
    have hx' := hx e he
    have hy' := hy e he
    evt [hx', hy']
    intro p hp hn
    filter_upwards [hx' p hp hn, hy' p hp hn] with q hq kq
    exact combo_zero a hq kq

theorem FineAmp.disk : Disk K.g (FineAmp v K b) where
  zero := ⟨Ev.all fun _ _ => contDiffAt_const,
    (Both.disk Scroll.Bounds.disk).zero, (Aim.disk (G := K.g)).zero⟩
  step hx hy ha := ⟨smoothDisk.step hx.smooth hy.smooth ha,
    (Both.disk Scroll.Bounds.disk).step hx.bounds hy.bounds ha,
    Aim.disk.step hx.aim hy.aim ha⟩

theorem Notes.Suitable.disk : Disk K.g (Suitable v K pin b z) where
  zero := ⟨Ev.all rfl, Ev.all fun _ => (star_zero _).symm,
    Ev.all fun _ => Scroll.Repeat.zero, fun _ => FineAmp.disk.zero⟩
  step {x y a} hx hy ha := {
    mean := by
      evt [hx.mean, hy.mean] with hx hy
      exact combo_zero a hx hy
    real := by
      evt [hx.real, hy.real] with hx hy
      intro k
      simp only [Pi.add_apply, Pi.smul_apply, hx k, hy k, star_add, star_smul, star_trivial]
    beat := by
      evt [hx.beat, hy.beat] with hx hy
      exact fun k => (hx k).step (hy k) a
    fine k := (FineAmp.disk.step (hx.fine k) (hy.fine k) ha :)
  }

private theorem echo_step {late : Bool} {x y : j.Id → ℤ → Fork}
    (hx : Echoing j late x) (hy : Echoing j late y) (a : ℝ) :
    Echoing j late (x + a • y) := by
  cases late
  · exact fun i n => combo_eq a (hx i n) (hy i n)
  · exact fun i n hn => combo_zero a (hx i n hn) (hy i n hn)

/-- Closure under bounded finite linear combinations for the leaf
invariant at any tick (even nonstandard). -/
theorem Leaf.Safe.disk : Disk K.g (Safe v K pin b z) where
  zero := ⟨Chord.Suitable.disk.zero, Ink.Suitable.disk.zero,
    SuitablePhase.disk.zero, Notes.Suitable.disk.zero, Ev.all (by
      intro
      cases pin && z.δ
      · exact fun _ _ => rfl
      · exact fun _ _ _ => rfl)⟩
  step {x y a} hx hy ha :=
    ⟨(Chord.Suitable.disk.step hx.chord hy.chord ha :),
      (Ink.Suitable.disk.step hx.ink hy.ink ha :),
      (SuitablePhase.disk.step hx.phase hy.phase ha :),
      (Notes.Suitable.disk.step hx.notes hy.notes ha :), by
        evt [hx.echo, hy.echo] with hx hy
        exact (echo_step hx hy a :)⟩

/-! ### Affine class and update -/

namespace World
variable {w : ℋ (World j)}

/-- `Healthy` except zeroth tick normalizations. -/
structure Pool (v : j.Venue) (K : Scale) (pin : Bool) (b : ℝ) (w : ℋ (World j)) : Prop where
  safe (z : ℋ Tick) : Leaf.Safe v K pin b z (w z)
  finite : Ev ((Function.support w).Finite)
  depth (z : ℋ Tick) (_ : Ev (w z ≠ 0)) : K.Bd 0 (fun [Cur] => (z.n : ℝ))

theorem Healthy.pool (hw : Healthy v K pin b w) : Pool v K pin b w :=
  ⟨hw.safe, hw.finite, hw.depth⟩

theorem Pool.disk : Disk K.g (Pool v K pin b) where
  zero := ⟨fun _ => Leaf.Safe.disk.zero, Ev.all (by simp), fun _ h => by
    obtain ⟨_, h⟩ := h.exists
    exact (h rfl).elim⟩
  step {x y a} hx hy ha := {
    safe t := (Leaf.Safe.disk.step (hx.safe t) (hy.safe t) ha :)
    finite := by
      evt [hx.finite, hy.finite] with hx hy
      have hf := hx.union (hy.subset (Function.support_const_smul_subset a _))
      exact hf.subset (Function.support_add _ _)
    depth z hz := by
      by_cases h : Ev (x z = 0)
      · apply hy.depth z
        evt [h, hz]
        exact fun e => hz (combo_zero a h e)
      · exact hx.depth z (Ev.not_iff.mpr h)
  }

theorem affine_eval {E F ι : Type} [Fintype ι] [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] (f : E → F)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (a : ℝ) x, f (a • x) = a • f x)
    {p : ι → ℝ} {x : ι → E} {b : F} (hp : ∑ i, p i = 1)
    (hx : ∀ i, f (x i) = b) :
    f (∑ i, p i • x i) = b := by
  let L : E →ₗ[ℝ] F := { toFun := f, map_add' := hadd, map_smul' := hsmul }
  change ∀ i, L (x i) = b at hx
  change L _ = _
  simp only [map_sum, map_smul, hx, ← Finset.sum_smul, hp, one_smul]

/-- Affine closure; index type fixed. -/
theorem Healthy.sum
    {ι : Type} [Fintype ι] (p : ℋ (ι → ℝ)) (d : ℋ (ι → World j))
    (hp : Ev (∑ i, p i = 1)) (hb : ∀ i : ι, K.Bd 0 (p i))
    (hd : ∀ i : ι, Healthy v K pin b (d i))
    (he : Ev (∑ i, p i • d i = w)) :
    Healthy v K pin b w := by
  evrw [← he]
  have hw : Pool v K pin b (∑ i, p i • d i) :=
    Pool.disk.sum Finset.univ fun i _ => Pool.disk.smul (hd i).pool (Scale.Bd.zero_iff.mp (hb i))
  refine ⟨hw.safe, hw.finite, hw.depth, ?_, ?_, ?_⟩
  · have hc := eventually_all.mpr fun i => (hd i).chord
    evt [hp, hc]
    exact affine_eval (fun w : World j => (w 0).chord) (fun _ _ => rfl)
      (fun _ _ => rfl) hp hc
  · have hc := eventually_all.mpr fun i => (hd i).ink
    evt [hp, hc]
    exact affine_eval (fun w : World j => (w 0).ink) (fun _ _ => rfl)
      (fun _ _ => rfl) hp hc
  · have hc := eventually_all.mpr fun i => (hd i).fundamental
    evt [hp, hc]
    intro i n x hx ht
    exact affine_eval (fun w : World j => (w 0).phase x) (fun _ _ => rfl)
      (fun _ _ => rfl) hp fun i => hc i _ _ _ hx ht

-- Compatibility: see also `Ev.exists_mem_const`.

theorem in_finite {E : Type*} {S : Set E} (hS : S.Finite)
    {x : ℋ E} (hx : Ev (x ∈ S)) : ∃ y ∈ S, Ev (x = y) := /-impl-/
  Ev.exists_mem_const hS hx

/-- Make finite changes. -/
theorem Pool.modify (hw : Pool v K pin b w)
    {S : Set Tick} (hS : S.Finite) {d : ℋ (World j)}
    (he : Ev (∀ z ∉ S, d z = w z))
    (hd : ∀ z ∈ S, Leaf.Safe v K pin b z (d z)) :
    Pool v K pin b d where
  safe z := by
    by_cases hz : Ev (z ∈ S)
    · obtain ⟨q, hq, eq⟩ := in_finite hS hz
      evrw [eq]
      exact hd q hq
    · have eq : Ev (d z = w z) := by
        replace hz := Ev.not_iff.mpr hz
        evt [he, hz]
        exact he z hz
      evrw [eq]
      exact hw.safe z
  finite := by
    evt [hw.finite, he] with hw he
    apply (hS.union hw).subset
    intro z hz
    by_cases h : z ∈ S
    · exact .inl h
    · exact .inr (fun g => hz ((he z h).trans g))
  depth z hz := by
    by_cases h : Ev (z ∈ S)
    · obtain ⟨q, _, eq⟩ := in_finite hS h
      evrw [eq]
      exact K.const_bd _
    · apply hw.depth z
      replace h := Ev.not_iff.mpr h
      evt [hz, he, h]
      rwa [← he z h]

/-- Arbitrary edit on a finite set of ticks away from zero.
Need only check leaf invariant there. -/
theorem Healthy.modify (hw : Healthy v K pin b w)
    {S : Set Tick} (hS : S.Finite) (ho : 0 ∉ S) {d : ℋ (World j)}
    (he : Ev (∀ z ∉ S, d z = w z))
    (hd : ∀ z ∈ S, Leaf.Safe v K pin b z (d z)) :
    Healthy v K pin b d := by
  have h := hw.pool.modify hS he hd
  have hz : Ev (d 0 = w 0) := he.mono fun he => he _ ho
  refine ⟨h.safe, h.finite, h.depth, ?_, ?_, ?_⟩ <;> evrw [hz]
  · exact hw.chord
  · exact hw.ink
  · exact hw.fundamental

theorem Healthy.change (hw : Healthy v K pin b w)
    {z : Tick} (hz : z ≠ 0) {d : ℋ (World j)}
    (he : Ev (∀ t ≠ z, d t = w t))
    (hd : Leaf.Safe v K pin b z (d z)) :
    Healthy v K pin b d := by
  refine hw.modify (finite_singleton z) hz.symm he ?_
  rintro t rfl
  exact hd

/-! ### Extracting properties of the scroll and coils -/

open Rows

set_option backward.isDefEq.respectTransparency.types false in
lemma scroll_primal (w : World j) : w.primal.scroll = w.scroll.primal := by
  unfold Scroll.primal scroll primal
  simp only [Scroll.mk.injEq, Logbook.mk.injEq]
  refine ⟨⟨funext fun t => ?_, funext fun t => ?_, funext fun t => ?_⟩,
    funext fun t => ?_, funext fun l => Rows.ext fun t => ?amp⟩
  case amp => simp only [coef_mk, Tone.tick_δ]; split <;> rfl
  all_goals split <;> rfl

section
variable (d : World j)

theorem chord_eq (z : Tick) : d.scroll.chord z = (d z).chord := rfl

theorem A_eq (t : Tone) : d.scroll.A t = (d t.tick).notes t.k := rfl

theorem coef_amp (l : IdS) (t : Tone) :
    coef t (d.scroll.amp l) = fun x => d.scroll.A t x l := rfl

theorem coil_front (i : j.Id) (n : ℤ) (f : Face) (l : Front) (t : Tone) :
    coef t (d.coil i n (.front f l)) = (d t.tick).fork i n f l t.k := rfl

theorem touched {z : Tick} (h : d.scroll.Touched z) : d z ≠ 0 := by
  intro hd
  rcases h with h | h | ⟨t, rfl, ht⟩
  · exact h (congrArg Leaf.chord hd)
  · exact h (congrArg Leaf.phase hd)
  · exact ht (congrArg (fun q => q.notes t.k) hd)

theorem coil_bulk (i : j.Id) (n : ℤ) (l : IdS) (t : Tone) (x : Pt) :
    coef t (d.coil i n (.bg (.bulk l))) x =
      if t.k = 0 then ((d t.tick).chord.metric (j.here i n x) l : ℂ) else 0 :=
  ite_apply _ _ _ _

theorem coil_port (i : j.Id) (n : ℤ) (l : Port) (t : Tone) (x : Pt) :
    coef t (d.coil i n (.bg (.port l))) x =
      if t.k = 0 then ((d t.tick).ink (j.here i n x) l : ℂ) else 0 :=
  ite_apply _ _ _ _

variable {d} {t : Tone}

theorem coil_congr {d' : World j} (he : d t.tick = d' t.tick)
    (i : j.Id) (n : ℤ) (l : Strand) :
    coef t (d.coil i n l) = coef t (d'.coil i n l) := by
  funext x
  match l with
  | .front .. => rw [coil_front, coil_front, he]
  | .bg (.bulk _) => rw [coil_bulk, coil_bulk, he]
  | .bg (.port _) => rw [coil_port, coil_port, he]

theorem coil_zero (he : d t.tick = 0) (i : j.Id) (n : ℤ) (l : Strand) :
    coef t (d.coil i n l) = 0 := by
  have bg : (if t.k = 0 then ((0 : ℝ) : ℂ) else 0) = 0 := by
    rw [Complex.ofReal_zero, ite_self]
  funext x
  match l with
  | .front .. => rw [coil_front, he]; rfl
  | .bg (.bulk _) => rw [coil_bulk, he]; exact bg
  | .bg (.port _) => rw [coil_port, he]; exact bg

variable (hf : (Function.support d).Finite)
include hf

lemma finite_book {E : Type} [Zero E] {g : Book E}
    (hg : ∀ z, d z = 0 → g z = 0) : (Function.support g).Finite :=
  hf.subset fun z hz he => hz (hg z he)

lemma finite_rows {f : Sheet} (h : ∀ t, d t.tick = 0 → coef t f = 0) :
    Rows.Finite f := by
  apply (hf.biUnion (fun z _ => z.tones.finite_toSet)).subset
  intro t ht
  have he : d t.tick ≠ 0 := fun hz => ht (h _ hz)
  exact mem_iUnion₂.mpr ⟨t.tick, he, Tick.mem_tones.mpr rfl⟩

end

namespace Healthy
variable (hw : Healthy v K pin b w)
include hw

theorem ink_ok : Ev (Book.OK w.ink) := by
  have h : Ev (∀ z : Tick, Odd z.n → w.ink z = 0) :=
    Ev.forall_iff.mpr fun z => (hw.safe z).ink.odd
  evt [hw.finite, h] with hf h
  exact ⟨finite_book hf (fun _ e => congrArg Leaf.ink e), h⟩

theorem chord_odd : Ev (∀ z : Tick, Odd z.n → (w z).chord = 0) :=
  Ev.forall_iff.mpr fun z => (hw.safe z).chord.odd

theorem logOK : Ev w.scroll.toLogbook.OK := by
  evt [hw.finite, hw.chord_odd] with hf ho
  have ok {E : Type} [Zero E] (f : Chord c → E) (h : f 0 = 0) :
      Book.OK (fun z => f (w z).chord) :=
    ⟨finite_book hf (fun _ e => (congrArg f (congrArg Leaf.chord e)).trans h),
      fun z hz => (congrArg f (ho z hz)).trans h⟩
  exact ⟨ok Chord.metric rfl, ok Chord.slots rfl, ok Chord.profile rfl⟩

theorem scrollOK : Ev w.scroll.OK := by
  have ho : Ev (∀ z : Tick, Odd z.n → w.scroll.phase z = 0) :=
    Ev.forall_iff.mpr fun z => (hw.safe z).phase.odd
  have hm : Ev (∀ z, (w z).notes 0 = 0) :=
    Ev.forall_iff.mpr fun z => (hw.safe z).notes.mean
  have hr : Ev (∀ z k, (w z).notes (-k) = star ((w z).notes k)) :=
    Ev.forall_iff.mpr fun z => (hw.safe z).notes.real
  evt [hw.finite, hw.logOK, ho, hm, hr] with hf hl ho hm hr
  refine ⟨hl, ⟨finite_book hf (fun _ e => congrArg Leaf.phase e), ho⟩, ?_, ?_, ?_⟩
  · intro l
    exact finite_rows hf (fun t e => by rw [coef_amp, A_eq, e]; rfl)
  · intro l t
    rw [coef_amp, A_eq, coef_amp, A_eq, Tone.tick_opp, Tone.k_opp, hr]
    rfl
  · intro l t ht
    rw [coef_amp, A_eq, ht, hm]
    rfl

theorem ampFine (t : ℋ Tone) : FineAmp v K b (w.scroll.A t) :=
  (hw.safe t.tick).notes.fine t.k

/-- Basic regularity of the scroll. -/
theorem neat : Ev (Scroll.Neat v w.scroll) := by
  have hm : Ev (∀ t, COn ⊤ (w.scroll.metric t) j.arena) :=
    Ev.forall_iff.mpr fun t => (hw.safe t).chord.smooth
  have hs : Ev (∀ t, COn ⊤ (w.scroll.slots t) univ) :=
    Ev.forall_iff.mpr fun t => (hw.safe t).chord.slots
  have hp : Ev (∀ t, COn ⊤ (w.scroll.profile t) univ) :=
    Ev.forall_iff.mpr fun t => (hw.safe t).chord.profile
  have hφ : Ev (∀ t, COn ⊤ (w.scroll.phase t) v.exterior) :=
    Ev.forall_iff.mpr fun t => (hw.safe t).phase.smooth
  have ha : Ev (∀ t, COn ⊤ (w.scroll.A t) v.exterior) :=
    Ev.forall_iff.mpr fun t => (hw.ampFine t).smooth
  evt [hw.scrollOK, hw.chord, hm, hs, hp, hφ, ha] with ok hc hm hs hp hφ ha
  exact ⟨ok, hc, hm, hs, hp, hφ, ha⟩

theorem rhythm : Ev (Scroll.Rhythm v pin w.scroll) := by
  have hc : Ev (∀ t, Chord.Beat j (pin && t.δ) (w.scroll.chord t)) :=
    Ev.forall_iff.mpr fun t => (hw.safe t).chord.beat
  have hφ : Ev (∀ t, Scroll.Repeat v (pin && t.δ) (w.scroll.phase t)) :=
    Ev.forall_iff.mpr fun t => (hw.safe t).phase.beat
  have ha : Ev (∀ t, Scroll.Repeat v (pin && t.δ) (w.scroll.A t)) :=
    Ev.forall_iff.mpr fun t => (hw.safe t.tick).notes.beat.mono fun h => h t.k
  evt [hc, hφ, ha]
  exact ⟨hc, hφ, ha⟩

theorem scrollDepth (t : ℋ Tick) (ht : Ev (w.scroll.Touched t)) :
    K.Bd 0 (fun [Cur] => (t.n : ℝ)) :=
  hw.depth t (ht.mono fun ht => touched _ ht)

end Healthy

end World

lemma Job.Venue.rays_tubes (a : ℝ) : v.rays a ⊆ j.tubes a := by
  rintro _ ⟨i, n, y, hy, ht, he⟩
  refine ⟨i, -n, ?_⟩
  rw [neg_neg]
  exact ⟨ht, y, (v.hub i 0).cap_subset_labels a hy, he⟩

lemma Aim.tubes {E : Type} [Zero E] {x : ℋ (Pt → E)}
    (h : Aim v b x) {a : ℝ} (ha : b < a) :
    Ev (∀ p ∈ v.exterior, p ∉ j.tubes a → x =ᶠ[𝓝 p] 0) :=
  (h a ha).mono fun h p hp hn =>
    h p hp (fun hr => hn (Job.Venue.rays_tubes (v := v) a hr))

namespace World

variable {w : ℋ (World j)}

/-- Scroll coefficient estimates, even through nonstandard indices. -/
theorem Healthy.packed (hw : Healthy v K pin b w) (hb : b < j.w / 2) :
    Scroll.Packed v K w.scroll where
  neat := hw.neat
  chord t := (hw.safe t).chord.tame
  phase t := (hw.safe t).phase.bounds
  inc t := (hw.safe t).phase.inc
  amp t := (hw.ampFine t).bounds
  focus := Ev.forall_iff.mpr fun t => (hw.ampFine t).aim.tubes hb
  optic := hw.fundamental
  depth := hw.scrollDepth

theorem Healthy.inkBound (hw : Healthy v K pin b w) (z : ℋ Tick) (x : ℋ Pt)
    (hx : Ev (x ∈ j.arena)) :
    K.g.Sym ⊤ (w.ink z) x 1 1 :=
  (hw.safe z).ink.bound x (hx.mono fun hx => hx.1)

namespace Atlas

variable {e : Tick} {u : ℋ (Harp j)} {r : ℋ Target}
variable (a : Atlas v K pin b e u r w)
include a

/-- Ink estimates and exact matching of port assignments through
standard orders, on the arena. -/
theorem receipt : Receipt j K r w.scroll w.ink where
  ok := a.toHealthy.ink_ok
  depth z h := a.depth z (h.mono fun h e => h (congrArg Leaf.ink e))
  bound := a.toHealthy.inkBound
  match_std z := by
    have hh := (a.runs z).reads
    evt [hh]
    intro x _
    exact congrFun hh x

variable (i : j.Id) (k : ℋ ℤ)

theorem spec : Coil.Spec (v.hub i b) K (w.coil i k) univ univ where
  bg t _ := ((a.runs t.tick).works i k).bg t (le_refl t.tick)
  outer t _ := ((a.runs t.tick).works i k).outer t (le_refl t.tick)
  mean z _ := ((a.runs z).works i k).mean z (le_refl z)
  inner t _ := ((a.runs t.tick).works i k).inner t (le_refl t.tick)
  matching n m δ _ _ :=
    ((a.runs ⟨max n m, δ⟩).works i k).matching n m δ
      ⟨le_max_left _ _, le_rfl⟩ ⟨le_max_right _ _, le_rfl⟩

/-- Each node ready for corner evaluation (estimates through all
tones, full solve through standard orders). -/
theorem ready : Coil.Ready (v.hub i b) K (w.coil i k) where
  spec := a.spec i k
  slim t := (a.lite t).slim i k
  finite := by
    evt [a.finite] with hf
    intro l
    exact finite_rows hf fun t h => coil_zero h i k l
  depth s t h := a.depth t.tick (h.mono fun h e => h (coil_zero e i k s))

end Atlas
end World

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
