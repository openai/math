module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Pulse.Calendar
public import OAI.Analysis.AsymptoticField.Integral
import OAI.Algebra.BigOperators.SumPair
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Param

/-!
# Wave trains and rendering

Paper III §N5. For wave fields supported inside their slots,
invisibility survives global time integration. The primitive
integrates separately in each slot with *no spillover whatsoever*
(in either direction). This replaces numerous tail estimates.

Retaining more information about a wave: it reveals a lead value,
as a function of local slot time, under extrapolation over the
repetitions of a given leaf. See `Render` below.
-/

open OAI.Algebra.BigOperators OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable {ι : Type} [Index ι] {f : ι → X}

lemma total_eq_zero (h : ∀ i, f i = 0) : total f = 0 :=
  (congrArg total (funext h)).trans total_zero

lemma exists_of_total (h : total f ≠ 0) : ∃ i, f i ≠ 0 := by
  by_contra! n
  exact h (total_eq_zero n)

end

namespace Pulse

variable [Params] [HarmonicTransfer.FarApart]
namespace Studio

open Index

section
variable (s : Studio) {t : 𝓡}

lemma start_mem : start ∈ s.b.U := s.venue.span start_span
lemma finish_mem : finish ∈ s.b.U := s.venue.span finish_span

lemma early (j) : start ≤ (s.slot j).dawn := (s.slot_span j (s.slot j).dawn_mem).1
lemma late (j) : (s.slot j).dusk ≤ finish := (s.slot_span j (s.slot j).dusk_mem).2

/-- Outside all slot interiors. -/
def Quiet (t) := ∀ j, t ∉ (s.slot j).active

lemma quiet {j} (ht : t ∈ (s.slot j).span) (ht' : t ∉ (s.slot j).active) : s.Quiet t := by
  intro i hi
  cases s.uniq ht ((s.slot i).sub hi)
  exact ht' hi

lemma dawn_quiet (j) : s.Quiet (s.slot j).dawn :=
  s.quiet (s.slot j).dawn_mem (fun h => lt_irrefl _ h.1)

lemma dusk_quiet (j) : s.Quiet (s.slot j).dusk :=
  s.quiet (s.slot j).dusk_mem (fun h => lt_irrefl _ h.2)

lemma start_quiet : s.Quiet start := fun j h => (s.early j).not_gt h.1
lemma finish_quiet : s.Quiet finish := fun j h => (s.late j).not_gt h.2

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

/-- Quiet outside the slot interiors. -/
structure Tucked (f : 𝓡 → X) : Prop where
  ni : NearlyInternalOn f s.b.U
  mute {t : 𝓡} : t ∈ s.b.U → s.Quiet t → f t = 0

/-- Quiet outside the slot interiors and invisible on each slot. -/
structure Wave (f : 𝓡 → X) : Prop extends Tucked s f where
  beat (j) : (s.loop j).Beat f

/-! ### Partition formula -/

private def piece (f : 𝓡 → X) (j : s.Slot) := fun t => f ((s.slot j).clip t)
variable {s} {f : 𝓡 → X}

namespace Tucked

omit [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] in
private lemma inside (j) (ht : t ∈ (s.slot j).span) : s.piece f j t = f t :=
  congrArg f ((s.slot j).clip_span ht)

omit [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] in
private lemma outside (h : s.Tucked f) (j) (ht : t ∉ (s.slot j).active) :
    s.piece f j t = 0 := by
  refine h.mute (s.within j ((s.slot j).clip_mem t)) ?_
  rcases lt_or_ge (s.slot j).dawn t with h | h
  · have r : (s.slot j).dusk ≤ t := not_lt.mp (fun r => ht ⟨h, r⟩)
    rw [(s.slot j).clip_right r]
    exact s.dusk_quiet j
  · rw [(s.slot j).clip_left h]
    exact s.dawn_quiet j

private lemma partition (h : s.Tucked f) (ht : t ∈ s.b.U) :
    total (fun j => s.piece f j t) = f t := by
  by_cases q : s.Quiet t
  · exact (total_eq_zero (fun j => h.outside j (q j))).trans (h.mute ht q).symm
  · unfold Quiet at q
    push Not at q
    obtain ⟨i, hi⟩ := q
    have m := (s.slot i).sub hi
    exact (total_single i (fun j ne => h.outside j
      (fun hj => ne (s.uniq ((s.slot j).sub hj) m)))).trans (inside i m)

private lemma intervalIntegral_partition (h : s.Tucked f) {a b} (ha : a ∈ s.b.U) (hb : b ∈ s.b.U) :
    intervalIntegral a b f = total (fun j => intervalIntegral a b (s.piece f j)) := by
  let S := uIcc a b ×ˢ (count s.Slot).idx
  let slot (i) := s.slot (decode i)
  have n₀ : NearlyInternalOn (fun p => (slot p.2).dawn) S :=
    NearlyInternalOn.comp (f := Prod.snd) s.dawn_var NearlyInternalOn.id.snd (fun _ hp => hp.2)
  have n₁ : NearlyInternalOn (fun p => (slot p.2).width) S :=
    NearlyInternalOn.comp (f := Prod.snd) s.width_var NearlyInternalOn.id.snd (fun _ hp => hp.2)
  have n : NearlyInternalOn (fun p => s.piece f (decode p.2) p.1) S :=
    h.ni.comp ((NearlyInternalOn.id.fst.max n₀).min (n₀.add n₁))
      (fun _ _ => s.within _ ((slot _).clip_mem _))
  trans intervalIntegral a b (fun t => total (fun j => s.piece f j t))
  · exact intervalIntegral_congr fun _ ht => (h.partition
      (s.board.interval.uIcc_subset ha hb ht)).symm
  · exact intervalIntegral_isum (g := fun t i => s.piece f (decode i) t) n

/-- Once past the slot, the integral of its piece is the
full integral over that slot. -/
private lemma past (h : s.Tucked f) (j) (r : (s.slot j).dusk ≤ t) :
    intervalIntegral start t (s.piece f j) = intervalIntegral (s.slot j).dawn (s.slot j).dusk f := by
  have n : NearlyInternal (s.piece f j) :=
    h.ni.comp ((NearlyInternalOn.id.max (.const _)).min (.const _))
      (fun _ _ => s.within _ ((s.slot j).clip_mem _))
  refine (intervalIntegral_on_support (s.early j) r n
    (fun _ hx => h.outside j (fun he => hx ((s.slot j).sub he)))).trans ?_
  apply intervalIntegral_congr
  rw [uIcc_of_le (s.slot j).lt.le]
  exact fun _ hx => inside j hx

/-- Integration rule without cancellation hypothesis (as needed
when waves interact). -/
lemma assemble (h : s.Tucked f) :
    intervalIntegral start finish f = total
      (fun j => intervalIntegral (s.slot j).dawn (s.slot j).dusk f) :=
  (h.intervalIntegral_partition s.start_mem s.finish_mem).trans
    (congrArg total (funext fun j => h.past j (s.late j)))

end Tucked

/-! ### Spillover cancellation -/

namespace Wave

private lemma spill (h : s.Wave f) (j) (ht : t ∉ (s.slot j).active) :
    intervalIntegral start t (s.piece f j) = 0 := by
  rcases lt_or_ge (s.slot j).dawn t with m|m
  · exact (h.past j (not_lt.mp fun a => ht ⟨m, a⟩)).trans (h.beat j).mean
  · trans intervalIntegral start t (fun _ => (0 : X))
    · exact intervalIntegral_congr fun _ hx => h.outside j
        (fun b => b.1.not_ge (hx.2.trans (max_le (s.early j) m)))
    · simp

lemma intervalIntegral_zero (h : s.Wave f) (ht : t ∈ s.b.U) (qt : s.Quiet t) :
    intervalIntegral start t f = 0 :=
  (h.toTucked.intervalIntegral_partition s.start_mem ht).trans
    (total_eq_zero (fun j => h.spill j (qt j)))

lemma mean (h : s.Wave f) : intervalIntegral start finish f = 0 :=
  h.intervalIntegral_zero s.finish_mem s.finish_quiet

lemma reset (h : s.Wave f) {a} (ha : a ∈ s.b.U) (qa : s.Quiet a) (ht : t ∈ s.b.U) :
    intervalIntegral a t f = intervalIntegral start t f := by
  simpa [h.intervalIntegral_zero ha qa] using intervalIntegral_add_adjacent
    (h.ni.mono (s.board.interval.uIcc_subset s.start_mem ha))
    (h.ni.mono (s.board.interval.uIcc_subset ha ht))

/-- Integrate separately on each slot; the same formula applies forward
from `lo` and backward from `hi`. -/
lemma integrate (h : s.Wave f) {a} (ha : a ∈ s.b.U) (qa : s.Quiet a)
    (j) (ht : t ∈ unitTime) :
    intervalIntegral a ((s.slot j).run t) f =
    (s.slot j).width • intervalIntegral 0 t (fun x => f ((s.slot j).run x)) := by
  rw [← s.intervalIntegral_dawn h.ni ht, h.reset ha qa (s.run_mem j ht),
    h.reset (s.within j (s.slot j).dawn_mem) (s.dawn_quiet j) (s.run_mem j ht)]

/-- Global invisibility of the primitive. -/
lemma primitive (h : s.Wave f) {a} (ha : a ∈ s.b.U) (qa : s.Quiet a) :
    s.Wave (fun t => intervalIntegral a t f) := by
  have n : NearlyInternalOn (fun t => intervalIntegral a t f) s.b.U :=
    h.ni.intervalIntegral_right s.board.interval ha
  refine ⟨⟨n, fun ht qt => (h.reset ha qa ht).trans (h.intervalIntegral_zero ht qt)⟩,
    fun j => ?_⟩
  exact (h.beat j).primitive.congr (fun _ ht => (h.reset ha qa ht).trans
    (h.reset (s.loop j).left (s.dawn_quiet j) ht).symm)

omit [ModelVectorSpace X X₀] in
lemma make (mute : ∀ t ∈ s.b.U, s.Quiet t → f t = 0) (beat : ∀ j, (s.loop j).Beat f) :
    s.Wave f :=
  ⟨⟨(beat (decode 0)).reg.ni, mute _⟩, beat⟩

/-! ### Linear operations -/

lemma zero : s.Wave (fun _ => (0 : X)) where
  ni := .const _
  mute _ _ := rfl
  beat _ := .zero

lemma add {g} (h : s.Wave f) (k : s.Wave g) : s.Wave (fun t => f t + g t) where
  ni := h.ni.add k.ni
  mute ht q := by rw [h.mute ht q, k.mute ht q, zero_add]
  beat j := (h.beat j).add (k.beat j)

lemma smul {g : 𝓡 → 𝓡} (h : s.Wave f) (k : ∀ j, (s.loop j).Soft g) :
    s.Wave (fun t => g t • f t) where
  ni := (k (decode 0)).reg.ni.smul h.ni
  mute ht q := by rw [h.mute ht q, smul_zero]
  beat j := (h.beat j).smul (k j)

lemma neg (h : s.Wave f) : s.Wave (fun t => -f t) := by
  simpa using h.smul (fun _ => Loop.Soft.const (-1))

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma map (h : s.Wave f) {L : X →L[𝓡] Y} (hL : NearlyInternal L) :
    s.Wave (fun t => L (f t)) :=
  make (fun _ ht q => by rw [h.mute ht q, map_zero])
    (fun j => (h.beat j).map hL)

variable [FiniteDimensional 𝓡 X]

variable {B : Type} {B₀ : ℕ → Type} [Model B B₀] [NormedAddCommGroup B]
  [NormedSpace 𝓡 B] [ModelVectorSpace B B₀] [FiniteDimensional 𝓡 B]

lemma bilinear (h : s.Wave f) {g : 𝓡 → B} (hg : ∀ j, (s.loop j).Soft g)
    (L : X →ₗ[𝓡] B →ₗ[𝓡] Y) :
    s.Wave (fun t => L (f t) (g t)) :=
  make (fun _ ht q => by rw [h.mute ht q, map_zero]; rfl)
    (fun j => (h.beat j).bilinear (hg j) L)

end Wave

end

/-! ### Rendering

Oscillation and exposure of a lead with respect to the repetitions
of a leaf. The lead is a function of local time.

The integration rule gains a shift (test weighting by slot width)
and the lead integrates in local time. And a shift can always
be wasted with lead zero! This enables evaluating operators on
leads by only the instantaneous terms.
-/

section
variable (r : Studio) (l : r.Leaf) {s : 𝓡}

lemma member (i) (hs : s ∈ unitTime) : r.whenOn l i s ∈ r.b.U := r.run_mem _ hs

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- Oscillation and exposure of a lead on local (unit interval) time. -/
structure Render (P : Tests) (f : 𝓡 → E) (L : 𝓡 → E) : Prop where
  wave : r.Wave f
  shows {s : 𝓡} : s ∈ unitTime → P.Fits (fun i => f (r.whenOn l i s)) (L s)

variable {r l} {f g L M : 𝓡 → E} {P : Tests}

/-- Integrate any slot signal at a group of repetitions. -/
lemma expose_intervalIntegral [ModelVectorSpace E E₀]
    (hf : RegularOn f r.b.U) {a : Copy → 𝓡} (ha : Varies a)
    (h : ∀ s ∈ unitTime, total (fun i => a i • f (r.whenOn l i s)) = L s)
    (hs : s ∈ unitTime) :
    total (fun i => a i • intervalIntegral 0 s (fun t => f (r.whenOn l i t))) =
      intervalIntegral 0 s L := by
  have sub := uIcc_subset_uIcc_left hs
  have p := (Store.const hf).comp ((r.store l).mono sub) (fun i _ ht => r.member l i (sub ht))
  refine Eq.trans ?_ ((intervalIntegral_total (ha.store.smul p)).symm.trans ?_)
  · exact congrArg total (funext fun i => (intervalIntegral_smul (p.slice i).ni _).symm)
  · exact intervalIntegral_congr fun _ ht => h _ (sub ht)

namespace Render

lemma lead (h : r.Render l P f L) (e : EqOn M L unitTime) : r.Render l P f M :=
  ⟨h.wave, fun hs => by rw [e hs]; exact h.shows hs⟩

lemma drop (h : r.Render l P f L) : r.Render l P.shift f (fun _ => 0) :=
  ⟨h.wave, fun hs => (h.shows hs).drop sample_depth⟩

lemma reg (h : r.Render l P f L) : RegularOn f r.b.U := (h.wave.beat (Index.decode 0)).reg

variable [ModelVectorSpace E E₀] [ModelVectorSpace F F₀]

lemma zero : r.Render l P (fun _ => (0 : E)) (fun _ => 0) :=
  ⟨.zero, fun _ => .zero⟩

lemma add (h : r.Render l P f L) (k : r.Render l P g M) :
    r.Render l P (fun t => f t + g t) (fun s => L s + M s) :=
  ⟨h.wave.add k.wave, fun hs => (h.shows hs).add (k.shows hs)⟩

lemma neg (h : r.Render l P f L) : r.Render l P (fun t => -f t) (fun s => -L s) :=
  ⟨h.wave.neg, fun hs => (h.shows hs).neg⟩

lemma smul (h : r.Render l P f L) {g : 𝓡 → 𝓡} (k : r.Guide g) :
    r.Render l P (fun t => g t • f t) (fun s => g (r.center l) • L s) :=
  ⟨h.wave.smul (r.slot_soft k), fun hs => (h.shows hs).smul (r.sample l k hs)⟩

lemma map (h : r.Render l P f L) {A : E →L[𝓡] F} (hA : NearlyInternal A) :
    r.Render l P (fun t => A (f t)) (fun s => A (L s)) :=
  ⟨h.wave.map hA, fun hs => (h.shows hs).map hA⟩

lemma linear [FiniteDimensional 𝓡 E] (h : r.Render l P f L) (A : E →ₗ[𝓡] F) :
    r.Render l P (fun t => A (f t)) (fun s => A (L s)) :=
  h.map (NearlyInternalOn.id.clm A.toContinuousLinearMap)

lemma sum {ι : Type*} (s : Finset ι) {f L : ι → 𝓡 → E}
    (h : ∀ i ∈ s, r.Render l P (f i) (L i)) :
    r.Render l P (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, L i t) := by
  simpa only [← Finset.sum_apply] using sum_induction₂ (r.Render l P) zero add h

variable {G : Type} {G₀ : ℕ → Type} [Model G G₀]
  [NormedAddCommGroup G] [NormedSpace 𝓡 G] [ModelVectorSpace G G₀]

lemma bilinear [FiniteDimensional 𝓡 E] [FiniteDimensional 𝓡 F] (h : r.Render l P f L)
    {g : 𝓡 → F} (k : r.Guide g) (A : E →ₗ[𝓡] F →ₗ[𝓡] G) :
    r.Render l P (fun t => A (f t) (g t)) (fun s => A (L s) (g (r.center l))) := by
  let b := Module.finBasis 𝓡 F
  have H := sum Finset.univ (fun i _ => (h.linear (A.flip (b i))).smul (k.linear (b.coord i)))
  have e (v) : ∑ i, b.coord i v • b i = v := b.sum_repr v
  simpa only [LinearMap.flip_apply, ← map_smul, ← map_sum, e] using H

/-- Primitive and resetting, with gain of one slot width. -/
lemma prim (h : r.Render l P.shift f L) {a} (ha : a ∈ r.b.U) (qa : r.Quiet a)
    (n : NearlyInternalOn L unitTime) :
    r.Render l P (fun t => intervalIntegral a t f) (fun s => intervalIntegral 0 s L) := by
  have w := h.wave.primitive ha qa
  refine ⟨w, ?_⟩
  intro s hs
  refine ⟨((r.store l).varies hs).comp w.ni (fun i => r.member l i hs), ?_⟩
  intro b x hb
  have h' : P.shift.test (fun i => depth i * b i) x := ⟨_, hb, rfl⟩
  rw [← intervalIntegral_smul (n.mono (uIcc_subset_uIcc_left hs)) x,
    ← expose_intervalIntegral h.reg (P.shift.varies h') (fun _ ht => (h.shows ht).pair h') hs]
  refine congrArg total (funext fun i => ?_)
  rw [mul_comm, mul_smul]
  unfold whenOn
  rw [h.wave.integrate ha qa _ hs]
  rfl

lemma reset (h : r.Render l P f L) {a} (ha : a ∈ r.b.U) (qa : r.Quiet a) :
    r.Render l P (fun t => intervalIntegral a t f) (fun _ => 0) := by
  simpa using h.drop.prim ha qa (NearlyInternalOn.const (0 : E))

end Render

end

/-! ### Rendering a scored operator

Lead by running the operator instantaneously, i.e., evaluated at the
same time as its integration anchor. We show this for the score
calculus, so that among others it will apply to command reduction.
-/

open Role

section
variable (r : Studio) (l : r.Leaf) (P : Tests) (x : AsymptoticVector3)
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]

/-- Actual world and a world per local time to produce leads.
All the latter are tested at `center`, which is also where their
score operator will be anchored. -/

private def Ready : Role → ((Option 𝓡) → FieldOn E) → Prop
  | coef, f => r.Guide (fun t => f none (t, x)) ∧
      ∀ s, f (some s) ((r.center l), x) = f none ((r.center l), x)
  | load, f => r.Render l P (fun t => f none (t, x))
      (fun s => f (some s) ((r.center l), x))

section

variable [ModelVectorSpace E E₀] [ModelVectorSpace F F₀]
variable {r l P x} {k : Role} {f g : (Option 𝓡) → FieldOn E}

private lemma add (h : Ready r l P x k f) (j : Ready r l P x k g) :
    Ready r l P x k (fun i p => f i p + g i p) := by
  cases k with
  | load => exact Render.add h j
  | coef => exact ⟨h.1.add j.1, fun s => by beta_reduce; rw [h.2, j.2]⟩

private lemma map (h : Ready r l P x k f) {L : E →L[𝓡] F} (hL : NearlyInternal L) :
    Ready r l P x k (fun i p => L (f i p)) := by
  cases k with
  | load => exact Render.map h hL
  | coef => exact ⟨h.1.map hL, fun s => by beta_reduce; rw [h.2]⟩

private lemma triple {f : (Option 𝓡) → FieldOn (Fin 3 → E)} :
    Ready r l P x k f ↔ ∀ j, Ready r l P x k (fun i p => f i p j) := by
  constructor
  · exact fun h j => map h (L := .proj j) (NearlyInternalOn.id.apply j)
  · intro h
    have h' (j : Fin 3) : Ready r l P x k (fun i p => (Pi.single j (f i p j) : Fin 3 → E)) := by
      refine map (h j) (L := .single 𝓡 (fun _ => E) j) (NearlyInternalOn.pi (fun i => ?_))
      by_cases e : i = j
      · subst i; simpa using NearlyInternalOn.id
      · simpa [e] using NearlyInternalOn.const 0
    convert add (add (h' 0) (h' 1)) (h' 2) using 1
    funext _ _ j
    fin_cases j <;> simp

end

private def score : Staff (Option 𝓡) Event where
  line := {
    has := fun k _ => Ready r l P x k
    raise := fun h _ => h
    add := add
    neg := by
      intro k m f h
      cases k with
      | load => exact Render.neg h
      | coef => exact ⟨h.1.neg, fun s => by beta_reduce; rw [h.2]⟩
  }
  number _ := ⟨.const _, fun _ => rfl⟩
  split h := ⟨map h (L := .fst ..) NearlyInternalOn.id.fst,
    map h (L := .snd ..) NearlyInternalOn.id.snd⟩
  triple_iff := triple
  times := by
    dsimp only
    intro k m n f g h j
    simp only [mul_comm (f _ _)]
    cases k with
    | load => exact (Render.smul h j.1).lead (fun _ _ => by beta_reduce; rw [j.2]; rfl)
    | coef => exact ⟨h.1.smul j.1, fun s => by beta_reduce; rw [h.2, j.2]⟩

private lemma pump {a} (ha : a ∈ r.b.U) (qa : r.Quiet a) :
    (score r l P x).Pumps (fun i => i.elim a (fun _ => (r.center l))) := by
  intro E _ _ _ _ _ m f h
  exact (Render.reset h ha qa).lead (fun _ _ => intervalIntegral_same ..)

end

end Studio
end Pulse

open Pulse Pulse.Studio
variable [Params] [HarmonicTransfer.FarApart]

variable {C : Type} {C₀ : ℕ → Type} [Model C C₀]
  [NormedAddCommGroup C] [NormedSpace 𝓡 C] [ModelVectorSpace C C₀]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F] [ModelVectorSpace F F₀]

/-- Render any scored operator on a single column. For the lead, use
the same coefficients and operator, but at the center both as output
and as integration anchor; i.e. the instantaneous action. -/
lemma Performs.render {Z : Type} {scene : Z → FieldOn C}
    {T : Z → 𝓡 → FieldOn E → FieldOn F} {n : ℕ}
    {r : Studio} {l : r.Leaf} {x : AsymptoticVector3} {P : Tests} {a : 𝓡}
    {w : Z} {f : FieldOn E} {L : 𝓡 → E}
    (h : Performs scene T n) (ha : a ∈ r.b.U) (qa : r.Quiet a)
    (hc : r.Guide (fun t => scene w (t, x)))
    (hf : r.Render l P (fun t => f (t, x)) L) :
    r.Render l P (fun t => T w a f (t, x))
      (fun s => T w (r.center l) (fun _ => L s) ((r.center l), x)) :=
  h (m := 0) (z := fun _ => w)
    (f := fun i : Option 𝓡 => i.elim f (fun s _ => L s))
    (pump r l P x ha qa) ⟨hc, fun _ => rfl⟩ hf

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
