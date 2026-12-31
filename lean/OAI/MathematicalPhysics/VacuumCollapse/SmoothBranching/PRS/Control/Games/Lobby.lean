module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Slate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.PolarReefInlet

/-!
# Messages on overlap edges of laser expansions (PRS)

Adapted from `Stab.Laser.GlobalK`, especially `Edge`, now over varying
interior geometry. We still use histories throughout the construction.
Both players see the same `radar` from matching histories, as used in
the dual-games mechanism.

This file: agreement of histories (`Seen`), sources (`reading` at
single-geometry level), message predicates, and the vocabulary of
coordinating an ensemble with the exterior in pinned steps (`Exchange`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter
open scoped Topology ContDiff

open Ultra Stab Stab.Laser
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open Stab.Laser.Polar.Reef

open EAlg WJ Stab.Laser.Ray
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Agreement -/

section

variable (q : Inlet) (T : ℝ)

/-- Coincidence on an overlap. -/
structure Face (u v : View) : Prop where
  mean : Set.EqOn u.1 v.1 (q.overlap T)
  phase : Set.EqOn u.2.1 v.2.1 (q.aperture T)
  wave : Set.EqOn u.2.2 v.2.2 (Prod.fst ⁻¹' q.overlap T)

end

lemma aperture_mono (q : Inlet) {T T' : ℝ} (h : T ≤ T') :
    q.aperture T ⊆ q.aperture T' :=
  fun {_} hx => ⟨q.overlap_mono h hx.1, hx.2⟩

namespace Face

variable {q : Inlet} {T T' : ℝ} {u v w x : View}

lemma refl (u : View) : Face q T u u := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma symm (h : Face q T u v) : Face q T v u :=
  ⟨h.mean.symm, h.phase.symm, h.wave.symm⟩

lemma trans (h : Face q T u v) (l : Face q T v w) : Face q T u w :=
  ⟨h.mean.trans l.mean, h.phase.trans l.phase, h.wave.trans l.wave⟩

lemma restrict (h : Face q T u v) (le : T' ≤ T) : Face q T' u v :=
  ⟨h.mean.mono (q.overlap_mono le), h.phase.mono (aperture_mono q le),
   h.wave.mono (Set.preimage_mono (q.overlap_mono le))⟩

lemma add (h : Face q T u v) (l : Face q T w x) : Face q T (u+w) (v+x) :=
  ⟨fun _ hx => congrArg₂ (· + ·) (h.mean hx) (l.mean hx),
   fun _ hx => congrArg₂ (· + ·) (h.phase hx) (l.phase hx),
   fun _ hx => congrArg₂ (· + ·) (h.wave hx) (l.wave hx)⟩

lemma smul (h : Face q T u v) (c : ℝ) : Face q T (c • u) (c • v) :=
  ⟨fun _ hx => congrArg (c • ·) (h.mean hx),
   fun _ hx => congrArg (c • ·) (h.phase hx),
   fun _ hx => congrArg (c • ·) (h.wave hx)⟩

lemma sum {ι : Type*} {s : Finset ι} {f g : ι → View} (h : ∀ a ∈ s, Face q T (f a) (g a)) :
    Face q T (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (refl (q := q) (T := T) 0)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end Face

/-- Two histories see each other on an edge throughout the
punctured parameter interval. -/
def Seen (H : Harbor) (T : ℝ) (u v : Hist View) : Prop :=
  Ev (∀ b, SmallB H.ω.a b → Face H.q T (u b) (v b))

namespace Seen

variable {H : Harbor} {T T' : ℝ} {u v w x : Hist View}

lemma refl (u : Hist View) : Seen H T u u := Ev.of_forall fun _ _ => .refl _

lemma of_ev (h : Ev (∀ b, u b = v b)) : Seen H T u v := by
  filter_upwards [h] with _ h b _
  rw [h b]
  exact .refl _

lemma symm (h : Seen H T u v) : Seen H T v u := by
  filter_upwards [h] with _ h b hb
  exact (h b hb).symm

lemma trans (h : Seen H T u v) (l : Seen H T v w) : Seen H T u w := by
  filter_upwards [h, l] with _ h l b hb
  exact (h b hb).trans (l b hb)

lemma restrict (h : Seen H T u v) (le : T' ≤ T) : Seen H T' u v := by
  filter_upwards [h] with _ h b hb
  exact (h b hb).restrict le

lemma eval (h : Seen H T u v) : Ev (Face H.q T (u H.ω.a) (v H.ω.a)) := by
  filter_upwards [h, H.ω.a_pos] with _ h hp
  exact h _ ⟨hp.ne', (abs_of_pos hp).le⟩

lemma add (h : Seen H T u v) (l : Seen H T w x) : Seen H T (u+w) (v+x) := by
  filter_upwards [h, l] with _ h l b hb
  exact (h b hb).add (l b hb)

lemma smul (h : Seen H T u v) (c : Hist ℝ) :
    Seen H T (fun b => c b • u b) (fun b => c b • v b) := by
  filter_upwards [h] with _ h b hb
  exact (h b hb).smul _

lemma sum {ι : Type*} [Fintype ι] {f g : ι → Hist View} (h : ∀ j, Seen H T (f j) (g j)) :
    Seen H T (fun b => ∑ j, f j b) (fun b => ∑ j, g j b) := by
  have e : Ev (∀ j b, SmallB H.ω.a b → Face H.q T (f j b) (g j b)) :=
    eventually_all.mpr h
  filter_upwards [e] with _ he b hb
  exact Face.sum fun j _ => he j b hb

lemma logmix {d : ℕ} {f g : Fin (d+1) → Hist View}
    (h : ∀ j, Seen H T (f j) (g j)) :
    Seen H T (GlobalK.logmix fun j => f j) (GlobalK.logmix fun j => g j) :=
  sum fun j => (h j).smul _

/-- Map a log-mixed increment forward to an edge. -/
lemma map_logmix {R : Type*} [AddCommGroup R] [Module ℝ R]
    (π : Hy (R →ₗ[ℝ] View))
    {d : ℕ} {r : Fin (d+1) → Hist R} {g : Fin (d+1) → Hist View}
    (h : ∀ j, Seen H T (fun b => π (r j b)) (g j)) :
    Seen H T (fun b => π (GlobalK.logmix (fun j => r j) b)) (GlobalK.logmix fun j => g j) := by
  refine Seen.trans ?_ (logmix h)
  exact Seen.of_ev (Ev.of_forall fun b => map_pmix π _ _)

end Seen

/-! ## Reading pointwise sources -/

section

variable (q : Inlet) (T : ℝ)

open Classical

/-- Pick one side (used only on lanes). -/
def leg (x : V 4) : Half :=
  if x ∈ q.lane .out 10 then .out else .back

lemma leg_eq {q : Inlet} (c : q.Core) {x s} (h : x ∈ q.lane s 10) : leg q x = s := by
  cases s
  · exact ite_eq_left h
  · refine ite_eq_right fun h' => ?_
    obtain ⟨_, a, _⟩ := h
    obtain ⟨_, b, _⟩ := h'
    exact Half.noConfusion (c.unique a b).1

def combine (ψb ψo : PhaseFn) : PhaseFn :=
  fun x => match leg q x with
    | .back => ψb x
    | .out => ψo x

lemma combine_lane {q : Inlet} (c : q.Core) {x s} (h : x ∈ q.lane s 10)
    (ψ : Half → PhaseFn) : combine q (ψ .back) (ψ .out) x = ψ s x := by
  rw [combine, leg_eq c h]
  cases s <;> rfl

/-- Add the background to a view. -/
def full (s : Half) (v : View) : View :=
  (q.c.base + v.1, q.c.φ s + v.2.1, v.2.2)

/-- Arguments for the deleted residual. Phase jet irrelevant off
the aperture (amplitudes there are to vanish germwise). -/
def waveArgs (p : ℝ) (y : Reduced.Param) (v : View) (z : V 4 × ℝ) :
    QForm.Args Reduced.Param SymIx :=
  ((p, y, j2 v.1 z.1),
    if z.1 ∈ q.aperture T then jCov v.2.1 z.1 else 0,
    jFast v.2.2 z)

def phaseDefect (k : Kind) (bg a : View) (x : V 4) : ℝ :=
  if k = .nonlinear then
    eik (Key.phaseJet (full q (leg q x) a) x)
  else
    dEik (Key.phaseJet (full q (leg q x) bg) x) (Key.phaseJet a x)

/-- In a linear role, insert the requested force. -/
def waveDefect (k : Kind) (force : MeanFn) (b : ℝ) (bg a : View)
    (z : V 4 × ℝ) : Ten ℝ :=
  let F := Reduced.qform
  if k = .nonlinear then
    F.Del (waveArgs q T (b^4) (q.c.param z.1) (full q (leg q z.1) a) z)
  else
    F.dDel (waveArgs q T (b^4) (q.c.param z.1) (full q (leg q z.1) bg) z)
      (waveArgs q T 0 0 a z) - b^4 • force z.1

variable (k : Kind) (force : MeanFn) (n : ℕ) (bg a : ℝ → View)

def phaseReading (ℓ : ℝ) (x : V 4) : ℝ :=
  if x ∈ q.aperture T then
    traceCoeff n (fun b => phaseDefect q k (bg b) (a b) x) ℓ
  else 0

def waveReading (ℓ : ℝ) (z : V 4 × ℝ) : Ten ℝ :=
  if z.1 ∈ q.overlap T then
    traceCoeff n (fun b => waveDefect q T k force b (bg b) (a b) z) ℓ
  else 0

def reading (ℓ : ℝ) : View :=
  Key.split (phaseReading q T k n bg a ℓ) (waveReading q T k force n bg a ℓ)

section

variable {q T k force n bg a} {x : V 4}

lemma reading_phase (hx : x ∈ q.aperture T)
    {c : ℝ → ℝ} (h : Trace n (fun b => phaseDefect q k (bg b) (a b) x) c)
    (ℓ : ℝ) (force : MeanFn) :
    (reading q T k force n bg a ℓ).2.1 x = c ℓ := by
  exact (ite_eq_left hx).trans (congrFun (traceCoeff_eq h) ℓ)

lemma reading_wave (hx : x ∈ q.overlap T)
    {c : ℝ → ℝ → Ten ℝ}
    (h : ∀ θ, Trace n (fun b => waveDefect q T k force b (bg b) (a b) (x, θ))
      (fun ℓ => c ℓ θ))
    (ℓ : ℝ) :
    (reading q T k force n bg a ℓ).1 x = circleMean (c ℓ) ∧
    ∀ θ, (reading q T k force n bg a ℓ).2.2 (x,θ) = c ℓ θ - circleMean (c ℓ) := by
  have hw θ : waveReading q T k force n bg a ℓ (x,θ) = c ℓ θ :=
    (ite_eq_left hx).trans (congrFun (traceCoeff_eq (h θ)) ℓ)
  have hm := circleMean_congr hw
  exact ⟨hm, fun θ => congrArg₂ (· - ·) (hw θ) hm⟩

end

end

/-- Read the defects at order n and hypothetical log-value ℓ
from a background and active history. `bg` ignored when nonlinear. -/
def radar (H : Harbor) (T : ℝ) (k : Kind) (force : Hy MeanFn) (n : ℕ)
    (bg a : Hist View) (ℓ : ℝ) : Hy View :=
  reading H.q T k force n bg a ℓ

section

variable {q : Inlet} {T : ℝ}

lemma aperture_open (c : q.Core) (hT : T ≤ q.c.maxT) : IsOpen (q.aperture T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, s, hl⟩
  filter_upwards [(c.overlap_open hT).mem_nhds hx, (c.lane_open s _).mem_nhds hl]
    with y hy hl using ⟨hy,s,hl⟩

/-! ## Radar depends only on the overlap -/

namespace Face

variable {u v : View}

lemma to_full (h : Face q T u v) {s : Half} : Face q T (full q s u) (full q s v) :=
  ⟨fun _ hx => congrArg (_ + ·) (h.mean hx),
   fun _ hx => congrArg (_ + ·) (h.phase hx), h.wave⟩

lemma phase_jet (h : Face q T u v) (c : q.Core) (hT : T ≤ q.c.maxT)
    {x} (hx : x ∈ q.aperture T) : Key.phaseJet u x = Key.phaseJet v x :=
  Prod.ext (h.mean hx.1)
    (congrArg Prod.fst (jCov_congr
      (h.phase.eventuallyEq_of_mem ((aperture_open c hT).mem_nhds hx))))

lemma wave_args (h : Face q T u v) (c : q.Core) (hT : T ≤ q.c.maxT)
    {z : V 4 × ℝ} (hz : z.1 ∈ q.overlap T)
    (p) (y) : waveArgs q T p y u z = waveArgs q T p y v z := by
  have nh := (c.overlap_open hT).mem_nhds hz
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Prod.ext rfl (Prod.ext rfl (j2_congr (h.mean.eventuallyEq_of_mem nh)))
  · simp only [waveArgs]
    split
    · rename_i hx
      exact jCov_congr (h.phase.eventuallyEq_of_mem ((aperture_open c hT).mem_nhds hx))
    · rfl
  · exact jFast_congr (h.wave.eventuallyEq_of_mem (continuous_fst.continuousAt nh))

end Face

lemma reading_congr (c : q.Core) (hT : T ≤ q.c.maxT)
    {bg bg' a a' : ℝ → View}
    (h : ∀ᶠ b in 𝓝[≠] 0, Face q T (bg b) (bg' b))
    (ha : ∀ᶠ b in 𝓝[≠] 0, Face q T (a b) (a' b))
    (k : Kind) (force : MeanFn) (n : ℕ) (ℓ : ℝ) :
    reading q T k force n bg a ℓ = reading q T k force n bg' a' ℓ := by
  refine congrArg₂ Key.split (funext fun x => ?_) (funext fun z => ?_)
  · rw [phaseReading, phaseReading]
    split
    · rename_i hx
      refine congrFun (traceCoeff_congr n ?_) ℓ
      filter_upwards [h, ha] with b h ha
      rw [phaseDefect, phaseDefect, ha.to_full.phase_jet c hT hx, h.to_full.phase_jet c hT hx,
        ha.phase_jet c hT hx]
    · rfl
  · rw [waveReading, waveReading]
    split
    · rename_i hz
      refine congrFun (traceCoeff_congr n ?_) ℓ
      filter_upwards [h, ha] with b h ha
      rw [waveDefect, waveDefect, ha.to_full.wave_args c hT hz, h.to_full.wave_args c hT hz,
        ha.wave_args c hT hz]
    · rfl

lemma radar_congr {H : Harbor} (c : H.Core) (hT : Range H.L T)
    {bg bg' a a' : Hist View}
    (h : Seen H T bg bg') (ha : Seen H T a a')
    (k : Kind) (force : Hy MeanFn) (n : ℕ) (ℓ : ℝ) :
    Ev (radar H T k force n bg a ℓ = radar H T k force n bg' a' ℓ) := by
  filter_upwards [h, ha, H.ω.a_pos, c.core, c.top hT] with i h ha hp g t
  exact reading_congr g t.le ((eventually_smallB hp).mono h) ((eventually_smallB hp).mono ha)
    _ _ _ _

end

/-! ## Message predicates -/

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def TameOn (β : Budget) (U : Hy (Set X)) (f : Hy (X → Y)) : Prop :=
  ∀ x : Hy X, Ev (x ∈ U) → Polar.TameAt β f x

lemma TameOn.smooth {β} {U : Hy (Set X)} {f : Hy (X → Y)} (h : TameOn β U f) :
    Ev (∀ x ∈ U, ContDiffAt ℝ ∞ f x) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).sm

end

section

variable (H : Harbor)

/-- A smooth through-node forcing offered to the exterior. -/
structure SendF (T : ℝ) (S : Hy View) (f : Hy MeanFn) : Prop where
  regular : TameOn H.ω.sub (H.q.c.diamond T) f
  edge : Ev (∀ x ∈ H.q.overlap T, f x = -S.1 x)

/-- Free (non-pinned) case: through-node solution returned by the exterior. -/
structure SendG (T : ℝ) (f g : Hy MeanFn) : Prop where
  regular : TameOn H.ω.sub (H.q.c.diamond (15 * H.L)) g
  eqn : Ev (∀ x ∈ H.q.c.diamond T, H.q.c.mean g x = f x)

/-- Regular phase change on one side. -/
structure PhaseAt (T : ℝ) (S : Hy View) (s : Half) (g : Hy MeanFn) (ψ : Hy PhaseFn) : Prop where
  regular : TameOn H.ω.sub (H.q.overlap T ∩ H.q.lane s 12) ψ
  eqn : Ev (∀ x ∈ H.q.overlap T ∩ H.q.lane s 10,
    H.q.c.D (H.q.c.φ s) ψ x + H.q.c.h (H.q.c.φ s) g x = -S.2.1 x)

/-- Regular oscillatory wave on one side. The last field says that a
point carrying nonzero amplitude must have infinitesimal lane label. -/
structure Plume (T : ℝ) (n : ℕ) (s : Half) (B : Hy WaveFn) : Prop where
  regular : TameOn H.ω.sub {z | z.1 ∈ H.q.overlap T} B
  musical : ∃ m : ℕ, Ev (∀ x ∈ H.q.overlap T, Musical m n (fun t => B (x,t)))
  support (z : Hy (V 4 × ℝ)) : Ev (z.1 ∈ H.q.overlap T) → Ev (B z ≠ 0) →
    ∃ l : Hy Label, Near (𝓝 0) (H.q.size l) ∧ Ev (H.q.On s l z.1)

/-- Oscillatory wave change solving the inhomogeneous transport. -/
structure WaveDriven (T : ℝ) (n : ℕ) (S : Hy View) (s : Half) (B : Hy WaveFn) : Prop where
  reg : Plume H T n s B
  eqn : Ev (∀ z : V 4 × ℝ, z.1 ∈ H.q.overlap T ∩ H.q.lane s 10 →
    H.q.c.W (H.q.c.φ s) B z = -S.2.2 z)

/-- Outgoing wave change solving homogeneous transport. -/
structure WaveFree (T : ℝ) (n : ℕ) (B : Hy WaveFn) : Prop where
  reg : Plume H T n .out B
  eqn : Ev (∀ z : V 4 × ℝ, z.1 ∈ H.q.overlap T ∩ H.q.lane .out 10 →
    H.q.c.W (H.q.c.φ .out) B z = 0)

end

lemma Plume.off {H : Harbor} {T n s} {B : Hy WaveFn} (h : Plume H T n s B)
    {a : ℝ} (ha : 0 < a) :
    Ev (∀ z : V 4 × ℝ, z.1 ∈ H.q.overlap T → z.1 ∉ H.q.lane s a → B z = 0) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hn => ?_
  by_contra he
  obtain ⟨l, hl, hm⟩ := h.support z hz (ev_not.mpr he)
  apply ev_not.mp hn
  filter_upwards [hm, hl.mem (Iio_mem_nhds ha)] with i hm h using ⟨l, hm, h⟩

/-! ## Pressure and increments -/

def Pressure (q : Inlet) (T : ℝ) (W : WaveFn) (Z : Density) (B : WaveFn) : Prop :=
  ∀ x ∈ q.overlap T, ∀ l, q.On .out l x → q.size l < 10 →
    lorOK (q.c.base x) (q.c.k .out x) (firstHarmonic B x) ∧
    intensity (q.c.base x) (firstHarmonic W x) (firstHarmonic B x) =
      q.flux x * Z l

/-- Outgoing wave message produced when the phases are corrected at a
vertex in the pinned case. It's polynomial in log; the prescribed
density does not depend on log. -/
structure Emits (H : Harbor) (T : ℝ) (W : Hy WaveFn) (Z : Hy Density)
    (B : Hy (ℝ → WaveFn)) : Prop where
  poly : ∃ d : ℕ, Ev (P1 d B)
  wave (r : ℝ) : WaveFree H T 1 (B r)
  pressure (r : ℝ) : Ev (Pressure H.q T W Z (B r))

def meanMove (q : Inlet) (n : ℕ) (g : MeanFn) (ψb ψo : PhaseFn) (b : ℝ) : View :=
  (b^n • g, b^n • combine q ψb ψo, 0)

def pinMove (q : Inlet) (n : ℕ) (w : MeanFn) (ψb ψo : PhaseFn) (B : ℝ → WaveFn) (b : ℝ) : View :=
  (b^n • w, b^n • combine q ψb ψo, b^(n-1) • B (Real.log b))

/-! ## Ensemble and exchange -/

abbrev Slot (I : Type) := I × Bool

abbrev Multi (I X : Type) := Slot I → X

/-- A slot of the ensemble. The Bool channel can be taken standard. -/
structure HSlot (I : Type) where
  idx : Hy I
  bit : Bool

section

variable {I : Type}

def HSlot.val (q : HSlot I) : Hy (Slot I) := (q.idx, q.bit)

theorem HSlot.surj (s : Hy (Slot I)) : ∃ q : HSlot I, Ev (s = q.val) := by
  have : Ev (s.2 = true ∨ s.2 = false) := Ev.of_forall (by intro; cases s.2 <;> simp)
  cases ev_or.mp this with
  | inl h => exact ⟨⟨s.1, true⟩, h.mono fun h => Prod.ext rfl h⟩
  | inr h => exact ⟨⟨s.1, false⟩, h.mono fun h => Prod.ext rfl h⟩

theorem ev_slot {P : Hy (Slot I → Prop)} :
    Ev (∀ s, P s) ↔ ∀ q : HSlot I, Ev (P q.val) := by
  refine ⟨fun h q => h.all _, fun h => ev_forall.mpr fun s => ?_⟩
  obtain ⟨q,e⟩ := HSlot.surj s
  filter_upwards [h q,e] with _ h e
  exact e.symm ▸ h

end

structure Board (I : Type) where
  uses : I → Prop
  inlet : I → Inlet

structure Venue (I : Type) where
  board : Hy (Board I)
  «ω» : Scale
  L : ℝ

namespace Venue

variable {I : Type} (v : Venue I)

def harbor (i : Hy I) : Harbor where
  q := v.board.inlet i
  L := v.L
  «ω» := v.ω

def Used (i : Hy I) : Prop := Ev (v.board.uses i)

def Live (q : HSlot I) : Prop := v.Used q.idx

def set (uses : Hy (I → Prop)) : Venue I :=
  {v with board := {v.board with uses := uses}}

end Venue

structure Delivery where
  w : MeanFn
  pole : MeanFn
  z : Density
  ψ : PhaseFn

/-- Interior receipt rule: T, f, ψp, delivery. -/
abbrev Receipt := ℝ → Hy MeanFn → Hy PhaseFn → Hy Delivery → Prop

/-- Exterior exchange: T, f, postcondition. -/
abbrev Exchange (I : Type) :=
  ℝ → Hy (Multi I MeanFn) → (Hy (Multi I Delivery) → Prop) → Prop

/-- Compatibility of an exchange rule with interior receipt rules.
`special` can encode a border-test case at row 4; in this case the
strategy must respect a zero-input prescription. -/
def Mediates {I : Type} (v : Venue I) (special : Prop)
    (ρ : HSlot I → Receipt) (χ : Exchange I) : Prop :=
  ∀ T, Range v.L T →
    ∀ (f : Hy (Multi I MeanFn)) (ψp : Hy (Multi I PhaseFn))
      (post : Hy (Multi I Delivery) → Prop),
    (∀ q : HSlot I, v.Live q →
      TameOn v.ω.sub ((v.board.inlet q.idx).c.diamond T) (f q.val)) →
    (∀ q : HSlot I, v.Live q →
      TameOn v.ω.sub ((v.board.inlet q.idx).overlap T ∩ (v.board.inlet q.idx).lane .back 12)
        (ψp q.val)) →
    (special → ∀ q : HSlot I, v.Live q → Ev (f q.val = 0 ∧ ψp q.val = 0)) →
    χ T f post →
    ∃ d : Hy (Multi I Delivery),
      post d ∧ ∀ q : HSlot I, v.Live q → ρ q T (f q.val) (ψp q.val) (d q.val)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games
