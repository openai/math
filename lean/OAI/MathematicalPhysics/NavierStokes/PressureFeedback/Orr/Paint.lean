module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.SmoothBiases
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RunOps

/-!
# Active seats and geometry prices (slow and fast)

In `Scroll.Green` and `Song.Green` we can price geometry on
a shorter time interval than the full seat history. We need
only prices for values (`Light`), not also for their time
derivatives: use their evolution equations.

`Light.fill`: price energy completion on the active window.
`Air`: properties of lag (elapsed clock time, the key variable
in both slow and fast prescriptions).
-/

open OAI.Analysis.AsymptoticField
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

open Matrix
open scoped Matrix.Norms.Elementwise

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {k : Run X} {x : X} {a t : 𝓡}

variable {X₀ : ℕ → Type} [Model X X₀]

/-- Active seats; seats work on a possibly larger time domain,
in particular containing launch. -/
structure Scene (k : Run X) (s : X → Seat) (D : Set 𝓡) : Prop where
  run : k.Good
  active : k.time.dom ⊆ D
  seat : ∀ x ∈ k.land.dom, (s x).Good D

variable {s : X → Seat} {D : Set 𝓡} {P H : ℝ} {m : Mesh}

lemma Scroll.Green.stage {r : Scroll} (h : r.Green k D s m P H) : Scene k s D :=
  ⟨h.run, h.active, h.scene⟩

lemma Song.Green.stage {r : Song X} (h : r.Green k D s m P H) : Scene k s D :=
  ⟨h.run, h.active, h.scene⟩

/-! ## From prices on values to prices on time derivatives -/

namespace Light
variable (h : Light k a s H)
include h

section
variable [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]
variable (scene : Scene k s D)
include scene

lemma timedX : Timed k (fun p => (s p.2).X p.1) (H ^ 6) := by
  refine timed_of_hasDerivAt scene.run h.X_dir (by trop [h.one_lt])
    (fun _ hp => ((scene.seat _ hp.2).evolves_X (scene.active hp.1)).hasDerivAt) ?_
  jets [h.grad, h.X_dir, h.N]
  trop [h.one_lt]

lemma timedN : Timed k (fun p => (s p.2).N p.1) (H ^ 6) := by
  refine timed_of_hasDerivAt scene.run h.N (by trop [h.one_lt])
    (fun _ hp => ((scene.seat _ hp.2).evolves_N (scene.active hp.1)).hasDerivAt) ?_
  jets [h.grad, h.X_dir, h.N]
  trop [h.one_lt]

lemma timedD : Timed k (fun p => ((s p.2).shape p.1).D) (H ^ 6) := by
  refine timed_of_hasDerivAt scene.run h.D (by trop [h.one_lt])
    (fun _ hp => ((scene.seat _ hp.2).evolves_D (scene.active hp.1)).hasDerivAt) ?_
  jets [h.grad, h.X_dir, h.N, h.D]
  trop [h.one_lt]

lemma timedQ : Timed k (fun p => ((s p.2).shape p.1).Q) (H ^ 6) := by
  refine timed_of_hasDerivAt scene.run h.Q (by trop [h.one_lt])
    (fun _ hp => ((scene.seat _ hp.2).evolves_Q (scene.active hp.1)).hasDerivAt) ?_
  jets [h.grad, h.X_dir, h.N, h.Q]
  trop [h.one_lt]

lemma timediD : Timed k (fun p => ((s p.2).shape p.1).D⁻¹) (H ^ 8) :=
  MovingDomain.Duty.timed ((((h.timedD scene).bridge scene.run.ok).inv
    (fun _ hp => ((scene.seat _ hp.2).D_pos (scene.active hp.1)).ne')
    h.iD).mono (by trop [h.one_lt]))

lemma timediQ : Timed k (fun p => ((s p.2).shape p.1).Q⁻¹) (H ^ 8) :=
  MovingDomain.Duty.timed ((((h.timedQ scene).bridge scene.run.ok).inv
    (fun _ hp => ((scene.seat _ hp.2).Q_pos (scene.active hp.1)).ne')
    h.iQ).mono (by trop [h.one_lt]))

lemma timedd : Timed k
    (fun p => ((s p.2).shape p.1).η - ((s p.2).shape a).η) (H ^ 6) := by
  refine timed_of_hasDerivAt scene.run h.d (by trop [h.one_lt])
    (fun p hp => (((scene.seat _ hp.2).evolves_η (scene.active hp.1)).sub
      (.const ((s p.2).shape a).η)).hasDerivAt) ?_
  simp only [sub_zero, PlaneKinematics.Shape.r, div_eq_mul_inv]
  jets [h.Q, h.iD, h.X_dir, h.N, h.grad]
  trop [h.one_lt]

end

/-! ## Pricing completion -/

variable {c : 𝓡 × X → Components} {A : ℝ}

lemma duct (hc : MovingDomain.LineExtensionBound k.sheet c A) :
    MovingDomain.LineExtensionBound k.sheet (fun p => (s p.2).duct p.1 (c p)) (H ^ 4 * A) := by
  simp only [Seat.duct, Seat.tensor, div_eq_mul_inv]
  jets [h.X_dir, h.N, h.grad, h.iQ]
  trop [hc.nonneg, h.one_lt]

variable [ModelVectorSpace X X₀]

lemma fill_from (hk : k.Short) (ha : a ∈ k.time.dom)
    (hc : MovingDomain.LineExtensionBound k.sheet c A) {r : X → 𝓡}
      (hr : MovingDomain.LineExtensionBound k.land r A) :
    MovingDomain.LineExtensionBound k.sheet
      (fun p => (s p.2).fill a (fun t => c (t, p.2)) (r p.2) p.1) (H ^ 7 * A) := by
  simp only [Seat.fill, div_eq_mul_inv, Seat.tensor]
  jets [h.X_dir, h.N, h.Q, hk.prim ha (h.duct hc), hr.comp k.place,
    (h.iQ.comp (k.atTime ha)).comp k.place]
  trop [hc.nonneg, h.one_lt]

lemma fill (hk : k.Good) (ha : a ∈ k.time.dom) (hc : MovingDomain.LineExtensionBound k.sheet c A) :
    MovingDomain.LineExtensionBound k.sheet
      (fun p => (s p.2).fill a (fun t => c (t, p.2)) 0 p.1) (H ^ 7 * A) :=
  h.fill_from hk.short ha hc (r := fun _ => 0)
    ((LineExtensionBound.zero _).mono hc.nonneg)

end Light

/-! ## The lag coordinate -/

/-- Elapsed since the anchor. -/
def lag (s : X → Seat) (a : 𝓡) (p : 𝓡 × X) := (s p.2).time p.1 - (s p.2).time a

lemma Shift.veer {S : MovingDomain.Sheet X} {f W} (hf : Shift S f W) {v}
    (hr : MovingDomain.Ray S x v) :
    Veer (fun z => f (x + z • v)) W := by
  simpa [Veer] using hf _ _ hr

/-- Active geometry with anchor. -/
structure Air (k : Run X) (a : 𝓡) (s : X → Seat) (D : Set 𝓡) (H : ℝ) : Prop
    extends Scene k s D where
  start : a ∈ k.time.dom
  old : Light k a s H

lemma Shift.segment [ModelVectorSpace X X₀] {S : MovingDomain.Sheet X} {f : 𝓡 × X → 𝓡} {W}
    (n : NearlyInternalOn f (uIcc a t ×ˢ S.dom)) (span : ‖t - a‖ ≤ 1)
    (hs : ∀ u ∈ uIcc a t, Shift S (fun x => f (u, x)) W) {g}
    (he : EqOn g (fun x => intervalIntegral a t fun u => f (u, x)) S.dom) :
    Shift S g W := by
  intro x v hr
  have fee := LineExtensionBound.ci (S := MovingDomain.solo)
    (a := a) (b := t) (f := fun z u => f (u, x + z • v) - f (u, x))
    ((n.comp (by fun_prop) (fun _ hp => ⟨hp.2, hr.stays _ hp.1⟩)).sub
      (n.comp (by fun_prop) (fun _ hp => ⟨hp.2, hr.mem⟩)))
    (fun u hu => hs u hu x v hr)
  refine (fee.mono (mul_le_of_le_one_left (hs t right_mem_uIcc x v hr).nonneg span)).congr
    (fun z hz => ?_)
  rw [he (hr.stays z hz), he hr.mem]
  exact (intervalIntegral_sub (n.holdRight (hr.stays z hz)) (n.holdRight hr.mem)).symm

namespace Air

variable (h : Air k a s D H)
include h

variable {u : 𝓡}

lemma elapsed {p} (hp : p ∈ k.sheet.dom) :
    lag s a p = intervalIntegral a p.1 (fun t => ((s p.2).shape t).Q) :=
  (h.seat _ hp.2).elapsed (h.active h.start) (h.active hp.1)

lemma upper (hx : x ∈ k.land.dom) (ht : t ∈ k.time.dom) (hu : u ∈ k.time.dom) :
    ‖lag s a (t, x) - lag s a (u, x)‖ ≤ ‖t - u‖ * H := by
  rw [lag, lag, sub_sub_sub_cancel_right, (h.seat x hx).elapsed (h.active hu) (h.active ht)]
  have sub := h.run.ord.uIcc_subset hu ht
  exact norm_intervalIntegral_le ((h.old.Q.comp (k.row hx)).ni.mono sub) fun z hz =>
    h.old.Q.bound (x := (z, x)) ⟨sub hz, hx⟩

lemma lower (hx : x ∈ k.land.dom) (ht : t ∈ k.time.dom) (hu : u ∈ k.time.dom) :
    ‖t - u‖ ≤ H * ‖lag s a (t, x) - lag s a (u, x)‖ := by
  rw [lag, lag, sub_sub_sub_cancel_right]
  refine (h.seat x hx).time_lower (h.active hu) (h.active ht) h.old.Q.nonneg (fun z hz => ?_)
  have mem := h.run.ord.uIcc_subset hu ht hz
  have pos := (h.seat x hx).Q_pos (h.active mem)
  have bound : ‖((s x).shape z).Q⁻¹‖ ≤ H := h.old.iQ.bound (x := (z, x)) ⟨mem, hx⟩
  trop [norm_pos_iff.mpr pos.ne', bound]

lemma mono (hx : x ∈ k.land.dom) (ht : t ∈ D) (hu : u ∈ D) (hle : t ≤ u) :
    lag s a (t, x) ≤ lag s a (u, x) :=
  sub_le_sub_right ((h.seat x hx).time_mono ht hu hle) _

lemma order (hx : x ∈ k.land.dom) (ht : t ∈ k.time.dom) (hu : u ∈ k.time.dom) (hle : t ≤ u) :
    lag s a (t, x) ≤ lag s a (u, x) :=
  h.mono hx (h.active ht) (h.active hu) hle

lemma clock_deriv {p} (hp : p ∈ k.sheet.dom) :
    HasDerivAt (fun t => lag s a (t, p.2)) (((s p.2).shape p.1).Q) p.1 :=
  ((h.seat _ hp.2).time_deriv (h.active hp.1)).sub_const ((s p.2).time a)

variable [ModelVectorSpace X X₀]

/-- Pass a sharp price for variations at fixed time to lag. -/
lemma clock_shift {W} (hs : ∀ u ∈ k.time.dom,
    Shift k.land (fun x => ((s x).shape u).Q) W) (ht : t ∈ k.time.dom) :
    Shift k.land (fun x => lag s a (t, x)) W := by
  have sub := h.run.ord.uIcc_subset h.start ht
  exact Shift.segment (h.old.Q.ni.mono (fun _ hp => ⟨sub hp.1, hp.2⟩))
    (h.run.diameter _ h.start _ ht) (fun u hu => hs u (sub hu))
    (fun _ hx => h.elapsed ⟨ht, hx⟩)

lemma clock : MovingDomain.LineExtensionBound k.sheet (lag s a) H :=
  (h.run.prim h.start h.old.Q).congr (fun _ hp => h.elapsed hp)

lemma elapsed_time [FiniteDimensional 𝓡 X] : Timed k (lag s a) H :=
  ⟨h.clock, h.old.Q.congr (fun _ hp => (h.run.tick hp h.clock).unique (h.clock_deriv hp))⟩

end Air

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
