module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Mask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak

/-!
# Reading an energy graph from a phase Hamiltonian

`top N H` selects the shell by proximity to the graph `N`; `H` is the
Hamiltonian on extended phase. Even for Hamiltonians computed using various
truncations we can take the shell exactly (at a zoom). This helps with
precision bookkeeping: discrepancies already known at some price, even an
extremely high one, can be used directly without converting precision
conventions. In particular we don't need the nominal graph to be accurate
at that price.

We work on all of `band` and can continue by homogeneity if the Euler
equation holds at zeros. The API is specified here; see `ShellTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section

open ZoomCalc Ultra

abbrev Full (R : Type) := (Fin 4 → R) × (Fin 4 → R)
abbrev FullFn (R : Type) := Full R → R

/-- Renderer. Uses a scale for reading the approximate inverse slope.
Replay a fixed point computation in real scalars. -/
@[expose] def topR (s : ℝ) (N : Fn ℝ) (H : FullFn ℝ) (z : Pt ℝ) : ℝ :=
  let n := -N z
  let put := fun τ => (z.1, Fin.cons τ z.2)
  let slope := Render.difZ s H (put n) (0, Pi.single 0 1)
  show ℝ from -(Render.fixed (fun τ => τ - H (put τ) / slope) n)

section
variable [Zoom]

@[expose] def fullBand : Set (Full K) := {u | ExactPrice 0 u.2}

@[expose] def dτ (H : FullFn K) (u : Full K) : K := OpticK.dp H u 0

open Classical in
def selectZero (n : K) (ok : K → Prop) : K :=
  if h : ∃ τ, ok τ ∧ ∀ t, ok t → |τ - n| ≤ |t - n|
  then h.choose else n

theorem selectZero_eq (n : K) (ok : K → Prop) {t : K}
    (ht : ok t) (hs : ∀ u, ok u → u ≠ t → |t - n| < |u - n|) :
    selectZero n ok = t := by
  classical
  unfold selectZero
  have h : ∃ τ, ok τ ∧ ∀ u, ok u → |τ - n| ≤ |u - n| := by
    refine ⟨t, ht, fun u hu => ?_⟩
    by_cases e : u = t
    · exact e ▸ le_rfl
    exact (hs u hu e).le
  rw [dite_eq_left h]
  exact of_not_not fun hne =>
    (hs _ h.choose_spec.1 hne).not_ge (h.choose_spec.2 _ ht)

@[expose] def len (z : Pt K) := K.sqrt (z.2 ⬝ᵥ z.2)

@[expose] def onBand (N : Fn K) (H : FullFn K) (z : Pt K) : K :=
  -selectZero (-N z) (fun τ => Price 0 τ ∧ H (hang z τ) = 0)

open Classical in
/-- Energy graph selected using the nominal `N`.
We specify a homogeneous extension when outside `band`. -/
def top (N : Fn K) (H : FullFn K) (z : Pt K) : K :=
  if z ∈ band then onBand N H z
  else len z * onBand N H (zoom (len z)⁻¹ z)

section
variable {N : Fn K} {H : FullFn K} {z : Pt K}

theorem top_on (h : z ∈ band) : top N H z = onBand N H z := ite_eq_left h

theorem top_off (h : z ∉ band) :
    top N H z = len z * onBand N H (zoom (len z)⁻¹ z) := ite_eq_right h

/-- In particular proves equivariance for corresponding nominal
energies and values of Hamiltonians. -/
theorem top_congr {z' : Pt K} {N' : Fn K} {H' : FullFn K}
    (hz : z ∈ band) (hz' : z' ∈ band)
    (hn : N z = N' z') (hh : ∀ τ, Price 0 τ → H (hang z τ) = H' (hang z' τ)) :
    top N H z = top N' H' z' := by
  rw [top_on hz, top_on hz']
  unfold onBand
  have h : (fun τ => Price 0 τ ∧ H (hang z τ) = 0) =
      (fun τ => Price 0 τ ∧ H' (hang z' τ) = 0) :=
    funext fun _ => propext (and_congr_right fun ht => by rw [hh _ ht])
  rw [hn, h]

end

/-- Conditions for solving the shell. -/
structure Shell (w : ℝ) (N : Fn K) (H : FullFn K) : Prop where
  pos : 0 < w
  hol_N (z) : z ∈ band → Hol N (disc w z)
  lifts_N : LiftsOn N band
  paid_N : Paid 0 N
  hol (u) : u ∈ fullBand → Hol H (disc w u)
  lifts : LiftsOn H fullBand
  price (u) : u ∈ fullBand → Price (-w) (H u)
  residual (z) : z ∈ band → Price (10*w) (H (shell N z))
  slope (z) : z ∈ band → ExactPrice 0 (dτ H (shell N z))

/-- Homogeneity premise. -/
@[expose] def Central (H : FullFn K) : Prop :=
  ∀ u ∈ fullBand, H u = 0 → difZ H u (OpticK.euler u) = 0

/-- To compare on a whole tube (e.g. even between constructions at
extremely different widths), have control of the slope there. -/
@[expose] def Transverse (N : Fn K) (H : FullFn K) (z : Pt K) : Prop :=
  ∀ τ, High 0 (τ + N z) → High 0 (dτ H (hang z τ) - dτ H (shell N z))

/-- Properties of the selected graph. -/
structure TopLaws (w : ℝ) (N : Fn K) (H : FullFn K) : Prop where
  zero {z} : z ∈ band → H (shell (top N H) z) = 0
  slope {z} : z ∈ band → ExactPrice 0 (dτ H (shell (top N H) z))
  near : Paid (10*w) (top N H - N)
  paid : Paid 0 (top N H)
  hol {z} : z ∈ band → Hol (top N H) (disc (10*w) z)
  lifts : LiftsOn (top N H) band
  price_iff {z τ e} : z ∈ band → Price (5*w) (τ + N z) →
    (Price e (τ + top N H z) ↔ Price e (H (hang z τ)))
  transverse_iff {z τ e} : z ∈ band → Transverse N H z → High 0 (τ + N z) →
    (Price e (τ + top N H z) ↔ Price e (H (hang z τ)))
  conic : Central H → Conic (top N H)
  renders {n : Hy (Fn ℝ)} {r : Hy (FullFn ℝ)} {s : Hy ℝ} {d : ℝ} {σ : K} :
    ModelsOn N n band → ModelsOn H r fullBand →
    Reads σ s → ExactPrice d σ → w ≤ d →
    ModelsOn (top N H) (topR s n r) band

/-! Joint regularity in one free parameter. -/

@[expose] def familyFull : Set (K × Full K) := {x | x.2 ∈ fullBand}

structure ShellGroup (w : ℝ) (N : K → Fn K) (H : K → FullFn K) : Prop where
  at_v (v) : Shell w (N v) (H v)
  hol_N (x) : x ∈ familyBand → Hol (Function.uncurry N) (disc w x)
  lifts_N : LiftsOn (Function.uncurry N) familyBand
  hol (x) : x ∈ familyFull → Hol (Function.uncurry H) (disc w x)
  lifts : LiftsOn (Function.uncurry H) familyFull

structure TopGroupLaws (w : ℝ) (N : K → Fn K) (H : K → FullFn K) : Prop where
  hol {x} : x ∈ familyBand →
    Hol (Function.uncurry (fun v => top (N v) (H v))) (disc (10*w) x)
  lifts : LiftsOn (Function.uncurry (fun v => top (N v) (H v))) familyBand

end

/-- Energy graph reading, rendering and joint variation. -/
class ShellTheory : Prop where
  top_laws [Zoom] {w N H} : Shell w N H → TopLaws w N H
  top_group [Zoom] {w N H} : ShellGroup w N H → TopGroupLaws w N H

variable [ShellTheory] [Zoom]

theorem Shell.laws {w N H} : Shell w N H → TopLaws w N H := ShellTheory.top_laws

theorem ShellGroup.laws {w N H} : ShellGroup w N H → TopGroupLaws w N H := ShellTheory.top_group

theorem ShellGroup.joint {w N H} (h : ShellGroup w N H) (hc : ∀ v, Central (H v)) :
    Joint (10*w) (fun v => top (N v) (H v)) where
  nonneg := mul_nonneg (by norm_num) (h.at_v 0).pos.le
  conic v := (h.at_v v).laws.conic (hc v)
  hol _ := h.laws.hol
  lifts := h.laws.lifts
  paid v := (h.at_v v).laws.paid.mono
    (neg_nonpos_of_nonneg (mul_nonneg (by norm_num) (h.at_v v).pos.le))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
