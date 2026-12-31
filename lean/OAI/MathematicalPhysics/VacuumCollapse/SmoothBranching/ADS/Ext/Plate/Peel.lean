module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI

/-!
# Carrying the optical plate

Interface for an averaging step at the level where we compare shells.
See also `Plate` (`S` mixed generator; `H` reference graph)
and `Theory` for reading it.

* **Carrying**: the Hamiltonian homotopy is on spatial energy graphs. Suppose
  `L` is the energy and `G` generates the change along parameter `s`, so ideally
  `ds L = drift L G`. We carry the plate along by transporting the physical end
  by the Hamiltonian flow of `G`. Importantly we can propagate even very high
  precision, locally in physical phase space. (A new flow has tiny motion; the
  motion already built into the plate may be much larger.)
* **Editing on the reference side**: precomposition variant.
* **Peeling**: what if the homotopy is on *extended* phase space? Then use
  `top`, restrict the generator to the energy graph, and carry as before.
  This also handles restricted precision, as needed for finite truncations or
  localization to angular sets.

Our theorem statements here concern one such step. In the application it's
crucial to work backward through layers and through truncations, and there's
quite a lot of geometry for assessing precision in these operations, here left
fully abstract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section

open ZoomCalc Ultra

section
variable [Zoom]

/-! ## Homotopy vocabulary -/

@[expose] def strip : Set (K × Pt K) := {x | Price 0 x.1 ∧ x.2 ∈ band}

@[expose] def sphere : Set (Pt K) := {z | z.2 ⬝ᵥ z.2 = 1}

@[expose] def ds {A : Type} (f : K → A → K) (s : K) (z : A) : K :=
  difZ (fun b => f b z) s 1

/-- Discrepancy in a spatial graph homotopy. `L` the energy, `G` the generator. -/
@[expose] def error (L G : Family K) (s : K) (z : Pt K) : K :=
  ds L s z - drift (L s) (G s) z

/-- A regular family with parameter in the price-zero ring. -/
structure Stream (w m : ℝ) (F : Family K) : Prop where
  conic (s : K) : Price 0 s → Conic (F s)
  hol (x) : x ∈ strip → Hol (Function.uncurry F) (disc w x)
  lifts : LiftsOn (Function.uncurry F) strip
  paid (s : K) : Price 0 s → Paid m (F s)

theorem Stream.mono {w m w' m' : ℝ} {F : Family K}
    (h : Stream w m F) (hw : w ≤ w') (hm : m' ≤ m) : Stream w' m' F :=
  ⟨h.conic, fun x hx => (h.hol x hx).mono (disc_anti hw),
    h.lifts, fun s hs => (h.paid s hs).mono hm⟩

theorem Stream.regular {w m : ℝ} {F : Family K}
    (h : Stream w m F) (hw : 0 ≤ w) (hm : -w ≤ m)
    {s} (hs : Price 0 s) : Regular w (F s) where
  nonneg := hw
  conic := h.conic _ hs
  hol z hz := (h.hol (s,z) ⟨hs, hz⟩).comp ((Hol.const s).pair .id) (fun _ hx => by
    rw [disc_prod]
    exact ⟨by simp, hx⟩)
  lifts := h.lifts.comp ((LiftsOn.const s).pair .id) (fun _ hx => ⟨hs, hx⟩)
  paid := (h.paid _ hs).mono hm

theorem Regular.stream {w : ℝ} {f : Fn K} (h : Regular w f) :
    Stream w (-w) (fun _ => f) where
  conic _ _ := h.conic
  hol x hx := h.joint.hol x hx.2
  lifts := h.joint.lifts.mono (fun _ hx => hx.2)
  paid _ _ := h.paid

theorem Stream.add {w m : ℝ} {F G : Family K} (h : Stream w m F) (k : Stream w m G) :
    Stream w m (F + G) where
  conic s hs z hz r hr := by
    simp only [Pi.add_apply]
    rw [h.conic s hs hz hr, k.conic s hs hz hr, mul_add]
  hol _ hx := (h.hol _ hx).add (k.hol _ hx)
  lifts := h.lifts.add k.lifts
  paid _ hs := (h.paid _ hs).add (k.paid _ hs)

/-- Uncurrying an additional parameter (e.g. phase angle). -/
@[expose] def unpack {A : Type} (F : K → K → A → K)
    (x : K × K × A) : K := F x.1 x.2.1 x.2.2

@[expose] def strips : Set (K × K × Pt K) := {x | x.2 ∈ strip}

/-- Family `F v s` (v arbitrary, `s` price zero). -/
structure Streams (w m : ℝ) (F : K → Family K) : Prop where
  conic (v s : K) : Price 0 s → Conic (F v s)
  hol (x) : x ∈ strips → Hol (unpack F) (disc w x)
  lifts : LiftsOn (unpack F) strips
  paid (v s : K) : Price 0 s → Paid m (F v s)

theorem Streams.at_v {w m : ℝ} {F : K → Family K} (h : Streams w m F) (v : K) :
    Stream w m (F v) where
  conic := h.conic _
  hol x hx := (h.hol (v,x) hx).comp ((Hol.const v).pair .id) (fun _ hy => by
    rw [disc_prod]
    exact ⟨by simp, hy⟩)
  lifts := h.lifts.comp ((LiftsOn.const v).pair .id) (fun _ hx => hx)
  paid := h.paid _

theorem Streams.mono {w m w' m' : ℝ} {F : K → Family K}
    (h : Streams w m F) (hw : w ≤ w') (hm : m' ≤ m) : Streams w' m' F :=
  ⟨h.conic, fun x hx => (h.hol x hx).mono (disc_anti hw),
    h.lifts, fun v s hs => (h.paid v s hs).mono hm⟩

/-! ## Carrying -/

namespace Carry

variable (U : Fn K) (G : Family K) (a b : K)

@[expose] def advect (G : Family K) (a b : K) (z : Pt K) : Pt K :=
  drop (flowZ (fun s => OpticK.X (G s ∘ drop)) a (hang z 0) b)

@[expose] def remix (z : Pt K) : Pt K :=
  (z.1, (advect G a b (dst U z)).2)

/-- Degree one generator from the displacement. -/
@[expose] def action (z : Pt K) : K :=
  let y := advect G a b (dst U (OpticK.nearInv (remix U G a b) z))
  z.2 ⬝ᵥ ksp (y.1 - z.1)

/-- Using homogeneous extension so the computation need only be
verified in the band. -/
def padded (z : Pt K) : K := len z * action U G a b (zoom (len z)⁻¹ z)

theorem padded_eq (z : Pt K) :
    padded U G a b z = len z * action U G a b (zoom (len z)⁻¹ z) := by unfold padded; rfl

end Carry

/-- Carry the plate on the physical side only. -/
@[expose] def carry (p : Plate K) (G : Family K) (a b : K) : Plate K :=
  ⟨Carry.padded p.S G a b, p.H⟩

/-- Fit through a disc (and with the fit propagation known solely on
the unit shell) are both useful. -/
structure Carried (w m : ℝ) (p : Plate K) (G : Family K) (a : K) : Prop where
  valid {b} : Price 0 b → Valid w (carry p G a b)
  stream : Stream w (-w) (fun s => (carry p G a s).S)
  initial {z} : z ∈ slit → (carry p G a a).S z = p.S z
  ode {s z} : Price 0 s → z ∈ slit →
    ds (fun s => (carry p G a s).S) s z = G s (dst (carry p G a s).S z)
  change_S {b} : Price 0 b → Paid (m - 10*w) ((carry p G a b).S - p.S)
  change_target {b} : Price 0 b → Paid (m - 10*w) ((carry p G a b).target - p.target)
  kept {b z} : Price 0 b → z ∈ slit →
    (∀ s, Price 0 s → ∀ᶠ x in nhdsZ (dst p.S z), G s x = 0) →
    (carry p G a b).S z = p.S z
  fits {L : Family K} {b z d e} :
    Price 0 b → z ∈ band → 0 ≤ d → d ≤ m - 10*w →
    LiftsOn (Function.uncurry L) strip →
    (∀ x ∈ strip, HolAt (Function.uncurry L) x) →
    (∀ s, Price 0 s → ∀ y ∈ disc d z, Price e (error L G s y)) →
    Fits p (L a) e (disc d z) →
    Fits (carry p G a b) (L b) e (disc d z)
  fits_sphere {L : Family K} {u r b z d e} :
    Price 0 b → z ∈ sphere → 0 ≤ d → d ≤ m - 10*w →
    Stream u r L →
    (∀ s, Price 0 s → ∀ y ∈ sphere ∩ disc d z, Price e (error L G s y)) →
    Fits p (L a) e (sphere ∩ disc d z) →
    Fits (carry p G a b) (L b) e (sphere ∩ disc d z)

end

class CarryTheory : Prop where
  carried [Zoom] {w m p G a} :
    0 < w → 100*w ≤ m → Valid w p → Stream w m G → Price 0 a →
    Carried w m p G a
  carry_equiv [Zoom] {w m p q G L a b t θ} :
    0 < w → 100*w ≤ m → Price 0 a → Price 0 b →
    Valid w p → Valid w q → Stream w m G → Stream w m L →
    Like t θ p.S q.S →
    (∀ s, Price 0 s → Like t θ (G s) (L s)) →
    Like t θ (carry p G a b).S (carry q L a b).S
  carry_works [Zoom] {w m P G a b} :
    0 < w → 100*w ≤ m → Price 0 a → Price 0 b →
    Works w P → Streams w m G →
    Works w (fun v => carry (P v) (G v) a b)
  carry_streams [Zoom] {w m P G a} :
    0 < w → 100*w ≤ m → Price 0 a → Works w P → Streams w m G →
    Streams w (-w) (fun v s => (carry (P v) (G v) a s).S)

export CarryTheory (carried carry_equiv carry_works carry_streams)

/-! ## Editing on the reference side -/

section
variable [Zoom]

/-- Given a reference edit by a flow from `a` to `b`, we go
*backward* through the flow, conjugating it into a motion on the
physical side. -/
@[expose] def precompose (p : Plate K) (G : Family K) (a b : K) (H : Fn K) : Plate K :=
  ⟨(carry p (fun s => G s ∘ p.back) b a).S, H⟩

structure Precomposed (w m : ℝ) (p : Plate K) (G : Family K) (a b : K) (L : Family K) :
    Prop where
  valid : Valid w (precompose p G a b (L b))
  change_S : Paid (m - 10*w) ((precompose p G a b (L b)).S - p.S)
  kept {z} : z ∈ slit →
    (∀ s, Price 0 s → ∀ᶠ x in nhdsZ (src p.S z), G s x = 0) →
    (precompose p G a b (L b)).S z = p.S z
  equiv {t θ} : Like t θ p.S p.S → (∀ s, Price 0 s → Like t θ (G s) (G s)) →
    Like t θ (precompose p G a b (L b)).S (precompose p G a b (L b)).S
  target {e} :
    (∀ s, Price 0 s → Paid e (error L G s)) →
    Paid e ((precompose p G a b (L b)).target - p.target)
end

class PrecomposeTheory : Prop where
  precomposed [Zoom] {w m p G a b L} :
    0 < w → 100*w ≤ m → Price 0 a → Price 0 b →
    Valid w p → Stream w m G → Stream w (-w) L →
    (∀ z ∈ band, L a z = p.H z) →
    Precomposed w m p G a b L

export PrecomposeTheory (precomposed)

/-! ## Peeling

Only a reduction lemma is needed: from the extended homotopy obtain
a generator and energy in the form required for carrying. -/

section
variable [Zoom]

@[expose] def strip4 : Set (K × Full K) := {x | Price 0 x.1 ∧ x.2 ∈ fullBand}
@[expose] def strips4 : Set (K × K × Full K) := {x | x.2 ∈ strip4}

/-- Extended homotopy with a selected energy shell. -/
structure Peels (w m : ℝ) (N : Family K) (H J : K → FullFn K) : Prop where
  shell (s) : Price 0 s → Shell w (N s) (H s)
  hol_N (x) : x ∈ strip → Hol (Function.uncurry N) (disc w x)
  hol_H (x) : x ∈ strip4 → Hol (Function.uncurry H) (disc w x)
  hol_J (x) : x ∈ strip4 → Hol (Function.uncurry J) (disc w x)
  lifts_N : LiftsOn (Function.uncurry N) strip
  lifts_H : LiftsOn (Function.uncurry H) strip4
  lifts_J : LiftsOn (Function.uncurry J) strip4
  price (s) : Price 0 s → ∀ u ∈ fullBand, Price m (J s u)
  euler_H (s) : Price 0 s → Central (H s)
  euler_J (s) : Price 0 s → ∀ u ∈ fullBand, difZ (J s) u (OpticK.euler u) = J s u

/-- Read the generator on the graph, extended homogeneously. -/
@[expose] def limitTo (E : Fn K) (J : FullFn K) (z : Pt K) : K :=
  len z * J (shell E (zoom (len z)⁻¹ z))

@[expose] def error4 (H J : K → FullFn K) (s : K) (u : Full K) : K :=
  ds H s u + OpticK.br (J s) (H s) u

@[expose] def energy (N : Family K) (H : K → FullFn K) (s : K) : Fn K :=
  top (N s) (H s)

@[expose] def generator (N : Family K) (H J : K → FullFn K) (s : K) : Fn K :=
  limitTo (energy N H s) (J s)

/-- From extended homotopy to spatial graph homotopy.
`CarryTheory` can now be used with `generator` and `energy`. -/
structure Reduced (w m : ℝ) (N : Family K) (H J : K → FullFn K) : Prop where
  stream_energy : Stream (100*w) 0 (energy N H)
  stream_generator : Stream (100*w) m (generator N H J)
  on_band {s z} : Price 0 s → z ∈ band →
    generator N H J s z = J s (shell (energy N H s) z)
  error_iff {s z e} : Price 0 s → z ∈ band →
    (Price e (error (energy N H) (generator N H J) s z) ↔
      Price e (error4 H J s (shell (energy N H s) z)))

structure PeelsGroup (w m : ℝ) (N : K → Family K) (H J : K → K → FullFn K) : Prop where
  at_v (v) : Peels w m (N v) (H v) (J v)
  hol_N (x) : x ∈ strips → Hol (unpack N) (disc w x)
  hol_H (x) : x ∈ strips4 → Hol (unpack H) (disc w x)
  hol_J (x) : x ∈ strips4 → Hol (unpack J) (disc w x)
  lifts_N : LiftsOn (unpack N) strips
  lifts_H : LiftsOn (unpack H) strips4
  lifts_J : LiftsOn (unpack J) strips4

end

class PeelTheory : Prop where
  reduced [Zoom] {w m N H J} : Peels w m N H J → Reduced w m N H J
  reduced_group [Zoom] {w m N H J} : PeelsGroup w m N H J →
    Streams (100*w) 0 (fun v => energy (N v) (H v)) ∧
    Streams (100*w) m (fun v => generator (N v) (H v) (J v))

export PeelTheory (reduced reduced_group)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
