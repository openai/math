module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

/-!
# Geometry for probes

Cd3, Hj, Xp. For each ray carrying a probe (station metric wave) we specify
a **pose** with an ordinary beam, vertex, event and phase reparameterization.

* Pose uses chamber I of the **site** shell, at specific lifts (time runs
  over ℝ) and past-raising momentum convention.
* We may use two poses together (`Pair`) if they avoid one another's vertex,
  including echoes, and have separated past labels. Multiple meetings between
  the rays aren't ruled out.
* Probe spread `tube`: emits from nearby vertices on nearby rays (and all
  echoes). Also contains an open ball around the vertex, for the wave's
  focusing core. Can accumulate at the red ray; outside the tube, we don't
  require a uniform neighborhood of quiet.
* `Window`: local observation window where the single wave is regular and
  takes WKB form; can be chosen before final narrowing of the tubes. Includes
  deterministic local description (`Emits`) of the carrier phase.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Bichar SmoothBranching.Geometry Cal SmoothBranching.Stab SmoothBranching.Stab.Port
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

structure Pose where
  z : V 4
  p : V 3
  f : ℝ → ℝ
  e : V 4

namespace Pose

def source (l : Pose) : Sky := (l.z, l.p)

variable (r : ℝ) (s : Shell) (l m : Pose)

abbrev reaches := ReachI s l.z l.p

structure Valid (φ : Farm) (r : ℝ) (s : Shell) (l : Pose) : Prop where
  strict : rad (sp l.z) < φ.rho
  beam : Beam φ s l.z l.p
  clear : ClearX r s l.z l.p
  cd : ContDiff ℝ ∞ l.f
  pos : 0 < deriv l.f 0
  event : l.reaches s l.e
  ne : l.e ≠ l.z
  gap : s.sheet.gap l.e ≤ 0

def step (k : ℤ) : V 4 := tx (k * s.P) 0

def label : ℝ → V 3 :=
  s.sheet.labelAt s.i (l.z 0) (sp l.z, l.p)

/-- Pair condition for the wave construction. -/
structure Pair : Prop where
  labels (k : ℤ) : l.label s 0 ≠ m.label s (k * s.P)
  left (k : ℤ) : ¬l.reaches s (m.z + step s k)
  right (k : ℤ) : ¬m.reaches s (l.z + step s k)

/-- Rays (including echoes) do not meet. -/
def Apart : Prop :=
  ∀ k : ℤ, ∀ x, l.reaches s x → ¬m.reaches s (x + step s k)

/-- A common event, no meetings elsewhere (even through E, even among echoes). -/
structure SingleHit : Prop where
  eq : l.e = m.e
  only {k : ℤ} {x : V 4} :
    ReachX r s l.z l.p x →
    ReachX r s m.z m.p (Real.exp (-(k * s.P)) • x) →
    k = 0 ∧ x = Cyl.ofI l.e

/-- Narrow footprint: rays launched near the source (Sky topology). -/
def stem (ε : ℝ) : Set (V 4) :=
  {x | ∃ w : Sky, dist w l.source < ε ∧ ReachI s w.1 w.2 x}

/-- Narrow tube, including echoes. -/
def tube (ε : ℝ) : Set (V 4) :=
  {x | ∃ k, x + step s k ∈ l.stem s ε}

def rate : ℝ :=
  l.source.cov s.i ⬝ᵥ sliceNormal (s.i l.z)

/-- Gradient of phase at a point on the ray. -/
def q (x : V 4) : V 4 :=
  (deriv l.f 0 / l.rate s) • (l.source.atTime s.i (x 0)).cov s.i

/-- Requested observation set along ray, away from vertex. -/
def look (δ : ℝ) : Set (V 4) :=
  insert l.e
    {x | l.reaches s x ∧ s.sheet.gap x ≤ 0 ∧ |x 0 - l.z 0| ∈ Icc δ δ⁻¹}

lemma event_mem_look (δ) : l.e ∈ l.look s δ :=
  mem_insert _ _

lemma stem_mono : Monotone (l.stem s) := by
  rintro _ _ h x ⟨w, hw, hx⟩
  exact ⟨w, hw.trans_le h, hx⟩

lemma tube_mono : Monotone (l.tube s) := by
  rintro _ _ h x ⟨k, hk⟩
  exact ⟨k, l.stem_mono s h hk⟩

@[simp] lemma step_zero : step s 0 = 0 := by simp [step]

lemma step_add (i j : ℤ) : step s (i + j) = step s i + step s j := by
  simp [step, add_mul, ← tx_add]

@[simp] lemma step_neg (i : ℤ) : step s (-i) = - step s i :=
  eq_neg_of_add_eq_zero_left (by rw [← step_add, neg_add_cancel, step_zero])

lemma stem_subset_tube (ε) : l.stem s ε ⊆ l.tube s ε := fun _ h => ⟨0, by simpa⟩

variable {s l m} {ε : ℝ} {x : V 4}

lemma reaches.stem (h : l.reaches s x) (hε : 0 < ε) : x ∈ l.stem s ε :=
  ⟨l.source, by simpa, h⟩

lemma reaches.tube (h : l.reaches s x) (hε : 0 < ε) : x ∈ l.tube s ε :=
  l.stem_subset_tube s ε (h.stem hε)

lemma add_mem_tube (h : x ∈ l.tube s ε) (i) : x + step s i ∈ l.tube s ε := by
  obtain ⟨k,hk⟩ := h
  exact ⟨-i+k, by simpa only [step_add, step_neg, add_assoc, add_neg_cancel_left]⟩

lemma Apart.symm (h : Apart s l m) : Apart s m l :=
  fun k _ h₁ h₂ => h (-k) _ h₂ (by rwa [step_neg, add_neg_cancel_right])

end Pose

/-- Shoot from the vertex with normal proper-time displacement,
spatial momentum as given. -/
def shoot (g : Met) (z : V 4) (b : ℝ × V 3 × ℝ) : V 4 :=
  let a : Sky := ((Node.drift g).flow 0 z b.1, b.2.1)
  (a.atTime g b.2.2).1

/-- Local criterion determining phase as a germ. -/
structure Emits (g : Met) (z : V 4) (p : V 3) (f : ℝ → ℝ)
    (φ : V 4 → ℝ) (x : V 4) : Prop where
  map : Filter.map (shoot g z) (𝓝 (0,p,x 0)) = 𝓝 x
  value : ∀ᶠ b in 𝓝 (0,p,x 0), φ (shoot g z b) = f b.1

section
variable {g : Met} {z x : V 4} {p : V 3} {f : ℝ → ℝ} {φ ψ : V 4 → ℝ}

lemma Emits.unique (h : Emits g z p f φ x) (k : Emits g z p f ψ x) :
    φ =ᶠ[𝓝 x] ψ := by
  rw [← h.map]
  exact eventually_map.mpr <| (h.value.and k.value).mono fun _ h => h.1.trans h.2.symm

lemma Emits.comp (h : Emits g z p f φ x) (c : ℝ → ℝ) :
    Emits g z p (c ∘ f) (c ∘ φ) x where
  map := h.map
  value := h.value.mono fun _ => congrArg c
end

/-- Regular observation window, carrying the phase. -/
structure Window where
  cloud : Set (V 4)
  phase : V 4 → ℝ

namespace Window

variable (s : Shell) (l : Pose) (δ : ℝ) (w : Window)

structure Ready : Prop where
  isOpen : IsOpen w.cloud
  cd {x} : x ∈ w.cloud → ContDiffAt ℝ ∞ w.phase x
  wav {x} : x ∈ w.cloud → Wav (s.i x) (grad w.phase x)
  rate : 0 < l.rate s
  cloud : l.look s δ ⊆ w.cloud
  emits {x} : x ∈ l.look s δ → Emits s.i l.z l.p l.f w.phase x
  value {x} : x ∈ l.look s δ → w.phase x = l.f 0
  grad {x} : x ∈ l.look s δ → grad w.phase x = l.q s x

variable {s l δ w} (h : Ready s l δ w)
include h

lemma Ready.event : l.e ∈ w.cloud := h.cloud (l.event_mem_look s δ)

lemma Ready.wav_q {x} (hx : x ∈ l.look s δ) : Wav (s.i x) (l.q s x) :=
  h.grad hx ▸ h.wav (h.cloud hx)

end Window

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
