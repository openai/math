module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabS2API

/-!
# Single-chamber speakers

A `Speaker` holds outgoing-cylinder fields (extended over a whole spatial
torus to use the linear and nonlinear evolution theory):

* metric variables `u` for the `Reduced` chart; the physical metric has the
  extra $e^{2t}$ factor;
* gauge settings `p`. In the emission problem these are **fixed**, including
  the gauge target component.
* No delay feedback for this problem.

Major predicates:

* `Valid` on a set of times: regularity, slicing, strict inflow at radius
  0.12. `Vac`: physical vacuum and gauge within that radius.
* `CanEmit` for stationary models: spectral and bicharacteristic gaps.
  Vacuum not required to define this.

This package serves the launch-fixed fast emission step of PRS VI;
related to PRS II for the gauge and reduced operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set EAlg Micro Ha WJ
open PDE.Ein (Settings)
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

structure Speaker where
  u : Ground (Ten ℝ)
  p : Ground Settings
  deriving Inhabited

namespace Speaker

def sigma (z : V 4) : ℝ := 2 * z 0

/-- Shop for supported emissions in a fixed chamber. -/
def hall : Shop := ⟨univ, fun _ => outer 0.12, outerStencil⟩

/-- Bare actual machine. -/
def mkActual {I : Type} (L : Ground (LC I ℝ)) : Machine I :=
  ⟨L, .actual, 0, 0, .off⟩

variable (S : Speaker)

def phys (z : V 4) : Ten ℝ :=
  Reduced.phys (sigma z) (S.u.uncurry z)

/-- Environment parameter as a function of spacetime. -/
def env : V 4 → Reduced.Param := Reduced.params S.p.uncurry sigma 0 0

def state (z : V 4) : Reduced.Param × Jet1 (Ten ℝ) :=
  (S.env z, j1 S.u.uncurry z)

def state2 (z : V 4) : Reduced.Param × Jet2 (Ten ℝ) :=
  (S.env z, j2 S.u.uncurry z)

/-- Gauge. -/
def C (z : V 4) := Reduced.C (S.state z)

/-- Einstein tensor density. -/
def E (z : V 4) := ein 0 (j2 S.phys z)

/-- Reduced residual. -/
def F (z : V 4) := Reduced.form.resid (S.state2 z)

/-- Metric linearization. -/
def band : Machine SymIx := mkActual (Ground.curry (Reduced.form.lin ∘ S.state2))

/-- Subsidiary operator. -/
def cb : Machine Ix := mkActual (Ground.curry (Reduced.cw ∘ S.state))

/-- Operator on gauge vector fields. -/
def xb : Machine Ix := mkActual (Ground.curry (Reduced.xw ∘ S.state))

/-- Regular, sliceable, with the exterior strictly past at radius 0.12. -/
structure Valid (k : ℕ) (T : Set ℝ) : Prop where
  cd : S.u.Class k T
  pcd : S.p.Class k T
  per : S.u.Per T
  pper : S.p.Per T
  good : ∀ z : V 4, z 0 ∈ T → Reduced.Good (S.u.uncurry z)
  inflow : ∀ z : V 4, z 0 ∈ T → rad (sp z) = 0.12 →
    (Cone.ofSlice (met S.u z)).temporal (-grad (fun y => rad (sp y)) z)

/-- Physical vacuum and gauge, through the open chamber plus a little collar. -/
structure Vac (T : Set ℝ) : Prop where
  ein : ∀ z : V 4, z 0 ∈ T → rad (sp z) < 0.121 → S.E z = 0
  gauge : ∀ z : V 4, z 0 ∈ T → rad (sp z) < 0.121 → S.C z = 0

structure Periodic (P : ℝ) : Prop where
  u : Function.Periodic S.u P
  p : Function.Periodic S.p P

/-- Conditions for emission about a stationary model: cold through the range
of orders needed; spectral gap at the desired weight exponent; and auxiliary
uniqueness conditions (*no* fast modes in the subsidiary and gauge equations).
One also needs validity, periodicity and positivity bounds, kept separate. -/
structure CanEmit (k : ℕ) (P β : ℝ) : Prop where
  cold : ∀ s : ℕ, 32 ≤ s → s ≤ k → S.band.Cold hall P s 0
  gap : Green.Gap (hall.state 32 0) (S.band.monoMap hall P) (β * P)
  cb_zero : S.cb.Zero hall P 32 β
  cb_cold : S.cb.Cold hall P 32 0
  xb_zero : S.xb.Zero hall P 32 β

/-- Fast-mode dimension. -/
def rank (P β : ℝ) : ℕ :=
  Module.finrank ℝ (Green.Past (hall.state 32 0) (S.band.monoMap hall P) (β * P))

/-- Station with an emission gap. -/
structure Station (k : ℕ) (P β : ℝ) : Prop where
  period_ge : 1 ≤ P
  pos : 0 < β
  periodic : S.Periodic P
  valid : S.Valid k univ
  can : S.CanEmit k P β

abbrev Delta := Ground (Ten ℝ)

def advance (r : ℝ) : Speaker := ⟨S.u.advance r, S.p.advance r⟩

def plus (d : Delta) : Speaker := ⟨S.u + d, S.p⟩

def Supported {E : Type*} [Zero E] (T : Set ℝ) (v : Ground E) : Prop :=
  ∀ t ∈ T, ∀ x ∈ outer 0.12, v t x = 0

/-- Supported wave solving the *difference* of the reduced equations. -/
structure Plays (k : ℕ) (T : Set ℝ) (d : Delta) : Prop where
  supp : Supported T d
  cd : d.Class k T
  per : d.Per T
  good : ∀ z : V 4, z 0 ∈ T → Reduced.Good ((S.plus d).u.uncurry z)
  eqn : ∀ z : V 4, z 0 ∈ T → (S.plus d).F z = S.F z

/-- Physical emission. -/
structure Emits (k : ℕ) (T : Set ℝ) (d : Delta) : Prop where
  supp : Supported T d
  valid : (S.plus d).Valid k T
  vac : (S.plus d).Vac T

variable {S} {k l : ℕ} {T U : Set ℝ} {P β : ℝ} {d : Delta} {ι : Type*}

/-- Local convergence on the stated slab, i.e. at each point thereof. -/
structure Converge (k : ℕ) (L : Filter ι) (f : ι → Speaker) (S : Speaker) (T : Set ℝ) : Prop where
  u : TendsCOn k L (fun i => (f i).u.uncurry) S.u.uncurry {z | z 0 ∈ T}
  p : TendsCOn k L (fun i => (f i).p.uncurry) S.p.uncurry {z | z 0 ∈ T}

theorem Valid.mono (h : S.Valid k T) (s : U ⊆ T) : S.Valid k U :=
  ⟨h.cd.mono s, h.pcd.mono s, fun t ht => h.per t (s ht), fun t ht => h.pper t (s ht),
   fun z hz => h.good z (s hz), fun z hz => h.inflow z (s hz)⟩

theorem Valid.of_le (h : S.Valid k T) (s : l ≤ k) : S.Valid l T :=
  { h with cd := h.cd.of_le s, pcd := h.pcd.of_le s }

theorem Vac.mono (h : S.Vac T) (s : U ⊆ T) : S.Vac U :=
  ⟨fun z hz => h.ein z (s hz), fun z hz => h.gauge z (s hz)⟩

theorem CanEmit.of_le (h : S.CanEmit k P β) (s : l ≤ k) : S.CanEmit l P β :=
  { h with cold := fun i hi hi' => h.cold i hi (hi'.trans s) }

theorem Station.of_le (h : S.Station k P β) (s : l ≤ k) : S.Station l P β :=
  { h with valid := h.valid.of_le s, can := h.can.of_le s }

theorem Supported.mono {E : Type*} [Zero E] {v : Ground E}
    (h : Supported T v) (s : U ⊆ T) : Supported U v :=
  fun t ht => h t (s ht)

theorem Plays.mono (h : S.Plays k T d) (s : U ⊆ T) : S.Plays k U d :=
  ⟨h.supp.mono s, h.cd.mono s, fun t ht => h.per t (s ht),
   fun z hz => h.good z (s hz), fun z hz => h.eqn z (s hz)⟩

theorem Plays.of_le (h : S.Plays k T d) (s : l ≤ k) : S.Plays l T d :=
  { h with cd := h.cd.of_le s }

theorem Emits.mono (h : S.Emits k T d) (s : U ⊆ T) : S.Emits k U d :=
  ⟨h.supp.mono s, h.valid.mono s, h.vac.mono s⟩

theorem Emits.of_le (h : S.Emits k T d) (s : l ≤ k) : S.Emits l T d :=
  { h with valid := h.valid.of_le s }

variable {L : Filter ι} {f : ι → Speaker}

theorem Converge.of_le (h : Converge k L f S T) (s : l ≤ k) : Converge l L f S T :=
  ⟨fun z hz => (h.u z hz).of_le (by exact_mod_cast s),
   fun z hz => (h.p z hz).of_le (by exact_mod_cast s)⟩

theorem Converge.mono (h : Converge k L f S T) (s : U ⊆ T) : Converge k L f S U :=
  ⟨fun z hz => h.u z (s hz), fun z hz => h.p z (s hz)⟩

theorem Converge.reindex (h : Converge k L f S T)
    {κ : Type*} {G : Filter κ} {g : κ → ι} (hg : Filter.Tendsto g G L) :
    Converge k G (f ∘ g) S T :=
  ⟨fun z hz => (h.u z hz).reindex hg, fun z hz => (h.p z hz).reindex hg⟩

@[simp] theorem plus_zero (S : Speaker) : S.plus 0 = S := by simp [plus]

theorem emits_zero (hv : S.Valid k T) (hw : S.Vac T) : S.Emits k T 0 :=
  ⟨fun _ _ _ _ => rfl, by rw [plus_zero]; exact hv, by rw [plus_zero]; exact hw⟩

theorem plays_zero (hv : S.Valid k T) : S.Plays k T 0 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => contDiffAt_const, fun _ _ _ _ => rfl,
   by rw [plus_zero]; exact hv.good, by rw [plus_zero]; intros; rfl⟩

end Speaker

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
