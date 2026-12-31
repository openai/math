module

public import OAI.MathematicalPhysics.VacuumCollapse.IVEastRebase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.LoadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR.Field
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Fixed spectral markers

After finding an armed station, we keep the entire gauge setup fixed
modulo rebasing and use the period matrix of a fixed isolated group as
our expanding-side marker. During shrinking-side treatments we keep this
marker at identity. We use a total definition on arbitrary conformal metrics
to facilitate composition; all results are for measurements with `Live`.

Importantly the configuration itself does not depend on the number of
periods taken: we're prepared to iterate. We work at a common low level
`600000` for stability and persistence. Higher regularity of the input
automatically supplies higher levels of control using the same configuration.

See `MarkerAPI` for a guide.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open SmoothBranching.Bichar

/-- Spectral equipment, before choosing a cut and coordinates. -/
structure Spec extends Capture where
  prototype : Setup

/-- Complete configuration of the spectral marker. -/
structure Config (d : ℕ) extends Spec where
  β : ℝ
  R : Reader d

namespace Spec

structure Sound (c : Spec) (P : ℝ) : Prop where
  valid : c.Valid
  right : c.prototype.RightE ⊤ P
  no_alloc : c.prototype.na = 0

variable (c : Spec) (P : ℝ) (g : Met)

/-- Saturated canonical field. -/
def u : U := fun t x => c.snap (Bank.load P g t x)

def setup : Setup := c.prototype.rebase (c.u P g)

abbrev cell : Reactor.Cell := East.cell (c.setup P g) (c.u P g)

/-- The capture will be exact in the chamber. -/
def Clear : Prop := ∀ t x, x ∈ core → c.Sharp (Bank.load P g t x)

theorem C : ((c.setup P g).expand 0).C (c.u P g) = 0 :=
  c.prototype.C_rebase _

end Spec

namespace Config

variable {d : ℕ}

/-- Reading this spectral marker is stable. -/
structure Live (c : Config d) (θ : Turf) (P : ℝ) (g : Met) : Prop where
  sound : c.Sound P
  clear : c.Clear P g
  frame : Frame θ c.γ P 600000 (c.setup P g) (c.u P g) c.β c.R
  negative : c.β < 0

abbrev ret (c : Config d) (P : ℝ) (g : Met) : Return SymIx :=
  East.ret c.γ P c.β (c.setup P g) (c.u P g)

def mat (c : Config d) (P : ℝ) (g : Met) : V d →L[ℝ] V d :=
  (c.ret P g).action c.R

end Config

/-! Basic relations: locality, reading the conformal metric. -/

open SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Bichar

theorem mem_core {x : V 3} : x ∈ core ↔ 0.123 ≤ radF x :=
  ⟨fun h => h.1, fun h => ⟨h,(radF_lt x).le.trans (by norm_num)⟩⟩

theorem mem_eastWindow {z : V 4} : z ∈ eastWindow ↔ sp z ∈ core := mem_core.symm

theorem eastWindow_eq : eastWindow = sp ⁻¹' core := Set.ext fun _ => mem_eastWindow

theorem met_periodic {v : U} {P : ℝ} (hv : Function.Periodic v P) :
    Function.Periodic (met v) (tx P 0) :=
  MR.periodic_met hv

namespace Spec
open SmoothBranching.Extensions

variable (c : Spec) {P : ℝ} {g g' : Met} [Bank.LoadAPI]

theorem u_congr (h : EqOn g g' eastWindow) :
    c.u P g = c.u P g' := by unfold u; rw [Bank.load_congr P h]

theorem setup_congr (h : EqOn g g' eastWindow) :
    c.setup P g = c.setup P g' := by rw [setup, setup, c.u_congr h]

theorem clear_congr (h : EqOn g g' eastWindow) :
    c.Clear P g = c.Clear P g' := by rw [Clear, Clear, Bank.load_congr P h]

theorem clear_iff (hp : Function.Periodic g (tx P 0)) :
    c.Clear P g ↔ ∀ z ∈ eastWindow, c.Sharp (g z) := by
  have agree := Bank.load_agree hp
  constructor
  · intro h z hz
    rw [← agree hz]
    exact h _ _ (mem_eastWindow.mp hz)
  · intro h t x hx
    have hz : tx t x ∈ eastWindow := mem_eastWindow.mpr (by simpa)
    have := h _ hz
    rwa [← agree hz, uncurry_tx] at this

theorem u_eq (hp : Function.Periodic g (tx P 0)) :
    EqOn (c.u P g).uncurry (c.snap ∘ g) eastWindow :=
  fun _ hz => congrArg c.snap (Bank.load_agree hp hz)

theorem u_periodic (hp : 0 < P) :
    Function.Periodic (c.u P g) P := fun r => by
  unfold u
  rw [Bank.load_periodic hp g r]

theorem u_profile (hc : c.Valid) (hp : 0 < P) {k : ℕ}
    (hg : ∀ z ∈ eastWindow, ContDiffAt ℝ k g z) :
    Profile k (c.u P g) := by
  have t : TendsCOn k (pure ()) (fun _ => g) g eastWindow := fun _ hz =>
    (hg _ hz).tendsCAt
  have cd : ContDiff ℝ k (Bank.load P g).uncurry :=
    contDiff_iff_contDiffAt.mpr fun _ => (Bank.load_tends hp t _ trivial).contDiffAt
  exact ⟨(hc.cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp cd,
    fun _ _ _ => congrArg c.snap (Bank.load_per _ _ _ trivial _ _)⟩

variable {c}

theorem Clear.encode (h : c.Clear P g) (hp : Function.Periodic g (tx P 0)) :
    EqOn (c.u P g).uncurry (Reduced.encode ∘ g) eastWindow :=
  fun _ hz => (c.u_eq hp hz).trans (((c.clear_iff hp).mp h _ hz).eq)

theorem Clear.agrees (h : c.Clear P g) (hp : Function.Periodic g (tx P 0))
    (hs : ∀ z ∈ eastWindow, (g z).IsSymm) :
    EqOn (met (c.u P g)) g eastWindow :=
  fun _ hz => (congrArg Reduced.decode (c.u_eq hp hz)).trans <|
    ((c.clear_iff hp).mp h _ hz).decode (hs _ hz)

theorem Clear.decoded {v : U} (h : c.Clear P (met v)) (hp : Function.Periodic v P)
    (hs : ∀ t x, x ∈ core → Reduced.Good (v t x)) (t x) (hx : x ∈ core) :
    c.u P (met v) t x = v t x := by
  have hz : tx t x ∈ eastWindow := mem_eastWindow.mpr (by simpa)
  have hh := h.encode (met_periodic hp) hz
  rw [uncurry_tx, Function.comp_apply, met, uncurry_tx] at hh
  exact hh.trans (Reduced.encode_decode (hs t x hx))

end Spec

namespace Config

variable {d : ℕ}

/-- Square alongside the matrix reading. -/
def square (c : Config d) (P : ℝ) (g : Met) : V d →L[ℝ] V d →L[ℝ] V d :=
  (c.cell P g).square c.γ P c.β c.R

variable {c : Config d} {P : ℝ} {θ : Turf} {g g' : Met} [Bank.LoadAPI]

theorem Live.congr (h : c.Live θ P g) (he : EqOn g g' eastWindow) :
    c.Live θ P g' where
  sound := h.sound
  clear := (c.clear_congr he).mp h.clear
  frame := by rw [← c.setup_congr he, ← c.u_congr he]; exact h.frame
  negative := h.negative

theorem mat_congr (c : Config d) (he : EqOn g g' eastWindow) :
    c.mat P g = c.mat P g' := by
  rw [mat, mat, ret, ret, c.setup_congr he, c.u_congr he]

theorem square_congr (c : Config d) (he : EqOn g g' eastWindow) :
    c.square P g = c.square P g' := by
  rw [square, square, Spec.cell, Spec.cell, c.setup_congr he, c.u_congr he]

end Config

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East
