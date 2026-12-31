module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Update
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCkMarker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkLive

/-!
# Ports and transfer

Conversion of spectral signals to actual fields at a gate (Cm3), and
desired result of solving the high logic via the spectral model (Cm6, Ve).

A rendered slot on a write gate has no temporal cutoff; it is used to
compare write inputs, not passed through the logic shelf again.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Cal Code
open Ribbons (mark)

/-- The three coordinates transverse to the label. Includes relative time. -/
def sideCoord (f : Face) (x : V 4) : V 3 :=
  tx (x 0 - f.center 0) (f.side (sp x))

variable [Device] [Built] [Annual]

/-- Temporal cutoff on each rendered terminal, in label coordinate. -/
def lip : Hy (Gate → ℤ → Fin 4 → ℝ → ℂ) :=
  fun g i j u => if g.shelf = .logic then
    win (u / (gateH g i ^ liftσ (layout.aperture ⟨g, j⟩)))
  else 1

variable [Ribbons]

/-- Core synthesis, componentwise Taylor polynomial in transverse
coordinates, with coefficients synthesized in the label coordinate.
Our Taylor convention here puts the factorial in the coefficient. -/
def corePort : Hy (Gate → ℤ → Fin 4 → Signal →ₗ[ℝ] CFld) :=
  fun g i j =>
    let h := gateH g i
    let face := inFace g i j
    let y := fun x => (h^σ0)⁻¹ • sideCoord face x
    {
      toFun := fun f x p => lip g i j (face.phase x) *
        ∑ s ∈ Taylor.through (Fin 3) order,
          Taylor.powMon s (y x) • syn h (f (p, s)) (face.phase x)
      map_add' := by
        intro f f'
        funext x p
        simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro r f
        funext x p
        simp only [Pi.smul_apply, LinearMap.map_smul_of_tower,
          smul_comm _ r, ← Finset.smul_sum, mul_smul_comm, RingHom.id_apply]
    }

/-- Render one terminal, including the spatial cutoff. -/
def port : Hy (Gate → ℤ → Fin 4 → Signal →ₗ[ℝ] CFld) :=
  fun g i j => {
    toFun := fun f x => stampCut σ0 g i x • corePort g i j f x
    map_add' := by intros; funext; simp only [map_add, Pi.add_apply, smul_add]
    map_smul' := by
      intros; funext x; rw [map_smul, Pi.smul_apply]; exact smul_comm ..
  }

/-- Render a whole stamp. -/
def render : Hy (Gate → ℤ → Arr →ₗ[ℝ] Terms) :=
  fun g i => {
    toFun := fun f j => port g i j (f i ⟨g, j⟩)
    map_add' := by intros; funext j; simp only [Pi.add_apply, map_add]
    map_smul' := by intros; funext j; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
  }

/-- Raw per-stamp signal for spot assembly at the logic shelf. -/
def focal : Hy (Fin 4 → Arr →ₗ[ℝ] (Gate → ℤ → CFld)) :=
  fun j => {
    toFun := fun f g i => if g.shelf = .logic then corePort g i j (f i ⟨g, j⟩) else 0
    map_add' := by
      intros; funext g i; simp only [Pi.add_apply, map_add, apply_ite₂, add_zero, ite_self]
    map_smul' := by
      intros; funext g i
      simp only [Pi.smul_apply, map_smul, smul_ite, smul_zero, RingHom.id_apply]
  }

/-- Assemble at logic stamps. -/
def lift : Hy (Arr →ₗ[ℝ] Terms) := {
  toFun := fun f j => spot σ0 (focal j f)
  map_add' := by intros; funext j; rw [map_add, spot_add]; rfl
  map_smul' := by intros; funext j; rw [map_smul, spot_smul]; rfl
}

section

variable [UIdx] (g : Gate) (i : ℤ) (j : Fin 4)

lemma corePort_apply (f : Signal) (x : V 4) (p : EAlg.SymIx) :
    corePort g i j f x p =
      lip g i j ((inFace g i j).phase x) *
        ∑ s ∈ Taylor.through (Fin 3) order,
          Taylor.powMon s ((gateH g i ^ σ0)⁻¹ • sideCoord (inFace g i j) x) •
          syn (gateH g i) (f (p, s)) ((inFace g i j).phase x) := rfl

lemma port_apply (f : Signal) (x : V 4) :
    port g i j f x = stampCut σ0 g i x • corePort g i j f x := rfl

lemma render_apply (f : Arr) :
    render g i f j = port g i j (f i ⟨g, j⟩) := rfl

lemma focal_apply (f : Arr) :
    focal j f g i = if g.shelf = .logic then corePort g i j (f i ⟨g, j⟩) else 0 := rfl

lemma lift_apply (f : Arr) : lift f j = spot σ0 (focal j f) := rfl

attribute [irreducible] corePort port render focal lift

lemma corePort_congr {f f' : Signal} (h : ∀ c ∈ channels, f c = f' c) :
    corePort g i j f = corePort g i j f' := by
  funext x p
  rw [corePort_apply, corePort_apply]
  refine congrArg _ (Finset.sum_congr rfl fun s hs => ?_)
  rw [h _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩)]

lemma lift_congr {f f' : Arr} (h : ∀ n t, ∀ c ∈ channels, f n t c = f' n t c) :
    lift f = lift f' := by
  funext a
  rw [lift_apply, lift_apply]
  apply congrArg
  funext b n
  rw [focal_apply, focal_apply, corePort_congr _ _ _ (h n _)]

end

variable [Cabinet] [Schedule] [RunsModel]

/-- The spectral prediction at unsourced solve. -/
def mid : Hy (Gate → ℤ → Fld → Terms) :=
  fun g i n => render g i (update n (RunsModel.solve n 0))

variable [WriterMap]

/-- Stability under replacing the ending solve signals. -/
class TerminalPrecision : Prop where
  /-- Use the four replacement spectra from the decoding formula as
  ending-wire inputs; then even after any write-envelope charge we are
  within tolerance of the prediction. -/
  render_ideal [Scale] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l)
    {n : Hy Fld} (hn : ValidN n) (j : Fin 4) (z : Hy (Fin 4 → Signal))
    (hz : ∀ a : Hy (Fin 4), SignalOK (10 * (A : ℝ))
      (RunsModel.solve n 0 (cal.ending k l) ⟨(jobWire k l j).src, a⟩ - z a))
    {x : Hy (V 4)} (hx : Mic σ0 (mark (jobGate k l) (cal.write k)) x)
    {b : Hy ℝ} (hb : EnvTag j ((inFace (jobGate k l) (cal.write k) j).phase x) b) :
    ‖mid (jobGate k l) (cal.write k) n j x -
      port (jobGate k l) (cal.write k) j
        (shot (jobWire k l j) (cal.ending k l) (cal.yearOfStack k) n z) x‖
      ≲[sub] hh ^ (2 * (A : ℝ) + b)

variable [Signals] [LiveGate] [Servo]

/-- Feedback fixed point with the spectral-model write precision. -/
structure TransferOK (e : Hy (Fld → Fld → Terms)) : Prop extends Settled e where
  agree [Scale] {R f : Hy Fld} (hR : Force A R) (hf : Ch 1 (10 * (S : ℝ)) f)
    {g : Hy Gate} {i : Hy ℤ} (h : StampOn .write g i)
    {x : Hy (V 4)} (hx : Mic σ0 (mark g i) x)
    (j : Fin 4) {b : Hy ℝ} (hb : EnvTag j ((inFace g i j).phase x) b) :
    ‖qOut (low b0 (sw R)) .write (e R f) j x - mid g i (low b0 (sw R)) j x‖
      ≲[sub] hh ^ (1.92 * (A : ℝ) + b)

/-- Solver transfer contract. A solution of the actual feedback whose
write inputs match the spectral predictions, including the envelope. -/
class Transfer : Prop where
  /-- Unless this write stamp is some actual writing job,
  the prediction vanishes. -/
  mid_zero [Scale] {g : Hy Gate} {i : Hy ℤ} (h : StampOn .write g i)
    (off : ¬ ∃ (k : Hy ℤ) (l : Hy Lane), Job k l ∧ Ev (g = jobGate k l ∧ i = cal.write k))
    (n : Hy Fld) :
    Ev (mid g i n = 0)
  settle : ∃ e : Hy (Fld → Fld → Terms), TransferOK e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
