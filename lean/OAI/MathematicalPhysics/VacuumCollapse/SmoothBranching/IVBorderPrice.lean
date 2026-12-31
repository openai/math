module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border.Defs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open Stabilization

/-! Costs for a fixed regular border, and budget form of the bordered problem estimate. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open Stabilization.Branching

open SmoothBranching.Ground Stabilization.Branching.Ground Set Ultra

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

theorem Gauge.Valid.on_Rpi {σ E : Type*} [Fintype σ] [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {L : (σ → ℝ) →ₗ[ℝ] E} (h : ∀ x, p.mem (L x)) :
    (ofNorm.op p).mem L := by
  classical
  choose C hc using fun i : σ => h (Pi.single i 1)
  refine ⟨∑ i, C i, op_of_unit ofNorm_valid hp (fun a x _ => map_smul L a x) ?_⟩
  intro x hx
  rw [← Finset.univ_sum_single x, map_sum]
  refine hp.sum fun i _ => ?_
  rw [show x i = x i • (1:ℝ) by exact (mul_one _).symm, Pi.single_smul, map_smul]
  have h1 : |x i| ≤ 1 := (norm_le_pi_norm x i).trans hx
  exact hp.mono (hp.smul _ (hc i)) (mul_le_of_le_one_left (hp.nonneg (hc i)) h1)

theorem Ultra.GBound.of_op_mem {E F : Type*} {p : Gauge E} {q : Gauge F} {f : E → F}
    {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    {x : Hy E} {r : Hy ℝ} (hx : GBound R p x r)
    (h : (p.op q).mem f) : GBound R q (f x) r := by
  obtain ⟨C,hc⟩ := h
  have hf : f ≲g[b, p.op q] 1 := ⟨C, .of_forall hc, b.of_bound (.const _)⟩
  simpa only [one_mul] using hf.apply_right hx

namespace Ha.Machine.Border
open Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

variable {I : Type} [Fintype I] {d : ℕ} {s t : ℝ}
  {w : Budget} {R : Hy ℝ → Hy ℝ → Prop} {r : Hy ℝ}
  {u : Hy (Ground (I → ℝ))} {b : Hy (V d)}

namespace Regular

variable {B : Border I d} {c : Shop} {P : ℝ}

theorem emit_mem (h : B.Regular c P s) :
    (Gauge.ofNorm.op (c.force s univ)).mem B.emit :=
  Shop.force_valid.on_Rpi h.force

theorem read_mem (h : B.Regular c P s) (ht : 20 ≤ t) :
    ((Wave t univ).op Gauge.ofNorm).mem B.read := by
  obtain ⟨C,hc⟩ := h.cost
  exact ⟨max C 0, le_max_right .., fun _ _ hu => (hc (Wave_of_le hu ht)).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Wave_valid.nonneg hu))⟩

theorem emit_bound [GRel R w] (h : B.Regular c P s) (hb : R ‖b‖ r) :
    GBound R (c.force s univ) (B.emit b) r :=
  (gbound_ofNorm_iff.mpr hb).of_op_mem h.emit_mem

theorem read_bound [GRel R w] (h : B.Regular c P s) (ht : 20 ≤ t)
    (hu : GBound R (Wave t univ) u r) : R ‖B.read u‖ r :=
  gbound_ofNorm_iff.mp (hu.of_op_mem (h.read_mem ht))

end Regular

/-- Uniform along a hyperfamily. -/
def Uniform (B : Hy (Border I d)) (l : Hy (Machine I)) (c : Hy Shop) (P : Hy ℝ) (s : ℝ) :
    Prop :=
  ∃ C : ℝ, Ev (B.Works l c P s C)

namespace Uniform

variable {B : Hy (Border I d)} {l : Hy (Machine I)} {c : Hy Shop} {P : Hy ℝ}
  {f : Hy (Ground (I → ℝ))} {x : Hy (V d)}

theorem cost [GRel R w] (h : Uniform B l c P s) (hu : Ev (B.Solution l c P s f x u b))
    (hf : GBound R (c.force s univ) f r) (hx : R ‖x‖ r) :
    GBound R (Wave s univ) u r ∧ R ‖b‖ r := by
  obtain ⟨C,hc⟩ := h
  obtain ⟨A,hf,ha⟩ := hf
  have bound : R (C * (A + ‖x‖)) r := by
    simpa only [one_mul] using GRel.mul_right (w.of_bound (.const C)) (GRel.add ha hx)
  have ev : Ev (Wave s univ u (C * (A + ‖x‖)) ∧ ‖b‖ ≤ C * (A + ‖x‖)) := by
    filter_upwards [hc,hu,hf] with _ hc hu hf
    exact hc.cost hu (Shop.force_valid.mono hf (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (Shop.force_valid.nonneg hf))
  exact ⟨⟨_,ev.mono And.left,bound⟩, gbound_ofNorm_iff.mp ⟨_,ev.mono And.right,bound⟩⟩

theorem spec (h : Uniform B l c P s) (hf : Ev ((c.force s univ).mem f))
    (hp : Ev (Function.Periodic f P)) (x : Hy (V d)) :
    Ev (B.Solution l c P s f x (B.solve l c P (f,x)).1 (B.solve l c P (f,x)).2) := by
  obtain ⟨_,hc⟩ := h
  filter_upwards [hc,hf,hp] with _ hc hf hp using hc.spec hf hp _

theorem solve [GRel R w] (h : Uniform B l c P s) (hf : GBound R (c.force s univ) f r)
    (hp : Ev (Function.Periodic f P)) (hx : R ‖x‖ r) :
    GBound R (Wave s univ) (B.solve l c P (f,x)).1 r ∧ R ‖(B.solve l c P (f,x)).2‖ r :=
  h.cost (h.spec hf.mem hp _) hf hx

end Uniform

end Ha.Machine.Border

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
