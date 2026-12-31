module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Job.Rare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Canopy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas

/-!
# Three-stage patterns and candidates for a job

`seat` is a pattern with reading depth relative to the short seam end
and center records at both possible bottom times. Its candidates are
depths whose joint support is between the ideal and sharp targets.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

open Set
namespace Job
variable (r : Job) (g : Show) (s : ℕ)

lemma isOpen_band : IsOpen r.band :=
  isOpen_Ioo.preimage Complex.continuous_re

lemma depth_sharp (t : ℝ) : IsDepth (fun q => t * r.sharp g s q) := by
  have he : (fun q => t * r.sharp g s q) =
      r.band.indicator (fun q => t * ⟪r.v g s, q⟫) := by
    funext q
    simp only [indicator, band, mem_ofPred_eq, mem_Ioo, sharp]
    split <;> simp
  rw [he]
  exact (IsDepth.of_continuous (by fun_prop)).indicator r.isOpen_band

variable (u : Rise)

structure Candidate (f : Plane → ℝ) : Prop where
  depth (t : ℝ) : IsDepth (fun q => t * f q)
  larger : r.cap g s (r.ideal g s u) ≤ r.cap g s f
  smaller : r.cap g s f ≤ r.cap g s (r.sharp g s)

lemma Valid.candidate_ideal {r : Job} (h : r.Valid) :
    r.Candidate g s u (r.ideal g s u) :=
  ⟨fun _ => .of_continuous (by fun_prop), le_rfl, h.ideal_le g s u⟩

lemma Valid.candidate_sharp {r : Job} (h : r.Valid) :
    r.Candidate g s u (r.sharp g s) :=
  ⟨r.depth_sharp g s, h.ideal_le g s u, le_rfl⟩


variable {p : ℕ} [Fact p.Prime] {N : Type}
variable (c : LocalScene p N) (a : Apt N)
variable {X : Type} [Finite X]

def hood (X : Type) [Finite X] (t : ℝ) :=
  putHeat c a X 0 (t*r.M)

variable [VerticalSystem] [Nontrivial N] (w : Measurements.Reading p X)

def layer (d t v : ℝ) :=
  putRead c a w u r.a r.b d (t*r.M) (v*r.T)

/-- Outer bottom layer with both time and reading dial v; then scale by t. -/
def outer (v t : ℝ) :=
  r.layer u c a w (-((t*v)*g.H s)) t (t*v)

/-- Middle layer candidate. -/
def seat (f : Plane → ℝ) (t : ℝ) :=
  c.D.vertState (-(t*g.h s)) (r.play g s c a w f t)

variable [TestAPI]

lemma layer_zero (hw : w.Valid) (t : ℝ) :
    r.layer u c a w 0 t 0 = r.hood c a X t := by
  rw [layer, zero_mul, putRead_zero _ _ hw]
  rfl

lemma seat_eq (hw : w.Valid) {f} (hf : r.Candidate g s u f) (t : ℝ) :
    r.seat g s c a w f t =
      (putHeat c a X (-(t * g.h s)) (t*r.M) ⊔ putHeat c a X (-(t * g.H s)) (t*r.M)) ⊔
      c.test a (-(t * g.h s)) w (fun q => t * f q) := by
  rw [seat, play, OrderIso.map_sup, wall, OrderIso.map_sup, vert_putHeat, vert_putHeat,
    c.vert_test hw (hf.depth t), zero_add,
    show -(t * g.D s) + -(t * g.h s) = -(t * g.H s) by unfold Show.D Show.h; ring]

end Job

namespace Canopy

lemma continuous_depth (k : Canopy) : Continuous (k.receiver.f ()) := by
  unfold Receiver.f
  simp only [k.clause_inf]
  unfold Receiver.head Receiver.clause
  fun_prop

lemma Valid.cap {k : Canopy} (h : k.Valid) :
    k.r.cap k.g k.s (k.receiver.f ()) =
      k.r.cap k.g k.s (k.r.ideal k.g k.s k.u) :=
  funext h.canopy

lemma Valid.candidate {k : Canopy} (h : k.Valid) :
    k.r.Candidate k.g k.s k.u (k.receiver.f ()) :=
  ⟨fun _ => .of_continuous (continuous_const.mul k.continuous_depth), h.cap.ge,
    h.cap.le.trans (h.job.ideal_le _ _ _)⟩

end Canopy


end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
