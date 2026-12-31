module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Fresco
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel

/-!
# Projection gates and Gaussian law in the fresco
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Digit

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : Nat.Primes} {N I : Type} [Finite I] {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C (Shelf I)} [L.Law]
variable [VerticalSystem] [Nontrivial N]
variable (B : Belt I) (f : Wheel) (t : I → ℝ)

namespace Stand.Scans
variable {w : Stand L r} {k : w.film.price.Recovery} (s : w.Scans k)
include s
variable [PacketAPI] [PeriodAPI] [Digit.RowAPI]
variable (D E : ALab finiteKit) [PPower p D] [PPower p E]

lemma fresco_project {V : DShell p D} (hU : Stony V) (e : D ≃+ E) :
    (w.fresco k B f t).read E (Digit.project e V) =
      k.S.act ((B.wire L).iso (f.gate (isoGate e))) ((w.fresco k B f t).read D V) := by
  have hv : Stony (Digit.project (e : D →+ E) V) := by
    rw [project_equiv]
    exact hU.restrict (f := e.symm.toAddMonoidHom) e.symm.injective
  let x i := r.rub (t i) V
  let y i := Epoch.pull (fun _ => e.symm.toEquiv) (x i)
  have hy i : r.Rubbed (t i) (y i) (Digit.project (e : D →+ E) V) :=
    (r.rub_rubbed (t i) hU).project e
  have he : (fun i => Epoch.pull (fun _ => (isoGate e).toEquiv) (y i)) = x := by
    funext i n
    change State.pull e.toEquiv (State.pull (e.toEquiv.symm) (x i n)) = _
    rw [← State.pull_comp, Equiv.symm_comp_self, State.pull_id]
  refine (s.fresco_show B f t E hv (fun i => (hy i).etch)).trans ?_
  have h := s.gate_wheel B f _ _ (isoGate e) (fun i => (hy i).tame)
  rw [he] at h
  exact h.symm

lemma fresco_gauss {U V : DShell p D} (hU : Stony U) (hV : Stony V) :
    let x := (w.fresco k B f t).read D U
    let y := (w.fresco k B f t).read D V
    displacement x y = ProbabilityTheory.gaussianReal 0 (dist x y ^ 2).toNNReal := by
  have h i := r.rub_rubbed (t i) hU
  have j i := r.rub_rubbed (t i) hV
  refine s.gauss B (f.page D.lab)
    (fun i => f.tame D.lab (h i).tame) (fun i => f.tame D.lab (j i).tame)
    (fun i => f.curve D.lab ((h i).curve (j i))) (fun i => ?_)
  rw [(physical p D).dSq_comm]
  exact f.curve D.lab ((j i).curve (h i))

end Stand.Scans
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
