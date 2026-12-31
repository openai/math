module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tour

/-!
# Reading the old samples back
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

variable {b : Booth d E}

namespace Venue

namespace Reader
variable {v : Venue b} {p : E} {e : (v.hall p).Eval}
variable (r : v.Reader p e)

lemma reads_old (A : Row B.R.Bs) :
    ∃ k : r.flue.Link (fun n => (d.L n).inclR.row A) (v.image A),
      ∀ x : (B.prime p).Lat A.asB.bdl, r.flue.Rel k
        (fun j => (d.raw E).spread p j.n j.ω x.pt)
        (e.pt (v.m.lat rfl x)) := by
  let i : (v.sol.F.row (b.L.inclR.row A)).Iso (v.image A) :=
    (b.L.inclR.seq v.sol.F).bridge (B.R.bs.inclR.seq v.m.bundleR)
      v.sol.over (RowFun.grade_unique_bdl ..) A
  obtain ⟨k,h⟩ := r.act (r.old A) i
  refine ⟨k, fun x => ?_⟩
  let y : (v.hall p).Lat (v.image A).bdl := v.m.lat rfl x
  have a : (v.sol.loc p).has (b.W.old p x.pt)
      ((v.hall p).system.act i.symm y.pt) := by
    have eqn : v.m.loc rfl x.pt = y.pt := v.m.loc_pt rfl x
    rw [← eqn]
    exact v.sol.old p x.pt
  have z := h (r.rel_old x.pt x.isScalarBound_pt a).2
  rw [y.good_pt.rep_act,y.rep_pt,LMS.act_act_symm] at z
  exact z

lemma old_pitch (hr : d.Ready) (A : Row B.R.Bs) (x y : (B.prime p).Lat A.asB.bdl) :
    Tendsto (fun j : d.Step p =>
      dist ((d.c.harp j.ω).pitch.pt x) ((d.c.harp j.ω).pitch.pt y)) r.filter
      (𝓝 (dist (e.pt (A := v.image A) (v.m.lat rfl x))
        (e.pt (v.m.lat rfl y)))) := by
  obtain ⟨k,h⟩ := r.reads_old A
  exact (r.dist (h x) (h y)).congr' (.of_forall fun j => (hr.voice j.n j.ω).sample_dist x y)

end Reader
end Venue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
