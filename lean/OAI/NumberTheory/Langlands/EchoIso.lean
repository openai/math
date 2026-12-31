module

public import OAI.NumberTheory.Langlands.Beat
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient
import OAI.NumberTheory.Langlands.ED.PencilBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition

/-! # Echoes respect isomorphism -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith ED

variable [Division]
variable {R : Arith}
variable {d : Type} [Fintype d]

namespace WireSys.SubRightAct

variable {G : Type} [Group G] [R.NeutralTensor]
variable (D : R.wires.SubRightAct (TimeGroup G)) (close : Bool) (v : Place R)
local notation "H" => D.sub.horiz close

theorem iso_twist_zero (A : Diagram d (H).R.B) :
    (A.post (D.twist close v 0).bundleAF).IsoOn
      (A.post (H).realize.bundleAF) Set.univ := by
  unfold twist
  rw [zero_div]
  exact .mk (fun W _ => isoObj (v.shiftUnit ((H).realize.c ((H).R.obj (A W)))))
    (fun _ _ _ _ f => v.shiftUnit_nat ((H).realize.c.map ((H).R.obj.map (A.map f))))

theorem iso_moved_zero (A : Diagram d (H).R.B) (z : TimeGroup G) :
    (A.post (D.moved close v 0 z).bundleAF).IsoOn
      ((A.post (D.translate close z).bundleAF).post (H).realize.bundleAF)
      Set.univ := by
  unfold moved twist
  rw [mul_zero, zero_div]
  exact .mk (fun W _ => isoObj (v.shiftUnit ((H).realize.c
    ((D.translate close z).c ((H).R.obj (A W))))))
    (fun _ _ _ _ f => v.shiftUnit_nat ((H).realize.c.map
      ((D.translate close z).c.map ((H).R.obj.map (A.map f)))))

end WireSys.SubRightAct

namespace ED.Scalar.Horizontal

variable {s : Scalar R} {A B : Diagram d R.B}

theorem of_isoOn (ha : s.Horizontal A) (hs : s.Valid) (e : A.IsoOn B Set.univ) :
    s.Horizontal B :=
  ⟨ha.pencil.iso hs.effective e,
   brank_iso (e.app (Set.mem_univ 0)).some ▸ ha.pos⟩

theorem vec_isoOn [Division.Laws] [PencilExtension.{0}] [R.Coherent]
    (ha : s.Horizontal A) (hs : s.Valid) (e : A.IsoOn B Set.univ) :
    s.vec A = s.vec B := by
  apply LinearMap.ext
  intro x
  simpa using ha.vec_compare hs (ha.of_isoOn hs e) e.compare x

end ED.Scalar.Horizontal

namespace FundamentalCurve.Renewal

variable [Division.Laws] [PencilExtension.{0}] [R.Coherent]
variable {I : Type} {s : Scalar R}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {J : I → V →ₗᵢ[ℂ] s.H}

theorem Echo.of_iso {l : Filter I} {A B} {v : (d → ℂ) → V} {r} (h : Echo l s J A v r)
    (hs : s.Valid) (e : ∀ i, (A i).IsoOn (B i) Set.univ) :
    Echo l s J B v r where
  horizontal i := (h.horizontal i).of_isoOn hs (e i)
  peaks W := (h.peaks W).iso (fun i => R.obj.iso ((e i).app (Set.mem_univ W)).some)
  tracks x := by
    simp_rw [← fun i => (h.horizontal i).vec_isoOn hs (e i)]
    exact h.tracks x

end FundamentalCurve.Renewal
end OAI.NumberTheory.Langlands
