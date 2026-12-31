module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Reads
import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeedGrow
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Fan.Cord

/-!
# Shifting lane relations by compensation
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED
open scoped Ac Scalar

variable {C : Ac.{0}} [Scalar C] {X Y Z : C}
variable {R : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData] {d : Type} [Fintype d]
open Torsion

open Code

variable {K J : Type} {W : Width d}
variable {f : K → Param d → K0} {g : J → Param d → K0}

namespace Fan

variable (F : Fan W f g)

variable (r : Rep R Y) (x : Seat d R)

def thread (k : K) (j : J) (t : Param d) : Mor Y Y :=
  ∑ b, F.r b t • r (x.read (W+W) (F.l k j b))

theorem based_thread (k : K) (j : J) :
    Based F.cloud (F.thread r x k j) :=
  Based.sums fun b => Based.leaf (F.cloud_mem b) _

variable [TorsionLaws] [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

theorem thread_single (t : Param d) :
    ∃ u : Rˣ, ∀ k j,
      F.thread r x k j t =
        r ((x.translate t).read W (f k)) ≫ₐ
        r (↑u * (x.translate (-t)).read W (g j)) := by
  obtain ⟨u,h⟩ := F.single x t
  exact ⟨u, fun k j => by
    simp only [thread, ← map_smul r, ← map_sum r, h, Rep.seq]
    rw [mul_left_comm]⟩

theorem thread_knot {e : Type} [Fintype e]
    (z : Seat e R) (T S : Matrix d e P) (t : Param d) :
    ∃ u : Rˣ, ∀ k j,
      plug r ((z.push S).translate t) (W+W) (F.thread r (z.push T) k j) =
        r (((z.push (T+S)).translate t).read W (f k)) ≫ₐ
        r (↑u * ((z.push (T-S)).translate (-t)).read W (g j)) := by
  obtain ⟨u,h⟩ := F.knot z T S t
  refine ⟨u, fun k j => ?_⟩
  rw [Rep.seq, mul_left_comm, ← h, map_sum]
  unfold thread
  simp only [plug_sum, map_mul]
  rfl

end Fan

variable {I : Type} [Fintype I]
variable (r : Rep R Y)

/-- Pass a homogeneous row at a seat. -/
def Fits (x : Seat d R) (A : Row d I) (p : I → Mor X Y) : Prop :=
  ∑ i, p i ≫ₐ r (x.read A.W (A.coeff i)) = 0

variable [TorsionLaws] [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
variable {e : Type} [Fintype e]

theorem knot_pass (z : Seat e R) (T S : Matrix d e P) (A : Row d I)
    (hw : W.Nonneg) {p : I → Param d → Mor X Y}
    (hp : ∀ i, Based (gamma W) (p i))
    (h : ∀ t, Fits r ((z.push T).translate t) A (fun i => p i t)) (t : Param d) :
    Fits r ((z.push (T+S)).translate t) A
      (fun i => plug r ((z.push S).translate t) W (p i)) := by
  obtain ⟨s⟩ := seed_exists _ A.nonneg
  obtain ⟨F⟩ := exists_fan A.nonneg A.mem s.mem
  obtain ⟨u,hu⟩ := F.thread_knot r z T S t
  unfold Fits at *
  refine r.cancel ((s.unimod ((z.push (T-S)).translate (-t))).scale u) _ (fun j => ?_)
  simp only [Mor.sum_seq, Mor.seq_assoc, ← hu]
  refine plug_relation r _ r hw (A.nonneg.add A.nonneg) hp
    (fun i => (F.based_thread ..).mono F.cloud_le) ?_ ?_
  · intro i a
    obtain ⟨v,hv⟩ := F.thread_single r (z.push T) a
    rw [hv, Rep.seq]
    exact r.over _
  · intro a
    obtain ⟨v,hv⟩ := F.thread_single r (z.push T) a
    simp only [hv, ← Mor.seq_assoc, ← Mor.sum_seq, h, Mor.zero_seq]

end OAI.ArithmeticGeometry.Langlands.Script.Generic
