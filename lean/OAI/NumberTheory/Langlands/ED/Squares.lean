module

public import OAI.NumberTheory.Langlands.ED.Framed.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Alpha
public import OAI.NumberTheory.Langlands.FramesAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi.SquareLift
import OAI.NumberTheory.Langlands.ED.RowLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Bilateral

/-!
# Square steps in frames

The system of a square step consists of its two theta coordinates. They can
be used consecutively in lists (`pathSystem`). The main lemma here shows that
when we realize our frame on a lattice with affine degrees, these systems are
priced exactly, by the bilateral chain argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ED

variable {d : Type}

/-- Width of a list of twice-square steps. -/
def advance (l : List (d → GaussRat)) : Width d := (l.map twice).sum

@[simp] lemma advance_nil : advance (d:=d) [] = 0 := rfl

@[simp] lemma advance_cons (x : d → GaussRat) (l) :
    advance (x::l) = twice x + advance l := by simp [advance]

lemma advance_append (l r : List (d → GaussRat)) :
    advance (l ++ r) = advance l + advance r := by simp [advance]

namespace Framed

open Division FundamentalCurve Trop

variable [Division] [Fintype d]
variable {k R : Type} [Field k] [Algebra K0 k] [CommRing R] [Algebra k R]
variable (p : Framed k d R)

/-- System of a square step. -/
def system (W : Width d) (x : d → GaussRat) : System k R :=
  .span k {p.eval (sqS W x), p.eval (sqT W x)} (by simp) (by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    exact p.coprime W x)


lemma sub_system (W x) :
    (p.system W x).sub = Submodule.span k {p.eval (sqS W x), p.eval (sqT W x)} := rfl

/-- System along a square path. -/
def pathSystem (W : Width d) : List (d → GaussRat) → System k R
| [] => 1
| x::l => p.system W x * pathSystem (W + twice x) l

@[simp] lemma pathSystem_nil (W) : p.pathSystem W [] = 1 := rfl

lemma pathSystem_cons (W x l) :
    p.pathSystem W (x::l) = p.system W x * p.pathSystem (W + twice x) l := rfl

lemma pathSystem_append (W l r) :
    p.pathSystem W (l ++ r) = p.pathSystem W l * p.pathSystem (W + advance l) r := by
  induction l generalizing W with
  | nil => simp
  | cons x l ih =>
    rw [List.cons_append, pathSystem_cons, ih, pathSystem_cons, mul_assoc, advance_cons,
      add_assoc]

variable {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)

lemma system_map (W x) : (p.map f).system W x = (p.system W x).map f := by
  apply System.sub_injective
  rw [System.sub_map, sub_system, sub_system, Submodule.map_span, Set.image_insert_eq,
    Set.image_singleton]
  rfl

lemma pathSystem_map (W l) : (p.map f).pathSystem W l = (p.pathSystem W l).map f := by
  induction l generalizing W with
  | nil => simp
  | cons x l ih => rw [pathSystem_cons, pathSystem_cons, ih, system_map, System.map_mul]


variable {L : Type*} [Lattice L] (w : LatticeData k R L) (A : Width d → L)

/-- Exact pricing of all square steps, for a lattice family A. -/
def Accurate [Nonempty L] : Prop :=
  ∀ W x, w.Exact (p.system W x) (A W) (A (W + twice x))

variable [Nonempty L]

theorem accurate_of_affine [Laws]
    (hp : ∀ u C, w.deg (w.perm u C) = w.deg C)
    (ha : ∀ W x, w.act (p.system W x) (A W) = A (W + twice x))
    (hd : ∀ x, ∃ δ : ℝ, ∀ W, w.deg (A (W + twice x)) = w.deg (A W) + δ) :
    p.Accurate w A := by
  intro W x
  obtain ⟨δ,hδ⟩ := hd x
  let U (i : ℤ) := W + i • twice x
  have hz : U 0 = W := by simp [U]
  have hn (i) : U (i+1) = U i + twice x := by simp [U, add_smul, add_assoc]
  rw [← hz, ← hn]
  refine w.exact_bilateral (fun i => A (U i)) hp
    (fun i => p.system (U i) x)
    (fun i => p.eval (sqS (U i) x)) (fun i => p.eval (sqT (U i) x))
    (fun i => p.sub_system ..) (fun i => ?_)
    (fun i => by rw [hn, ha]) δ (fun i => by rw [hn, hδ]) 0
  rw [hn, ← eval_comp, ← eval_comp]
  congr 1
  exact Laws.symbol_injective (by
    rw [Laws.symbol_comp, Laws.symbol_comp, symbol_sqS, symbol_sqT,
      symbol_sqT, symbol_sqS, mul_comm])


variable {p w A}

lemma Accurate.path (h : p.Accurate w A) (W l) :
    w.Exact (p.pathSystem W l) (A W) (A (W + advance l)) := by
  induction l generalizing W with
  | nil =>
    rw [pathSystem_nil, advance_nil, add_zero]
    exact w.exact_one _
  | cons x l ih =>
    rw [pathSystem_cons, advance_cons, ← add_assoc]
    exact (h W x).mul (ih _)

lemma Accurate.component (h : p.Accurate w A) (v z : LatticeData k R L)
    (hv : w.perm = v.perm) (hz : w.perm = z.perm)
    (hd : ∀ U, w.deg U = v.deg U + z.deg U) :
    p.Accurate v A :=
  fun W x => (h W x).component v z hv hz hd

end Framed
end OAI.NumberTheory.Langlands.ED


namespace OAI.NumberTheory.Langlands.ED.Framed

open Analysis.Langlands

open CategoryTheory FundamentalCurve Trop Forms Division

variable [Division] {d : Type} [Fintype d]
variable {k R : Type} [Field k] [Algebra K0 k] [CommRing R] [Algebra k R]
variable [Points k] [Points.FramesAPI k]
variable (p : Framed k d R)

lemma term_system (W x) :
    (BillAtom.theta k).Term (𝟙 _) (p.phi x) (p.system W x).term := by
  refine ⟨_, p.phi_coord W x, ?_⟩
  refine (System.term_eq_tuple _ _ ?_).symm
  rw [sub_system]
  congr 1
  ext
  simp [Option.exists, eq_comm]

lemma lift_system (W x) :
    (p.phi x).Lift ((2:ℚ)⁻¹ • (p.system W x).term) := by
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [one_smul, Nat.cast_one, one_pow, mul_one, smul_inv_smul₀ two_ne_zero]
  exact p.term_system W x


variable {E : Type*} [AddCommGroup E] [Module ℚ E]

lemma liftOf_path (f : E →ₗ[ℚ] Phi (.of k R)) (v : (d → GaussRat) → E)
    (hv : ∀ x, f (v x) = p.phi x) (W l) :
    Phi.LiftOf f (l.map (fun x => (2:ℚ) • Square.sq ℚ (v x))).sum
      (p.pathSystem W l).term := by
  induction l generalizing W with
  | nil =>
    rw [pathSystem_nil, System.term_one]
    exact Phi.LiftOf.zero
  | cons x l ih =>
    rw [pathSystem_cons, System.term_mul, List.map_cons, List.sum_cons]
    refine Phi.LiftOf.add ?_ (ih _)
    have h : Phi.LiftOf f (Square.sq ℚ (v x)) ((2:ℚ)⁻¹ • (p.system W x).term) :=
      .sq (by rw [hv]; exact p.lift_system ..)
    simpa only [smul_inv_smul₀ (two_ne_zero (α := ℚ))] using h.smul 2

end OAI.NumberTheory.Langlands.ED.Framed

