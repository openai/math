module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Collision
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Variation

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Width at collision

A high form vanishing at the node gives a nonzero highest-step
class orthogonal to the image of the nilpotent.
-/
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
open Geometry

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M) {p : B.H.Pt} (e : Edge p)
include h e

lemma R_filt (j) :
    ((L.page p).F j).map
      (((L.rack p).S.val.map (·.coeff 0)) * G.R n p).mulVecLin ≤
        OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration L.V.grade (j-1) := by
  rintro _ ⟨y,ym,rfl⟩
  obtain ⟨x,f,c,rfl⟩ := (h.reg p).mem_F.mp ym
  have lo (i j) : Lo ((L.page p).s.val i j) 0 := Bound.toLaurent _
  have q : piece 0 ((L.page p).face x) =
      ((L.rack p).S.val.map (·.coeff 0)) *ᵥ piece 0 x :=
    (piece_mv lo c.plus).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => cf_toLaurent 0 _))
  rw [mulVecLin_apply,← mulVec_mulVec,h.R_class e,mulVec_smul,← q]
  apply Submodule.smul_mem
  intro i k
  rw [piece_apply, (L.page p).mem_step'.mp c.ha i k,map_zero]

lemma nodeClass_orth {x f} (c : (L.page p).Cycle x f) (z : From x 1) (v) :
    (L.page p).cupForm ((L.page p).cl x) (h.nodeClass p v) = 0 := by
  have d : (L.page p).Cycle ((L.page p).D (monomialColumn (-1) v)) (monomialColumn (-1) v) :=
    ⟨h.node_D e (monomialColumn_from _ _), by rw [sub_self]; exact Caps.zero⟩
  have q : From ((L.page p).Q.val *ᵥ monomialColumn (-1) v) (-1) :=
    (monomialColumn_from _ _).mulVec (h.sound p).Q_plus
  have r : Lo ((L.page p).ribbon x (monomialColumn (-1) v)) 0 := by
    rw [LaurentComplex.ribbon_eq]
    exact Bound.sum fun i _ => (z i).mul (q i)
  rw [nodeClass_eq,(h.sound p).duet_cup c d,LaurentComplex.cup,sub_self,map_zero,sub_zero,
    LaurentComplex.chord_eq,r _ (show (-1:ℤ)<0 by decide),neg_zero]

lemma clef {k : ℤ} (b : L.High p k) :
    (L.page p).F k = ⊤ ∧
    (L.page p).F (k+1) ⊔ LinearMap.range ((L.gaussManinMatrix none).map p).mulVecLin ≠ ⊤ := by
  obtain ⟨w,a,n,z,g,t⟩ := b
  refine ⟨(h.reg p).F_top (fun i => (w i).1), fun eq => ?_⟩
  let x := carry toLaurent a
  have c : (L.page p).At (L.V.w-k+1) x 0 := by
    refine ⟨⟨fun _ => Bound.toLaurent _,?_⟩, ?_, Submodule.zero_mem _⟩
    · rw [map_zero,sub_zero]; exact fun i => up_toLaurent (g i)
    · rw [add_sub_cancel_right,LaurentComplex.mem_step']
      intro i l
      rw [LaurentComplex.face_eq]
      change ((L.rack p).S.val.map toLaurent *ᵥ carry toLaurent a) i = 0
      rw [← carry_mulVec,carry_apply,t i l,map_zero]
  have gap : From x 1 := fun i =>
    (c.plus i).up ((cf_toLaurent 0 _).trans (z i))
  have ort : (L.page p).cl x = 0 := by
    apply (h.sound p).duet_nondegenerate.1
    intro y
    obtain ⟨f,m,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp
      (eq.ge (show y ∈ ⊤ from Submodule.mem_top))
    rw [map_add, (h.sound p).duet_zero (by rw [page_w]; omega)
      ((h.reg p).cl_mem c) m,zero_add,mulVecLin_apply,h.residueCollision e,
      h.nodeClass_orth e c.toCycle gap]
  obtain ⟨u,r,d⟩ := ((h.reg p).cl_eq_zero c.plus).mp ort
  rw [d] at c
  have uz := (L.page p).step_zero (fun i => Int.lt_add_one_iff.mpr (w i).2)
    ((h.sound p).strict r c)
  rw [uz,map_zero] at d
  apply n
  funext i
  exact toLaurent_injective ((congrFun d i).trans (map_zero _).symm)
