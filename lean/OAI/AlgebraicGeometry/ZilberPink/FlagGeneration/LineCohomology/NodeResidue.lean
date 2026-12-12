module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PeriodConditions
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FiberConnection

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Boundary residue pair

At collision, a 1-form can be evaluated at the node (R); there
is also an injection given by a simple pole primitive (nodeClass).
-/
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

section
variable {n : Type}

def piece (a : ℤ) : Col n ℂ →ₗ[ℂ] (n → ℂ) :=
  LinearMap.pi fun i => (cf a).comp (LinearMap.proj i)

lemma piece_apply (a : ℤ) (x : Col n ℂ) (i) : piece a x i = cf a (x i) := rfl

def monomialColumn (a : ℤ) : (n → ℂ) →ₗ[ℂ] Col n ℂ :=
  LinearMap.pi fun i => (LinearMap.proj i).smulRight (T a)

lemma monomialColumn_from (a) (v : n → ℂ) : From (monomialColumn a v) a :=
  fun _ => (Bound.T _).smul _

@[simp] lemma piece_monomialColumn (a) (v : n → ℂ) : piece a (monomialColumn a v) = v := by
  funext i; change cf a (v i • (T a : LP ℂ)) = _; simp

lemma piece_smul {x : Col n ℂ} {a b} {f : LP ℂ}
    (g : Lo f a) (p : From x b) :
    piece (a+b) (f • x) = cf a f • piece b x :=
  funext fun i => g.top_mul (p i)

lemma piece_mv [Fintype n] {x : Col n ℂ} {a b} {A : Matrix n n (LP ℂ)}
    (g : ∀ i j, Lo (A i j) a) (p : From x b) :
    piece (a+b) (A *ᵥ x) = A.map (cf a) *ᵥ piece b x := by
  funext i; change cf _ (∑ j, A i j * x j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (g i j).top_mul (p j)

lemma piece_bump {x : Col n ℂ} {a} (p : From x a) :
    From x (a+1) ↔ piece a x = 0 :=
  ⟨fun h => funext fun i => h i a (by dsimp only; omega),
   fun h i => (p i).up (congrFun h i)⟩

end

open Geometry

def Geometry.gap (G : Geometry B) (p : B.H.Pt) := ((G.eval p).coeff 2)⁻¹

def Geometry.left (G : Geometry B) : Fin G.d := ⟨0,G.pos⟩

lemma R_mv (p : B.H.Pt) (v) :
    G.R n p *ᵥ v = G.gap p • fun i => v (G.left,i) := by
  rw [R, smul_mulVec]
  refine congrArg (_ • ·) (funext fun i => ?_)
  change ∑ j, (if j.1.val = 0 ∧ i = j.2 then 1 else 0) * v j = _
  have c (j : G.Index n) : (j.1.val = 0 ∧ i = j.2) ↔ j = (G.left,i) := by
    rw [show 0 = G.left.val from rfl,Fin.val_inj, Prod.ext_iff, eq_comm (a := i)]
  simp [c]

namespace Line
variable (L : Line G n)
open Geometry

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M) {p : B.H.Pt} (e : Edge p)
include h e

lemma gap_ne : G.gap p ≠ 0 :=
  inv_ne_zero (h.geom.double p e).2

lemma R_onto : Function.Surjective (G.R n p).mulVec := by
  intro y; refine ⟨fun j => ((G.gap p)⁻¹ • y) j.2, ?_⟩
  rw [R_mv]
  exact smul_inv_smul₀ (h.gap_ne e) y

lemma node_g : Lo (L.page p).g 2 := by
  rw [page_g]
  refine ((Bound.toLaurent _).up ?_).up ?_
  · exact (cf_toLaurent 0 _).trans (h.eval_zero _)
  · exact (cf_toLaurent 1 _).trans (h.geom.double p e).1

lemma node_N (i j) : Lo ((L.page p).N i j) 1 := by
  rw [page_N]
  exact (Bound.toLaurent _).up ((cf_toLaurent 0 _).trans
    (Matrix.ext_iff.mpr (h.double p e).1 i j))

lemma node_D {a x} (hx : From x a) : From ((L.page p).D x) (a+1) := by
  rw [LaurentComplex.D_eq]
  exact ((hx.dz.scale (h.node_g e)).mono (by intro; omega)).add
    (hx.mulVec fun i j => (h.node_N e i j).mono (by omega))

lemma R_class (x) :
    G.R n p *ᵥ (L.page p).cl x = G.gap p • piece 0 x := by
  rw [R_mv]; refine congrArg (_ • ·) (funext fun i => ?_)
  change cf 0 (x i - (L.page p).D _ i) = _
  rw [map_sub,h.node_D e ((L.page p).solve_plus _) i 0 (show (0:ℤ)<1 from by decide),sub_zero]
  rfl

omit e in
def nodeClass (p : B.H.Pt) : (n → ℂ) →ₗ[ℂ] (G.Index n → ℂ) :=
  ((h.reg p).project.comp (L.page p).D).comp (monomialColumn (-1))

omit e in
lemma nodeClass_eq (p : B.H.Pt) (v) :
    h.nodeClass p v = (L.page p).cl ((L.page p).D (monomialColumn (-1) v)) := rfl

omit e in
lemma nodeClass_of {x} (hx : From x (-1)) :
    (L.page p).cl ((L.page p).D x) = h.nodeClass p (piece (-1) x) := by
  rw [nodeClass_eq,← sub_eq_zero,← (h.reg p).cl_sub,← map_sub]
  apply (h.reg p).cl_D
  apply (piece_bump (hx.sub (monomialColumn_from (-1) _))).mpr
  rw [map_sub,piece_monomialColumn,sub_self]

lemma nodeClass_inj : Function.Injective (h.nodeClass p) := by
  refine (injective_iff_map_eq_zero _).mpr fun v eq => ?_
  obtain ⟨x,u,q⟩ := ((h.reg p).cl_eq_zero (h.node_D e (monomialColumn_from (-1) v))).mp eq
  rw [← (h.reg p).D_injective q] at u
  simpa using (piece_bump (monomialColumn_from (-1) v)).mp u

lemma R_node {x} (hx : From x (-1)) :
    G.gap p • piece 0 ((L.page p).D x) = L.A p *ᵥ piece (-1) x := by
  have s : piece 0 ((L.page p).g • dzCol x) = (G.eval p).coeff 2 • -piece (-1) x := by
    refine (piece_smul (h.node_g e) hx.dz).trans ?_
    rw [page_g]
    refine congrArg₂ (· • ·) (cf_toLaurent 2 _) ?_
    funext i; rw [piece_apply,dzCol_apply,cf_dz,Pi.neg_apply,piece_apply]
    norm_num
  have n : piece 0 ((L.page p).N *ᵥ x) = (L.num p).map (·.coeff 1) *ᵥ piece (-1) x := by
    refine (piece_mv (h.node_N e) hx).trans ?_
    rw [page_N]; exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => cf_toLaurent 1 _)
  rw [LaurentComplex.D_eq,map_add,s,n,A,sub_mulVec,smul_mulVec,one_mulVec,smul_add,gap,
    inv_smul_smul₀ (h.geom.double p e).2]
  abel

lemma R_nodeClass (v) :
    G.R n p *ᵥ h.nodeClass p v = L.A p *ᵥ v := by
  rw [nodeClass_eq,h.R_class e,h.R_node e (monomialColumn_from _ _),piece_monomialColumn]
