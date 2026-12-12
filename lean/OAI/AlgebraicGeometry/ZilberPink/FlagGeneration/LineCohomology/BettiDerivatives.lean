module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.RelativeForms
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LieDerivative
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ChainRule

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Wind on the water

Derivatives in z and along parameters.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ
variable {y : ℂ → B.U.Mark} {t z : ℂ}

def sea (u : M.Fiber b) (x) :=
  (h.skin u L.laurentComplex.g)⁻¹ • h.surf u x

lemma via_air {u : ∀ r, M.Fiber (y r)} {a x x'}
    (d : HasDerivAt (fun r => h.skin (u r) L.laurentComplex.g) (h.skin (u t) a) t)
    (p : HasDerivAt (fun r => h.air (u r) x) (h.surf (u t) x') t) :
    HasDerivAt (fun r => h.surf (u r) x) (h.sea (u t) (x' - a • x)) t := by
  simp_rw [surf_eq]
  refine ((d.inv (h.dry _)).smul p).congr_deriv ?_
  rw [sea,map_sub,surf_smul,h.surf_eq (u t) x]
  rw [smul_sub,smul_smul,smul_smul,neg_div,neg_smul,← sub_eq_add_neg, Pi.inv_apply]
  congr 2; ring

lemma vert_air {u : ℂ → M.Fiber b} (e : Branch (h.lens b).z u z) (x) :
    HasDerivAt (fun w => h.air (u w) x) (h.surf (u z) (L.laurentComplex.D x)) z := by
  change HasDerivAt _ (L.note _ _ (carry (lmap _) _)) _
  rw [LaurentComplex.carry_D,map_laurentComplex]
  exact h.der_bell _ e _

lemma vert_surf {u : ℂ → M.Fiber b} (e : Branch (h.lens b).z u z) (x) :
    HasDerivAt (fun w => h.surf (u w) x) (h.sea (u z) (L.laurentComplex.MD x)) z := by
  rw [LaurentComplex.MD_eq]
  refine h.via_air (y := fun _ => b) ?_ (h.vert_air e x)
  change HasDerivAt _ (laurentEval _ (lmap _ _)) _
  rw [lmap_dz]
  exact ((laurentEval_der ((h.lens b).nz (u z)) (wash b L.laurentComplex.g)).comp z
    ((hasDerivAt_id z).congr_of_eventuallyEq e.2)).congr_deriv (mul_one _)

open Geometry

omit h in
abbrev FourierGates (B : BoundaryPair E ι) (y : ℂ → B.U.Mark) (t) (i) :=
  CoordinateMotion B.open y t i (place B (y t) (fac B i))

namespace LocalSheet
variable {h} {σ : Sheet M y} {i : Option ι}

lemma δ_skin (s : h.LocalSheet σ t z) (g : FourierGates B y t i) (f) :
    HasDerivAt (fun r => h.skin (σ (r,z)) f)
      (h.skin (σ (t,z)) (drift B i f)) t := by
  induction f using LaurentPolynomial.induction_on' with
  | add f f' ih jh => simp_rw [map_add]; exact ih.add jh
  | C_mul_T k x =>
    have e : B.open.partialD i (B.loc.ψ x) = B.loc.ψ (B.partialD i x) :=
      (bedShrinks B).partial_incl i x
    rw [drift_term,map_mul,skin_T,s.center,skin_C,map_mul]
    refine (((CoordinateMotion.der g (B.loc.ψ x)).congr_deriv
      (by rw [e]; rfl)).mul_const (z^k)).congr_of_eventuallyEq ?_
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually s.coord]
      with r a
    dsimp only [id] at a
    rw [map_mul,skin_T,skin_C,a]; rfl

lemma δ_P (s : h.LocalSheet σ t z) (g : FourierGates B y t i) :
    HasDerivAt (fun r => (L.split.P (h.liftSheet σ (r,z))).val)
      ((h.skin (σ (t,z)) L.laurentComplex.g)⁻¹ •
        ((L.split.P (h.liftSheet σ (t,z))).val * (L.logDirection i).map (h.skin (σ (t,z))))) t := by
  let u := σ (t,z)
  refine (h.split_der (s.glow g) ((h.lens _).base u) ((h.lens _).coord u)).congr_deriv ?_
  rw [skin_g,smul_comm, ← Matrix.mul_smul]
  refine congrArg (_ • ·) (congrArg (_ * ·) ?_)
  refine Matrix.ext fun j k => ?_
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.map_apply,logDirection,
    Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,map_mul,skin_C]
  congr 1
  change _ = laurentEval _ (lmap _ _)
  rw [lmap_toLaurent,laurentEval_poly ((h.lens _).nz u)]; rfl

lemma δ_air (s : h.LocalSheet σ t z) (g : FourierGates B y t i) (x) :
    HasDerivAt (fun r => h.air (σ (r,z)) x) (h.surf (σ (t,z)) (L.weightedSectionDerivative i x)) t := by
  have d : HasDerivAt (fun r => carry (h.skin (σ (r,z))) x)
      (carry (h.skin (σ (t,z))) (driftCol B i x)) t :=
    hasDerivAt_pi.mpr fun j => s.δ_skin g (x j)
  refine (der_mulVec (s.δ_P g) d).congr_deriv ?_
  rw [weightedSectionDerivative_eq,surf_eq,air_eq,map_add,carry_smul,carry_mulVec,mulVec_add,mulVec_smul,
    smul_add,inv_smul_smul₀ (h.dry _),smul_mulVec,mulVec_mulVec,add_comm]
  rfl

lemma δ_surf (s : h.LocalSheet σ t z) (g : FourierGates B y t i) (x) :
    HasDerivAt (fun r => h.surf (σ (r,z)) x)
      (h.sea (σ (t,z)) (L.weightedFormDerivative i x)) t :=
  h.via_air (s.δ_skin g _) (s.δ_air g x)

end LocalSheet

lemma surf_wind (u : M.Fiber b) (i x) :
    h.surf u (L.wind i x) = h.sea u (L.weightedFormDerivative i x) +
      h.sea u (L.laurentComplex.MD (puff G i • x)) := by
  rw [sea,sea,← smul_add,← map_add,← h.wind_eq,surf_smul,inv_smul_smul₀ (h.dry _)]
