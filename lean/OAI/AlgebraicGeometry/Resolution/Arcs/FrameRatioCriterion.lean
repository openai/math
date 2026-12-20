module

public import OAI.AlgebraicGeometry.Resolution.Arcs.CartierFrame
public import OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
public import OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction
public import OAI.Analysis.Nonarchimedean.BoundedSeries.CoefficientReduction
public import OAI.RingTheory.AdditiveSubstitution.Reduction
import OAI.AlgebraicGeometry.Resolution.Arcs.DefectField
import OAI.AlgebraicGeometry.Resolution.Arcs.Newton
import OAI.AlgebraicGeometry.Resolution.Arcs.PolynomialFactors
import OAI.AlgebraicGeometry.Resolution.Arcs.StrictDisplacement
import OAI.LinearAlgebra.Unitriangular.Superdiagonal
import OAI.RingTheory.AdditiveSubstitution.Projection

/-!
# A displacement criterion for Cartier frame ratios

An integral frame ratio compares the image of a frame under a motion with a
frame defined over a Tate subring. If the reduced ratio fixes the frame data
and admits reparametrization, the formal square transfers strict displacement
from the compositum to the original field. The reduced ratio is then trivial.

* `CartierFrame.woundReduction` applies this argument to a constant motion. It rules out
  nonconstant based polynomial stabilizers of the reduced frame data.
* `CartierFrame.dist_lt_one_and_exists_tate_substitution` gives displacement
  strictly below one when the substituted reduction has polynomial translation
  ratio. Decimation yields a common additive substitution under which the
  motion takes values in the Tate algebra and the reduced ratio is polynomial.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean BoundedSeries Reduction Decimation Plucker
open scoped OAI.Analysis.Nonarchimedean.Unramified

universe u

variable {p n : ℕ} [Fact p.Prime]
  {Z : Type u} [NormedField Z] [IsUltrametricDist Z] [CharP Z p]
  {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z} {D : Subfield Z}

namespace Newton

/-- A based motion of the base field with trivial coefficient reduction. The integral
ratio records the discrepancy between the transported basis and a frame defined
over the Tate subring of the chosen substitution. -/
structure Motion (P : CartierFrame s X D) (h : s.CompleteCoordinateBasis X D) where
  substitution : AdditiveSubstitution.Integral p D
  hom : D →+*₁ BoundedSeries D
  constantCoeff_hom : ∀ x, constantCoeff (hom x) = x
  trivialReduction : HasTrivialReduction hom
  coordinates_isTate : ∀ i, (hom ⟨X i, h.mem i⟩).IsTate
  ratio : Unitriangular P.size (BoundedSeries D)
  constantCoeff_ratio : Unitriangular.map constantCoeff.toRingHom ratio = 1
  norm_ratio_le_one : ‖ratio‖ ≤ 1
  frame_mem : ∀ i j, (ratio⁻¹ * Unitriangular.map hom.toRingHom P.basisChange) i j ∈ substitution.tateSubring

namespace Motion

variable {P : CartierFrame s X D} {h : s.CompleteCoordinateBasis X D} (m : Motion P h)

/-- Moving coordinates. -/
def movingData := P.action.act m.ratio⁻¹ (m.hom ∘ P.data)

/-- Reduced coordinates in the moving frame. -/
def reducedCoordinates := P.action.act m.ratio.reduceCoeff⁻¹ (PowerSeries.C ∘ residue ∘ P.data)

lemma mem_of_mem_coordinateRing (x : D) (hx : (x : Z) ∈ s.coordinateRing X) :
    m.hom x ∈ m.substitution.tateSubring := by
  refine h.coordinateRing_ind (m.substitution.tateSubring.comap m.hom.toRingHom) ?_ ?_ x hx
  · intro y hy
    obtain ⟨c, hc⟩ := constant_on_base m.hom h.ground_le ⟨_, hy⟩
    change m.hom y = _ at hc
    change m.hom y ∈ m.substitution.tateSubring
    exact hc ▸ m.substitution.C_mem_tateSubring c
  · rintro ⟨_, _⟩ ⟨i, rfl⟩
    exact m.substitution.mem_tateSubring (m.coordinates_isTate i)

lemma movingData_mem (i) : m.movingData i ∈ m.substitution.tateSubring := by
  change P.action.act _ (m.hom.toRingHom ∘ P.action.act P.basisChange P.originalData) i ∈ _
  rw [FrameAction.map_act, ← FrameAction.mul_act]
  exact P.action.act_mem _ m.frame_mem
    (fun j => m.mem_of_mem_coordinateRing _ (P.originalData_mem j)) i

lemma norm_movingData : ‖m.movingData‖ ≤ 1 :=
  P.action.norm_act_le ((Unitriangular.norm_inv _).trans_le m.norm_ratio_le_one) (norm_comp_le_one _ P.norm_data)

lemma reduceCoeff_movingData : reduceCoeff ∘ m.movingData = m.reducedCoordinates := by
  rw [movingData, FrameAction.reduceCoeff_act _ ((Unitriangular.norm_inv _).trans_le m.norm_ratio_le_one)
    (norm_comp_le_one _ P.norm_data),
    Unitriangular.reduceCoeff_inv m.norm_ratio_le_one]
  unfold reducedCoordinates
  congr 1
  exact funext fun i => m.trivialReduction _ ((norm_le_pi_norm _ i).trans P.norm_data)

lemma constantCoeff_reducedRatio : Unitriangular.map PowerSeries.constantCoeff m.ratio.reduceCoeff = 1 := by
  rw [Unitriangular.constantCoeff_reduceCoeff m.norm_ratio_le_one, m.constantCoeff_ratio,
    Unitriangular.reduction_one]

lemma reducedCoordinates_mem_polynomialSubring (i) :
    m.reducedCoordinates i ∈ m.substitution.reduction.polynomialSubring := by
  rw [← m.reduceCoeff_movingData]
  exact m.substitution.reduceCoeff_mem_polynomialSubring (m.movingData_mem i)

/-- The residue ratio stabilizes the residue coordinates. -/
def FixesReduction : Prop :=
  P.action.act m.ratio.reduceCoeff (PowerSeries.C ∘ residue ∘ P.data) = PowerSeries.C ∘ residue ∘ P.data

lemma error (hs : m.FixesReduction) (i) : ‖C (P.data i) - m.movingData i‖ < 1 := by
  have he : reduceCoeff ∘ m.movingData = PowerSeries.C ∘ residue ∘ P.data := by
    rw [m.reduceCoeff_movingData, reducedCoordinates]
    exact (congrArg (P.action.act _) hs.symm).trans (P.action.inv_act_act ..)
  rw [← m.substitution.reduceCoeff_eq_reduceCoeff_iff (m.substitution.C_mem_tateSubring _) (m.movingData_mem _)
    ((C.norm_le _).trans ((norm_le_pi_norm _ i).trans P.norm_data))
    ((norm_le_pi_norm _ i).trans m.norm_movingData), reduceCoeff_C]
  exact congrFun he.symm i

/-! ## Estimates from the jet and tube filtrations -/

/-- The substitution over the compositum. -/
def targetSubstitution := m.substitution.map (compositumEmbedding s D)

lemma isTateSubring_of_basis {K : Type*} [NormedField K] [IsUltrametricDist K] [CharP K p]
    {κ : Type*} [Finite κ] {x : κ → K} (hx : IsOrthonormalPBasis p x) (a : AdditiveSubstitution.Integral p K) :
    IsTateSubring p a.tateSubring :=
  ⟨a.isClosed_tateSubring, a.C_mem_tateSubring, a.X_mem_tateSubring, a.ball_induction hx.pBasis hx.bound⟩

lemma isTateSubring_source : IsTateSubring p m.substitution.tateSubring := by
  obtain ⟨_, hx⟩ := h.exists_orthonormalPBasis
  exact isTateSubring_of_basis hx _

lemma isTateSubring_target : IsTateSubring p m.targetSubstitution.tateSubring := isTateSubring_of_basis P.pBasis _

variable (q : FormalSquare P m.hom m.ratio)

lemma rotate :
    P.action.act (Unitriangular.map q.transport.toRingHom m.ratio) (q.transport ∘ m.movingData) =
      q.motion ∘ s.inclusion D ∘ P.data := by
  change P.action.act _ (q.transport.toRingHom ∘ m.movingData) = _
  rw [← FrameAction.map_act, movingData, FrameAction.act_inv_act]
  exact funext fun i => q.commute (P.data i)

lemma satisfiesEquations : SatisfiesEquations (q.transport ∘ m.movingData) q.vectors := by
  let M := Unitriangular.map q.transport.toRingHom m.ratio
  have h : SatisfiesEquations (P.action.act M (q.transport ∘ m.movingData)) (M.actVec q.vectors) := by
    rw [m.rotate q, q.frame]
    exact P.equations.map q.motion.toRingHom
  have hf := h.act M⁻¹
  rwa [FrameAction.inv_act_act, ← Unitriangular.actVec_mul, inv_mul_cancel, Unitriangular.actVec_one] at hf

lemma mark_eq :
    mark (q.transport ∘ m.movingData) q.vectors = q.motion ∘ mark (s.inclusion D ∘ P.data) P.vectors := by
  rw [← mark_act (Unitriangular.map q.transport.toRingHom m.ratio), m.rotate q, q.frame]
  exact (map_mark q.motion.toRingHom _ _).symm

/-- Estimates on a formal square. The transport respects the substituted Tate
rings and is uniformly close to the coefficient embedding. The lifted vectors
are Tate valued and reduce to the original frame vectors. -/
structure Estimates : Prop where
  strict : dist q.transport (BoundedSeries.map (compositumEmbedding s D)) < 1
  maps : ∀ x ∈ m.substitution.tateSubring, q.transport x ∈ m.targetSubstitution.tateSubring
  mem : ∀ i, q.vectors i ∈ m.targetSubstitution.tateSubring
  close : ∀ i, ‖q.vectors i - C (P.vectors i)‖ < 1

lemma estimates (hs : m.FixesReduction) : m.Estimates q := by
  have he : ‖C ∘ P.data - m.movingData‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr (m.error hs)
  obtain ⟨r, hr0, hr1⟩ := exists_between he
  have hi : ImprovesFiltration m.substitution.tateSubring q.transport q.vectors r :=
    improvesFiltration P q.constantCoeff_transport q.constantCoeff_vectors q.basis (m.satisfiesEquations q)
      (fun i => m.substitution.tateSubring.sub_mem (m.substitution.C_mem_tateSubring _) (m.movingData_mem i))
      (fun i => (norm_le_pi_norm (C ∘ P.data - m.movingData) i).trans hr0.le)
  have hd : dist q.transport (BoundedSeries.map (compositumEmbedding s D)) =
      dist (q.transport.comp C) (C.comp (compositumEmbedding s D)) := by
    rw [dist_eq_comp_C q.transport_X (map_X _)]
    exact congrArg _ (ContractiveHom.ext fun _ => map_C _ _)
  obtain ⟨hd, hm, hy, he⟩ := hi.dist_lt_one_and_mem
    ((pi_norm_le_iff_of_nonneg zero_le_one).mp q.norm_vectors_le_one)
    m.isTateSubring_source m.isTateSubring_target (preservesScales h.ground_le _)
    (ι := compositumEmbedding s D) q.constantCoeff_transport q.transport_X
    (fun x => (m.substitution.map_mem_tateSubring_iff _ x).mpr)
    hd.le ⟨(norm_nonneg _).trans_lt hr0, hr1⟩
  exact ⟨hd, hm, hy, fun i => by simpa only [q.constantCoeff_vectors] using he i⟩

/-! ## Consequences of the estimates -/

namespace Estimates

variable {m q}

/-- Image of coordinate frame under the motion `χ` belongs to the target subring. -/
lemma original_mem (he : m.Estimates q) (i) : q.motion (P.original i) ∈ m.targetSubstitution.tateSubring := by
  let N := (m.ratio⁻¹ * Unitriangular.map m.hom.toRingHom P.basisChange)⁻¹
  have hn : Unitriangular.map q.transport.toRingHom N =
      Unitriangular.map q.motion.toRingHom (Unitriangular.map (s.inclusion D) P.basisChange⁻¹) *
        Unitriangular.map q.transport.toRingHom m.ratio := by
    dsimp only [N]
    rw [mul_inv_rev, inv_inv, map_mul, ← map_inv]
    exact congrArg (· * _) (Unitriangular.ext fun _ _ => q.commute _)
  have hy : q.motion.toRingHom ∘ P.original = (Unitriangular.map q.transport.toRingHom N).actVec q.vectors := by
    rw [hn, Unitriangular.actVec_mul, q.frame, P.frame_inv, ← Unitriangular.actVec_map]
    rfl
  change (q.motion.toRingHom ∘ P.original) i ∈ _
  rw [hy, Unitriangular.actVec_apply]
  exact m.targetSubstitution.tateSubring.sum_mem fun j _ =>
    m.targetSubstitution.tateSubring.mul_mem (he.maps _ (Unitriangular.EntriesIn.inv m.frame_mem i j)) (he.mem j)

lemma coordinate_mem (he : m.Estimates q) (i) :
    q.motion (s.completedCoordinate D i) ∈ m.targetSubstitution.tateSubring := by
  obtain ⟨c, hc, heq⟩ := P.coordinate_cover i
  rw [← show ∑ j, s.inclusion D (c j) * P.original j =
    s.completedCoordinate D i from Subtype.ext heq, map_sum]
  apply m.targetSubstitution.tateSubring.sum_mem
  intro j _
  rw [map_mul, ← q.commute]
  exact m.targetSubstitution.tateSubring.mul_mem
    (he.maps _ (m.mem_of_mem_coordinateRing _ (hc j))) (he.original_mem j)

lemma reduction_transport (he : m.Estimates q) (x) (hx : ‖x‖ ≤ 1) :
    reduceCoeff (q.transport x) =
      PowerSeries.map (ResidueRing.map (compositumEmbedding s D)) (reduceCoeff x) := by
  rw [← reduceCoeff_map _ hx]
  exact reduceCoeff_eq_of_norm_sub_lt ((q.transport.norm_sub_le _ x).trans_lt
    ((mul_le_of_le_one_right dist_nonneg hx).trans_lt he.strict))

lemma reduction_vectors (he : m.Estimates q) :
    reduceCoeff ∘ q.vectors = PowerSeries.C ∘ residue ∘ P.vectors :=
  funext fun i => (reduceCoeff_eq_of_norm_sub_lt (he.close i)).trans (reduceCoeff_C _)

/-- Residue action on the orthonormal frame. -/
lemma reduction_frame (he : m.Estimates q) :
    reduceCoeff ∘ q.motion ∘ P.vectors =
    (Unitriangular.map (PowerSeries.map (ResidueRing.map (compositumEmbedding s D))) m.ratio.reduceCoeff).actVec
      (PowerSeries.C ∘ residue ∘ P.vectors) := by
  rw [← q.frame,
    Unitriangular.reduceCoeff_actVec ((Unitriangular.norm_map_le ..).trans m.norm_ratio_le_one)
      q.norm_vectors_le_one, he.reduction_vectors,
    Unitriangular.reduceCoeff_natural _ _ he.reduction_transport m.norm_ratio_le_one]

lemma reduction_inc (he : m.Estimates q) (x : D) (hx : ‖x‖ ≤ 1) :
    reduceCoeff (q.motion (s.inclusion D x)) = reduceCoeff (C (s.inclusion D x)) := by
  rw [← q.commute, he.reduction_transport _ ((m.hom.norm_le _).trans hx),
    m.trivialReduction _ hx, reduceCoeff_C,
    PowerSeries.map_C, ← residue_map _ hx]
  rfl

lemma reduction_dot {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y : Fin n → BoundedSeries K} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    reduceCoeff (∑ i, x i * y i) = ∑ i, reduceCoeff (x i) * reduceCoeff (y i) := by
  rw [reduceCoeff_sum (fun i _ => norm_mul_le_of_left (hx i) (hy i))]
  exact Finset.sum_congr rfl fun i _ => reduceCoeff_mul (hx i) (hy i)

/-- A motion fixing the reduced frame also fixes the residues of the markers. -/
lemma reduction_marker (he : m.Estimates q) (hs : m.FixesReduction) (i : Fin s.residueRank) :
    let x := Subfield.inclusion (s.rational_le_completedField D h.ground_le) (s.markers i)
    reduceCoeff (q.motion x) = reduceCoeff (C x) := by
  intro x
  have hw j : reduceCoeff (q.transport (m.movingData j)) = reduceCoeff (C (s.inclusion D (P.data j))) := by
    rw [he.reduction_transport _ ((norm_le_pi_norm m.movingData j).trans m.norm_movingData),
      ← reduceCoeff_eq_of_norm_sub_lt (m.error hs j),
      ← reduceCoeff_map _ ((C.norm_le _).trans ((norm_le_pi_norm P.data j).trans P.norm_data)), map_C]
    rfl
  have hym j : reduceCoeff (q.vectors j) = reduceCoeff (C (P.vectors j)) :=
      reduceCoeff_eq_of_norm_sub_lt (he.close j)
  rw [show x = mark _ _ i from (Subtype.ext (P.mark_vectors_eq i)).symm]
  change reduceCoeff ((q.motion ∘ _) i) = _
  rw [← m.mark_eq q, mark, mark, map_sum]
  simp only [Function.comp_apply, map_mul]
  rw [reduction_dot, reduction_dot]
  · simp only [hw, hym]
  · exact fun j => (C.norm_le _).trans ((norm_le_pi_norm P.data (.inr (i, j))).trans P.norm_data)
  · exact fun j => (C.norm_le _).trans (P.orthonormal.norm_eq_one j).le
  · exact fun _ => (q.transport.norm_le _).trans ((norm_le_pi_norm m.movingData _).trans m.norm_movingData)
  · exact fun _ => (norm_le_pi_norm q.vectors _).trans q.norm_vectors_le_one

lemma reduction_basis_mem (he : m.Estimates q)
    (R : Subring (PowerSeries (ResidueRing (s.completedField D))))
    (hc : ∀ c, PowerSeries.C c ∈ R)
    (hv : ∀ i j, PowerSeries.map (ResidueRing.map (compositumEmbedding s D)) (m.ratio.reduceCoeff i j) ∈ R)
    (i) : reduceCoeff (q.motion (P.axis i)) ∈ R := by
  have hy j : (reduceCoeff ∘ q.motion ∘ P.vectors) j ∈ R := by
    rw [he.reduction_frame, Unitriangular.actVec_apply]
    exact R.sum_mem fun k _ => R.mul_mem (hv j k) (hc _)
  obtain ⟨d, hd, hn⟩ := P.exists_integral_coordinates _ (P.axis_mem_span i) (P.pBasis.unit i).le
  rw [← hd, map_sum]
  simp_rw [map_mul]
  rw [reduction_dot (fun j => (q.motion.norm_le _).trans (hn j))
    (fun j => (q.motion.norm_le _).trans (P.orthonormal.norm_eq_one j).le)]
  refine R.sum_mem fun j _ => R.mul_mem ?_ (hy j)
  rw [he.reduction_inc _ (hn j), reduceCoeff_C]
  exact hc _

omit [Fact p.Prime] [CharP Z p] [Finite ι] in
lemma independent (P : CartierFrame s X D) {d : Fin P.size → ResidueRing D}
    (hd : ∑ j, ResidueRing.map (compositumEmbedding s D) (d j) * residue (P.vectors j) = 0)
    (j) : d j = 0 := by
  choose c hc hc' using fun k => exists_residue (d k)
  let y k := compositumEmbedding s D (c k) * P.vectors k
  have hc'' k : ‖compositumEmbedding s D (c k)‖ ≤ 1 := hc k
  have hy k : ‖y k‖ ≤ 1 := norm_mul_le_of_left (hc'' k) (P.orthonormal.norm_eq_one k).le
  have hsum : ‖∑ k, y k‖ < 1 := by
    rw [← residue_eq_zero (Ultrametric.sum zero_le_one (fun k _ => hy k)),
      residue_sum (fun k _ => hy k)]
    refine (Finset.sum_congr rfl (fun k _ => ?_)).trans hd
    rw [residue_mul (hc'' k) (P.orthonormal.norm_eq_one k).le,
      residue_map _ (hc k), hc']
  rw [← hc', residue_eq_zero (hc j)]
  exact (P.orthonormal.coeff_le_univ c j).trans_lt hsum

lemma reducedRatio_eq_one (he : m.Estimates q) (hχ : HasTrivialReduction q.motion) : m.ratio.reduceCoeff = 1 := by
  apply Unitriangular.ext_lt
  intro i j hij
  rw [Unitriangular.one_apply_ne hij.ne]
  apply PowerSeries.ext
  intro t
  rw [map_zero]
  by_cases ht : t = 0
  · rw [ht, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← Unitriangular.map_apply, m.constantCoeff_reducedRatio,
      Unitriangular.one_apply_ne hij.ne]
  refine independent P (d := fun j => PowerSeries.coeff t (m.ratio.reduceCoeff i j)) ?_ j
  have hrow := congrArg (PowerSeries.coeff t) (congrFun he.reduction_frame i)
  simpa [Unitriangular.actVec_apply, hχ _ (P.orthonormal.norm_eq_one i).le, PowerSeries.coeff_C, ht]
    using hrow.symm

end Estimates

/-! ## Twist and detect -/

/-- Residue ratio a series in the auxiliary series of the substitution. -/
def HasReparametrizedReduction (m : Motion P h) : Prop :=
  ∀ i j, m.ratio.reduceCoeff i j ∈ (PowerSeries.reparam m.substitution.reduction.coordinate).range

lemma residue_twist {q : FormalSquare P m.hom m.ratio}
    (he : m.Estimates q) (hy : m.HasReparametrizedReduction) (i) :
    ∃ f, PowerSeries.map
      (iterateFrobenius (ResidueRing (s.completedField D)) p m.targetSubstitution.twist) f =
      reduceCoeff (m.targetSubstitution.twistedMap (q.motion (P.axis i))) := by
  have hb : reduceCoeff (q.motion (P.axis i)) ∈
      (PowerSeries.reparam m.targetSubstitution.reduction.coordinate).range := by
    apply he.reduction_basis_mem
    · exact fun c => ⟨PowerSeries.C c, PowerSeries.reparam_C _ _⟩
    · intro j k
      obtain ⟨f, hf⟩ := hy j k
      rw [← hf, PowerSeries.map_reparam _ m.substitution.reduction.constantCoeff_coordinate,
        m.substitution.reduction.map_coordinate, ← m.substitution.reduction_map]
      exact ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := hb
  rw [m.targetSubstitution.reduceCoeff_twistedMap, ← hf,
    AdditiveSubstitution.twistedMap_reparam_coordinate, AdditiveSubstitution.Integral.twist_reduction,
    ← PowerSeries.reparam_map_iterateFrobenius, PowerSeries.reparam_X_pow m.targetSubstitution.q_ne_zero]
  exact ⟨_, PowerSeries.map_expand _ _ _ f⟩

variable [IsAlgClosed Z] [CompleteSpace Z]

lemma dist_motion_lt_one {q : FormalSquare P m.hom m.ratio} (he : m.Estimates q)
    (hs : m.FixesReduction) (hy : m.HasReparametrizedReduction) :
    (∀ x, q.motion x ∈ m.targetSubstitution.tateSubring) ∧ dist q.motion C < 1 := by
  have hnorm x : ‖m.targetSubstitution.twistedMap (q.motion x)‖ ≤ ‖x‖ ^ p ^ m.targetSubstitution.twist :=
    (m.targetSubstitution.norm_twistedMap _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (q.motion.norm_le _) _)
  -- The moving frame recovers the generators so we have Tate motion
  -- on these generators after twisting (coordinate_mem); marker movement is
  -- residually trivial (reduction_marker); the hypothesis on the form of
  -- the residue ratio is designed exactly so after twisting we land
  -- in a power subfield on residual coefficients (residue_twist).
  obtain ⟨ht, c, -, hc, hd⟩ := exists_strict_bound_of_frobenius_twist s
    (s.rational_le_completedField D h.ground_le)
    (s.completedField_le_ultrapower D h.le) P.pBasis m.targetSubstitution.twist
    (m.targetSubstitution.twistedMap.comp q.motion.toRingHom)
    hnorm (by simp [q.constantCoeff_motion]) he.coordinate_mem
    (fun i => by
      dsimp only [RingHom.comp_apply, ContractiveHom.coe_toRingHom]
      rw [m.targetSubstitution.reduceCoeff_twistedMap, he.reduction_marker hs i, reduceCoeff_C,
        AdditiveSubstitution.twistedMap_C, AdditiveSubstitution.Integral.twist_reduction])
    (m.residue_twist he hy)
  refine ⟨ht, ?_⟩
  open Filter Topology in
  have hn : ∀ᶠ d : ℝ in 𝓝 1, 0 < d ∧ c < d ^ p ^ m.targetSubstitution.twist :=
    (lt_mem_nhds zero_lt_one).and
      ((continuous_id'.pow _).continuousAt.eventually_const_lt (by simpa))
  obtain ⟨d, hd1, hd0, hcd⟩ := hn.exists_lt
  refine lt_of_le_of_lt ((ContractiveHom.dist_le_iff hd0.le).mpr (fun x => ?_)) hd1
  apply le_of_pow_le_pow_left₀ m.targetSubstitution.q_ne_zero (by positivity)
  rw [mul_pow, ← m.targetSubstitution.norm_twistedMap, map_sub, m.targetSubstitution.twistedMap_C]
  exact (hd x).trans (mul_le_mul_of_nonneg_right hcd.le (by positivity))

/-- If the reduced ratio fixes the frame data and comes from a reparametrization,
it equals one. The motion has displacement below one and takes values in the
original Tate subring. -/
theorem reducedRatio_eq_one_of_fixesReduction (hs : m.FixesReduction) (hy : m.HasReparametrizedReduction) :
    m.ratio.reduceCoeff = 1 ∧ dist m.hom C < 1 ∧ ∀ x, m.hom x ∈ m.substitution.tateSubring := by
  obtain ⟨q⟩ := nonempty_formalSquare P m.hom m.constantCoeff_hom m.ratio m.constantCoeff_ratio m.norm_ratio_le_one
  have he := m.estimates q hs
  obtain ⟨ht, hd⟩ := m.dist_motion_lt_one he hs hy
  exact ⟨he.reducedRatio_eq_one (HasTrivialReduction.of_dist_lt_one hd),
    q.dist_lt_one_and_mem m.constantCoeff_hom m.isTateSubring_source m.isTateSubring_target
      (fun _ => (m.substitution.map_mem_tateSubring_iff _ _).mp) he.strict he.maps hd ht
      (preservesScales (h.ground_le.trans (s.le_completedField D)) _)⟩

/-- A polynomial correction carrying the reduced ratio to a reparametrized
stabilizer suffices for strict displacement and Tate membership. -/
theorem changeRatio (a : AdditiveSubstitution.Integral p D) (ha : m.substitution.tateSubring ≤ a.tateSubring)
    (e : Unitriangular P.size (PowerSeries (ResidueRing D)))
    (he0 : Unitriangular.map PowerSeries.constantCoeff e = 1)
    (hs : P.action.act e (PowerSeries.C ∘ residue ∘ P.data) = PowerSeries.C ∘ residue ∘ P.data)
    (hp : ∀ i j,
      (m.ratio.reduceCoeff⁻¹ * Unitriangular.map (PowerSeries.reparam a.reduction.coordinate) e) i j ∈
        a.reduction.polynomialSubring) :
    dist m.hom C < 1 ∧ (∀ x, m.hom x ∈ a.tateSubring) ∧
      (∀ i j, m.ratio.reduceCoeff i j ∈ a.reduction.polynomialSubring) := by
  let φ := PowerSeries.reparam a.reduction.coordinate
  have h0 : Unitriangular.map PowerSeries.constantCoeff (m.ratio.reduceCoeff⁻¹ * Unitriangular.map φ e) = 1 := by
    rw [map_mul, map_inv, m.constantCoeff_reducedRatio, inv_one, one_mul, ← Unitriangular.map_comp]
    rwa [show PowerSeries.constantCoeff.comp φ = PowerSeries.constantCoeff from
      RingHom.ext (PowerSeries.constantCoeff_reparam _)]
  -- Lift the residue correction.
  obtain ⟨g, gn, gr, g0, gt⟩ :=
    Unitriangular.exists_reduceCoeff_based h0 a.tateSubring a.C_mem_tateSubring fun i j => by
      obtain ⟨f, hf, hf', hf''⟩ := a.exists_reduceCoeff (hp i j)
      exact ⟨f, hf', hf'', a.polynomialSubring_le_tateSubring hf⟩
  let m' : Motion P h := {
    m with
    substitution := a
    ratio := m.ratio * g
    constantCoeff_ratio := by rw [map_mul, m.constantCoeff_ratio, g0, one_mul]
    norm_ratio_le_one := Unitriangular.mul_le m.norm_ratio_le_one gn
    frame_mem := by
      rw [mul_inv_rev, mul_assoc]
      exact Unitriangular.EntriesIn.mul (Unitriangular.EntriesIn.inv gt) (fun i j => ha (m.frame_mem i j))
  }
  -- Its effect on the residue ratio.
  have hv : m'.ratio.reduceCoeff = Unitriangular.map φ e := by
    dsimp only [m']
    rw [Unitriangular.reduceCoeff_mul m.norm_ratio_le_one gn, gr, mul_inv_cancel_left]
  have hs' : m'.FixesReduction := by
    have hφ : φ ∘ PowerSeries.C ∘ residue ∘ P.data = PowerSeries.C ∘ residue ∘ P.data :=
      funext fun i => PowerSeries.reparam_C _ _
    rw [FixesReduction, hv, ← hφ, ← FrameAction.map_act, hs]
  have hy : m'.HasReparametrizedReduction := by
    rw [HasReparametrizedReduction, hv]
    exact fun i j => ⟨e i j, rfl⟩
  obtain ⟨hv', hd, ht⟩ := m'.reducedRatio_eq_one_of_fixesReduction hs' hy
  rw [hv] at hv'
  refine ⟨hd, ht, ?_⟩
  rw [hv', mul_one] at hp
  simpa only [Unitriangular.EntriesIn, inv_inv] using Unitriangular.EntriesIn.inv hp

end Motion
end Newton

open Newton

variable [IsAlgClosed Z] [CompleteSpace Z]

/-! ## Wound reduction and the displacement criterion -/

/-- No nonconstant based polynomial path stabilizes the reduced Cartier frame data. -/
public theorem CartierFrame.woundReduction (P : CartierFrame s X D)
    (h : s.CompleteCoordinateBasis X D) : P.action.WoundReduction P.data := by
  refine ⟨P.norm_data, (P.action.woundStabilizer_iff_polynomial_series _).mpr ?_⟩
  intro v hv hv0 hvs
  obtain ⟨g, gn, rfl, g0, gp⟩ := Unitriangular.exists_reduceCoeff_based_poly hv0 hv
  let a := AdditiveSubstitution.Integral.id p D
  let m : Motion P h := {
    substitution := a
    hom := C
    constantCoeff_hom := constantCoeff_C
    trivialReduction := fun x _ => reduceCoeff_C x
    coordinates_isTate := fun _ => isTate_C _
    ratio := g
    constantCoeff_ratio := g0
    norm_ratio_le_one := gn
    frame_mem := Unitriangular.EntriesIn.mul
      (Unitriangular.EntriesIn.inv (fun i j => a.polynomialSubring_le_tateSubring (a.mem_polynomialSubring (gp i j))))
      (fun i j => a.C_mem_tateSubring (P.basisChange i j))
  }
  refine (m.reducedRatio_eq_one_of_fixesReduction hvs ?_).1
  intro i j
  rw [show m.substitution.reduction.coordinate = PowerSeries.X by simp [m, a]]
  exact ⟨m.ratio.reduceCoeff i j, by simp⟩

/-- The displacement criterion for the ratio between a transported Cartier frame and a
Tate-valued frame. The inverse reduced ratio acts polynomially on the
reduced frame data after substitution.

If the substituted ratio has polynomial translation difference, then the motion
has displacement strictly below one. A common additive substitution makes
the motion Tate valued and the reduced ratio polynomial. When the initial
substitution is trivial and the reduced ratio is a formal homomorphism, the
orbit degree bounds the degree of this new substitution. -/
public theorem CartierFrame.dist_lt_one_and_exists_tate_substitution
    (P : CartierFrame s X D) (h : s.CompleteCoordinateBasis X D)
    (τ : D →+*₁ BoundedSeries D) (hτ : ∀ x, constantCoeff (τ x) = x)
    (hg : HasTrivialReduction τ) (ht : ∀ i, (τ ⟨X i, h.mem i⟩).IsTate)
    (a : AdditiveSubstitution.Integral p D) (f : Unitriangular P.size (BoundedSeries D))
    (f0 : Unitriangular.map constantCoeff.toRingHom f = P.basisChange)
    (ft : ∀ i j, f i j ∈ a.tateSubring)
    (hv : ‖Unitriangular.map τ.toRingHom P.basisChange / f‖ ≤ 1) :
    let v := (Unitriangular.map τ.toRingHom P.basisChange / f).reduceCoeff
    let w' := P.action.act v⁻¹ (PowerSeries.C ∘ residue ∘ P.data)
    (∀ i, w' i ∈ a.reduction.polynomialSubring) ∧
      (PolynomialTranslationRatio (Unitriangular.map a.reduction.twistedMap v) →
        dist τ C < 1 ∧
          ∃ B : AdditiveSubstitution.Integral p D,
            (∀ x, τ x ∈ B.tateSubring) ∧
            (∀ i j, v i j ∈ B.reduction.polynomialSubring) ∧
            (∀ d, a = AdditiveSubstitution.Integral.id p D →
              FormalAdditiveHom v → (∀ i, PowerSeries.HasDegreeLE (w' i) d) →
              B.cover.natDegree ≤ degreeBound p P.action (ResidueRing D) d)) := by
  let m : Motion P h := {
    substitution := a
    hom := τ
    constantCoeff_hom := hτ
    trivialReduction := hg
    coordinates_isTate := ht
    ratio := Unitriangular.map τ.toRingHom P.basisChange / f
    constantCoeff_ratio := by
      have e : constantCoeff.toRingHom.comp τ.toRingHom = RingHom.id D :=
        RingHom.ext hτ
      rw [map_div, f0, ← Unitriangular.map_comp, e, Unitriangular.map_id, div_eq_mul_inv, mul_inv_cancel]
    norm_ratio_le_one := hv
    frame_mem := by rw [inv_div, div_mul_cancel]; exact ft
  }
  refine ⟨m.reducedCoordinates_mem_polynomialSubring, fun hΔ => ?_⟩
  obtain ⟨_, hx⟩ := h.exists_orthonormalPBasis
  obtain ⟨b₀, e, he0, hs, hp, hd⟩ :=
    Decimation.exists_stabilizer_factor (U := P.action) (w := residue ∘ P.data)
      (A := a.reduction) hx.residue hΔ m.reducedCoordinates_mem_polynomialSubring
  obtain ⟨b, rfl⟩ := AdditiveSubstitution.Integral.exists_reduction b₀
  rw [← AdditiveSubstitution.Integral.reduction_trans] at hp
  obtain ⟨hdτ, htτ, hpv⟩ := m.changeRatio (a.trans b) (a.tateSubring_le_trans b) e he0 hs hp
  refine ⟨hdτ, a.trans b, htτ, hpv, fun d ha => ?_⟩
  rw [show a.trans b = b by rw [ha, AdditiveSubstitution.Integral.id_trans], ← b.natDegree_cover_reduction]
  exact hd d (by rw [ha, AdditiveSubstitution.Integral.reduction_id])

end OAI.AlgebraicGeometry.Resolution.Arcs
