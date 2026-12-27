module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual.Side
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.BoxFrame

/-!
# Generic residue criterion for cube duality
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual
open Box

variable {p : Nat.Primes}
variable {X Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℚ_[p] X]
  [NormedAddCommGroup Z] [NormedSpace ℚ_[p] Z]
variable {Y W : Type}
  [NormedAddCommGroup Y] [NormedSpace ℚ_[p] Y]
  [NormedAddCommGroup W] [NormedSpace ℚ_[p] W]

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]

local notation "K" => ℚ_[p]

section

open ContinuousLinearMap

variable (R) (q : X →L[ℚ_[p]] Y →L[ℚ_[p]] ℚ_[p])

private def matePre : Y →L[K] (X →L[K] R) :=
  ((compL K X K R) (Algebra.linearMap K R).toContinuousLinearMap).comp q.flip

local instance : IsBoundedSMul R (X →L[K] R) :=
  .of_norm_smul_le fun r f => opNorm_le_bound _ (by positivity) fun x => by
    rw [mul_assoc]
    exact (norm_mul_le r (f x)).trans
      (mul_le_mul_of_nonneg_left (f.le_opNorm x) (norm_nonneg _))

variable [IsUltrametricDist R]

local instance : IsUltrametricDist (X →L[K] R) := by
  refine ⟨fun f g h => ?_⟩
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← sub_add_sub_cancel f g h]
  refine opNorm_le_bound _ (by positivity) fun x =>
    (IsUltrametricDist.norm_add_le_max ..).trans <| max_le
      (((f-g).le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg x)))
      (((g-h).le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg x)))

variable [CompleteSpace R]

private def mate : Box R Y →L[R] (X →L[K] R) :=
  Box.extend p (matePre R q)

variable {R}

private lemma mate_tmul (r : R) (y : Y) (x : X) :
    mate R q (tmul r y) x = q x y • r := by
  rw [mate,extend_tmul]
  change r * algebraMap K R (q x y) = _
  rw [Algebra.smul_def,mul_comm]

private lemma mate_natural (q' : Z →L[K] W →L[K] K)
    (f : X →L[K] Z) (g : Y →L[K] W)
    (h : ∀ x y, q' (f x) (g y) = q x y) (y : Box R Y) (x : X) :
    mate R q' (right p R g y) (f x) = mate R q y x := by
  induction y using Box.induction with
  | tmul => rw [right_tmul,mate_tmul,mate_tmul,h]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h k => rw [map_add,map_add,map_add,add_apply,add_apply,h,k]

private lemma mate_wit [FiniteDimensional K R] (L : X → R)
    (h : ∀ t : R →L[K] K, ∃ y, ∀ x, q x y = t (L x)) :
    ∃ y, ∀ x, mate R q y x = L x := by
  let b := Module.finBasis K R
  choose y hy using fun i => h (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, tmul (b i) (y i), fun x => ?_⟩
  simp_rw [map_sum,sum_apply,mate_tmul,hy]
  exact b.sum_repr (L x)

variable [CompleteSpace Y] [IsUltrametricDist Y]

private lemma mate_probe (y : Box R Y) (t : R →L[K] K) (x : X) :
    q x (probe p t y) = t (mate R q y x) := by
  induction y using Box.induction with
  | tmul => rw [probe_tmul,mate_tmul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h k => rw [map_add,map_add,map_add,add_apply,map_add,h,k]

private lemma mate_ext (sep : ∀ y, (∀ x, q x y = 0) → y = 0)
    {y v : Box R Y} (h : ∀ x, mate R q y x = mate R q v x) : y = v :=
  ext_probe p fun t => sub_eq_zero.mp <| sep _ fun x => by
    rw [map_sub, mate_probe,mate_probe,h,sub_self]

end

variable (s : Side p X Z) (t : Side p Y W)
  (q : X →L[ℚ_[p]] Y →L[ℚ_[p]] ℚ_[p])
  (q' : Z →L[ℚ_[p]] W →L[ℚ_[p]] ℚ_[p])

structure Pairing : Prop where
  res : ∀ x y, q' (s.res x) (t.res y) = q x y
  phi : ∀ x y, q' (s.phi x) (t.phi y) = q x y
  gam : ∀ x y, q (s.gam x) (t.gam y) = q x y
  sep : ∀ y, (∀ x, q x y = 0) → y = 0
  sep' : ∀ y, (∀ x, q' x y = 0) → y = 0
  dense_res : DenseRange s.res
  dense_phi : DenseRange s.phi
  surj_gam : Function.Surjective s.gam

namespace Pairing

variable [IsUltrametricDist R] [CompleteSpace R]

variable (R) in
private def pair : Box R Y →ₗ[R] (Z →L[K] R) :=
  ((mate R q').comp (right p R t.res)).toLinearMap

variable {s t q q'} (h : Pairing s t q q')

include h

private lemma on_res (y : Box R Y) (x : X) :
    pair R t q' y (s.res x) = mate R q y x :=
  mate_natural q q' _ _ h.res y x

private lemma inj [CompleteSpace Y] [IsUltrametricDist Y] :
    Function.Injective (pair R t q') :=
  fun _ _ e => mate_ext q h.sep fun x => by rw [← h.on_res, ← h.on_res, e]

private lemma hor [CompleteSpace W] [IsUltrametricDist W]
    (a : R) (y : Box R Y) :
    (∀ x, pair R t q' y (s.res x) = a * pair R t q' y (s.phi x)) ↔
      right p R t.phi y = a • right p R t.res y := by
  have left (x) : pair R t q' y (s.res x) = mate R q' (right p R t.phi y) (s.phi x) :=
    (h.on_res y x).trans (mate_natural q q' _ _ h.phi y x).symm
  have rt (z) : a * pair R t q' y z = mate R q' (a • right p R t.res y) z := by
    rw [map_smul]; rfl
  simp_rw [left,rt]
  refine ⟨fun eq => mate_ext q' h.sep' fun z =>
    h.dense_phi.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) eq, ?_⟩
  intro e x
  rw [e]

private lemma vert [CompleteSpace Y] [IsUltrametricDist Y] (y : Box R Y) :
    (∀ z, pair R t q' y (s.gal z) = pair R t q' y z) ↔ right p R t.gam y = y := by
  have g (x) := mate_natural q q _ _ h.gam y x
  constructor
  · intro e
    refine mate_ext q h.sep fun x => ?_
    obtain ⟨x,rfl⟩ := h.surj_gam x
    rw [g,← h.on_res,← h.on_res,s.res_gam,e]
  · intro e z
    refine h.dense_res.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
    rw [← s.res_gam,h.on_res,h.on_res]
    simpa only [e] using g x

variable (a b : R) (hab : a*b=1)
  [CompleteSpace Y] [IsUltrametricDist Y]
  [CompleteSpace W] [IsUltrametricDist W]

include hab

private lemma cycle (y : Box R Y) :
    pair R t q' y ∈ s.Func a ↔ (t.cube b).d0 y = 0 := by
  rw [t.cycle_iff]
  refine and_congr ((h.hor a y).trans ?_) (h.vert y)
  constructor
  · intro e; rw [e,← mul_smul,mul_comm b a,hab,one_smul]
  · intro e; rw [← e,← mul_smul,hab,one_smul]

theorem duality [FiniteDimensional K R] [Module.Finite R (s.cube a).H2]
    (wit : ∀ (L : Z →L[K] R), L ∈ s.Func a → ∀ f : R →L[K] K,
      ∃ y, ∀ x, q x y = f (L (s.res x))) :
    Nonempty (Module.Dual R (s.cube a).H2 ≃ₗ[R] (t.cube b).H0) := by
  let i : (t.cube b).H0 →ₗ[R] s.Func a :=
    (pair R t q').restrict (fun y hy => (h.cycle a b hab y).mpr hy)
  obtain ⟨e⟩ := s.top_dual a
  refine ⟨e.trans (LinearEquiv.ofBijective i ⟨?_,?_⟩).symm⟩
  · exact fun _ _ eq => Subtype.ext (h.inj (congrArg Subtype.val eq))
  · rintro ⟨L,hL⟩
    obtain ⟨y,hy⟩ := mate_wit q _ (wit L hL)
    have eq : pair R t q' y = L := ContinuousLinearMap.ext fun z =>
      h.dense_res.induction_on z (isClosed_eq (by fun_prop) L.continuous)
        (fun x => (h.on_res y x).trans (hy x))
    exact ⟨⟨y,(h.cycle a b hab y).mp (eq.symm ▸ hL)⟩,Subtype.ext eq⟩

end Pairing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual
