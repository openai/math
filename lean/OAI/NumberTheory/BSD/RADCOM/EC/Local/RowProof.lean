module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Rows
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.BandJets
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowSpec
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Adapted
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Model
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Retract
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI

/-!
# Good-prime estimates for adapted jet rows: proof

Work first in the valuation ring in KB, with integral flags.
Use a nonexpanding-on-finite-data linear retraction to get the
conclusions over the desired number field.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Matrix
universe u

variable {p : Nat.Primes} (v : Abs (some p))

namespace RowProof
section

variable (E : Curve) (F : NF) (P : E.Point KB) (S : Finset Nat.Primes) (n : ℕ)

def mat : Matrix (Fin n) (Fin n) v.V := of fun i j =>
  ⟨_, v.mem_V.mpr (v.integral_le_one (E.jetRows_integral F P S n i j))⟩

lemma map_mat :
    (mat v E F P S n).map v.V.subtype = E.jetRows F P S n := by ext; rfl

lemma map_cut (k) :
    (cutRows k (mat v E F P S n)).map v.V.subtype =
      cutRows k (E.jetRows F P S n) := by
  ext i j; rw [map_apply, cutRows_apply, cutRows_apply]
  split <;> rfl

lemma cut_field (k i j) : cutRows k (E.jetRows F P S n) i j ∈ F := by
  rw [cutRows_apply]; split
  · exact E.jetRows_field ..
  · simp

variable {S}

lemma mat_unit (hp : E.Good p) (hS : p ∈ S) :
    IsUnit (mat v E F P S n).det := by
  rw [v.V_unit]
  change v.abs (v.V.subtype _) = 1
  rw [RingHom.map_det]
  exact E.jetRows_det_abs F P S n hp hS v

variable {F P} (S)

lemma flag [JetRowThm] [E.Smooth v.V] (hP : P ∈ E.rational F) :
    E.LocalFlag (E.liftV v P) (mat v E F P S n) := by
  intro k hk x
  rw [←E.bandJets_van, E.bandJets_van_map _ _ _ (show Function.Injective v.V.subtype
    from Subtype.val_injective), E.map_liftV, ← E.jetRows_van S n hP hk,
    ← map_cut v, funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [← RingHom.map_mulVec, Pi.zero_apply, Pi.zero_apply]
  exact (map_eq_zero_iff v.V.subtype Subtype.val_injective).symm

section
variable [E.Smooth v.V]

lemma z_le (hp : E.Good p) (P Q) :
    v.abs (E.liftV v P - E.liftV v Q).z ≤ Real.exp (-E.contact v (P-Q)) := by
  rw [← E.liftV_sub]
  by_cases hz : P-Q=0
  · rw [hz, E.liftV_zero, Curve.Proj.z_zero]
    simp
  exact (E.abs_z_liftV v hp hz).le

lemma z_assoc (hp : E.Good p) {P Q L} (hL : 0 < L) (h : E.contact v (P-Q) = L)
    {a : v.V} (ha : v.abs a = Real.exp (-L)) :
    Associated (E.liftV v P - E.liftV v Q).z a := by
  have hne : P-Q ≠ 0 := by
    intro hz
    rw [hz, E.contact_zero] at h
    exact hL.ne h
  rw [← E.liftV_sub, ← dvd_dvd_iff_associated, v.V_dvd, v.V_dvd,
    E.abs_z_liftV v hp hne, h, ha]
  exact ⟨le_rfl,le_rfl⟩

end

lemma estimate {x a : v.V} {m : ℕ} {D : ℝ} (ha : v.abs a ≤ Real.exp D)
    (hx : a^m ∣ x) : v.abs (v.V.subtype x) ≤ Real.exp (D*m) := by
  apply ((v.V_dvd _ _).mp hx).trans
  change v.abs (v.V.subtype (a^m)) ≤ _
  rw [_root_.map_pow, _root_.map_pow, mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (v.abs.nonneg _) ha _

end

section

variable (F : NF)
  {ι r s c : Type*} [Fintype r] [Fintype s]

lemma descendRight [DecidableEq r]
    (T : Matrix r s v.V) (T' : Matrix r s KB)
    (e : T.map v.V.subtype = T') (hT : ∀ i j, T' i j ∈ F)
    (B : Matrix s r v.V) (hB : T * B = 1) :
    ∃ B' : Matrix s r KB, (∀ i j, B' i j ∈ F) ∧ (∀ i j, v.abs (B' i j) ≤ 1) ∧
      T' * B' = 1 := by
  obtain ⟨f,h1,hF,hv⟩ := v.exists_retract F _ (Set.finite_range
    (fun q : s × r => (B q.1 q.2 : KB)))
  refine ⟨(B.map v.V.subtype).map f, fun _ _ => hF _,
    fun i j => (hv _ ⟨(i,j),rfl⟩).trans (v.V_le (B i j)), ?_⟩
  rw [← F.matrix_map_mul_left f _ hT, ← e, ← Matrix.map_mul, hB,
    Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),
    Matrix.map_one _ (_root_.map_zero _) h1]

lemma descendSpan [Fintype c] [Fintype ι]
    (U : Matrix r c v.V) (T : ι → Matrix s c v.V)
    (M : ι → Matrix r s v.V)
    {U' : Matrix r c KB} (eu : U.map v.V.subtype = U')
    {T' : ι → Matrix s c KB} (et : ∀ z, (T z).map v.V.subtype = T' z)
    (hU : ∀ i j, U' i j ∈ F) (hT : ∀ z i j, T' z i j ∈ F)
    {C : ℝ} (h : ∀ i j, v.abs (v.V.subtype ((U - ∑ z, M z * T z) i j)) ≤ C) :
    ∃ M' : ι → Matrix r s KB, (∀ z i j, M' z i j ∈ F) ∧
      (∀ z i j, v.abs (M' z i j) ≤ 1) ∧
      ∀ i j, v.abs ((U' - ∑ z, M' z * T' z) i j) ≤ C := by
  let err (i j) := v.V.subtype ((U - ∑ z, M z * T z) i j)
  obtain ⟨f,h1,hF,hv⟩ := v.exists_retract F _ ((Set.finite_range
    (fun q : ι × r × s => (M q.1 q.2.1 q.2.2 : KB))).union
    (Set.finite_range (fun q : r × c => err q.1 q.2)))
  refine ⟨fun z => ((M z).map v.V.subtype).map f, fun _ _ _ => hF _,
    fun z i j => (hv _ (.inl ⟨(z,i,j),rfl⟩)).trans (v.V_le (M z i j)),
    fun i j => ?_⟩
  suffices f (err i j) = (U' - ∑ z, ((M z).map v.V.subtype).map f * T' z) i j by
    rw [←this]
    exact (hv _ (.inr ⟨(i,j),rfl⟩)).trans (h i j)
  unfold err
  rw [Matrix.sub_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.sum_apply,
    _root_.map_sub, _root_.map_sub, map_sum, map_sum,
    show v.V.subtype (U i j) = U' i j from congrFun (congrFun eu i) j, F.map_eq_self f h1 (hU i j)]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← F.matrix_map_mul_right f _ _ (hT z), ← et, ← Matrix.map_mul]
  rfl

end
end RowProof

open RowProof

public theorem rowContact [BandStack] [JetDivision] [JetRowThm] :
    RowContact where
  entry := by
    intro E F G S T P Q hP hQ p hp hT v n i j
    have := hp.smooth_V v
    have hu := mat_unit v E G Q n hp hT
    have hi : (E.jetRows G Q T n)⁻¹ = (mat v E G Q T n)⁻¹.map v.V.subtype := by
      apply inv_eq_right_inv
      rw [← map_mat v, ← Matrix.map_mul, mul_nonsing_inv _ hu,
        Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
    rw [hi, ← map_mat v, ← Matrix.map_mul]
    exact estimate v (z_le v E hp P Q)
      ((flag v E S n hP).entry (flag v E T n hQ) hu i j)

  prefix_approx := by
    intro E F S P Q hP hQ p hp hS v n k l hk hl
    have := hp.smooth_V v
    obtain ⟨M,hM⟩ := (flag v E S n hP).prefix_approx (flag v E S n hQ)
      (mat_unit v E F Q n hp hS) hk hl
    obtain ⟨B,hF,hv,h⟩ := descendSpan v F _ _ (fun _ : Unit => M)
      (map_cut v E F P S n k) (fun _ => map_cut v E F Q S n l)
      (cut_field E F P S n k) (fun _ => cut_field E F Q S n l)
      (fun i j => by rw [Fintype.sum_unique]; exact estimate v (z_le v E hp P Q) (hM i j))
    exact ⟨B (), hF (), hv (), fun i j => by simpa using h i j⟩

public theorem rowLocal [BandStack] [JetDivision] [JetRowThm] :
    RowLocal.{u} where
  stack := by
    intro ι _ _ E F S P hP p hp hS v hi hc n k hk
    have := hp.smooth_V v
    have hinj : Function.Injective
        (fun i => (E.liftV v (P i)).map (IsLocalRing.residue v.V)) := by
      intro i j e
      by_contra h
      exact ((E.reduce_liftV_eq v hp (hi.ne h)).mp e).ne' (hc i j h)
    obtain ⟨B,hB⟩ := Curve.LocalFlag.stack (fun i => flag v E S n (hP i))
      (fun i => mat_unit v E F (P i) n hp hS) hinj hk
    refine descendRight v F _ _ ?_ (fun i j => cut_field E F _ S n _ i.2 j) B hB
    ext i j
    exact congrFun (congrFun (map_cut v E F (P i.1) S n (k i.1)) i.2) j

  interpolation := by
    intro ι _ E F S P hP Q hQ p hp hS v L hL hc hc' a ha hv n k e t hk he ht
    have := hp.smooth_V v
    have ha1 : v.abs a < 1 := by rw [hv, Real.exp_lt_one_iff]; exact neg_lt_zero.mpr hL
    let b : v.V := ⟨a, v.mem_V.mpr ha1.le⟩
    obtain ⟨M,hM⟩ := (flag v E S n hQ).interpolate
      (fun i => flag v E S n (hP i)) (fun i => mat_unit v E F (P i) n hp hS)
      ((v.V_nonunit b).mpr ha1)
      (fun i j h => z_assoc v E hp hL (hc i j h) hv)
      (fun i => z_assoc v E hp hL (hc' i) hv) hk he ht
    refine descendSpan v F ((b^t) • cutRows k (mat v E F Q S n)) _ M ?_
      (fun z => map_cut v E F (P z) S n e) ?_
      (fun z => cut_field E F (P z) S n e) ?_
    · ext i j
      rw [map_apply, Matrix.smul_apply, smul_eq_mul, _root_.map_mul, _root_.map_pow,
        Matrix.smul_apply, ← map_cut v]
      rfl
    · intro i j
      rw [Matrix.smul_apply]
      exact F.field.mul_mem (pow_mem ha t) (cut_field E F Q S n k i j)
    · intro i j
      rw [mul_assoc, ←Nat.cast_mul]
      exact estimate v (a := b) hv.le (hM i j)

end OAI.NumberTheory.BSD.RADCOM
