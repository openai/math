module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.BandJets
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowCut
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Interp
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Contact

/-!
# Prefix estimates over smooth local models

* Stack: proper prefixes independent jointly for disjoint points.
* Contact: transition entries vanish to the index-gap order.
* Interpolation: clustered scaled jets, transferred from actual Taylor rows.

We then use these results in valuation rings, to obtain the arithmetic
bounds in `Local.Rows`, at good primes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open Matrix

variable {A : Type} [CommRing A]
  {n k l : ℕ}

private lemma rightInv {r c : Type*} [DecidableEq r] [Fintype c]
    {T : Matrix r c A} (h : Function.Surjective T.mulVec) :
    ∃ B : Matrix c r A, T * B = 1 := by
  choose x hx using fun j => h (Pi.single j 1)
  refine ⟨of fun i j => x j i, ?_⟩
  ext i j
  rw [one_apply, ←Pi.single_apply]
  exact congrFun (hx j) i

private lemma cutSurj {J : Matrix (Fin n) (Fin n) A}
    (h : IsUnit J.det) (hk : k ≤ n) :
    Function.Surjective (cutRows k J).mulVec := by
  intro y
  let x (i : Fin n) := if hi : i.val < k then y ⟨i.val, hi⟩ else 0
  refine ⟨J⁻¹ *ᵥ x, funext fun i => ?_⟩
  rw [cutRows_mulVec_le _ _ hk, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]
  simp [x]

private lemma approxFactor {r c s : Type*} [Fintype r] [Fintype c]
    {T : Matrix r c A} (h : Function.Surjective T.mulVec)
    (U : Matrix s c A) (p : A → Prop)
    (hp : ∀ x, T *ᵥ x = 0 → ∀ i, p ((U *ᵥ x) i)) :
    ∃ M : Matrix s r A, ∀ i j, p ((U - M * T) i j) := by
  classical
  obtain ⟨B,hB⟩ := rightInv h
  refine ⟨U * B, fun i j => ?_⟩
  have e : U - U * B * T = U * (1 - B * T) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rw [e]
  refine hp (fun a => (1 - B * T : Matrix c c A) a j) ?_ i
  funext a
  change (T * (1 - B * T) : Matrix r c A) a j = 0
  rw [Matrix.mul_sub, Matrix.mul_one, ←Matrix.mul_assoc, hB, Matrix.one_mul, sub_self, Matrix.zero_apply]

private lemma factor {r c s : Type*} [Fintype r] [Fintype c]
    {T : Matrix r c A} (h : Function.Surjective T.mulVec)
    (U : Matrix s c A) (hp : ∀ x, T *ᵥ x = 0 → U *ᵥ x = 0) :
    ∃ M : Matrix s r A, U = M * T := by
  obtain ⟨M,hM⟩ := approxFactor h U (· = 0) (fun x hx => congrFun (hp x hx))
  exact ⟨M, sub_eq_zero.mp (Matrix.ext hM)⟩

variable {ι : Type*} [Fintype ι]

/-- Row span of a family of matrices, allowing errors divisible by b. -/
private def errSpan {r c : Type*} [Fintype r] (U : ι → Matrix r c A) (b : A) :
    Submodule A (c → A) where
  carrier := {x | ∃ v : ι → r → A, ∀ j, b ∣ x j - ∑ i, ((v i) ᵥ* (U i)) j}
  zero_mem' := ⟨fun _ => 0, fun j => by simp⟩
  add_mem' := by
    rintro x y ⟨v,hv⟩ ⟨w,hw⟩
    refine ⟨v+w, fun j => ?_⟩
    simp only [Pi.add_apply, add_vecMul, Finset.sum_add_distrib, add_sub_add_comm]
    exact dvd_add (hv j) (hw j)
  smul_mem' := by
    rintro a x ⟨v,hv⟩
    refine ⟨a • v, fun j => ?_⟩
    simp only [Pi.smul_apply, smul_vecMul, smul_eq_mul, ←Finset.mul_sum, ←mul_sub]
    exact dvd_mul_of_dvd_right (hv j) _

variable {E : Curve} [IsLocalRing A] [E.Smooth A]

/-- Proper prefixes represent jet vanishing on a smooth local model.
Determinant unit not included. -/
@[expose]
def LocalFlag (E : Curve) [E.Smooth A] (P : E.Proj A) (J : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ ⦃k : ℕ⦄, k < n → ∀ x, cutRows k J *ᵥ x = 0 ↔ E.Van P k (E.bandSec A n x)

namespace LocalFlag

variable [BandStack]
  {P Q : E.Proj A}
  {J K : Matrix (Fin n) (Fin n) A}

theorem factors (hJ : E.LocalFlag P J) (hk : k < n) :
    ∃ C : Matrix (Fin k) (Fin k) A, cutRows k J = C * (E.bandJets P n k) :=
  factor (E.bandJets_surjective P hk) _ fun x hx =>
    (hJ hk x).mpr ((E.bandJets_van ..).mp hx)

theorem stack [DecidableEq ι]
    {P : ι → E.Proj A} {J : ι → Matrix (Fin n) (Fin n) A}
    (hJ : ∀ i, E.LocalFlag (P i) (J i)) (hu : ∀ i, IsUnit (J i).det)
    (hi : Function.Injective fun i => (P i).map (IsLocalRing.residue A))
    {k : ι → ℕ} (hk : ∑ i, k i < n) :
    ∃ B : Matrix (Fin n) ((i : ι) × Fin (k i)) A, stackRows k J * B = (1 : Matrix _ _ A) := by
  have hk' (i) : k i < n :=
    lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ i)) hk
  apply rightInv
  intro y
  choose x hx using fun i => cutSurj (hu i) (hk' i).le (fun j => y ⟨i,j⟩)
  obtain ⟨w,hw⟩ := E.bandJets_stack_surjective P hi k hk
    (fun i => E.bandJets (P i) n (k i) *ᵥ x i)
  refine ⟨w, funext ?_⟩
  rintro ⟨i,j⟩
  obtain ⟨C,hC⟩ := (hJ i).factors (hk' i)
  have e : cutRows (k i) (J i) *ᵥ w = (fun j => y ⟨i,j⟩) := by
    rw [←hx, hC, ←mulVec_mulVec, hw, mulVec_mulVec]
  exact congrFun e j

variable [JetDivision]

theorem dvd (hJ : E.LocalFlag P J)
    (hK : E.LocalFlag Q K) (hu : IsUnit K.det) (hk : k ≤ n) (hl : l ≤ n)
    (x : Fin n → A) (hx : cutRows l K *ᵥ x = 0) (i : Fin k) :
    (P-Q).z ^ (l+1-k) ∣ (cutRows k J *ᵥ x) i := by
  rcases hl.eq_or_lt with rfl|hl
  · have : x = 0 := by
      rw [cutRows_self] at hx
      calc x
        _ = K⁻¹ *ᵥ (K *ᵥ x) := by rw [mulVec_mulVec, nonsing_inv_mul K hu, one_mulVec]
        _ = 0 := by rw [hx, mulVec_zero]
    simp [this]
  rcases hk.eq_or_lt with rfl|hk
  · simp [Nat.sub_eq_zero_of_le hl]
  obtain ⟨C,hC⟩ := hJ.factors hk
  have hvan := (hK hl x).mp hx
  rw [hC, ←mulVec_mulVec, mulVec, dotProduct]
  refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
  rw [E.bandJets_mulVec]
  exact dvd_trans (pow_dvd_pow _ (by omega : l+1-k ≤ l-j.val))
    (hvan.jet_dvd (E.bandSec_mem ..) P j)

theorem entry (hJ : E.LocalFlag P J) (hK : E.LocalFlag Q K) (hu : IsUnit K.det)
    (i j : Fin n) :
    (P-Q).z ^ (j.val-i.val) ∣ (J * K⁻¹) i j := by
  have hx : cutRows j.val K *ᵥ (K⁻¹ *ᵥ Pi.single j 1) = 0 := by
    rw [cutRows_mulVec_zero_iff]
    intro t ht
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec,
      Pi.single_eq_of_ne (ne_of_lt (show t < j from ht))]
  have h := hJ.dvd hK hu i.isLt j.isLt.le _ hx ⟨i.val, by omega⟩
  rw [Nat.succ_sub_succ_eq_sub, cutRows_mulVec_le _ _ i.isLt,
    mulVec_mulVec, mulVec_single_one] at h
  exact h

theorem prefix_approx (hJ : E.LocalFlag P J)
    (hK : E.LocalFlag Q K) (hu : IsUnit K.det) (hk : k ≤ n) (hl : l ≤ n) :
    ∃ M : Matrix (Fin k) (Fin l) A, ∀ i j,
      (P-Q).z ^ (l+1-k) ∣ (cutRows k J - M * cutRows l K) i j :=
  approxFactor (cutSurj hu hl) _ (_ ∣ ·) (hJ.dvd hK hu hk hl)

theorem interpolate
    {P : ι → E.Proj A} {J : ι → Matrix (Fin n) (Fin n) A}
    (hK : E.LocalFlag Q K) (hJ : ∀ i, E.LocalFlag (P i) (J i)) (hu : ∀ i, IsUnit (J i).det)
    {a : A} (ha : ¬ IsUnit a)
    (hP : ∀ i j, i ≠ j → Associated (P i - P j).z a)
    (hQ : ∀ i, Associated (Q-P i).z a)
    (hk : k < n) (hl : l < n) {t : ℕ} (ht : k ≤ t + 1) :
    ∃ M : ι → Matrix (Fin k) (Fin l) A, ∀ i j, a ^ (Fintype.card ι * l) ∣
      ((a ^ t) • cutRows k K - ∑ z, M z * cutRows l (J z)) i j := by
  classical
  rcases k with _|k0
  · exact ⟨0, fun i => Fin.elim0 i⟩
  let k := k0 + 1
  let m := Fintype.card ι * l
  let U := fun z => cutRows l (J z)
  let D := errSpan U (a ^ m)
  have err (v : Fin n → A) : (a ^ m) • v ∈ D :=
    ⟨fun _ => 0, fun j => by simp⟩
  have gen (z) : ∃ s ∈ (n • E.theta A).sects, IsUnit (E.jet (P z) 0 s) := by
    obtain ⟨x,hx⟩ := E.bandJets_surjective (P z) (by omega : 1 < n) (fun _ => 1)
    refine ⟨_, E.bandSec_mem A n x, ?_⟩
    have e := congrFun hx 0
    rw [E.bandJets_mulVec, Fin.val_zero] at e
    rw [e]
    exact isUnit_one
  have base (z : ι) (i : Fin l) : E.bandJets (P z) n l i ∈ D := by
    obtain ⟨C,hC⟩ := factor (cutSurj (hu z) hl.le) (E.bandJets (P z) n l)
      (fun x hx => (E.bandJets_van ..).mpr ((hJ z hl x).mp hx))
    rw [hC]
    refine ⟨Pi.single z (C i), fun j => ?_⟩
    rw [Finset.sum_eq_single z, Pi.single_eq_same]
    · rw [show (C * cutRows l (J z)) i j = ((C i) ᵥ* U z) j from rfl, sub_self]
      exact dvd_zero _
    · intro p _ h; rw [Pi.single_eq_of_ne h, zero_vecMul]; rfl
    · simp
  have est := interp_jets D a P Q ha hP hQ m (fun _ => l) (by simp [m])
    _ gen (E.band A n) (E.band_mem A n) err
    (fun z i hi => D.smul_mem (a ^ i) (base z ⟨i,hi⟩))
  have mid (i : Fin k) : (a ^ t) • E.bandJets Q n k i ∈ D := by
    have hi := i.isLt
    rw [←Nat.sub_add_cancel (show i.val ≤ t by unfold k at hi; omega), pow_add, mul_smul]
    exact D.smul_mem _ (est i)
  have last (i : Fin k) : (a ^ t) • cutRows k K i ∈ D := by
    obtain ⟨C,hC⟩ := hK.factors (k := k) hk
    have eq : (a ^ t) • cutRows k K i =
        ∑ j, C i j • ((a ^ t) • E.bandJets Q n k j) := by
      funext p
      rw [hC, Pi.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [eq]
    exact D.sum_mem (fun j _ => D.smul_mem _ (mid j))
  change ∀ i, ∃ v : ι → Fin l → A, ∀ j,
    a ^ m ∣ a ^ t * cutRows k K i j - ∑ z, (v z ᵥ* U z) j at last
  choose v hv using last
  refine ⟨fun z => of fun i => v i z, fun i j => ?_⟩
  rw [Matrix.sub_apply, Matrix.sum_apply]
  exact hv i j

end LocalFlag
end OAI.NumberTheory.BSD.RADCOM.Curve
