module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Interpolation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecLevel

/-!
# Isolating inside a fiber: kernel and Bernstein polynomial
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil} {s t : P.USec} {r : ℕ}

def LowX (P : Pencil) (r : ℕ) (s : P.USec) : Prop :=
  ∀ m, r ≤ m.x → s.uni m = 0

namespace LowX

lemma iff : P.LowX r s ↔ ∀ m, s.uni m ≠ 0 → m.x < r :=
  forall_congr' fun _ ↦ by rw [← not_le]; tauto

lemma mono (hs : P.LowX r s) {k} (h : r ≤ k) : P.LowX k s := fun m hm ↦ hs m (h.trans hm)

lemma add (hs : P.LowX r s) (ht : P.LowX r t) : P.LowX r (s+t) := by
  intro m hm; simp [hs _ hm, ht _ hm]

lemma sub (hs : P.LowX r s) (ht : P.LowX r t) : P.LowX r (s-t) := by
  intro m hm; simp [hs _ hm, ht _ hm]

lemma smul (hs : P.LowX r s) (a : Qbar) : P.LowX r (a • s) := by
  intro m hm; simp [hs _ hm]

lemma zero : P.LowX r 0 := by intro; simp
lemma eq_zero (hs : P.LowX 0 s) : s = 0 := Sec.uni_eq_zero s |>.mp
  (Finsupp.ext fun m ↦ hs m (Nat.zero_le _))

lemma sum {I : Type*} {S : Finset I} {f : I → P.USec} (h : ∀ i ∈ S, P.LowX r (f i)) :
    P.LowX r (∑ i ∈ S, f i) :=
  Finset.sum_induction f _ (fun _ _ ↦ add) zero h

lemma mon {m : P.Mon} (hm : m.x < r) : P.LowX r (P.uMon m) := by
  intro n h
  simp [show m ≠ n from fun e ↦ not_le_of_gt hm (e ▸ h)]

lemma shift (x y : ℕ) :
    P.LowX (r+x) (s * P.uMon (P.mOne.shift x y)) ↔ P.LowX r s := by
  have eq : (s * P.uMon (P.mOne.shift x y)).uni =
      ∑ m ∈ s.uni.support, Finsupp.single (m.shift x y) (s.uni m) := by
    conv_lhs => rw [← s.sum_uMon, Finset.sum_mul]
    simp [Sec.uni_uMon_mul_uMon,P.times_mOne_shift]
  constructor
  · intro h m hm
    by_contra hn
    have h' := h (m.shift x y) (Nat.add_le_add_right hm _)
    simp [eq,Finsupp.single_apply,(PencilMon.shift_injective x y).eq_iff,hn] at h'
  · intro h u hu
    rw [eq, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [Finsupp.single_apply]
    split
    · subst u; exact h m (Nat.add_le_add_iff_right.mp hu)
    · rfl

lemma mul_L (z : Qbar) :
    P.LowX (r+1) (s * P.linearForm z) ↔ P.LowX r s := by
  rw [linearForm,mul_sub,mul_smul_comm]
  refine ⟨fun h ↦ ?_, fun hs ↦ ((shift 1 0).mpr hs).sub
    ((((shift 0 1).mpr hs).mono (Nat.le_succ _)).smul z)⟩
  obtain ⟨k,hk⟩ : ∃ k, P.LowX (r+k) s := by
    use s.uni.support.sup PencilMon.x + 1
    rw [iff]
    intro m hm
    have : m.x ≤ _ := Finset.le_sup (f := PencilMon.x) (Finsupp.mem_support_iff.mpr hm)
    omega
  induction k with
  | zero => exact hk
  | succ k ih =>
    apply ih
    apply (shift 1 0).mp
    change P.LowX _ (s * P.uX)
    rw [← sub_add_cancel (s * P.uX) (z • (s * P.uY))]
    exact (h.mono (by omega)).add (((shift 0 1).mpr hk).smul z)

lemma mul_L_pow (z : Qbar) (k : ℕ) :
    P.LowX (r+k) (s * P.linearForm z ^ k) ↔ P.LowX r s := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ,pow_succ, ← mul_assoc, mul_L, ih]

lemma kernel (hs : P.LowX r s) (hP : P.IsFull) {D} (hd : P.At D s) (hD : r ≤ D)
    {z : Qbar} (hz : P.Clean z)
    (ho : ∀ x ∈ P.affineFiber z, ↑r ≤ s.order () x) : s = 0 := by
  obtain ⟨u,_,he⟩ := hP (D-r) r (P.linearForm z ^ r) s
    (At.power_one (P.pure_linearForm _) _)
    (by rwa [Nat.sub_add_cancel hD])
    (pow_ne_zero _ (P.linearForm_ne_zero _)) (fun x ↦ by
      rw [← P.order_unit,← P.order_unit,Sec.order_pow]
      by_cases hx : x ∈ P.affineFiber z
      · simpa [hz.order_linearForm hx] using ho x hx
      · simp [not_ne_iff.mp (mt (P.order_linearForm_ne_zero z x).mp hx)])
  have : P.LowX 0 u := (mul_L_pow z r).mp (by rwa [zero_add, ← he])
  rw [he,this.eq_zero,zero_mul]

end LowX

variable (P) (r)

lemma le_order_pow_of_zero {P : Pencil} {x : P.Point} {s : P.USec} (h : P.uVal x s = 0) (j : ℕ) :
    ↑j ≤ (s^j).order () x := by
  have : 1 ≤ s.order () x := by
    simpa using (P.le_order_iff x s 1).mpr (by simpa [P.uJet_zero])
  simpa using nsmul_le_nsmul_right this j

def berTerm (r : ℕ) (s t : P.USec) (j : ℕ) : P.USec :=
  (↑((2*r).choose j) : Qbar) • (s^j * (t-s)^(2*r-j))

def bern (r : ℕ) (s t : P.USec) : P.USec :=
  ∑ j ∈ Finset.Icc r (2*r), P.berTerm r s t j

variable {P}

lemma bern_at {w} (hs : P.At w s) (ht : P.At w t) :
    P.At (2*r*w) (P.bern r s t) := by
  refine Sec.pure_sum fun j hj ↦ ?_
  have g := At.times (hs.power j) (At.power (ht.sub hs) (2*r-j))
  rw [← add_mul,Nat.add_sub_of_le (Finset.mem_Icc.mp hj).2] at g
  exact g.smul _

lemma bern_level {F : Level} (hP : P.AtLevel F) (hs : s.AtLevel F) (ht : t.AtLevel F) :
    (P.bern r s t).AtLevel F :=
  .sum fun _ _ ↦ .smul (.mul (fun _ ↦ hP) (hs.pow (fun _ ↦ hP) _)
    ((ht.sub hs).pow (fun _ ↦ hP) _)) (natCast_mem ..)

lemma bern_zero {x : P.Point} (h : P.uVal x s = 0) (t : P.USec) :
    ↑r ≤ (P.bern r s t).order () x := by
  rw [P.le_order_iff,bern]
  intro i hi
  rw [map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ (P.le_order_iff ..).mp ?_ _ hi
  refine le_trans ?_ (Sec.le_order_smul ..)
  rw [Sec.order_mul]
  exact le_add_right ((Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1).trans (le_order_pow_of_zero h _))


lemma bern_eq {x : P.Point} (h : P.uVal x s = P.uVal x t) :
    ↑r ≤ (P.bern r s t - t^(2*r)).order () x := by
  have e : t^(2*r) = ∑ j ∈ Finset.range (2*r+1), P.berTerm r s t j := by
    conv_lhs => rw [← add_sub_cancel s t,add_pow]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [berTerm,Algebra.smul_def,map_natCast,mul_comm]
  rw [P.le_order_iff,bern,e]
  intro i hi
  rw [map_sub,sub_eq_zero,map_sum,map_sum]
  refine Finset.sum_subset (fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)) (fun j hj hj' ↦ ?_)
  rw [Finset.mem_range] at hj
  rw [Finset.mem_Icc] at hj'
  refine (P.le_order_iff ..).mp (le_trans ?_ (Sec.le_order_smul ..)) _ hi
  rw [Sec.order_mul]
  exact le_add_left ((Nat.cast_le.mpr (show r ≤ 2*r-j by omega)).trans
    (le_order_pow_of_zero (by rw [map_sub,h,sub_self]) _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
