module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DivFilter

/-!
# Integral coefficients and clearing denominators

`QSubring.denom K D` allows denominators from a multiplicative set D of naturals.
Used here to clear denominators of Graded matrices, also useful when restricting
which denominators may be used (e.g. prime-to-p).

Main consequences: `{QMat,HMat}.Graded.eventually_integral` on `OAI.NumberTheory.BSD.RADCOM.divFilter`.
-/

@[expose] public noncomputable section

open scoped Quaternion
open Filter

namespace OAI.NumberTheory.BSD.RADCOM

variable {g : Prop} {ι κ : Type} {c : ι → Color} {d : κ → Color}

lemma mem_qIntI_iff {x : ℍ} : x ∈ qIntI ↔
    (∃ a : ℤ, (a:ℝ) = x.re) ∧ (∃ b : ℤ, (b:ℝ) = x.imI) ∧ x.imJ = 0 ∧ x.imK = 0 := by
  rw [mem_qIntI]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,by simp⟩, ⟨b,by simp⟩, by simp, by simp⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,hj,hk⟩
    exact ⟨a,b,by ext <;> simp [ha,hb,hj,hk]⟩

lemma Color.intCoeff_le (c) : intCoeff g c ≤ qIntI := by
  refine (intCoeff_mono (fun _ => trivial) c).trans ?_
  cases c
  · exact qInt_le _
  · rw [intCoeff_true_M]

lemma Color.mem_intCoeff {x : ℍ} {a} : x ∈ intCoeff g a ↔
    x ∈ qIntI ∧ (x.imI ≠ 0 → a = .M ∧ g) := by
  by_cases h : a = .M ∧ g
  · rw [h.1, intCoeff_M h.2]; simp [h.2]
  · have he : intCoeff g a = qInt := by
      cases a
      · rfl
      · exact intCoeff_of_not (fun hg => h ⟨rfl,hg⟩) _
    rw [he, mem_qInt]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨intCast_mem _ _, by simp⟩
    · rintro ⟨hx,hx'⟩
      obtain ⟨⟨b,hb⟩,_,hj,hk⟩ := mem_qIntI_iff.mp hx
      have hi : x.imI = 0 := not_ne_iff.mp (mt hx' h)
      exact ⟨b,by ext <;> simp [hb,hi,hj,hk]⟩

lemma Color.ofReal_mem_intCoeff {r : ℝ} {a} :
    (r : ℍ) ∈ intCoeff g a ↔ ∃ b : ℤ, (b:ℝ) = r := by
  rw [mem_intCoeff, mem_qIntI_iff]; simp

section

variable {A : QMat ι κ}

lemma QMat.Graded.int_mono {g h : Prop} (hA : A.Integral g c d) (gh : g → h) :
    A.Integral h c d := hA.mono (Color.intCoeff_mono gh)

lemma QMat.Graded.int_re (hA : A.Integral g c d) (i j) :
    ∃ b : ℤ, (b:ℝ) = (A i j).re :=
  (mem_qIntI_iff.mp (Color.intCoeff_le _ (hA.mem i j))).1

lemma QMat.Graded.int_imI (hA : A.Integral g c d) (i j) :
    ∃ b : ℤ, (b:ℝ) = (A i j).imI :=
  (mem_qIntI_iff.mp (Color.intCoeff_le _ (hA.mem i j))).2.1

lemma QMat.Graded.rat_re (hA : A.Graded Color.coeff c d) (i j) :
    ∃ b : ℚ, (b:ℝ) = (A i j).re :=
  (mem_qRatI_iff.mp (Color.coeff_le_qRatI _ (hA.mem i j))).1

lemma QMat.Graded.rat_imI (hA : A.Graded Color.coeff c d) (i j) :
    ∃ b : ℚ, (b:ℝ) = (A i j).imI :=
  (mem_qRatI_iff.mp (Color.coeff_le_qRatI _ (hA.mem i j))).2.1

variable {W : HMat ι}

lemma HMat.Graded.int_mono {g h : Prop} (hW : W.Integral g c) (gh : g → h) :
    W.Integral h c := hW.mat.int_mono gh

lemma HMat.Graded.int_diagonal (hW : W.Integral g c) (i) :
    ∃ b : ℤ, (b:ℝ) = W.diagonal i := hW.mat.int_re i i

lemma HMat.Graded.rat_diagonal (hW : W.Graded Color.coeff c) (i) :
    ∃ b : ℚ, (b:ℝ) = W.diagonal i := hW.mat.rat_re i i

end

variable {D : Submonoid ℕ}

namespace QSubring

/-- Allow denominators from D. -/
def denom (K : QSubring) (D : Submonoid ℕ) : QSubring where
  carrier := {x | ∃ n ∈ D, n • x ∈ K}
  zero_mem' := ⟨1, one_mem _, by simp⟩
  one_mem' := ⟨1, one_mem _, by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    refine ⟨m*n, mul_mem hm hn, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact nsmul_mem hx _
    · rw [mul_smul]; exact nsmul_mem hy _
  neg_mem' := by
    rintro x ⟨n,hn,hx⟩
    exact ⟨n,hn,by rw [smul_neg]; exact neg_mem hx⟩
  star_mem' := by
    rintro x ⟨n,hn,hx⟩
    exact ⟨n,hn,by rw [← star_nsmul]; exact star_mem hx⟩
  mul_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    refine ⟨m*n, mul_mem hm hn, ?_⟩
    rw [mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
    exact mul_mem hx hy

lemma le_denom (K : QSubring) (D : Submonoid ℕ) : K ≤ K.denom D :=
  fun _ hx => ⟨1,one_mem _,by rwa [one_smul]⟩

lemma common_denom {α : Type*} (s : Finset α) (x : α → ℍ) (K : α → QSubring)
    (h : ∀ i ∈ s, x i ∈ (K i).denom D) : ∃ n ∈ D, ∀ i ∈ s, n • x i ∈ K i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_mem _,by simp⟩
  | @insert i s hi ih =>
      obtain ⟨m,hm,hx⟩ := h i (Finset.mem_insert_self ..)
      obtain ⟨n,hn,hx'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      refine ⟨m*n,mul_mem hm hn, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [mul_comm,mul_smul]; exact nsmul_mem hx _
      · rw [mul_smul]; exact nsmul_mem (hx' j hj) _

lemma ratCast_mem_denom (K : QSubring) (q : ℚ) (hq : q.den ∈ D) :
    (q : ℍ) ∈ K.denom D := by
  refine ⟨q.den,hq,?_⟩
  have : q.den • (q:ℍ) = q.num := by
    simpa only [nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast]
      using congrArg (fun r : ℚ => (r:ℍ)) (Rat.den_mul_eq_num q)
  rw [this]
  exact intCast_mem _ _

lemma qRat_subset_denom (K : QSubring) :
    (qRat : Set ℍ) ⊆ K.denom (nonZeroDivisors ℕ) := by
  rintro x ⟨q,rfl⟩
  exact ratCast_mem_denom _ q (mem_nonZeroDivisors_iff_ne_zero.mpr q.den_ne_zero)

lemma qRatI_subset_denom :
    (qRatI : Set ℍ) ⊆ qIntI.denom (nonZeroDivisors ℕ) := by
  intro x hx
  obtain ⟨a,b,rfl⟩ := mem_qRatI.mp hx
  exact add_mem (qRat_subset_denom _ (mem_qRat.mpr ⟨_,rfl⟩))
    (mul_mem (qRat_subset_denom _ (mem_qRat.mpr ⟨_,rfl⟩)) (le_denom _ _ qi_mem_qIntI))

end QSubring

lemma Color.coeff_subset_denom (a : Color) :
    (a.coeff : Set ℍ) ⊆ (intCoeff True a).denom (nonZeroDivisors ℕ) := by
  cases a
  · exact QSubring.qRat_subset_denom _
  · rw [intCoeff_true_M]
    exact QSubring.qRatI_subset_denom

namespace QMat.Graded

variable {A : QMat ι κ}

lemma clear_denom {C : Type} {K : C → QSubring} {c : ι → C} {d : κ → C}
    (h : A.Graded (fun a => (K a).denom D) c d) :
    ∃ n ∈ D, (n • A).Graded K c d := by
  obtain ⟨s,t,hst⟩ := A.isFinite
  obtain ⟨n,hn,he⟩ := QSubring.common_denom (D := D) (s ×ˢ t)
    (fun ij => A ij.1 ij.2) (fun ij => K (c ij.1)) (fun _ _ => h.mem _ _)
  refine ⟨n,hn,(h.nsmul n).color,fun i j => ?_⟩
  by_cases hz : A i j = 0
  · simp [hz]
  · exact he (i,j) (Finset.mem_product.mpr (hst hz))

lemma eventually_clear {C : Type} {K : C → QSubring} {c : ι → C} {d : κ → C}
    (h : A.Graded (fun a => (K a).denom (nonZeroDivisors ℕ)) c d) :
    ∀ᶠ n in divFilter, (n • A).Graded K c d := by
  obtain ⟨m,hm,hA⟩ := h.clear_denom
  refine eventually_divFilter.mpr
    ⟨m, Nat.pos_of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hm), ?_⟩
  rintro n _ ⟨k,rfl⟩
  rw [mul_comm,← smul_smul]
  exact hA.nsmul _

lemma eventually_integral (h : A.Graded Color.coeff c d) :
    ∀ᶠ n in divFilter, (n • A).Integral True c d :=
  eventually_clear (h.mono Color.coeff_subset_denom)

lemma graded_qRat (h : A.Graded Color.coeff c d) (hr : A.EntriesIn qReal) :
    A.Graded (fun _ => OAI.NumberTheory.BSD.RADCOM.qRat) c d := by
  refine ⟨h.color,fun i j => ?_⟩
  rw [eq_qRatH_inf]
  exact ⟨qRatI_le_qRatH (Color.coeff_le_qRatI _ (h.mem i j)), hr i j⟩

lemma eventually_integral_real (h : A.Graded Color.coeff c d) (hr : A.EntriesIn qReal) :
    ∀ᶠ n in divFilter, (n • A).Integral False c d :=
  eventually_clear ((h.graded_qRat hr).mono fun _ => QSubring.qRat_subset_denom _)

end QMat.Graded

namespace HMat.Graded

variable {A : HMat ι}

lemma graded_qRat (h : A.Graded Color.coeff c) (hr : A.EntriesIn qReal) :
    A.Graded (fun _ => OAI.NumberTheory.BSD.RADCOM.qRat) c := h.mat.graded_qRat hr

lemma eventually_integral (h : A.Graded Color.coeff c) :
    ∀ᶠ n in divFilter, (n • A).Integral True c := h.mat.eventually_integral

lemma eventually_integral_real (h : A.Graded Color.coeff c) (hr : A.EntriesIn qReal) :
    ∀ᶠ n in divFilter, (n • A).Integral False c := h.mat.eventually_integral_real hr

end HMat.Graded
end OAI.NumberTheory.BSD.RADCOM
