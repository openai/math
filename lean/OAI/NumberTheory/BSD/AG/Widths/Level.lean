module

public import OAI.NumberTheory.BSD.AG.Widths.Restrict
public import OAI.NumberTheory.BSD.AG.FMat.Vec

/-!
# Level changes and clearing denominators
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

open Filter

set_option maxSynthPendingDepth 4

namespace Axis

-- Defeq Lit.dlarge; copy to avoid imports.
/-- Sufficiently divisible. -/
def dlarge : Filter ℕ+ where
  sets := {s | ∃ m : ℕ+, ∀ n, m ∣ n → n ∈ s}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨m,hm⟩ h
    exact ⟨m,fun n hn => h (hm n hn)⟩
  inter_sets := by
    rintro _ _ ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m*n,fun k hk =>
      ⟨hm k (dvd_of_mul_right_dvd hk), hn k (dvd_of_mul_left_dvd hk)⟩⟩

instance : dlarge.NeBot := by
  constructor; intro H
  obtain ⟨m,h⟩ : ∅ ∈ dlarge := by rw [H]; trivial
  exact h m (dvd_refl m)

theorem eventually_dlarge {P : ℕ+ → Prop} :
    (∀ᶠ D in dlarge, P D) ↔ ∃ m : ℕ+, ∀ n, m ∣ n → P n :=
  Iff.rfl

theorem dlarge_dvd {m : ℕ} (hm : 0 < m) :
    ∀ᶠ D in dlarge, m ∣ D.val := by
  refine ⟨⟨m,hm⟩, fun n hn => ?_⟩
  rcases hn with ⟨k,rfl⟩
  exact dvd_mul_right m k

theorem dlarge_le_atTop : dlarge ≤ atTop := by
  apply le_iInf
  intro n
  rw [le_principal_iff]
  filter_upwards [dlarge_dvd n.pos] with k hk
  exact Nat.le_of_dvd k.pos hk

lemma dlarge_tendsto {α : Type*} {l : Filter α} {f : α → ℕ+}
    (h : ∀ m, ∀ᶠ a in l, m ∣ f a) : Tendsto f l dlarge := by
  rintro s ⟨m, hm⟩
  exact (h m).mono fun a ha => hm _ ha

end Axis

open Axis (dlarge)

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}

variable {q : ℚ} {n : ℕ}

/-! ## Clearing denominators -/

lemma eventually_mul_rat_int (q : ℚ) :
    ∀ᶠ d : ℕ+ in dlarge, ∃ n : ℤ, (d : ℕ) * q = (n : ℚ) := by
  filter_upwards [Axis.dlarge_dvd q.den_pos] with d hd
  obtain ⟨k, e⟩ := hd
  refine ⟨(k : ℤ) * q.num, ?_⟩
  rw [e, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm _ (k : ℚ), mul_assoc,
    Rat.den_mul_eq_num]

lemma eventually_ZI {z : ℂ} (h : z ∈ QI) :
    ∀ᶠ d : ℕ+ in dlarge, (d : ℕ) * z ∈ ZI := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  filter_upwards [eventually_mul_rat_int a, eventually_mul_rat_int b]
  rintro d ⟨m, hm⟩ ⟨n, hn⟩
  refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩
  · simp [ha]
    exact_mod_cast hm
  · simp [hb]
    exact_mod_cast hn

lemma RatRow.eventually_ZI (h : RatRow c x) :
    ∀ᶠ d : ℕ+ in dlarge, ∀ i, (d : ℕ) * x i ∈ ZI := by
  have h' : ∀ᶠ d : ℕ+ in dlarge, ∀ i ∈ x.support, (d : ℕ) * x i ∈ ZI :=
    (eventually_all_finset _).mpr fun i _ => BSD.eventually_ZI (h.rat i)
  filter_upwards [h'] with d hd i
  by_cases e : x i = 0
  · rw [e, mul_zero]
    exact ZI.zero_mem
  · exact hd i (Finsupp.mem_support_iff.mpr e)

lemma RatRow.eventually_agRow (h : RatRow c x) :
    ∀ᶠ d : ℕ+ in dlarge, AGRow false c ((d : ℕ) • x) := by
  filter_upwards [h.eventually_ZI] with d hd
  exact ⟨(h.nsmul _).toBlockRow, (h.nsmul _).rat, fun i _ => by simpa using hd i⟩

lemma RatBlock.eventually_ZI (h : RatBlock A) :
    ∀ᶠ d : ℕ+ in dlarge, ∀ i j, (d : ℕ) * A i j ∈ ZI := by
  obtain ⟨I, hi⟩ := A.exists_rows
  have h' : ∀ᶠ d : ℕ+ in dlarge, ∀ i ∈ I, ∀ j, (d : ℕ) * A i j ∈ ZI :=
    (eventually_all_finset _).mpr fun i _ => (h.rf i).eventually_ZI
  filter_upwards [h'] with d hd i j
  by_cases e : i ∈ I
  · exact hd i e j
  · rw [hi e, mul_zero]
    exact ZI.zero_mem

lemma RatBlock.eventually_even (h : RatBlock A) :
    ∀ᶠ d : ℕ+ in dlarge, ∀ i j, (d : ℕ) * (A i j / 2) ∈ ZI := by
  filter_upwards [(h.qsmul (2:ℚ)⁻¹).eventually_ZI] with d hd i j
  simpa [Rat.smul_def, div_eq_inv_mul] using hd i j

lemma RatBlock.agSubst (h : RatBlock A) (hi : ∀ i j, A i j ∈ ZI) :
    AGSubst false false A :=
  ⟨h, fun _ _ _ => hi _ _, by simp⟩

lemma RatBlock.eventually_agSubst (h : RatBlock A) :
    ∀ᶠ d : ℕ+ in dlarge, AGSubst false false ((d : ℕ) • A) := by
  filter_upwards [h.eventually_ZI] with d hd
  exact (h.nsmul _).agSubst fun i j => by simpa using hd i j

lemma RatBlock.eventually_agWidth (h : RatBlock W) (hs : Star.star W = W) :
    ∀ᶠ d : ℕ+ in dlarge, AGWidth false ((d : ℕ) • W) := by
  filter_upwards [h.eventually_ZI, h.eventually_even] with d hd he
  exact {
    toRatBlock := h.nsmul _
    herm := by simp [hs]
    int := fun i j _ _ => by simpa using hd i j
    evenM := fun i j _ _ _ => by simpa [mul_div_assoc] using he i j
  }

lemma RawWidth.eventually_smul (h : RawWidth t W) :
    ∀ᶠ d : ℕ+ in dlarge, AGWidth false ((d : ℕ) • W) :=
  h.eventually_agWidth h.herm

/-! ## Level matrix -/

lemma RealMatrix.lev : RealMatrix (lev J q) :=
  .diag fun _ _ => by split <;> simp

lemma GoodSubst.lev : GoodSubst (lev J q) :=
  .diag (fun _ _ _ => by split <;> simp)
    (fun _ _ => by split <;> simp)
    (fun _ _ hi => by simp [hi])

lemma RealSubst.lev : RealSubst (lev J q) :=
  GoodSubst.lev.toRealSubst

lemma RatBlock.lev : RatBlock (lev J q) := GoodSubst.lev.toRatBlock

lemma AGSubst.lev : AGSubst true true (lev J q) :=
  GoodSubst.lev.toAGSubst

lemma AGSubst.lev_natCast : AGSubst t t (BSD.lev J n) :=
  .diag (fun _ _ _ => by split <;> simp)
    (fun _ _ => by split <;> simp)
    (fun _ _ _ => by split <;> simp)

lemma lev_one (J : Scope) : lev J 1 = projW J := by simp [lev, projW, proj]

lemma FMat.In.lev : (lev J q).In J := .diag

lemma lev_apply (J : Scope) (q : ℚ) (i j : Axis) :
    lev J q i j = if i ∈ J ∧ i = j then if i.div then (q : ℂ) else 1 else 0 :=
  diag_apply ..

lemma star_lev (J : Scope) (q : ℚ) : star (lev J q) = lev J q := by
  change (lev J q).adj = _
  rw [lev, adj_diag]
  congr 1
  funext i
  split <;> simp

lemma lev_mul_apply (J : Scope) (q : ℚ) (A : Width) (i j : Axis) :
    (lev J q * A) i j = if i ∈ J then (if i.div then (q : ℂ) else 1) * A i j else 0 :=
  diag_mul_apply ..

lemma mul_lev_apply (A : Width) (J : Scope) (q : ℚ) (i j : Axis) :
    (A * lev J q) i j = if j ∈ J then A i j * (if j.div then (q : ℂ) else 1) else 0 :=
  mul_diag_apply ..

lemma vecMul_lev_apply (x : MarkRow) (J : Scope) (q : ℚ) (i : Axis) :
    (lev J q).vecMul x i = if i ∈ J then x i * (if i.div then (q : ℂ) else 1) else 0 :=
  vecMul_diag_apply ..

lemma pullW_lev_apply (J : Scope) (q : ℚ) (W : Width) (i j : Axis) :
    pullW (lev J q) W i j = if i ∈ J ∧ j ∈ J then
      (if i.div then (q : ℂ) else 1) * W i j * (if j.div then (q : ℂ) else 1)
      else 0 := by
  rw [pullW, star_lev, mul_lev_apply, lev_mul_apply]
  by_cases hi : i ∈ J <;> simp [hi]

lemma lev_mul_lev_inter (I J : Scope) (q r : ℚ) :
    lev I q * lev J r = lev (I ∩ J) (q*r) := by
  ext1 i j
  rw [lev_mul_apply, lev_apply, lev_apply]
  simp only [Finset.mem_inter, and_assoc]
  by_cases hi : i ∈ I <;> simp only [hi, true_and, false_and, ite_true, ite_false]
  by_cases hj : i ∈ J ∧ i = j
  · rw [ite_eq_left hj, ite_eq_left hj]
    split <;> simp
  · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]

lemma lev_mul_lev (J : Scope) (q r : ℚ) :
    lev J q * lev J r = lev J (q*r) := by
  rw [lev_mul_lev_inter, Finset.inter_self]

lemma lev_mul_lev_of_subset (h : I ⊆ J) (q r : ℚ) :
    lev I q * lev J r = lev I (q*r) := by
  rw [lev_mul_lev_inter, Finset.inter_eq_left.mpr h]

lemma lev_mul_lev_of_superset (h : J ⊆ I) (q r : ℚ) :
    lev I q * lev J r = lev J (q*r) := by
  rw [lev_mul_lev_inter, Finset.inter_eq_right.mpr h]

lemma lev_mul_inv (J : Scope) (h : q ≠ 0) :
    lev J q * lev J q⁻¹ = projW J := by
  rw [lev_mul_lev, mul_inv_cancel₀ h, lev_one]

lemma lev_inv_mul (J : Scope) (h : q ≠ 0) :
    lev J q⁻¹ * lev J q = projW J := by
  rw [lev_mul_lev, inv_mul_cancel₀ h, lev_one]

lemma FMat.In.pullW_lev (hw : W.In I) (h : I ⊆ J) (q : ℚ) :
    BSD.pullW (BSD.lev J q) W = BSD.pullW (BSD.lev I q) W :=
  hw.pullW_congr fun k hk _ => by simp [lev_apply, hk, h hk]

lemma FMat.In.in_pullW_lev (hw : W.In I) (J : Scope) (q : ℚ) :
    (BSD.pullW (BSD.lev J q) W).In I := by
  constructor
  · intro i j hi
    simp [pullW_lev_apply, hw.1 hi]
  · intro i j hj
    simp [pullW_lev_apply, hw.2 hj]

lemma AllDiv.lev_eq (h : AllDiv J) (q : ℚ) :
    lev J q = q • projW J := by
  ext1 i j
  rw [lev_apply, FMat.smul_apply, proj_apply]
  split
  · rename_i hi
    simp [h hi.1, Rat.smul_def]
  · rw [smul_zero]

lemma smul_pullW (r : ℝ) (A W : Width) :
    pullW (r • A) W = r ^ 2 • pullW A W := by
  rw [pullW, pullW, star_smul, star_trivial, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, sq]

lemma pullW_nsmul (n : ℕ) (A W : Width) :
    pullW (n • A) W = n ^ 2 • pullW A W := by
  simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using smul_pullW n A W

lemma pullW_qsmul (q : ℚ) (A W : Width) :
    pullW (q • A) W = q ^ 2 • pullW A W := by
  simpa only [← Rat.cast_pow, Rat.cast_smul_eq_qsmul] using smul_pullW q A W

lemma AllDiv.pullW_lev (d : AllDiv J) (hs : W.In J) (q : ℚ) :
    pullW (lev J q) W = q ^ 2 • W := by
  rw [d.lev_eq, pullW_qsmul, hs.pullW_proj]

/-! ## Passage to a finite level -/

lemma AGSubst.eventually_mul_lev (h : AGSubst true t A) :
    ∀ᶠ d : ℕ+ in dlarge, ∀ J, AGSubst false false (A * BSD.lev J d) := by
  filter_upwards [h.eventually_ZI] with d hd J
  refine (h.toRatBlock.mul .lev).agSubst fun i j => ?_
  rw [mul_lev_apply]
  split
  · cases e : j.div with
    | false => simpa using (h.int (i:=i) (j:=j) e)
    | true => simpa [mul_comm] using hd i j
  · exact ZI.zero_mem

lemma AGSubst.eventually_lev (h : AGSubst true true A) (I : Scope) (q : ℚ) :
    ∀ᶠ d : ℕ+ in dlarge, ∀ J, AGSubst false false (BSD.lev I q * A * BSD.lev J d) :=
  (AGSubst.lev.mul h).eventually_mul_lev

lemma AGRow.eventually_lev (h : AGRow true c x) :
    ∀ᶠ d : ℕ+ in dlarge, ∀ J, AGRow false c ((lev J d).vecMul x) := by
  filter_upwards [h.toRatRow.eventually_ZI] with d hd J
  have ht := h.vecMul (AGSubst.lev (J:=J) (q:=d))
  refine ⟨ht.toBlockRow, ht.rat, ?_⟩
  intro i _
  rw [vecMul_lev_apply]
  split
  · cases e : i.div with
    | false => simpa using (h.int (i:=i) e)
    | true => simpa [mul_comm] using hd i
  · exact ZI.zero_mem

private lemma mulLev_int {i j : Axis} {z : ℂ} (hd : (n : ℂ) * z ∈ ZI)
    (ho : i.div = false → j.div = false → z ∈ ZI) :
    (if i.div then (((n : ℚ) : ℂ)) else 1) * z *
      (if j.div then (((n : ℚ) : ℂ)) else 1) ∈ ZI := by
  cases ei : i.div <;> cases ej : j.div <;> simp
  · exact ho ei ej
  · rwa [mul_comm]
  · exact hd
  · exact ZI.mul_mem hd (by simp)

lemma RawWidth.eventually_lev (h : RawWidth true W) :
    ∀ᶠ d : ℕ+ in dlarge, ∀ J, RawWidth false (BSD.pullW (lev J d) W) := by
  filter_upwards [h.eventually_ZI] with d hd J
  have ht := h.pullW (AGSubst.lev (J:=J) (q:=d))
  refine ⟨ht.toBlockWidth, ht.rat, ?_⟩
  intro i j _ _
  rw [pullW_lev_apply]
  split
  · exact mulLev_int (hd i j) (fun hi hj => h.int hi hj)
  · exact ZI.zero_mem

lemma AGWidth.eventually_lev (h : AGWidth true W) :
    ∀ᶠ d : ℕ+ in dlarge, ∀ J, AGWidth false (BSD.pullW (lev J d) W) := by
  filter_upwards [h.toRawWidth.eventually_lev, h.eventually_even] with d ht hd J
  refine ⟨ht J, ?_⟩
  intro i j _ _ hm
  rw [pullW_lev_apply]
  split
  · rw [mul_div_right_comm, mul_div_assoc]
    exact mulLev_int (hd i j) (fun hi hj => h.evenM hi hj hm)
  · rw [zero_div]
    exact ZI.zero_mem

end OAI.NumberTheory.BSD
