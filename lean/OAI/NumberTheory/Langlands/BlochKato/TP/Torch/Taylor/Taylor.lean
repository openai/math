module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Tensor
public import OAI.NumberTheory.Langlands.BlochKato.TP.MPoly.Slice
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Taylor matrix kernel

On one marker axis, identify the literal jet condition with vanishing
on the prefix rows from Toric, whose symmetric powers use a unimodular
choice of site coordinates. Pass first to the standard translation matrices
(exchange coordinates at infinity). Then argue on univariate slices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Taylor

open LinearAlgebra.Langlands.BinaryJet _root_.NumberField ArithmeticIntersections.Toric Axis
open scoped Matrix

abbrev k := AlgClosure ℚ

section
open Polynomial

private def std : Option k → M k
  | some x => !![1, x; 0, 1]
  | none => !![0, 1; 1, 0]

private lemma inv_tri {A B : M k} (h : A * B = 1) (z : A 0 1 = 0) : B 0 1 = 0 := by
  have one := congrArg (fun C => C 0 0) h
  have zero := congrArg (fun C => C 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, z] at one zero
  exact zero.resolve_left (by intro e; simp [e] at one)

variable {d : ℕ}

private def vanish (r : ℕ) (u : I d → k) : Prop :=
  ∀ j, j.val < r → u j = 0

private lemma via {A B : M k} (h : A * B = 1) (z : A 0 1 = 0)
    (r : ℕ) (u : I d → k) :
    vanish r (sym d A *ᵥ u) ↔ vanish r u := by
  have step {C : M k} (z : C 0 1 = 0) {v : I d → k} (hv : vanish r v) :
      vanish r (sym d C *ᵥ v) := by
    intro i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases le_or_gt j i with l | l
    · rw [hv j (Nat.lt_of_le_of_lt l hi), mul_zero]
    · rw [sym_zero_of_lt _ z l, zero_mul]
  refine ⟨fun hu => ?_, step z⟩
  have q := step (inv_tri h z) hu
  rwa [Matrix.mulVec_mulVec, ← sym_mul, mul_eq_one_comm.mp h, sym_one, Matrix.one_mulVec] at q

private lemma standard {F : LField} {P : Apple} (hp : P.Over F)
    (r) (u : I d → k) :
    vanish r ((mat F P d).map (Apple.κ F) *ᵥ u) ↔
      vanish r (sym d (std P.value) *ᵥ u) := by
  let A := (P.basis F).map (Apple.κ F)
  let B := (P.dual F).map (Apple.κ F)
  have ab : A * B = 1 := by
    unfold A B
    rw [← Matrix.map_mul, hp.inv]
    simp
  let C := std P.value
  let E := std (P.value.map Neg.neg)
  have ec : E * C = 1 := by
    unfold E C
    cases P.value <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [std, Matrix.mul_apply, Fin.sum_univ_two]
  have z : (A*E) 0 1 = 0 := by
    have l : P.Line (A 0 0) (A 0 1) := hp.line
    unfold E
    unfold Apple.Line at l
    cases e : P.value <;> simp_all [Matrix.mul_apply, Fin.sum_univ_two, std]
  have h : A*E*(C*B) = 1 := by
    rw [mul_assoc, ← mul_assoc E, ec, one_mul, ab]
  rw [mat, map_sym, ← via h z r (sym d (std P.value) *ᵥ u), Matrix.mulVec_mulVec,
    ← sym_mul, mul_assoc, ec, mul_one]

private def crit (d r : ℕ) (p : k[X]) : Option k → Prop
  | some x => (X - C x) ^ r ∣ p
  | none => ∀ j, d < j+r → p.coeff j = 0

private lemma finite (p : k[X]) (hd : p.natDegree ≤ d)
    (u : I d → k) (hu : ∀ i, p.coeff i.val = u i) (r) (x : k) :
    vanish r (sym d (std (some x)) *ᵥ u) ↔ crit d r p (some x) := by
  have expand : p = ∑ i, monomial i.val (u i) := by
    ext j
    simp only [finsetSum_coeff, coeff_monomial]
    by_cases h : j < d+1
    · rw [Finset.sum_eq_single_of_mem ⟨j, h⟩ (Finset.mem_univ _), ite_eq_left rfl]
      · exact hu ⟨j, h⟩
      · intro i _ hi
        rw [ite_eq_right (mt Fin.ext hi)]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
      intro i _; rw [ite_eq_right (by omega)]
  have e (i : I d) : (taylor x p).coeff i.val = (sym d (std (some x)) *ᵥ u) i := by
    rw [expand, map_sum, finsetSum_coeff]
    simp [taylor_monomial, Matrix.mulVec, dotProduct, sym, col, lin, std, add_comm, mul_comm]
  rw [crit, ← map_dvd_iff (taylorEquiv x), map_pow, map_sub,
    show ⇑(taylorEquiv x) = ⇑(taylor x) from rfl,
    taylor_X, taylor_C, add_sub_cancel_right, X_pow_dvd_iff]
  constructor
  · intro h i hi
    rcases lt_or_ge d i with l | l
    · apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_taylor]; exact hd.trans_lt l
    exact (e ⟨i, by omega⟩).trans (h _ hi)
  exact fun h i hi => (e i).symm.trans (h _ hi)

private lemma infinity (p : k[X]) (hd : p.natDegree ≤ d)
    (u : I d → k) (hu : ∀ i, p.coeff i.val = u i) (r) :
    vanish r (sym d (std none) *ᵥ u) ↔ crit d r p none := by
  have e (i : I d) : (sym d (std none) *ᵥ u) i = p.coeff i.rev.val := by
    have test (j : I d) : (i.val = d - j.val) ↔ j = i.rev := by
      rw [Fin.ext_iff, Fin.val_rev]; omega
    rw [hu]
    simp [Matrix.mulVec, dotProduct, sym, col, lin, std, coeff_X_pow, test]
  rw [crit]
  constructor
  · intro h j hj
    rcases lt_or_ge d j with l | l
    · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt l)
    let i : I d := ⟨j, by omega⟩
    have : i.rev.val < r := by rw [Fin.val_rev]; dsimp [i]; omega
    simpa [e, i] using h i.rev this
  · intro h i hi
    rw [e]
    apply h
    rw [Fin.val_rev]; omega

private lemma criterion {F : LField} {P : Apple} (hp : P.Over F)
    {p : k[X]} (hd : p.natDegree ≤ d)
    {u : I d → k} (hu : ∀ i, p.coeff i.val = u i) (r) :
    vanish r ((mat F P d).map (Apple.κ F) *ᵥ u) ↔ crit d r p P.value := by
  rw [standard hp]
  cases P.value with
  | none => exact infinity p hd u hu _
  | some x => exact finite p hd u hu ..

end

variable {g n : ℕ} {a : Vec g} {F : LField}

private lemma pad_zero (b : Vec g) (u : Slot a n → k) :
    (ins (𝓞 F) a b 0 n).map (Apple.κ F) *ᵥ u = 0 ↔
      ∀ z, Low z b → u z = 0 := by
  classical
  constructor
  · intro h z hz
    have s := congrArg (fun v => (((ins (𝓞 F) a b 0 n)ᵀ).map (Apple.κ F) *ᵥ v) z) h
    simp only [Matrix.mulVec_mulVec, ← Matrix.map_mul, ins_cols, Matrix.mulVec_zero] at s
    have : In z b 0 := in_zero_iff.mpr hz
    simpa [Matrix.mulVec_diagonal, this] using s
  · intro h
    funext j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases e : ins (𝓞 F) a b 0 n j z = 0
    · simp [e]
    rw [h z (in_zero_iff.mp (ins_in e)), mul_zero]

open Function

private lemma t_apply (i) (P : Apple) (u : Slot a n → k) (z : Slot a n) (j) :
    ((T F (flag i P) a n).map (Apple.κ F) *ᵥ u) (update z i j) =
      ((mat F P _).map (Apple.κ F) *ᵥ (fun l => u (update z i l))) j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, T, kron_apply]
  symm
  refine Fintype.sum_of_injective (update z i) (fun _ _ h => by simpa using congrFun h i) _ _ ?_ ?_
  · intro w hw
    obtain ⟨b, hb, e⟩ : ∃ b ≠ i, z b ≠ w b := by
      by_contra! h
      refine hw ⟨w i, funext fun b => ?_⟩
      by_cases hb : b = i
      · subst b; simp
      simp [hb, h b hb]
    rw [Finset.prod_eq_zero (Finset.mem_univ b), map_zero, zero_mul]
    simp [flag, hb, zeroMark, mat_origin, e]
  · intro l
    rw [Finset.prod_eq_single i]
    · simp [flag]
    · intro b _ hb
      simp [flag, hb, zeroMark, mat_origin]
    · simp

private lemma rows_zero (i) (P : Apple) (u : Slot a n → k) (s : ℝ) :
    (rows F (flag i P) a (update a i s) n).map (Apple.κ F) *ᵥ u = 0 ↔
      ∀ z, vanish (deg n s+1)
        ((mat F P _).map (Apple.κ F) *ᵥ (fun l => u (update z i l))) := by
  rw [rows, Matrix.map_mul, ← Matrix.mulVec_mulVec, pad_zero]
  constructor
  · intro h z j hj
    rw [← t_apply]
    refine h _ (fun b => ?_)
    by_cases hb : b = i
    · subst b; simpa using Nat.lt_succ_iff.mp hj
    · simpa [hb] using Nat.lt_succ_iff.mp (z b).isLt
  · intro h z hz
    simpa [← t_apply] using h z (z i) (Nat.lt_succ_iff.mpr (by simpa using hz i))

open MPoly MvPolynomial

variable {μ : Type}

/-- Literal jet condition at integer depth. -/
def Condition (d r : ℕ) (p : MvPolynomial μ k) (i : μ) : Option k → Prop
  | some x => (X i - C x) ^ r ∣ p
  | none => ∀ m ∈ p.support, m i + r ≤ d

private lemma slices (d r : ℕ) (p : MvPolynomial μ k) (i : μ) (x) :
    Condition d r p i x ↔ ∀ m, crit d r (slice i m p) x := by
  cases x with
  | some x => exact jet_dvd_iff ..
  | none =>
    refine ⟨fun h m j hj => ?_, fun h m hm => ?_⟩
    · rw [coeff_slice]
      by_contra hh
      have := h _ (mem_support_iff.mpr hh)
      classical
      simp [Finsupp.update_apply] at this
      omega
    · by_contra! hh
      exact mem_support_iff.mp hm (by simpa using h m (m i) hh)

lemma kernel [Finite μ] {P : Apple} (hP : P.Over F)
    (e : μ ≃ Fin g) (i : μ) (s : ℝ)
    (v : Slot a n → F) (p : MvPolynomial μ k)
    (hex : ∀ m ∈ p.support, ∃ z : Slot a n, ∀ j, m j = (z (e j)).val)
    (coeffs : ∀ (m : μ →₀ ℕ) (z : Slot a n),
      (∀ j, m j = (z (e j)).val) → p.coeff m = F.emb (v z)) :
    (rows F (flag (e i) P) a (update a (e i) s) n).map (algebraMap (𝓞 F) F) *ᵥ v = 0 ↔
      Condition (deg n (a (e i))) (deg n s+1) p i P.value := by
  classical
  have up {b : Vec g} (B : Matrix (Slot b n) (Slot a n) (𝓞 F)) :
      B.map (algebraMap (𝓞 F) F) *ᵥ v = 0 ↔ B.map (Apple.κ F) *ᵥ (F.emb ∘ v) = 0 := by
    -- Map F.emb
    have H (x) := (F.emb).map_mulVec (B.map (algebraMap (𝓞 F) F)) v x
    simp only [Matrix.map_map] at H
    constructor
    · intro h
      funext x
      simpa [h] using! (H x).symm
    · intro h
      funext x
      apply F.emb.injective
      rw [H]
      exact (congrFun h x).trans (map_zero F.emb).symm
  rw [up, rows_zero, slices]
  have hd m : (slice i m p).natDegree ≤ deg n (a (e i)) := by
    apply (natDegree_slice_le ..).trans
    apply degreeOf_le_iff.mpr
    intro m hm
    obtain ⟨z, hz⟩ := hex m hm
    rw [hz]
    exact Nat.lt_succ_iff.mp (z _).isLt
  have hx (m : μ →₀ ℕ) (z : Slot a n)
      (h : ∀ j, m j = (z (e j)).val)
      (l : I (deg n (a (e i)))) :
      (slice i m p).coeff l.val = F.emb (v (update z (e i) l)) := by
    rw [coeff_slice]
    apply coeffs
    intro j
    by_cases h' : j = i
    · subst j; simp
    simp [Finsupp.update_apply, h', h]
  constructor
  · intro h m
    by_cases hm : ∃ l, m.update i l ∈ p.support
    · obtain ⟨l, hl⟩ := hm
      obtain ⟨z, hz⟩ := hex _ hl
      rw [← slice_update i m p l]
      exact (criterion hP (hd _) (hx _ z hz) _).mp (h z)
    simp only [mem_support_iff, ne_eq, not_exists, not_not] at hm
    have zero : slice i m p = 0 := by ext; simp [hm]
    rw [zero]
    cases P.value <;> simp [crit]
  · intro h z
    let m := Finsupp.equivFunOnFinite.symm (fun j => (z (e j)).val)
    exact (criterion hP (hd m) (hx m z (fun _ => rfl)) _).mpr (h m)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Taylor
