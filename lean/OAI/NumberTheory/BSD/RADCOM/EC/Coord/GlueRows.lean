module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.LocalRows
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.BandJets

/-! # Gluing local jet rows

Working down the jet filtration, add a multiple of a lower-index
local row so as to match on the next vanishing space. This multiple
is controlled thanks to adelic approximation.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
open Real
open scoped Matrix
set_option autoImplicit false

variable {E : Curve} {F : NF} {P : E.Point KB} {τ : KB}
variable {S : Finset Nat.Primes} {n i j : ℕ} {C D : ℝ}

public lemma descend_rows {I J : Type*} [Fintype J] {u : I → J → KB}
    (hu : ∀ k l, u k l ∈ F) {y : I → KB} (hy : ∀ k, y k ∈ F)
    (solv : ∃ x, ∀ k, u k ⬝ᵥ x = y k) :
    ∃ x, (∀ l, x l ∈ F) ∧ ∀ k, u k ⬝ᵥ x = y k := by
  obtain ⟨g,hg⟩ := (Algebra.linearMap F KB).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F KB).injective)
  let f := (Algebra.linearMap F KB).comp g
  have fix (k) : f (y k) = y k :=
    congrArg (Algebra.linearMap F KB) (DFunLike.congr_fun hg ⟨y k, hy k⟩)
  obtain ⟨x,hx⟩ := solv
  refine ⟨f ∘ x, fun l => (g (x l)).property, fun k => ?_⟩
  rw [← fix k, ← hx k, dotProduct, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul f (⟨u k l, hu k l⟩ : F) (x l)).symm

private lemma pivot [BandStack] (hp : P ∈ E.rational F)
    (hτ : Scale F S P n τ) (hj : j+1 < n) :
    ∃ x : Fin n → KB, (∀ l, x l ∈ F) ∧ E.Van P.toProj j (E.bandSec KB n x) ∧
      E.jet P.toProj j (E.bandSec KB n x) = τ⁻¹ := by
  let J := E.bandJets P.toProj n (j+1)
  have overBand (l) : (E.band KB n l).Over F :=
    fun σ _ => E.extend_band KB n σ.toRingHom l
  have hJ (k l) : J k l ∈ F :=
    E.jet_mem (E.band_mem ..) (overBand l) hp k.val
  let y : Fin (j+1) → KB := fun k => if k.val = j then τ⁻¹ else 0
  have hy (k) : y k ∈ F := by
    unfold y
    split
    · exact inv_mem hτ.field
    · exact zero_mem F
  obtain ⟨z,hz⟩ := E.bandJets_surjective P.toProj hj y
  obtain ⟨x,hx,h⟩ := descend_rows hJ hy ⟨z, congrFun hz⟩
  have e (k) : E.jet P.toProj k.val (E.bandSec KB n x) = y k :=
    (E.bandJets_mulVec ..).symm.trans (h k)
  exact ⟨x,hx,van_iff.mpr fun k hk => (e ⟨k,by omega⟩).trans (ite_eq_right hk.ne),
    (e ⟨j,by omega⟩).trans (ite_eq_left rfl)⟩

variable {m : ℝ} {u w : Seat F → Fin n → KB}

private lemma addFamily (hC : 0 ≤ C) (hi : i < n) (hj : j < i)
    (hu : Family F P τ i C D m u) (hw : Family F P τ j C D 1 w)
    {b : Seat F → KB} {r : ℝ} (hb : ∀ s, b s ∈ F)
    (hf : ∀ p (v : Abs (some p)), v.abs (b (seat F v)) ≤ 1)
    (ha : ∀ v : Abs none, v.abs (b (seat F v)) ≤ r) :
    Family F P τ i C D (m+r) (fun s => u s + b s • w s) where
  field s l := add_mem (hu.field _ _) (mul_mem (hb _) (hw.field _ _))
  lead s x hx := by
    rw [add_dotProduct, smul_dotProduct, hu.lead s x hx,
      hw.lead s x (hx.mono hj.le), hx.jet_zero hj, mul_zero, smul_zero, add_zero]
  fin v l := (v.nonarch ..).trans (max_le (hu.fin v l)
    (abs_mul_le_one v (hf _ v) (hw.fin v l)))
  arch t := by
    rw [add_dotProduct, smul_dotProduct, add_mul]
    refine (t.σ.av.abs.add_le ..).trans (add_le_add (hu.arch t) ?_)
    rw [smul_eq_mul, map_mul]
    have h := hw.arch t
    rw [one_mul] at h
    exact mul_le_mul (ha _) (h.trans (t.allow_mono hC hj.le hi.le))
      (t.σ.av.abs.nonneg _) ((t.σ.av.abs.nonneg _).trans (ha _))

private def Matches (P : E.Point KB) (j : ℕ) (u : Seat F → Fin n → KB) : Prop :=
  ∀ x, E.Van P.toProj j (E.bandSec KB n x) →
    ∀ s t, u s ⬝ᵥ x = u t ⬝ᵥ x

-- Rows u(s) already agree on the tail j+1; now
-- a(s) = u(s) · z ∈ F is to be matched for a pivot column
-- z in tail j. Row w(s) pairs to one with z, so we add the
-- needed multiple y - a(s) of w(s).
private lemma match_step [BandStack] (hp : P ∈ E.rational F)
    (hτ : Scale F S P n τ) (hC : 0 ≤ C) (hi : i < n) (hj : j < i)
    (hu : Family F P τ i C D m u) (hw : Family F P τ j C D 1 w)
    (eq : Matches P (j+1) u) :
    ∃ u' : Seat F → Fin n → KB, Family F P τ i C D (m+exp (fee F ∅)) u' ∧
      Matches P j u' := by
  obtain ⟨z,hz,vz,ez⟩ := pivot hp hτ (j := j) (by omega)
  let a s := u s ⬝ᵥ z
  have ha (s) : a s ∈ F := sum_mem (fun l _ => mul_mem (hu.field s l) (hz l))
  have ht : FinTail a := FinTail.sum (fun l =>
    (FinTail.of_all (fun _ v => hu.fin v l)).mul (FinTail.const (z l)))
  obtain ⟨y,hy,hf,-,ha'⟩ := approx0 ∅ ha ht
  refine ⟨_, addFamily hC hi hj hu hw (b := fun s => y - a s)
    (fun s => sub_mem hy (ha s)) hf ha', ?_⟩
  intro x hx s t
  let c := τ * E.jet P.toProj j (E.bandSec KB n x)
  have v : E.Van P.toProj (j+1) (E.bandSec KB n (x - c • z)) := by
    rw [map_sub, map_smul]
    apply (hx.sub (vz.smul c)).succ_iff.mpr
    rw [map_sub, map_smul, ez, smul_eq_mul, sub_eq_zero]
    unfold c
    rw [mul_comm τ, mul_assoc, mul_inv_cancel₀ hτ.ne, mul_one]
  have e (r) : (u r + (y - a r) • w r) ⬝ᵥ x =
      u r ⬝ᵥ (x - c • z) + y * c := by
    rw [add_dotProduct, smul_dotProduct, hw.lead r x hx,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    unfold c a
    ring
  rw [e, e, eq _ v s t]

public lemma many_fee (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    n * exp c ≤ exp ((c+2) * √n) := by
  rw [add_comm, add_mul, exp_add]
  apply mul_le_mul _ (exp_le_exp.mpr (le_mul_of_one_le_right hc (sqrt_lower hn)))
    (exp_nonneg _) (exp_nonneg _)
  rw [two_mul, exp_add]
  calc
    _ = √n * √n := (mul_self_sqrt (Nat.cast_nonneg n)).symm
    _ ≤ _ := mul_self_le_mul_self (sqrt_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

/-- Integral row with envelope estimates. -/
public structure Global (F : NF) (P : E.Point KB) (i : ℕ) (C D : ℝ)
    (a : Fin n → KB) : Prop where
  field (l) : a l ∈ F
  integral (l) : IsIntegral ℤ (a l)
  arch (t : Trial E n) : t.σ.av.abs (a ⬝ᵥ t.x) ≤ t.allow P C D i

public theorem Global.mono {a : Fin n → KB} (h : Global F P i C D a) (hi : i ≤ n)
    {C' D' : ℝ} (hc : C ≤ C') (hd : D ≤ D') :
    Global F P i C' D' a :=
  ⟨h.field,h.integral,fun t => (h.arch t).trans (t.allow_le hi hc hd)⟩

private theorem glue [BandStack] (hp : P ∈ E.rational F)
    (hτ : Scale F S P n τ) (hC : 0 ≤ C) (hi : i < n)
    (h : ∀ j < n, ∃ u : Seat F → Fin n → KB, Family F P τ j C D 1 u) :
    ∃ a : Fin n → KB, Global F P i C (D + (fee F ∅ + 2)) a ∧ Leading P τ i a := by
  let m (j : ℕ) := 1 + ((i:ℝ)-j)*exp (fee F ∅)
  have aux (j) (hj : j ≤ i) :
      ∃ u : Seat F → Fin n → KB, Family F P τ i C D (m j) u ∧ Matches P j u := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [show m i = 1 by simp [m]]
      obtain ⟨u,hu⟩ := h i hi
      exact ⟨u,hu,fun x hx s t => (hu.lead s x hx).trans (hu.lead t x hx).symm⟩
    | of_succ j hj ih =>
      obtain ⟨u,hu,eq⟩ := ih
      obtain ⟨w,hw⟩ := h j (hj.trans hi)
      rw [show m j = m (j+1) + exp (fee F ∅) by unfold m; push_cast; ring]
      exact match_step hp hτ hC hi hj hu hw eq
  obtain ⟨u,hu,eq⟩ := aux 0 (Nat.zero_le _)
  obtain ⟨s⟩ := (inferInstance : Nonempty (Seat F))
  have he (t) : u s = u t := by
    funext l
    simpa using eq (Pi.single l 1) van_zero_order s t
  refine ⟨u s, ⟨hu.field s, fun l => (Abs.integral_iff _).mpr (fun p v => ?_), ?_⟩, hu.lead s⟩
  · rw [he (seat F v)]
    exact hu.fin v l
  · intro t
    rw [he (seat F t.σ.av), t.allow_add]
    refine (hu.arch t).trans (mul_le_mul_of_nonneg_right ?_ (t.allow_nonneg ..))
    refine le_trans ?_ (many_fee (by omega) (fee_nonneg F ∅))
    have he1 := one_le_exp (fee_nonneg F ∅)
    have he2 : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    simp only [m, Nat.cast_zero, sub_zero]
    linarith only [he1, mul_le_mul_of_nonneg_right he2 (exp_nonneg (fee F ∅))]

public theorem globals [CubeLaw] [BandAPI] [BandStack] (E : Curve) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : NF) (S : Finset Nat.Primes), ∃ D : ℝ, 0 ≤ D ∧
      ∀ P ∈ E.rational F, ∀ {n : ℕ}, 0 < n →
      ∃ τ, Scale F S P n τ ∧ ∀ i < n,
        ∃ a : Fin n → KB, Global F P i C D a ∧ Leading P τ i a := by
  obtain ⟨C,hC,h⟩ := families E
  refine ⟨C,hC, fun F S => ?_⟩
  obtain ⟨D,hD,f⟩ := h F S
  refine ⟨D + (fee F ∅ + 2), add_nonneg hD (add_nonneg (fee_nonneg ..) (by norm_num)), ?_⟩
  intro P hp n hn
  obtain ⟨τ,hτ,k⟩ := f P hp hn
  exact ⟨τ,hτ,fun i hi => glue hp hτ hC hi k⟩

end OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
