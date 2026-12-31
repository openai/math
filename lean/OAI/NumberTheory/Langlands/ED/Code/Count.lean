module

public import OAI.NumberTheory.Langlands.ED.Code.Surface
public import OAI.NumberTheory.Langlands.ED.Code.Grid

/-!
# Torsion enumeration for the square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix


variable {n ι : Type} {S : Mat}

def reds (x : n → P) := fun i => red (x i)

lemma reds_eq {x y : n → P} :
    reds x = reds y ↔ Periods (x - y) :=
  funext_iff.trans (forall_congr' fun _ => red_eq_iff)

@[simp] lemma reds_zero : reds (0 : n → P) = 0 := funext fun _ => map_zero _
@[simp] lemma reds_add (x y : n → P) : reds (x+y) = reds x + reds y :=
  funext fun _ => map_add _ _ _

@[simp] lemma reds_eq_zero {x : n → P} : reds x = 0 ↔ Periods x := by
  rw [← reds_zero, reds_eq, sub_zero]

/-- Enumerating preimages under an isogeny. -/
structure Reps (S : Mat) (z : Plane) (r : ι → Plane) : Prop where
  good (i) : reds (mp S *ᵥ r i) = reds z
  full (x : Plane) (h : reds (mp S *ᵥ x) = reds z) : ∃ i, reds (r i) = reds x
  unique : Function.Injective (reds ∘ r)

lemma Reps.periods {r : ι → Plane} (h : Reps S 0 r) (i) :
    Periods (mp S *ᵥ r i) := by simpa using h.good i

lemma Reps.shift [Finite ι] {r : ι → Plane} (h : Reps S 0 r)
    (a) (ha : Periods (mp S *ᵥ a)) :
    ∃ e : ι ≃ ι, ∀ i, Periods (r (e i) - (a + r i)) := by
  choose f hf using fun i => h.full (a + r i)
    (by simpa only [mulVec_add, reds_zero, reds_eq_zero] using ha.add (h.periods i))
  have hi : Function.Injective f := by
    intro i j hij
    apply h.unique
    change reds (r i) = reds (r j)
    rw [← add_right_inj (reds a), ← reds_add, ← reds_add, ← hf, ← hf, hij]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),
    fun i => reds_eq.mp (hf i)⟩

private lemma reps_tri (hs : S.det ≠ 0) (ht : S 1 0 = 0) (z : Plane) [Fintype ι]
    (hi : Fintype.card ι = S.det ^ 2) :
    ∃ r : ι → Plane, Reps S z r := by
  rw [det_fin_two, ht, mul_zero, sub_zero] at hs hi
  have : NeZero (S 0 0) := ⟨left_ne_zero_of_mul hs⟩
  have : NeZero (S 1 1) := ⟨right_ne_zero_of_mul hs⟩
  let e : ι ≃ Grid (S 0 0) × Grid (S 1 1) :=
    Fintype.equivOfCardEq (by
      apply_fun (Nat.cast : ℕ → ℤ)
      · rw [hi, Fintype.card_prod, Nat.cast_mul, grid_card, grid_card, mul_pow]
      · exact Nat.cast_injective)
  have iff (x : Plane) : reds (mp S *ᵥ x) = reds z ↔
      S 1 1 • red (x 1) = red (z 1) ∧
      S 0 0 • red (x 0) = red (z 0) - S 0 1 • red (x 1) := by
    rw [funext_iff, Fin.forall_fin_two, and_comm, eq_sub_iff_add_eq]
    simp [reds, mulVec, dotProduct, Fin.sum_univ_two, ht, ← map_zsmul, zsmul_eq_mul]
  let y := grid (S 1 1) (z 1)
  let t j := z 0 - S 0 1 • y j
  let f j := grid (S 0 0) (t j)
  refine ⟨fun i => ![f (e i).2 (e i).1, y (e i).2], ?_, ?_, ?_⟩
  · intro i
    rw [iff]
    exact ⟨grid_red_zsmul .., (grid_red_zsmul ..).trans (by simp [t, ← map_zsmul])⟩
  · intro x hx
    obtain ⟨h, h'⟩ := (iff x).mp hx
    obtain ⟨j,hj⟩ := grid_cover h
    change red (y j) = _ at hj
    have : S 0 0 • red (x 0) = red (t j) := by simp only [map_sub, map_zsmul, h', t, hj]
    obtain ⟨i, hi'⟩ := grid_cover this
    refine ⟨e.symm (i,j), ?_⟩
    rw [e.apply_symm_apply, funext_iff, Fin.forall_fin_two]
    exact ⟨hi',hj⟩
  · intro i j hij
    have h1 : (e i).2 = (e j).2 := grid_injective _ (congrFun hij 1)
    have h0 : red (f (e i).2 (e i).1) = red (f (e j).2 (e j).1) := congrFun hij 0
    rw [h1] at h0
    exact e.injective (Prod.ext (grid_injective _ h0) h1)

lemma reps (hs : S.det ≠ 0) (z : Plane) [Fintype ι]
    (hi : Fintype.card ι = S.det ^ 2) :
    ∃ r : ι → Plane, Reps S z r := by
  obtain ⟨U, hU, hz⟩ : ∃ U : Mat, U.det = 1 ∧ (U * S) 1 0 = 0 := by
    rw [det_fin_two] at hs
    suffices ∀ (a c : ℤ) (_ : a * S 1 1 - S 0 1 * c ≠ 0),
        ∃ U : Mat, U.det = 1 ∧ U 1 0 * a + U 1 1 * c = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this _ _ hs
    intro a c hn
    obtain ⟨r,hr⟩ := Int.gcd_dvd_left a c
    obtain ⟨s,hs'⟩ := Int.gcd_dvd_right a c
    obtain ⟨d,e,f,h⟩ : ∃ d e f : ℤ, a = d*r ∧ c = d*s ∧ d = a*e+c*f :=
      ⟨_, _, _, hr, hs', Int.gcd_eq_gcd_ab a c⟩
    obtain ⟨rfl,rfl,h⟩ := h
    have hd : d ≠ 0 := by rintro rfl; simp at hn
    refine ⟨!![e,f; -s,r], ?_, ?_⟩
    · apply mul_left_cancel₀ hd
      simp [det_fin_two]
      linear_combination -h
    · simp; ring
  have hdet : (U * S).det = S.det := by simp [det_mul, hU]
  obtain ⟨r,h⟩ := reps_tri (by rwa [hdet]) hz (mp U *ᵥ z) (ι := ι) (by rwa [hdet])
  have iff (x : Plane) :
      reds (mp (U * S) *ᵥ x) = reds (mp U *ᵥ z) ↔ reds (mp S *ᵥ x) = reds z := by
    rw [mp_mul, ← mulVec_mulVec, reds_eq, reds_eq, ← mulVec_sub]
    refine ⟨fun hx => ?_, fun hx => hx.mulVec _⟩
    have := hx.mulVec U.adjugate
    rwa [mulVec_mulVec, ← mp_mul, adjugate_mul, hU, one_smul, mp_one, one_mulVec] at this
  exact ⟨r, fun i => (iff _).mp (h.good i), fun x hx => h.full x ((iff _).mpr hx), h.unique⟩

/-- Matrix with columns p and q. -/
def cols (p q : Dir) : Mat := Matrix.of fun i => ![p i,q i]

@[simp] lemma cols_det (p q : Dir) : (cols p q).det = det₂ p q := by
  simp [det_fin_two, cols, det₂, turn, dotProduct, Fin.sum_univ_two]
  ring

lemma cols_act (p q : Dir) (x : Plane) :
    mp (cols p q) *ᵥ x = x 0 • vp p + x 1 • vp q := by
  ext i : 1
  simp [mulVec, dotProduct, Fin.sum_univ_two, cols, mul_comm]

theorem torsionCounts : TorsionCounts where
  torsion {d} hd {ι} _ hi := by
    have : NeZero d := ⟨hd⟩
    let e : ι ≃ Grid d := Fintype.equivOfCardEq (Nat.cast_injective (hi.trans grid_card.symm))
    refine ⟨grid d 0 ∘ e, (grid_injective 0).comp e.injective, ?_, ?_⟩
    · intro i
      simpa using grid_red_mul 0 (e i)
    · intro t ht
      have : d • red t = red 0 := by simpa [← map_zsmul] using ht
      obtain ⟨j,hj⟩ := grid_cover this
      exact ⟨e.symm j, by simpa⟩
  crossings {p q} h a b {ι} _ hi := by
    have hd : (cols p (-q)).det = -det₂ p q := by simp [det₂]
    obtain ⟨r,hr⟩ := reps (S := cols p (-q)) (by simpa only [hd, ne_eq, neg_eq_zero])
      (b-a) (ι := ι) (by rwa [hd, neg_sq])
    have iff (x : Plane) :
        Periods (along q b (x 1) - along p a (x 0)) ↔
        reds (mp (cols p (-q)) *ᵥ x) = reds (b-a) := by
      rw [eq_comm, reds_eq, cols_act, vp_neg, smul_neg, along, along]
      convert Iff.rfl using 2
      abel
    refine ⟨_, _, fun i => (iff _).mpr (hr.good i), ?_, ?_⟩
    · intro t s h
      obtain ⟨i,hi⟩ := hr.full ![t,s] ((iff _).mp h)
      exact ⟨i, congrFun hi.symm 0, congrFun hi.symm 1⟩
    · intro i j hij
      apply hr.unique
      rw [funext_iff, Fin.forall_fin_two]
      exact Prod.mk.inj hij

end OAI.NumberTheory.Langlands.ED.Code
