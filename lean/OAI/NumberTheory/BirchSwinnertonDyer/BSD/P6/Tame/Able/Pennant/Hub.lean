module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Flag

/-!
# A multiplicative criterion for a theta formula
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common CategoryTheory
open Filter hiding principal

open Sch Cartier EC.Capstan
open scoped LocalNorm

attribute [local instance] integral_curve proper_curve smooth_dim_curve

variable {E : EC ℚ} {q : Nat.Primes} {C : E.Capstan q}

namespace Pennant

variable (w : Pennant C) (f : (Deck E q).ffˣ)

def Shows (n : ℤ) (c : Pool q) (P : Post E q) : Prop :=
  ∀ u ≠ 0, C.t u = P → Reads f P (c * u^n * w.cloth u (principal f))

/-- Functions matching a theta recipe on some member of the filter. -/
def box (F : Filter (Post E q)) : Subgroup (Deck E q).ffˣ where
  carrier := {g | ∃ n c, c ≠ 0 ∧ ∀ᶠ P in F, w.Shows g n c P}
  one_mem' := by
    refine ⟨0,1,one_ne_zero, .of_forall fun P u _ _ => ?_⟩
    simp
    exact Reads.scalar (by simp)
  mul_mem' := by
    rintro f g ⟨n,c,hc,h⟩ ⟨m,d,hd,k⟩
    refine ⟨n+m,c*d,mul_ne_zero hc hd, ?_⟩
    filter_upwards [h,k] with P hp kp u hu e
    rw [principal_mul,cloth_add,zpow_add₀ hu]
    convert (hp u hu e).mul (kp u hu e) using 1
    ring
  inv_mem' := by
    rintro f ⟨n,c,hc,h⟩
    refine ⟨-n,c⁻¹,inv_ne_zero hc, ?_⟩
    filter_upwards [h] with P hp u hu e
    rw [principal_inv,cloth_neg,zpow_neg,←mul_inv,←mul_inv]

    exact (hp u hu e).inv (mul_ne_zero (mul_ne_zero hc (zpow_ne_zero _ hu)) (w.cloth_ne _ _))

lemma box_scalar (F : Filter (Post E q)) (a : Pool q)
    (e : f.val = algebraMap _ _ a) : f ∈ w.box F := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at e
    exact f.ne_zero e
  refine ⟨0,a,ha, .of_forall fun P u hu he => ?_⟩
  have d : principal f = 0 := ext_coeff fun P => by
    rw [coeff_zero, (Reads.scalar (x := P) e).dry]
    exact ha
  rw [zpow_zero,d,cloth_zero,mul_one,mul_one]
  exact Reads.scalar e

lemma shows_uniq {n m : ℤ} {c d : Pool q} (hc : c ≠ 0)
    {P : Post E q} (h : w.Shows f n c P) (k : w.Shows f m d P) :
    n = m ∧ c = d := by
  have eq (u : Pool q) (hu : u ≠ 0) (he : C.t u = P) : c * u^n = d * u^m :=
    (mul_left_inj' (w.cloth_ne _ _)).mp ((h _ hu he).uniq (k _ hu he))
  obtain ⟨u,hu,he⟩ := C.onto P
  have eq' := eq (u*C.q) (mul_ne_zero hu C.q_ne) (by
    rw [C.mul hu C.q_ne, (C.ker C.q_ne).mpr ⟨1,(zpow_one _).symm⟩,add_zero,he])

  rw [mul_zpow,mul_zpow,←mul_assoc,←mul_assoc,←eq u hu he,
    mul_right_inj' (mul_ne_zero hc (zpow_ne_zero _ hu))] at eq'
  have r := congrArg norm eq'
  rw [norm_zpow,norm_zpow] at r
  obtain rfl := (zpow_right_strictAnti₀ (norm_pos_iff.mpr C.q_ne) C.small).injective r
  exact ⟨rfl,(mul_left_inj' (zpow_ne_zero _ hu)).mp (eq _ hu he)⟩

/-- Patching the punctured recipes gives the full theta product formula. -/
theorem patch
    (h : ∀ P : Post E q, (principal f).coeff P = 0 → f ∈ w.box (pure P ⊔ cofinite)) :
    ∃ (n : ℤ) (c : Pool q), c ≠ 0 ∧ ∀ u ≠ 0, (principal f).coeff (C.t u) = 0 →
      Reads f (C.t u) (c * u^n *
        (toWeil (principal f)).prod (fun P b => fan C.q (u / w.v P) ^ b)) := by
  have : Infinite ((Deck E q).pts (Pool q)) := infinite_points_smooth
  have : Infinite (Post E q) := this
  obtain ⟨P,hP⟩ := Infinite.exists_notMem_finset (toWeil (principal f)).support
  obtain ⟨n,c,hc,k⟩ := h P (by simpa using hP)
  refine ⟨n,c,hc, fun u hu hf => ?_⟩
  obtain ⟨m,d,hd,l⟩ := h _ hf
  obtain ⟨l₁,l₂⟩ := eventually_sup.mp l
  obtain ⟨_,g₁,g₂⟩ := ((eventually_sup.mp k).2.and l₂).exists

  obtain ⟨rfl,rfl⟩ := w.shows_uniq f hc g₁ g₂
  rw [← w.cloth_eq u _ hu hf]
  exact (eventually_pure.mp l₁) u hu rfl

end Pennant

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
