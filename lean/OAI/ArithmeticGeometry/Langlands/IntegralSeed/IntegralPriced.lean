module

public import OAI.ArithmeticGeometry.Langlands.IntegralSeed
import OAI.ArithmeticGeometry.Langlands.IntegralSeed.IntegralCut
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.PriceRay
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.EquivBasic

/-! # From an integral seed to a price -/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.IntegralSeed

open NumberTheory.Langlands

open CategoryTheory Limits

variable {C : TriCat.{0}} (Q : Cuts C)

lemma zero_shift (X : C) (k : ℤ) : IsZero (C.shift X k) ↔ IsZero X :=
  TriCat.shift_ind (p := fun k => IsZero (C.shift X k) ↔ IsZero X) (by simp)
    (fun k => by rw [(C.susp_shift X k).isZero_iff]) k

lemma z_shift {W : C → ℂ} (h : IsCharge W) (X : C) (k : ℤ) :
    W X = W (C.shift X (-k)) * ray k := by
  refine TriCat.shift_ind (p := fun k => W X = W (C.shift X (-k)) * ray k)
    (by simp) (fun k => ?_) k
  rw [show -(k+1) = -k-1 by omega, h.susp (C.susp_shift' X (-k)),
      Int.cast_add, Int.cast_one, ray_add_one, neg_mul, mul_neg]

variable (hf : ∀ p X, Q.High p X ↔ Q.High ⌊p⌋ X)
include hf

lemma integral : ∀ (k : ℤ) X, Q.High k X → Q.Ge (k + 1 : ℝ) X :=
  fun k X h a lt => (hf a X).mpr (Q.high_mono h (by
    have : ⌊a⌋ < k+1 := Int.floor_lt.mpr (by push_cast; exact lt)
    exact_mod_cast (by omega : ⌊a⌋ ≤ k)))

lemma sector {W : C → ℂ} (w : IsCharge W)
    (pos : ∀ X : Q.heart (-1/2), ¬ IsZero X.1 → ∃ r : ℝ, 0 < r ∧ W X.1 = r)
    {a b X} (lt : b < a+1) (xa : Q.High a X) (xb : Q.Low b X) (nz : ¬ IsZero X) :
    ∃ p ∈ Set.Ioc a b, 0 < ‖W X‖ ∧ W X = (‖W X‖ : ℂ) * ray p := by
  let k := ⌊b⌋
  have kb : k ≤ b := Int.floor_le _
  have lo : Q.Low k X := Q.low_of_orth (fun _ hy => Q.orth ((hf b _).mpr hy) xb)
  have ak : a < k := lt_of_not_ge fun e => nz (Q.isZero (Q.high_mono xa e) lo)
  have hi : Q.High ((k : ℝ) - 1/2) X := integral Q hf (k-1) X
    (Q.high_mono xa (by push_cast; linarith)) (by push_cast; linarith)
  have m : Q.Ioc (-1/2) (-1/2+1) (C.shift X (-k)) :=
    ⟨Q.high_mono ((Q.high_shift_int _).mpr hi) (by push_cast; linarith),
     Q.low_mono ((Q.low_shift_int _).mpr lo) (by push_cast; linarith)⟩
  obtain ⟨r,hr,e⟩ := pos ⟨_,m⟩ ((zero_shift X _).not.mpr nz)
  change W (C.shift X (-k)) = r at e
  refine ⟨k,⟨ak,kb⟩,?_⟩
  rw [z_shift w X k, e, norm_mul, norm_ray, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact ⟨hr,rfl⟩

omit hf


/-- Integral seed gives a price with prescribed heart. -/
public theorem priced {A : Ac.{0}} [Abel A] [Measured A]
    {F : AF A C.ac} (h : IntegralSeed F) : ∃ P, Priced F P := by
  obtain ⟨Q,l,u,hf,g⟩ := h.cuts
  let e := u.equiv.symm
  let L := (len A).precomp e.exact
  obtain ⟨W,w,z⟩ := Q.exists_charge L
  have pos : ∀ X : Q.heart (-1/2), ¬ IsZero X.1 → ∃ r : ℝ, 0 < r ∧ W X.1 = r := by
    intro X nz
    refine ⟨_, (L.nonneg X).lt_of_ne (fun h₀ => nz ?_), z X⟩
    have zero := len_faithful A (e.functor X) h₀.symm
    have one : aid X = 0 :=
      e.faithful (by rw [AF.map_aid, AF.map_zero, zero])
    exact (IsZero.iff_id_eq_zero _).mpr one
  let P : Price C :=
    { Q with Z := W, add := fun t => w t, sector := fun _ => sector Q hf w pos }
  refine ⟨P, integral Q hf, l, u, fun a => ?_, fun pv _ _ _ => g pv _ _ _⟩
  exact (z (heartFunctor l a)).trans
    (congrArg Complex.ofReal ((len A).iso (e.counit.app a)))

end OAI.ArithmeticGeometry.Langlands.IntegralSeed
