module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSLES
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Finite
import all OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.RationalBound

/-!
# Hochschild–Serre in μ-adic towers
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Deep

namespace Hochschild

variable {X Y : Scheme.{0}} {π : X ⟶ Y} {φ : X ⟶ X} (c : HS.Setup π φ)

abbrev data (n : ℕ) : HS.Data (mu n Y) (mu n X) where
  res := muMap n π
  Φ := muMap n φ
  comm := by rw [← muMap_comp, c.over]

lemma valid {n : ℕ} (h : Good n Y) : (data c n).Valid :=
  .mk c rfl rfl (muMap_bijective h π)

variable {ℓ : ℕ} [Fact ℓ.Prime] [HS.{0}]
variable (h : Good ℓ Y)
include h

lemma qiso (n : ℕ) : (data c (ℓ^n)).frame.hs.Qiso :=
  HS.qiso (valid c (h.pow n)) fun _ x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨_, pow_pos (Fact.out : ℓ.Prime).pos n, Subtype.ext x.2⟩

def boundary {i j : ℤ} (e : i+1 = j) : (tower ℓ X i).Hom (tower ℓ Y j) where
  f n := (data c _).δ (qiso c h n) e
  comm {m n} l x := by
    have t := ((data c _).δ_naturality (qiso c h n) _ (qiso c h m)
      (lowerMu (pow_dvd_pow ℓ l) Y).arrow (lowerMu _ X).arrow
      (lowerMu_muMap _ _).symm (lowerMu_muMap _ _).symm e x).symm
    rw [AbSh.Hom.arrow_H, AbSh.Hom.arrow_H] at t
    exact t


variable {i j : ℤ}

lemma left (e : i+1 = j) (n : ℕ) :
    Exact ((boundary c h e).f n) ((pullTower ℓ j π).f n) :=
  ((data c _).les (qiso c h n)).left e

include c in
lemma mid (i : ℤ) (n : ℕ) :
    Exact ((pullTower ℓ i π).f n) ((ATower.Hom.id _ - pullTower ℓ i φ).f n) :=
  ((data c _).les (qiso c h n)).mid i

lemma right (e : i+1 = j) (n : ℕ) :
    Exact ((ATower.Hom.id _ - pullTower ℓ i φ).f n) ((boundary c h e).f n) :=
  ((data c _).les (qiso c h n)).right e

variable (fin : FiniteCoh ℓ X)
include c fin

public lemma finite : FiniteCoh ℓ Y where
  good := h
  level n i :=
    have _t (j : ℤ) : Finite ((tower ℓ X j) n) := fin.level n j
    fin_mid _ _ (left c h (sub_add_cancel i 1) n)

public lemma liftZ (x : HZ ℓ X i) (hx : pullZ ℓ i φ x = x) :
    ∃ y, pullZ ℓ i π y = x := by
  have t (n) : Finite ((tower ℓ Y i) n) := (finite c h fin).level n i
  exact (ATower.lim_exact _ _ (mid c h i) x).mp (sub_eq_zero.mpr hx.symm)

public lemma liftQ (x : HQ ℓ X i) (hx : pullQ ℓ i φ x = x) :
    ∃ y, pullQ ℓ i π y = x := by
  have t (n) : Finite ((tower ℓ Y i) n) := (finite c h fin).level n i
  apply (ATower.Hom.rat_exact _ _ (mid c h i) x).mp
  rw [ATower.Hom.sub_rat, ATower.Hom.id_rat]
  exact sub_eq_zero.mpr hx.symm

open scoped nonZeroDivisors

/-- If pullback is zero in the previous degree integrally,
then pullback is injective in this degree rationally. -/
public lemma injectiveQ (e : i+1 = j) (zero : ∀ y, pullZ ℓ i π y = 0) :
    Injective (pullQ ℓ j π) := by
  let f := ATower.Hom.id _ - pullTower ℓ i φ
  have inj : Injective f.lim := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨y, rfl⟩ := liftZ c h fin x (sub_eq_zero.mp hx).symm
    exact zero y
  have := fin.finiteQ i
  have : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat _ ℤ_[ℓ]⁰
  have surj : Surjective f.rat := LinearMap.surjective_of_injective
    (Module.Flat.lTensor_preserves_injective_linearMap _ inj)

  have t (n) : Finite ((tower ℓ X i) n) := fin.level n i
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  obtain ⟨x, rfl⟩ := (ATower.Hom.rat_exact _ _ (left c h e) y).mp hy
  exact (ATower.Hom.rat_exact _ _ (right c h e) x).mpr (surj x)

end Hochschild
end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
