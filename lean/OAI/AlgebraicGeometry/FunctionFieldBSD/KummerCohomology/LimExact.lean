module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Adic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Tate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Strict

/-!
# Kummer exact sequence in the limit
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Deep

variable (ℓ : ℕ) [Fact ℓ.Prime]

def toUTower (X : Scheme.{0}) (i : ℤ) : (tower ℓ X i).Hom (Tate.tower (HU X i) ℓ) where
  f n := (toU (ℓ^n) X i).codRestrict _ (fun x => by
    change ℓ^n • _ = _
    rw [← map_nsmul, kill, map_zero])
  comm {m n} h x := Subtype.ext (by
    change ℓ^(n-m) • toU _ X i x = toU _ X i (lower _ X i x)
    rw [toU_lower, Nat.pow_div h (Fact.out : ℓ.Prime).pos])

variable {ℓ} {X Y : Scheme.{0}}

lemma toUTower_surjective (h : Good ℓ X) (i : ℤ) (n) :
    Surjective ((toUTower ℓ X i).f n) := by
  intro x
  obtain ⟨y,hy⟩ := ((les (h.pow n)).mid i x.1).mp x.2
  exact ⟨y,Subtype.ext hy⟩

lemma toUTower_pull (ℓ : ℕ) [Fact ℓ.Prime] (f : X ⟶ Y) (i : ℤ) :
    (toUTower ℓ X i).comp (pullTower ℓ i f) =
      (Tate.towerMap ℓ (pullU i f)).comp (toUTower ℓ Y i) :=
  ATower.Hom.ext fun _ x => Subtype.ext (toU_pull f x)

variable {i j : ℤ}

def connZ (h : Good ℓ X) (e : i+1 = j) : HU X i →+ HZ ℓ X j :=
  ATower.liftAdd (fun n => conn (h.pow n) e) (fun _ x => lower_conn _ _ _ x)

lemma exact_toUTower (h : Good ℓ X) (e : i+1 = j) (n) :
    Exact (fun x => connZ h e x n) ((toUTower ℓ X j).f n) := by
  intro x
  rw [Subtype.ext_iff]
  exact (les (h.pow n)).left e x

lemma toUTower_lim_surjective (h : Good ℓ X) (j : ℤ) :
    Surjective (toUTower ℓ X j).lim :=
  (toUTower ℓ X j).lim_surjective_of_dense (toUTower_surjective h j) _
    (exact_toUTower h (sub_add_cancel j 1))

/-- Reduction at ℓ^n on integral cohomology is injective modulo ℓ^n. -/
lemma strict (h : Good ℓ X) (j : ℤ) : (tower ℓ X j).Strict :=
  (Tate.strict (HU X j) ℓ).extension (toUTower ℓ X j) (toUTower_surjective h j) _
    (exact_toUTower h (sub_add_cancel j 1))
    (fun n x hx => ((les (h.pow n)).right (sub_add_cancel j 1) x).mp hx)

lemma finite_Z_of_level (h : Good ℓ X) (hf : Finite (H ℓ X i)) :
    Module.Finite ℤ_[ℓ] (HZ ℓ X i) := by
  have : Finite ((tower ℓ X i) 1) := show Finite (H (ℓ^1) X i) by rwa [pow_one]
  exact (strict h i).finite

lemma finite_Q_of_level (h : Good ℓ X) (hf : Finite (H ℓ X i)) :
    Module.Finite ℚ_[ℓ] (HQ ℓ X i) := by
  have := finite_Z_of_level h hf
  infer_instance

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
