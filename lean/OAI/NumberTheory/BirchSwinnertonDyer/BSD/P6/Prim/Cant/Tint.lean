module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame

/-!
# Tinted matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
open Nat (Primes)

namespace Cant
variable [Palette]
open Common Patch
local notation "c" => qbarConj
local notation "J" => refE.cofShape

variable {R S : Type} [CommRing R] [CommRing S]

/-- A multiplier on semilinear Gaussian coordinates. -/
@[ext] structure Tint (R : Type) [CommRing R] where
  val : Γ → Gauss R
  mul (g h : Γ) : val (g * h) = val g * skew g (val h)
  one : val 1 = 1

def Tint.move (T : Tint R) (f : R →+* S) : Tint S where
  val := gMap f ∘ T.val
  mul g h := by simp only [Function.comp_apply, T.mul, map_mul, gMap_skew]
  one := by simp [T.one]

theorem Tint.move_val (T : Tint R) (f : R →+* S) (g : Γ) :
    (T.move f).val g = gMap f (T.val g) := rfl

def Tint.tint (T : Tint R) (χ : Γ →* R) : Tint R where
  val g := algebraMap R (Gauss R) (χ g) * T.val g
  mul g h := by rw [map_mul, map_mul, T.mul, map_mul, skew_algebraMap]; ring
  one := by simp [T.one]

theorem Tint.tint_val (T : Tint R) (χ : Γ →* R) (g : Γ) :
    (T.tint χ).val g = algebraMap R (Gauss R) (χ g) * T.val g := rfl

def flip (g : Γ) : Γ := c * g * c

theorem flip_mem {g : Γ} (hg : g ∈ gSub) : flip g ∈ gSub := by
  rw [← gChar_eq_one, flip, map_mul, map_mul, gChar_qbarConj, (gChar_eq_one g).mpr hg]
  simp

theorem square_mem (g : Γ) : g ^ 2 ∈ gSub := by
  rw [← gChar_eq_one, map_pow]
  exact Int.units_sq _

variable {g : Γ}

theorem Tint.product (T : Tint R) (hg : g ∈ gSub) (h : Γ) :
    T.val (g * h) = T.val g * T.val h := by
  rw [T.mul, skew_pos hg]

theorem Tint.vic (T : Tint R) (hg : g ∈ gSub) :
    T.val (flip g) = star (T.val g) := by
  rw [flip, T.mul, T.mul, skew_mul, skew_pos hg, mul_comm (T.val c),
    mul_assoc, ← T.mul, qbarConj_mul_qbarConj, T.one, mul_one, skew_conj]

theorem Tint.inverse (T : Tint R) (hg : g ∈ gSub) : T.val g * T.val g⁻¹ = 1 := by
  rw [← T.product hg, mul_inv_cancel, T.one]

open _root_.Matrix Matrix

theorem same {A B : Matrix J J R}
    (h : ∀ z, act A (cross R z) = act B (cross R z)) : A = B :=
  mulVec_injective (funext ((cross R).surjective.forall.mpr h))

def mat (g : Γ) (u : Gauss R) : Matrix J J R := LinearMap.toMatrix'
  { toFun := fun v => cross R (u * skew g ((cross R).symm v))
    map_add' := by simp [mul_add]
    map_smul' := by simp [skew_smul] }

theorem mat_act (g : Γ) (u z : Gauss R) :
    act (mat g u) (cross R z) = cross R (u * skew g z) := by
  simp [mat, act_eq]

theorem mat_col (g : Γ) (u : Gauss R) (i j : J) :
    mat g u i j = cross R (u * skew g ((cross R).symm (Pi.single j 1))) i := by
  simp [mat, LinearMap.toMatrix'_apply]

theorem move_mat (f : R →+* S) (g : Γ) (u : Gauss R) :
    (mat g u).map f = mat g (gMap f u) := by
  ext i j
  rw [map_apply, mat_col, mat_col, ← Function.comp_apply (f := ⇑f), ← cross_map,
    map_mul, gMap_skew]
  have e : gMap f ((cross R).symm (Pi.single j 1)) = (cross S).symm (Pi.single j 1) := by
    apply (cross S).injective
    rw [cross_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    ext
    simp [Pi.single_apply]
  rw [e]

theorem mat_smul (g : Γ) (x : R) (u : Gauss R) :
    mat g (x • u) = x • mat g u :=
  same fun z => by rw [smul_act, mat_act, mat_act, smul_mul_assoc, map_smul]

theorem cross_cont [TopologicalSpace R] [IsTopologicalRing R] : Continuous (cross R) :=
  IsModuleTopology.continuous_of_linearMap (cross R).toLinearMap

theorem mat_cont [TopologicalSpace R] [IsTopologicalRing R]
    {φ : Γ → Gauss R} (h : Continuous φ) : Continuous (fun g => mat g (φ g)) := by
  apply continuous_matrix
  intro i j
  simp_rw [mat_col]
  exact (continuous_apply i).comp (cross_cont.comp
    (h.mul (continuous_skew continuous_id continuous_const)))

def raw (T : Tint R) : RepMat Γ J R where
  toFun g := mat g (T.val g)
  map_one' := same fun z => by rw [one_act, mat_act, T.one, one_mul, skew_one]
  map_mul' _ _ := same fun z => by
    rw [mul_act, mat_act, mat_act, mat_act, T.mul, skew_mul, map_mul (skew _), mul_assoc]

theorem raw_at (T : Tint R) (g : Γ) : raw T g = mat g (T.val g) := rfl

theorem move_raw (T : Tint R) (f : R →+* S) : pushM f (raw T) = raw (T.move f) :=
  MonoidHom.ext fun _ => move_mat ..

theorem tint_raw (T : Tint R) (χ : Γ →* R) : raw (T.tint χ) = twistM χ (raw T) :=
  MonoidHom.ext fun g => by
    rw [twistM_apply, raw_at, raw_at, Tint.tint_val, ← Algebra.smul_def, mat_smul]

variable (p : Primes) [Algebra ℤ_[p] R]

def rep (T : Tint R) : RepMat Γ J R :=
  twistM (pushC (algebraMap ℤ_[p] R) (κ p)) (raw T)

theorem rep_at (T : Tint R) (g : Γ) :
    rep p T g = algebraMap ℤ_[p] R (κ p g) • mat g (T.val g) := rfl

theorem rep_map_at (T : Tint R) (f : R →+* S) (g : Γ) :
    pushM f (rep p T) g =
      f (algebraMap ℤ_[p] R (κ p g)) • mat g (gMap f (T.val g)) := by
  rw [rep, pushM_twistM, move_raw]
  rfl

theorem tint_rep (T : Tint R) (χ : Γ →* R) :
    rep p (T.tint χ) = twistM χ (rep p T) := by
  rw [rep, tint_raw]
  exact MonoidHom.ext fun _ => smul_comm _ _ _

/-- Test the cocycle law on Gaussian and archimedean parts. -/
theorem two_parts (ρ : RepMat Γ J R) (z : Γ → J → R)
    (ha : ∀ g ∈ gSub, ∀ h, z (g * h) = z g + act (ρ g) (z h))
    (hc : ∀ h, z (c * h) = act (ρ c) (z h)) : Law ρ z := by
  intro g h
  rcases gSub_cases g with hg|hg
  · exact ha g hg h
  obtain ⟨g',hg',rfl⟩ : ∃ g' ∈ gSub, g = c * g' :=
    ⟨_, hg, by rw [← mul_assoc, qbarConj_mul_qbarConj, one_mul]⟩
  rw [mul_assoc, hc, hc, ha _ hg', act_add, map_mul, mul_act]

end Cant
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
