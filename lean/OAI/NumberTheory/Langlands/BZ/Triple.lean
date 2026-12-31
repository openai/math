module

public import OAI.NumberTheory.Langlands.BZ.ParabolicRule
public import OAI.NumberTheory.Langlands.MGL.Cat
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.MGL.BasicLemmas

/-!
# Triple blocks

Reassociation calculations for (lower) products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open MGL
open scoped Matrix

variable {a b c d e n : ℕ}
variable (hab : a + b = d) (hdc : d + c = n) (hbc : b + c = e) (hae : a + e = n)

section Matrix

variable {R : Type}

lemma vcat_surj {ι : Type} (T : Matrix (Fin d) ι R) :
    ∃ U V, T = vcat hab U V := by
  obtain ⟨u, v, h⟩ := cat_surj hab (fun i => T i)
  exact ⟨Matrix.of u, Matrix.of v, congrArg Matrix.of h⟩

lemma hcat_surj {ι : Type} (T : Matrix ι (Fin d) R) :
    ∃ U V, T = hcat hab U V := by
  obtain ⟨U, V, h⟩ := vcat_surj hab Tᵀ
  exact ⟨Uᵀ, Vᵀ, congrArg Matrix.transpose h⟩

variable [CommRing R]

lemma block₂_assoc (g : MGL a R) (h : MGL b R) (k : MGL c R) :
    block₂ d c hdc (block₂ a b hab (g, h), k) =
      block₂ a e hae (g, block₂ b c hbc (h, k)) := by
  apply ext_mulVec_cat hdc
  intro u z
  obtain ⟨x, y, rfl⟩ := cat_surj hab u
  conv_lhs => simp only [block₂_mulVec_cat]
  rw [cat_assoc hab hdc hbc hae x y z]
  simp only [block₂_mulVec_cat, cat_assoc hab hdc hbc hae]

lemma rad₂_assoc (X : Matrix (Fin a) (Fin b) R) (Y : Matrix (Fin b) (Fin c) R)
    (T : Matrix (Fin a) (Fin c) R) :
    block₂ d c hdc (rad₂ a b hab X, 1) * rad₂ d c hdc (vcat hab T Y) =
      block₂ a e hae (1, rad₂ b c hbc Y) * rad₂ a e hae (hcat hbc X (T + X * Y)) := by
  apply ext_mulVec_cat hdc
  intro u z
  obtain ⟨x, y, rfl⟩ := cat_surj hab u
  conv_lhs =>
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, rad₂_mulVec_cat,
      vcat_mulVec, cat_add, block₂_mulVec_cat]
  conv_rhs =>
    rw [cat_assoc hab hdc hbc hae, Units.val_mul, ← Matrix.mulVec_mulVec,
      rad₂_mulVec_cat, hcat_mulVec, block₂_mulVec_cat]
  simp only [Units.val_one, Matrix.one_mulVec, rad₂_mulVec_cat, cat_assoc hab hdc hbc hae,
    Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.one_mul]
  rw [add_assoc, add_left_comm (T *ᵥ z)]

lemma exists_rad₂_assoc (P : MGL n R → Prop) :
    (∃ X Z, P (block₂ d c hdc (rad₂ a b hab X, 1) * rad₂ d c hdc Z)) ↔
    (∃ Y W, P (block₂ a e hae (1, rad₂ b c hbc Y) * rad₂ a e hae W)) := by
  constructor
  · rintro ⟨X, Z, h⟩
    obtain ⟨T, Y, rfl⟩ := vcat_surj hab Z
    rw [rad₂_assoc hab hdc hbc hae] at h
    exact ⟨_, _, h⟩
  · rintro ⟨Y, W, h⟩
    obtain ⟨X, T, rfl⟩ := hcat_surj hbc W
    refine ⟨X, vcat hab (T - X * Y) Y, ?_⟩
    rwa [rad₂_assoc hab hdc hbc hae, sub_add_cancel]

end Matrix

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

lemma deltaHalf_assoc (x : MGL a K) (y : MGL b K) (z : MGL c K) :
    deltaHalf (block₂ a b hab (x, y), z) * deltaHalf (x, y) =
      deltaHalf (x, block₂ b c hbc (y, z)) * deltaHalf (y, z) := by
  subst d e
  have hadd (s t : ℂ) (u : Kˣ) :
      LocalChar.normPow K (s + t) u =
        LocalChar.normPow K s u * LocalChar.normPow K t u := by
    rw [LocalChar.normPow_add]
    rfl
  simp only [deltaHalf_apply, det_block₂, Nat.cast_add, neg_add, add_div, hadd, map_mul]
  exact (show ∀ A B C D E F : ℂˣ, A * B * (C * D) * (E * F) =
    E * A * (F * C) * (B * D) by intros; ac_rfl) _ _ _ _ _ _

namespace LowerTriple

def ruleLeft : IndRule (MGL n K) ((MGL a K × MGL b K) × MGL c K) :=
  (lowerRule hdc).chain ((lowerRule hab).prod (.id _))

def ruleRight : IndRule (MGL n K) (MGL a K × (MGL b K × MGL c K)) :=
  (lowerRule hae).chain ((IndRule.id _).prod (lowerRule hbc))

variable (g : MGL n K) (x : MGL a K) (y : MGL b K) (z : MGL c K) (w : ℂˣ)

private lemma rel_left :
    (ruleLeft hab hdc).rel g ((x, y), z) w ↔
    (∃ X Z,
      transpose (block₂ d c hdc (rad₂ a b hab X, 1) * rad₂ d c hdc Z) *
      block₂ d c hdc (block₂ a b hab (x, y), z) = g) ∧
    (deltaHalf (block₂ a b hab (x, y), z) * deltaHalf (x, y))⁻¹ = w := by
  have eq (X Z) :
      transpose (block₂ d c hdc (rad₂ a b hab X, 1) * rad₂ d c hdc Z) *
        block₂ d c hdc (block₂ a b hab (x, y), z) =
      transpose (rad₂ d c hdc Z) *
        block₂ d c hdc (transpose (rad₂ a b hab X) * block₂ a b hab (x, y), z) := by
    rw [transpose_mul, transpose_block₂, mul_assoc, ← map_mul]
    simp
  have hd (X) :
      deltaHalf (transpose (rad₂ a b hab X) * block₂ a b hab (x, y), z) =
      deltaHalf (block₂ a b hab (x, y), z) := by
    simp [deltaHalf_apply]
  simp only [eq]
  constructor
  · rintro ⟨⟨k, z'⟩, α, β, h, ⟨γ, ε, hk, hz, rfl⟩, rfl⟩
    change z' = z ∧ ε = 1 at hz
    rcases hz with ⟨rfl, rfl⟩
    change (lowerRule hab).rel k (x, y) γ at hk
    obtain ⟨⟨X, rfl⟩, rfl⟩ := (lowerRule_iff ..).mp hk
    obtain ⟨⟨Z, rfl⟩, rfl⟩ := (lowerRule_iff ..).mp h
    exact ⟨⟨X, Z, rfl⟩, by rw [hd, mul_one, mul_inv]⟩
  · rintro ⟨⟨X, Z, rfl⟩, rfl⟩
    exact ⟨_, _, _, (lowerRule_iff ..).mpr ⟨⟨Z, rfl⟩, rfl⟩,
      ⟨_, _, (lowerRule_iff ..).mpr ⟨⟨X, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      by rw [hd, mul_one, mul_inv]⟩

private lemma rel_right :
    (ruleRight hbc hae).rel g (x, (y, z)) w ↔
    (∃ Y W,
      transpose (block₂ a e hae (1, rad₂ b c hbc Y) * rad₂ a e hae W) *
      block₂ a e hae (x, block₂ b c hbc (y, z)) = g) ∧
    (deltaHalf (x, block₂ b c hbc (y, z)) * deltaHalf (y, z))⁻¹ = w := by
  have eq (Y W) :
      transpose (block₂ a e hae (1, rad₂ b c hbc Y) * rad₂ a e hae W) *
        block₂ a e hae (x, block₂ b c hbc (y, z)) =
      transpose (rad₂ a e hae W) *
        block₂ a e hae (x, transpose (rad₂ b c hbc Y) * block₂ b c hbc (y, z)) := by
    rw [transpose_mul, transpose_block₂, mul_assoc, ← map_mul]
    simp
  have hd (Y) :
      deltaHalf (x, transpose (rad₂ b c hbc Y) * block₂ b c hbc (y, z)) =
      deltaHalf (x, block₂ b c hbc (y, z)) := by
    simp [deltaHalf_apply]
  simp only [eq]
  constructor
  · rintro ⟨⟨x', k⟩, α, β, h, ⟨ε, γ, hx, hk, rfl⟩, rfl⟩
    change x' = x ∧ ε = 1 at hx
    rcases hx with ⟨rfl, rfl⟩
    change (lowerRule hbc).rel k (y, z) γ at hk
    obtain ⟨⟨Y, rfl⟩, rfl⟩ := (lowerRule_iff ..).mp hk
    obtain ⟨⟨W, rfl⟩, rfl⟩ := (lowerRule_iff ..).mp h
    exact ⟨⟨Y, W, rfl⟩, by rw [hd, one_mul, mul_inv]⟩
  · rintro ⟨⟨Y, W, rfl⟩, rfl⟩
    exact ⟨_, _, _, (lowerRule_iff ..).mpr ⟨⟨W, rfl⟩, rfl⟩,
      ⟨_, _, ⟨rfl, rfl⟩, (lowerRule_iff ..).mpr ⟨⟨Y, rfl⟩, rfl⟩, rfl⟩,
      by rw [hd, one_mul, mul_inv]⟩

lemma rule_iff :
    (ruleLeft hab hdc).rel g ((x, y), z) w ↔ (ruleRight hbc hae).rel g (x, (y, z)) w := by
  rw [rel_left, rel_right, block₂_assoc hab hdc hbc hae, deltaHalf_assoc hab hbc]
  exact and_congr (exists_rad₂_assoc hab hdc hbc hae
    (fun u => transpose u * block₂ a e hae (x, block₂ b c hbc (y, z)) = g)) Iff.rfl

end LowerTriple

end OAI.NumberTheory.Langlands.BZ
