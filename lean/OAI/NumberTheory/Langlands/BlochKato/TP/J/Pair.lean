module

public import OAI.NumberTheory.Langlands.BlochKato.TP.J
public import Mathlib.Algebra.Exact.Basic

/-!
# Reductions on paired digits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.J

open Function

variable {m n a b : ℕ}

theorem single_exact_red (h : m ∣ n) :
    Exact (⇑(m • AddMonoidHom.id (ZMod n))) (ZMod.castHom h (ZMod m)) := by
  intro x
  change _ ↔ ∃ y, m • y = x
  constructor
  · obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨w,rfl⟩
    exact ⟨(w : ZMod n), by simp [nsmul_eq_mul]⟩
  · rintro ⟨y,rfl⟩
    rw [map_nsmul]
    simp

theorem single_exact_nsmul (e : a*b = n) (ha : 0 < a) :
    Exact (⇑(b • AddMonoidHom.id (ZMod n))) (⇑(a • AddMonoidHom.id (ZMod n))) := by
  intro x
  change a • x = 0 ↔ ∃ y, b • y = x
  constructor
  · obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    have k : a • (z : ZMod n) = Int.cast (a * z) := by simp [nsmul_eq_mul]
    rw [k, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨w,g⟩
    exact ⟨(w : ZMod n), by
      have z_eq : z = b*w := mul_left_cancel₀ (by exact_mod_cast ha.ne' : (a:ℤ) ≠ 0)
        (by rw [g, ← mul_assoc, ← e, Nat.cast_mul])
      simp [z_eq,nsmul_eq_mul]⟩
  · rintro ⟨y,rfl⟩
    rw [← mul_smul,e]
    simp

/-- Reduction on paired digits. -/
def red (h : m ∣ n) : J n →+ J m :=
  AddMonoidHom.prodMap (ZMod.castHom h _).toAddMonoidHom (ZMod.castHom h _).toAddMonoidHom

theorem red_surj (h : m ∣ n) : Surjective (red h) := by
  rintro ⟨x,y⟩
  obtain ⟨x,rfl⟩ := ZMod.castHom_surjective h x
  obtain ⟨y,rfl⟩ := ZMod.castHom_surjective h y
  exact ⟨(x,y),rfl⟩

private theorem pair {f : ZMod n → ZMod n} {g : ZMod n → ZMod m}
    (h : Exact f g) : Exact (Prod.map f f) (Prod.map g g) := by
  rintro ⟨x,y⟩
  rw [Prod.ext_iff]
  change g x = 0 ∧ g y = 0 ↔ _
  rw [h x,h y]
  constructor
  · rintro ⟨⟨z,rfl⟩,⟨w,rfl⟩⟩
    exact ⟨(z,w),rfl⟩
  · rintro ⟨⟨z,w⟩,e⟩
    exact ⟨⟨z,congrArg Prod.fst e⟩,⟨w,congrArg Prod.snd e⟩⟩

theorem exact_red (h : m ∣ n) : Exact (⇑(m • AddMonoidHom.id (J n))) (red h) :=
  pair (single_exact_red h)

theorem exact_nsmul (e : a*b = n) (ha : 0 < a) :
    Exact (⇑(b • AddMonoidHom.id (J n))) (⇑(a • AddMonoidHom.id (J n))) :=
  pair (single_exact_nsmul e ha)

end OAI.NumberTheory.Langlands.BlochKato.TP.J
