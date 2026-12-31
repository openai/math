module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Warm

/-!
# Scaling displayed chips
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open Detect.Signal

/-- Read any projection of a displayed chip (including its scalar)
if the original money is lit. -/
lemma bareBeacon_project
    {C : TriCat.{0}} {P : ℝ → Price C} {a : Bow C} {G : Grid}
    {g : ℕ} {r s K : ℝ} {z : C → ℂ}
    (h : Glow.Lit P g a r z s K)
    (hg : g ≤ G.g) (hr : 0 ≤ r) (hs : s ≤ 7/16)
    (π : ℂ →ₗ[ℝ] ℝ) (c : ℂ) :
    BareBeacon P G a (fun v => π (c * z v)) r := by
  let x (v) := (z v).re
  let y (v) := (z v).im
  have hx : BareBeacon P G a x r :=
    bareBeacon_of_lit h hg hr hs fun _ => Complex.abs_re_le_norm _
  have hy : BareBeacon P G a y r :=
    bareBeacon_of_lit h hg hr hs fun _ => Complex.abs_im_le_norm _
  have eq : (fun v => π (c * z v)) = π c • x + π (c * Complex.I) • y := by
    funext v
    have q : c * z v = x v • c + y v • (c * Complex.I) := by
      calc
        _ = c * ((x v : ℂ) + (y v : ℂ) * Complex.I) :=
          congrArg _ (Complex.re_add_im (z v)).symm
        _ = _ := by rw [Complex.real_smul, Complex.real_smul]; ring
    rw [q, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (y v)]
    rfl
  rw [eq]
  exact (hx.smul _).add (hy.smul _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
