module

public import OAI.ArithmeticGeometry.Langlands.Sen.Ice.Rounds
public import OAI.Analysis.Langlands.MNA.NA

/-! # Linear characters and periods in a congruence layer -/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.Ice

open Analysis.Langlands NumberTheory.Langlands

open scoped MNA

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]
variable {H : Subgroup (Gp p)}

abbrev M (d : Type) (R : Type) := Matrix d d R

def entry {n : ℕ} (ρ : H →* M d ℚ_[p]) (ct : Continuous ρ)
    (s : ∀ g, Deep p (ρ g - 1) n) (i j : d) : Ch H n where
  q g := (ρ g - 1) i j / p^n
  cont := ((ct.sub continuous_const).matrix_elem i j).div_const _
  deep g := ((s g).of_norm_le (MNA.entry_le _ i j) |>.div (depth_p_pow p n).shallow).mono
    (by linarith)
  add g h := by
    have eq : ρ (g*h) - 1 - ((ρ g - 1)+(ρ h - 1)) = (ρ g - 1) * (ρ h - 1) := by
      rw [map_mul, mul_sub, sub_mul, mul_one, one_mul]; abel
    rw [← add_div, ← sub_div, ← Matrix.add_apply, ← Matrix.sub_apply, eq]
    exact ((((s g).mul (s h)).of_norm_le (MNA.entry_le _ i j)).div
      (depth_p_pow p n).shallow).mono (by linarith)

abbrev up (p : ℕ) [Fact p.Prime] (d : Type) [Fintype d] [DecidableEq d] :=
  (algebraMap ℚ_[p] (Cp p)).mapMatrix (m := d)

lemma norm_up (x : M d ℚ_[p]) : ‖up p d x‖ = ‖x‖ := by
  refine le_antisymm (MNA.norm_map_le x (fun _ => (norm_algebraMap' (Cp p) _).le))
    ((Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j =>
      (norm_algebraMap' (Cp p) _).ge.trans (MNA.entry_le (up p d x) i j))

private abbrev act (g : H) :=
  (MulSemiringAction.toRingHom H (Cp p) g).mapMatrix (m := d)

/-- Period frame pair; use D = B⁻¹. -/
structure Pair (ρ : H →* M d ℚ_[p]) where
  B : M d (Cp p)
  D : M d (Cp p)
  bd : B*D = 1
  db : D*B = 1
  period (g : H) : up p d (ρ g) * (g • B) = B

namespace Pair

variable {ρ : H →* M d ℚ_[p]} (f : Pair ρ)

lemma D_smul (g : H) : g • f.D = f.D * up p d (ρ g) := by
  have e := congrArg (act (d:=d) g) f.bd
  rw [map_mul, map_one] at e
  change (g • f.B) * (g • f.D) = 1 at e
  calc
    _ = f.D * (f.B * (g • f.D)) := by rw [← mul_assoc, f.db, one_mul]
    _ = _ := by rw [← f.period g, mul_assoc _ (g • f.B), e, mul_one]

include f in
lemma cont : Continuous ρ := by
  have hi : Isometry (up p d) := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, ← map_sub, norm_up, dist_eq_norm]
  rw [hi.isEmbedding.continuous_iff]
  have e : up p d ∘ ρ = fun g => f.B * (g • f.D) := funext fun g => by
    rw [f.D_smul, ← mul_assoc, f.bd, one_mul]; rfl
  rw [e]
  exact continuous_const.mul (continuous_id.smul continuous_const)

lemma approx [AxAPI] (o : Open H) {n : ℕ} {b : ℝ} (h : Deep p f.B b)
    (s : ∀ g, Deep p (ρ g - 1) n) :
    ∃ C : M d (Cp p), Deep p (C - f.B) (n+b-2) ∧ ∀ g : H, g • C = C := by
  have move (g : H) : Deep p (g • f.B - f.B) (n+b) := by
    have eg : f.B - g • f.B = up p d (ρ g - 1) * (g • f.B) := by
      rw [map_sub, map_one, sub_mul, one_mul, f.period]
    apply Deep.symm
    rw [eg]
    exact ((s g).of_norm_le (norm_up _).le).mul
      (h.of_norm_le (MNA.norm_map_le (f := fun x => (g : Gp p) • x) f.B fun x => by
        simpa using (isometry_smul _ (g : Gp p)).dist_eq x 0 |>.le))
  choose y hy using fun i j => ax_fixed o (x := f.B i j) (fun g =>
    (move g).of_norm_le (MNA.entry_le (g • f.B - f.B) i j))
  exact ⟨Matrix.of y, (Matrix.norm_le_iff (pRad_nonneg ..)).mpr (fun i j => (hy i j).1.symm),
    fun g => Matrix.ext fun i j => (hy i j).2 g⟩

lemma near [AxAPI] (o : Open H) {n : ℕ} {b d₀ : ℝ}
    (h : Deep p f.B b) (k : Deep p f.D d₀)
    (s : ∀ g, Deep p (ρ g - 1) n) (i j : d) :
    (entry ρ f.cont s i j).Near (b-2+d₀) := by
  obtain ⟨C,hC,hg⟩ := f.approx o h s
  refine ⟨(C*f.D) i j / p^n, fun g => ?_⟩
  have E : g • (C*f.D) - C*f.D - up p d (ρ g - 1) =
      ((C-f.B)*f.D) * up p d (ρ g - 1) := by
    have eg : g • (C*f.D) = (g • C) * (g • f.D) := map_mul (act g) _ _
    rw [eg, hg, f.D_smul, ← mul_assoc, map_sub, map_one, sub_mul, f.bd, sub_mul,
      one_mul, mul_sub, mul_one]
  have he : Deep p ((g • (C*f.D) - C*f.D - up p d (ρ g - 1)) i j) (n+b-2+d₀+n) := by
    rw [E]
    exact ((hC.mul k).mul ((s g).of_norm_le (norm_up _).le)).of_norm_le (MNA.entry_le _ i j)
  have dp : Depth p ((p : Cp p)^n) n := by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), ← map_pow]
    exact (depth_p_pow p n).of_norm_eq (norm_algebraMap' ..)
  change Deep p ((MulSemiringAction.toRingHom H (Cp p) g) _ - _ -
    algebraMap ℚ_[p] (Cp p) ((ρ g - 1) i j / p^n)) _
  rw [map_div₀, map_pow, map_natCast, map_div₀, map_pow, map_natCast,
    ← sub_div, ← sub_div]
  exact (he.div dp.shallow).mono (by linarith)

abbrev restr {K : Subgroup (Gp p)} (e : K ≤ H) :
    Pair (ρ.comp (K.inclusion e)) :=
  ⟨f.B, f.D, f.bd, f.db, fun _ => f.period _⟩

end Pair
end OAI.ArithmeticGeometry.Langlands.Sen.Ice
