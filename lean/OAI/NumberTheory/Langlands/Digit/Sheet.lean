module

public import OAI.NumberTheory.Langlands.Digit.DABasic
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Lifting integral rows

Any additive map into a standard digit modulo a shift lifts to
an integral row. We use purity as abelian groups (for any digit
label and any depth), checked by exactness of DA modulo shifts.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open Function

private lemma additive_lift {M N D : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (pure : ∀ n : ℕ, ∀ x : N, n • x = 0 → ∃ y, f y = x ∧ n • y = 0)
    [AddCommGroup D] [Finite D] (d : D →+ N) :
    ∃ g : D →+ M, f.comp g = d := by
  classical
  have lift (n : ℕ) (x : ZMod n →+ N) : ∃ y : ZMod n →+ M, f.comp y = x := by
    obtain ⟨m, hm, h⟩ := pure n (x 1) (by
      rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero])
    let y : ℤ →+ M := (LinearMap.toSpanSingleton ℤ M m).toAddMonoidHom
    have hy : y n = 0 := (natCast_zsmul m n).trans h
    refine ⟨ZMod.lift n ⟨y, hy⟩, ?_⟩
    ext a
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    rw [AddMonoidHom.comp_apply, ZMod.lift_coe]
    change f (k • m) = _
    rw [map_zsmul, hm, ← map_zsmul, zsmul_one]
  obtain ⟨ι, _, n, _, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' D
  let F := d.comp e.symm.toAddMonoidHom
  choose y hy using fun i : ι => lift (n i) (F.comp (DirectSum.of (fun i => ZMod (n i)) i))
  have h : f.comp (DirectSum.toAddMonoid y) = F := by
    refine DirectSum.addHom_ext fun i a => ?_
    rw [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
    exact DFunLike.congr_fun (hy i) _
  refine ⟨(DirectSum.toAddMonoid y).comp e.toAddMonoidHom, ?_⟩
  rw [← AddMonoidHom.comp_assoc, h]
  exact DFunLike.ext _ _ fun x => congrArg d (e.symm_apply_apply x)

variable (p : ℕ) [Fact p.Prime] (D E : Type) [AddCommGroup D] [AddCommGroup E]

namespace DA

open ArithmeticGeometry.Langlands

def plate (t : ℝ) : Submodule (AinfC p) (DA p E) :=
  (shift t (std p (DA p E))).comap (inc p _)

abbrev Sheet (t : ℝ) := DA p E ⧸ plate p E t

def thin (t : ℝ) : DA p E →ₗ[AinfC p] Sheet p E t :=
  (plate p E t).mkQ

lemma thin_surjective (t : ℝ) : Surjective (thin p E t) :=
  Submodule.mkQ_surjective _

lemma thin_eq_zero (t : ℝ) (x : DA p E) :
    thin p E t x = 0 ↔ inc p _ x ∈ shift t (std p _) :=
  Submodule.Quotient.mk_eq_zero (plate p E t)

variable [Finite E] [PPower p E]

private lemma bracket_unsmul (q : ℚ) (n : ℕ) (x y : DA p E)
    (h : boxBracket p q • y = n • x) : ∃ z, n • z = y := by
  let f : E →+ E := n • (AddMonoidHom.id E)
  have eq (x : DA p E) : map p f x = n • x := by
    induction x using DA.induction_on with
    | smul a d =>
      rw [map_smul, map_ι]
      change a • ι p (n • d) = _
      rw [map_nsmul, smul_comm]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
  let g := QuotientAddGroup.mk' f.range
  have he : Exact (map p f) (map p g) := map_exact p (exact_range_quotient f)
  simp_rw [← eq] at h ⊢
  apply (he y).mp
  apply bracket_regular p _ q
  change _ • _ = _ • 0
  rw [smul_zero, ← map_smul, h]
  exact (he _).mpr ⟨x, rfl⟩

lemma thin_unsmul (t : ℝ) (n : ℕ) (x : Sheet p E t) (h : n • x = 0) :
    ∃ y, thin p E t y = x ∧ n • y = 0 := by
  obtain ⟨x, rfl⟩ := thin_surjective p E t x
  rcases le_total t 0 with ht|ht
  · exact ⟨0, (map_zero _).trans ((thin_eq_zero p E t x).mpr
      (le_shift ht ⟨x, rfl⟩)).symm, smul_zero _⟩
  rw [← map_nsmul, thin_eq_zero, mem_shift] at h
  obtain ⟨q, hq, hx⟩ := h
  have hq₀ := Rat.cast_nonneg.mp (nonneg_of_mul_nonneg_left (ht.trans hq) (logP_pos p))
  obtain ⟨y, hy⟩ := (inc_mem_qshift p hq₀ _).mp hx
  obtain ⟨z, rfl⟩ := bracket_unsmul p E q n x y hy
  have hz : thin p E t (boxBracket p q • z) = 0 := (thin_eq_zero ..).mpr
    (qshift_le_shift hq ((inc_mem_qshift p hq₀ _).mpr ⟨z, rfl⟩))
  exact ⟨x - boxBracket p q • z, by rw [map_sub, hz, sub_zero],
    by rw [smul_sub, smul_comm n, hy, sub_self]⟩

lemma thin_lift [Finite D] {t : ℝ} (d : DA p D →ₗ[AinfC p] Sheet p E t) :
    ∃ f : DA p D →ₗ[AinfC p] DA p E, ∀ x, thin p E t (f x) = d x := by
  obtain ⟨g, hg⟩ := additive_lift (thin p E t).toAddMonoidHom
    (thin_unsmul p E t) (d.toAddMonoidHom.comp (ι p))
  refine ⟨extend p g, ?_⟩
  suffices (thin p E t).comp (extend p g) = d from DFunLike.congr_fun this
  apply DA.ext
  intro x
  rw [LinearMap.comp_apply, extend_ι]
  exact DFunLike.congr_fun hg x

end DA
section
variable {R M N P : Type} [Semiring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

lemma descend_linear (f : M →ₗ[R] N) (hf : Surjective f) (g : M →ₗ[R] P)
    (hg : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ h : N →ₗ[R] P, ∀ x, h (f x) = g x := by
  let s := surjInv hf
  have hs (x) : f (s x) = x := surjInv_eq hf _
  let h (x) := g (s x)
  have e (x) : h (f x) = g x := by
    change g _ = _
    rw [← sub_eq_zero, ← map_sub]
    apply hg
    rw [LinearMap.mem_ker, map_sub, hs, sub_self]
  refine ⟨⟨⟨h, ?_⟩, ?_⟩, e⟩
  · intro x y
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← map_add, e, e, e, map_add]
  · intro r x
    obtain ⟨x, rfl⟩ := hf x
    change h (r • f x) = r • h _
    rw [← map_smul, e, e, map_smul]

end
end OAI.NumberTheory.Langlands.Digit
