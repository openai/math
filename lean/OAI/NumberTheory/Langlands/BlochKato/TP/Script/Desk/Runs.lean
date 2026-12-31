module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Pattern
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Power modules after scaling
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b} [AddCommGroup V] [Module Torsion.P V]

variable {a c : D.R}

omit [AddCommGroup V] [Module Torsion.P V] in
theorem Inj.pow (ha : D.Inj a) (m : ℕ) : D.Inj (a ^ m) := by
  induction m with
  | zero => intro x y h; simpa using h
  | succ m ih =>
    rw [pow_succ, Inj, map_mul]
    intro x y h
    rw [Grid.Actor.mul_apply, Grid.Actor.mul_apply] at h
    exact ha (ih h)

omit [AddCommGroup V] [Module Torsion.P V] in
theorem Inj.scalar {k : K0} (hk : k ≠ 0) : D.Inj (algebraMap K0 _ k) := by
  intro x y h
  simpa only [← Grid.Actor.mul_apply, ← map_mul,
    inv_mul_cancel₀ hk, map_one, Grid.Actor.one_apply]
    using congrArg (D.act (algebraMap K0 _ k⁻¹)) h

private def see (w : V) : Func →ₐ[K0] ((V →ₗ[Torsion.P] Torsion.P) → K0) where
  __ := look w
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  commutes' _ := rfl

namespace Thread
open ED.Code Torsion
variable {i : α} {w : V} {fee} {T} (ht : D.Thread i w fee T)

variable [Phases] [InfiniteLaws]

private theorem power (m : ℕ) : unary (m * 2) = unary 2 ^ m := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero, Submodule.one_eq_span]
    simpa using unary_span (ι := Empty)
  | succ m ih =>
    by_cases hm : m = 0
    · subst m; simp
    rw [pow_succ, ← ih, Submodule.mul_eq_span_mul_set, Nat.cast_succ, add_mul, one_mul,
      unary_mul_span (by positivity) (by norm_num)]
    congr 1
    ext f
    exact exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => eq_comm

include ht

private theorem lift {m : ℕ} {g} (hg : g ∈ unary (m * 2)) :
    ∃ r, (look w g, r) ∈ Submodule.span K0 T ^ m := by
  let fst := (AlgHom.fst K0 _ _ : D.Double →ₐ[K0] _)
  have le : (unary (m * 2)).map (see w).toLinearMap ≤
      (Submodule.span K0 T ^ m).map fst.toLinearMap := by
    rw [power, Submodule.map_pow, Submodule.map_pow]
    apply pow_le_pow_left'
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨_, hr⟩ := ht.generates hf
    exact ⟨_, Submodule.subset_span hr, rfl⟩
  obtain ⟨z, hz, e⟩ := le (Submodule.mem_map_of_mem hg)
  change z.1 = look w g at e
  exact ⟨z.2, by rwa [← e]⟩

variable [TorsionLaws] {s m : ℕ} {d : ℚ} (hm : (s : ℚ)^2 * d = m * 2)
include hm

theorem run {f} (hf : f ∈ unary d) :
    ∃ r, (look (s • w) f, r) ∈ Submodule.span K0 T ^ m := by
  have hg := unary_scale hf s
  rw [hm] at hg
  obtain ⟨r, hr⟩ := ht.lift hg
  refine ⟨r, ?_⟩
  have : look (s • w) f = look w (fun x => f (↑(s : ℚ) * x)) := by
    ext x
    change f (x _) = f _
    rw [map_nsmul, nsmul_eq_mul, Rat.cast_natCast]
  rwa [this]

theorem run_inj (hs : 0 < s) :
    ∃ f ∈ unary d, ∃ r,
      (look (s • w) f, r) ∈ Submodule.span K0 T ^ m ∧ D.Inj r := by
  obtain ⟨g, hg, r, hr, hi⟩ := ht.injects
  let f : Func := fun x => (g ^ m) ((s : Torsion.P)⁻¹ * x)
  have he (x : Torsion.P) : f (s * x) = (g ^ m) x := by
    dsimp [f]
    rw [inv_mul_cancel_left₀ (by exact_mod_cast hs.ne')]
  refine ⟨f, ?_, r^m, ?_, hi.pow m⟩
  · apply (unary_scale_iff (m := s) (by positivity)).mp
    simpa only [Rat.cast_natCast, he, hm, power] using (unary 2).pow_mem_pow hg m
  · have eq : (look (s • w) f, r^m) = (look w g, r)^m := by
      refine Prod.ext (funext fun x => ?_) rfl
      change f (x _) = _
      rw [map_nsmul, nsmul_eq_mul, he]
      rfl
    rw [eq]
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hr) m

end Thread
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
