module

public import OAI.MathematicalPhysics.NewtonianGravity.Ultra
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public section

open OAI.MathematicalPhysics.NewtonianGravity.Ul Filter
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

variable [World] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k m : ℕ∞} {x : Ul E} {f g : Ul E → Ul F}

/-- Hyper differentiability. Like `ucont`, only meaningful on internal functions. -/
@[expose, ultra] def udifferentiable (f : Ul E → Ul F) (x : Ul E) : Prop :=
  std (fun f : E → F => fun x => DifferentiableAt ℝ f x) (pack f) x

/-- Hyper local equality. Only meaningful on internal functions. -/
@[expose, ultra] def ueq (f g : Ul E → Ul F) (x : Ul E) : Prop :=
  std (fun f g : E → F => fun x => f =ᶠ[𝓝 x] g) (pack f) (pack g) x

namespace UCont

theorem of_le (hf : UCont k f x) (hm : m ≤ k) : UCont m f x :=
  ⟨hf.internal, fun j hj => hf.cont j (hj.trans hm)⟩

theorem differentiable (hf : UCont k f x) (hk : 1 ≤ k) : udifferentiable f x := by
  obtain ⟨f, rfl⟩ := hf.internal
  transfer [hf.cont 1 (by simpa only [Nat.cast_one] using hk)]
  exact fun h => h.differentiableAt (by rw [Nat.cast_one]; exact one_ne_zero)

theorem diff (hf : UCont 1 f x) : udifferentiable f x :=
  hf.differentiable le_rfl

theorem congr (hf : UCont k f x) (hg : Internal g) (h : ueq g f x) : UCont k g x := by
  obtain ⟨f, rfl⟩ := hf.internal
  refine ⟨hg, fun j hj => ?_⟩
  obtain ⟨g, rfl⟩ := hg
  transfer [hf.cont j hj, h]
  exact ContDiffAt.congr_of_eventuallyEq

theorem fderiv (hf : UCont k f x) (hm : m + 1 ≤ k) : UCont m (ufderiv f) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  refine ⟨internal_ufderiv _, fun j hj => ?_⟩
  have hj' : ((j + 1 : ℕ) : ℕ∞) ≤ k := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left hj _).trans hm
  transfer [hf.cont (j + 1) hj']
  exact fun h => h.fderiv_right (by rw [Nat.cast_add, Nat.cast_one])

/-- Prove UCont one order at a time (including internality), e.g. to transfer. -/
theorem assemble (h : ∀ j : ℕ, j ≤ k → Internal f ∧ ucont j f x) : UCont k f x :=
  ⟨(h 0 (by rw [Nat.cast_zero]; exact bot_le)).1, fun j hj => (h j hj).2⟩

theorem const (c : Ul F) : UCont k (fun _ => c) x := by
  refine assemble fun _ _ => ?_
  transfer
  exact ⟨trivial, contDiffAt_const⟩

protected theorem id : UCont k (fun y => y) x := by
  refine assemble fun _ _ => ?_
  transfer
  exact ⟨trivial, contDiffAt_id⟩

theorem comp {g : Ul F → Ul G} (hg : UCont k g (f x)) (hf : UCont k f x) :
    UCont k (fun y => g (f y)) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj, hg.cont j hj]
  exact fun h h' => ⟨trivial, ContDiffAt.comp _ h' h⟩

theorem post {g : Ul F → Ul G} (hf : UCont k f x) (hg : UCont k g (f x)) :
    UCont k (fun y => g (f y)) x :=
  hg.comp hf

protected theorem std {f : E → F} {x : E} (hf : ContDiffAt ℝ k f x) :
    UCont k (std f) (std x) := by
  refine ⟨internal_app _, fun j hj => ?_⟩
  transfer
  exact hf.of_le (by exact_mod_cast hj)

theorem add (hf : UCont k f x) (hg : UCont k g x) :
    UCont k (fun y => f y + g y) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj, hg.cont j hj]
  exact fun h h' => ⟨trivial, h.add h'⟩

theorem sub (hf : UCont k f x) (hg : UCont k g x) :
    UCont k (fun y => f y - g y) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj, hg.cont j hj]
  exact fun h h' => ⟨trivial, h.sub h'⟩

theorem neg (hf : UCont k f x) :
    UCont k (fun y => -f y) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj]
  exact fun h => ⟨trivial, h.neg⟩

theorem mul {f g : Ul E → Ul ℝ} (hf : UCont k f x) (hg : UCont k g x) :
    UCont k (fun y => f y * g y) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj, hg.cont j hj]
  exact fun h h' => ⟨trivial, h.mul h'⟩

theorem smul {f : Ul E → Ul ℝ} (hf : UCont k f x) (hg : UCont k g x) :
    UCont k (fun y => f y • g y) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj, hg.cont j hj]
  exact fun h h' => ⟨trivial, h.smul h'⟩

protected theorem pair {g : Ul E → Ul G} (hf : UCont k f x) (hg : UCont k g x) :
    UCont k (fun y => pair (f y) (g y)) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj, hg.cont j hj]
  exact fun h h' => ⟨trivial, h.prodMk h'⟩

theorem fst {f : Ul E → Ul (F × G)} (hf : UCont k f x) :
    UCont k (fun y => (f y).fst) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj]
  exact fun h => ⟨trivial, h.fst⟩

theorem snd {f : Ul E → Ul (F × G)} (hf : UCont k f x) :
    UCont k (fun y => (f y).snd) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj]
  exact fun h => ⟨trivial, h.snd⟩

protected theorem uclm {f : Ul E → Ul (F →L[ℝ] G)} (hf : UCont k f x) (hg : UCont k g x) :
    UCont k (fun y => uclm (f y) (g y)) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj, hg.cont j hj]
  exact fun h h' => ⟨trivial, h.clm_apply h'⟩

theorem pow {f : Ul E → Ul ℝ} (hf : UCont k f x) (n : ℕ) :
    UCont k (fun y => f y ^ n) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj]
  exact fun h => ⟨trivial, h.pow n⟩

theorem inv {f : Ul E → Ul ℝ} (hf : UCont k f x) (hx : f x ≠ 0) :
    UCont k (fun y => (f y)⁻¹) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj, hx]
  exact fun h h0 => ⟨trivial, h.inv h0⟩

theorem div {f g : Ul E → Ul ℝ} (hf : UCont k f x) (hg : UCont k g x)
    (hx : g x ≠ 0) :
    UCont k (fun y => f y / g y) x := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  refine assemble fun j hj => ?_
  transfer [hf.cont j hj, hg.cont j hj, hx]
  exact fun h h' h0 => ⟨trivial, h.div h' h0⟩

end UCont

/-! ### Linear maps -/

theorem uclm_ext {L M : Ul (E →L[ℝ] F)}
    (h : ∀ v, uclm L v = uclm M v) : L = M := by
  transfer [h]
  exact ContinuousLinearMap.ext

section
variable (L : Ul (E →L[ℝ] F)) (u v : Ul E) (c : Ul ℝ)

theorem uclm_zero_input : uclm L 0 = 0 := by
  transfer
  exact map_zero _

theorem uclm_add_input : uclm L (u + v) = uclm L u + uclm L v := by
  transfer
  exact map_add _ _ _

theorem uclm_neg_input : uclm L (-u) = -uclm L u := by
  transfer
  exact map_neg _ _

theorem uclm_sub_input : uclm L (u - v) = uclm L u - uclm L v := by
  transfer
  exact map_sub _ _ _

theorem uclm_smul_input : uclm L (c • u) = c • uclm L u := by
  transfer
  exact map_smul _ _ _

end

section
variable (f : Ul E → Ul F) (x u v : Ul E) (c : Ul ℝ)

theorem ud_zero_input : ud f x 0 = 0 := uclm_zero_input _

theorem ud_add_input : ud f x (u + v) = ud f x u + ud f x v := uclm_add_input _ _ _

theorem ud_neg_input : ud f x (-u) = -ud f x u := uclm_neg_input _ _

theorem ud_sub_input : ud f x (u - v) = ud f x u - ud f x v := uclm_sub_input _ _ _

theorem ud_smul_input : ud f x (c • u) = c • ud f x u := uclm_smul_input _ _ _

end

/-! ### Directional derivatives -/

theorem ufderiv_congr (h : ueq f g x) : ufderiv f x = ufderiv g x := by
  unfold ueq at h
  unfold ufderiv
  generalize pack f = f' at h ⊢
  generalize pack g = g' at h ⊢
  transfer [h]
  exact EventuallyEq.fderiv_eq

theorem ud_congr (h : ueq f g x) (v : Ul E) : ud f x v = ud g x v := by
  unfold ud
  rw [ufderiv_congr h]

theorem ud_symm (hf : UCont 2 f x) (u v : Ul E) :
    uclm (ud (ufderiv f) x u) v = uclm (ud (ufderiv f) x v) u := by
  obtain ⟨f, rfl⟩ := hf.internal
  transfer [hf.cont 2 (by exact le_rfl)]
  exact fun h => h.isSymmSndFDerivAt (by simp) _ _

theorem ud_const (c : Ul F) (x v : Ul E) :
    ud (fun _ => c) x v = 0 := by
  transfer
  rw [fderiv_fun_const]
  rfl

theorem ud_id (x v : Ul E) :
    ud (fun y => y) x v = v := by
  transfer
  rw [fderiv_fun_id]
  rfl

theorem ud_comp {g : Ul F → Ul G}
    (hg : UCont 1 g (f x)) (hf : UCont 1 f x) (v : Ul E) :
    ud (fun y => g (f y)) x v = ud g (f x) (ud f x v) := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  transfer [hf.diff, hg.diff]
  intro h h'
  rw [fderiv_fun_comp _ h' h]
  rfl

theorem ud_post {g : Ul F → Ul G}
    (hf : UCont 1 f x) (hg : UCont 1 g (f x)) (v : Ul E) :
    ud (fun y => g (f y)) x v = ud g (f x) (ud f x v) :=
  ud_comp hg hf v

theorem ud_add (hf : UCont 1 f x) (hg : UCont 1 g x) (v : Ul E) :
    ud (fun y => f y + g y) x v = ud f x v + ud g x v := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  transfer [hf.diff, hg.diff]
  intro h h'
  rw [fderiv_fun_add h h']
  rfl

theorem ud_sub (hf : UCont 1 f x) (hg : UCont 1 g x) (v : Ul E) :
    ud (fun y => f y - g y) x v = ud f x v - ud g x v := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  transfer [hf.diff, hg.diff]
  intro h h'
  rw [fderiv_fun_sub h h']
  rfl

theorem ud_neg (hf : UCont 1 f x) (v : Ul E) :
    ud (fun y => -f y) x v = -(ud f x v) := by
  obtain ⟨f, rfl⟩ := hf.internal
  transfer
  rw [fderiv_fun_neg]
  rfl

theorem ud_smul {f : Ul E → Ul ℝ} (hf : UCont 1 f x) (hg : UCont 1 g x) (v : Ul E) :
    ud (fun y => f y • g y) x v = ud f x v • g x + f x • ud g x v := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  transfer [hf.diff, hg.diff]
  intro h h'
  rw [fderiv_fun_smul h h']
  exact add_comm _ _

theorem ud_pair {g : Ul E → Ul G} (hf : UCont 1 f x) (hg : UCont 1 g x) (v : Ul E) :
    ud (fun y => pair (f y) (g y)) x v = pair (ud f x v) (ud g x v) := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  transfer [hf.diff, hg.diff]
  intro h h'
  rw [h.fderiv_prodMk h']
  rfl

theorem ud_fst {f : Ul E → Ul (F × G)} (hf : UCont 1 f x) (v : Ul E) :
    ud (fun y => (f y).fst) x v = (ud f x v).fst := by
  obtain ⟨f, rfl⟩ := hf.internal
  transfer [hf.diff]
  intro h
  rw [fderiv.fst h]
  rfl

theorem ud_snd {f : Ul E → Ul (F × G)} (hf : UCont 1 f x) (v : Ul E) :
    ud (fun y => (f y).snd) x v = (ud f x v).snd := by
  obtain ⟨f, rfl⟩ := hf.internal
  transfer [hf.diff]
  intro h
  rw [fderiv.snd h]
  rfl

theorem ud_uclm {f : Ul E → Ul (F →L[ℝ] G)} (hf : UCont 1 f x) (hg : UCont 1 g x) (v : Ul E) :
    ud (fun y => uclm (f y) (g y)) x v = uclm (ud f x v) (g x) + uclm (f x) (ud g x v) := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨g, rfl⟩ := hg.internal
  transfer [hf.diff, hg.diff]
  intro h h'
  rw [fderiv_clm_apply h h']
  exact add_comm _ _

theorem ud_pow {f : Ul E → Ul ℝ} (hf : UCont 1 f x) (n : ℕ) (v : Ul E) :
    ud (fun y => f y ^ n) x v = (n : Ul ℝ) * f x ^ (n - 1) * ud f x v := by
  obtain ⟨f, rfl⟩ := hf.internal
  transfer [hf.diff]
  intro h
  rw [fderiv_fun_pow n h, nsmul_eq_mul]
  rfl

theorem ud_mul {f g : Ul E → Ul ℝ}
    (hf : UCont 1 f x) (hg : UCont 1 g x) (v : Ul E) :
    ud (fun y => f y * g y) x v = ud f x v * g x + f x * ud g x v :=
  ud_smul hf hg v

omit [World] in
private theorem inv_rule (x u : ℝ) :
    -(x⁻¹ * u * x⁻¹) = -u / x ^ 2 := by
  rw [div_eq_mul_inv, ← inv_pow, pow_two, neg_mul, mul_comm x⁻¹ u, mul_assoc]

theorem ud_inv {f : Ul E → Ul ℝ}
    (hf : UCont 1 f x) (hx : f x ≠ 0) (v : Ul E) :
    ud (fun y => (f y)⁻¹) x v = -ud f x v / f x ^ 2 := by
  obtain ⟨f, rfl⟩ := hf.internal
  transfer [hf.diff, hx]
  intro h hx
  rw [fderiv_fun_comp _ (differentiableAt_inv hx) h, fderiv_inv' hx]
  exact inv_rule _ _

private theorem div_rule (x y u v : Ul ℝ) :
    u * y⁻¹ + x * (-v / y ^ 2) = (u * y - x * v) / y ^ 2 := by
  rw [sub_div, ← mul_div_assoc, mul_neg, neg_div, ← sub_eq_add_neg]
  congr 1
  rw [mul_div_assoc]
  by_cases hy : y = 0
  · rw [hy, inv_zero, zero_div]
  · rw [pow_two, ← div_div, div_self hy, one_div]

theorem ud_div {f g : Ul E → Ul ℝ}
    (hf : UCont 1 f x) (hg : UCont 1 g x) (hx : g x ≠ 0) (v : Ul E) :
    ud (fun y => f y / g y) x v = (ud f x v * g x - f x * ud g x v) / g x ^ 2 := by
  rw [show (fun y => f y / g y) = _ from funext (fun y => div_eq_mul_inv ..),
    ud_mul hf (hg.inv hx), ud_inv hg hx]
  exact div_rule ..

end OAI.MathematicalPhysics.NewtonianGravity
