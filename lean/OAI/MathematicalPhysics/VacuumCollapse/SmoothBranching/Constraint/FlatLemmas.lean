module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintBaseLemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Constant-coefficient leading constraint operator (Zd1): bounds, linearity, support
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

open Function Filter Topology

open Extensions

open PDE
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {v w : Pair} {a b : ℝ}

/-- Matrix form of `HBall.apply`. -/
lemma entry {g : V 3 → Mat 3 3} (h : HBall k g a) (i j : Fin 3) :
    HBall k (fun x => g x i j) a := by
  change HBall k (fun x i j => g x i j) a at h
  exact (h.apply i).apply j

public lemma hBall_sum3 {g : Fin 3 → V 3 → ℝ} (h : ∀ i, HBall k (g i) a) :
    HBall k (fun x => ∑ i, g i x) (3 * a) := by
  rw [← show (∑ _ : Fin 3, a) = 3 * a by simp]
  exact HBall.sum fun i _ => h i

public theorem L_bound (m : ℕ) (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : Pair} {b : ℝ}, PairBall (m + 1) v b → HBall m (L v) (C * b) := by
  refine ⟨3 * 3, by positivity, ?_⟩
  intro v b h
  have h1 := hm.trans (Nat.le_succ m)
  have h2 := h1.trans (Nat.le_succ (m + 1))
  rw [mul_assoc]
  refine HBall.prodMk_same (hBall_sum3 fun i => hBall_sum3 fun j =>
    entry ((h.1.pd h2 le_rfl j).pd h1 le_rfl i) i j) ?_
  exact HBall.pi fun i =>
    (hBall_sum3 fun j => entry (h.2.pd h1 le_rfl j) i j).mono (by linarith only [h.nonneg])

lemma pd_add_ball (hk : 3 ≤ k) {f g : V 3 → Mat 3 3}
    (hf : HBall k f a) (hg : HBall k g b) (i : Fin 3) :
    pd i (f + g) = pd i f + pd i g :=
  funext fun _ => pd_add
    ((hf.contDiff_one hk).differentiable one_ne_zero _)
    ((hg.contDiff_one hk).differentiable one_ne_zero _)

public theorem L_add (hk : 4 ≤ k) (hv : PairBall k v a) (hw : PairBall k w b) :
    L (v + w) = L v + L w := by
  have h1 : 3 ≤ k := by omega
  have h2 := h1.trans (Nat.le_succ k)
  have hp (i j : Fin 3) : pd i (pd j (fst v + fst w)) =
      pd i (pd j (fst v)) + pd i (pd j (fst w)) := by
    rw [pd_add_ball h2 hv.1 hw.1]
    exact pd_add_ball h1 (hv.1.pd h2 le_rfl j) (hw.1.pd h2 le_rfl j) i
  unfold L
  rw [fst_add, snd_add]
  simp only [hp, pd_add_ball h1 hv.2 hw.2, Pi.add_apply, Matrix.add_apply,
    Finset.sum_add_distrib]
  rfl

public theorem L_smul (c : ℝ) (v : Pair) :
    L (c • v) = c • L v := by
  have step (i : Fin 3) (f : V 3 → Mat 3 3) : pd i (c • f) = c • pd i f :=
    funext fun _ => pd_const_smul _
  unfold L
  rw [fst_smul, snd_smul]
  simp only [step, Pi.smul_apply, Matrix.smul_apply, ← Finset.smul_sum]
  rfl

public theorem L_zero : L 0 = 0 := by
  simpa only [zero_smul] using L_smul 0 0

public theorem L_neg (v : Pair) : L (-v) = -L v := by
  simpa only [neg_one_smul] using L_smul (-1) v

public theorem L_sub (hk : 4 ≤ k) (hv : PairBall k v a) (hw : PairBall k w b) :
    L (v - w) = L v - L w := by
  rw [sub_eq_add_neg, L_add hk hv hw.neg, L_neg, sub_eq_add_neg]

public theorem L_sum (hk : 4 ≤ k) {ι : Type*} (s : Finset ι) {v : ι → Pair}
    (hv : ∀ i ∈ s, ∃ b, PairBall k (v i) b) :
    L (∑ i ∈ s, v i) = ∑ i ∈ s, L (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, L_zero]
  | @insert i s hi ih =>
    obtain ⟨_, hv₁⟩ := hv i (Finset.mem_insert_self ..)
    have hv₂ := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    specialize ih hv₂
    choose! a ha using hv₂
    rw [Finset.sum_insert hi, Finset.sum_insert hi, L_add hk hv₁ (PairBall.sum ha), ih]

public theorem L_congr {x : V 3} (h : v =ᶠ[𝓝 x] w) :
    L v x = L w x := by
  have hf : fst v =ᶠ[𝓝 x] fst w := h.fun_comp Prod.fst
  have hs : snd v =ᶠ[𝓝 x] snd w := h.fun_comp Prod.snd
  have h1 (i j : Fin 3) : pd i (pd j (fst v)) x = pd i (pd j (fst w)) x :=
    (hf.pd j).pd_eq
  have h2 (i : Fin 3) : pd i (snd v) x = pd i (snd w) x :=
    hs.pd_eq
  simp only [L, h1, h2]

public theorem L_support (v : Pair) : support (L v) ⊆ tsupport v := by
  intro x hx
  by_contra h
  apply hx
  rw [L_congr (notMem_tsupport_iff_eventuallyEq.mp h), L_zero]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
