module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze.Optic
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Spelling out observations

In an insertion of modes into a packet: spelling equivalence after
observation. Similarly for batch amplification. Therefore comparison
with the full packet actually compares with the **mode tuple**.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze

open Filter
open scoped ENNReal

variable {E : Point}

private lemma spell {L M N : Type}
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module E.R L] [Module E.R M] [Module E.R N]
    {f : L →ₗ[E.R] M} {g : L →ₗ[E.R] N}
    (h : f.ker = g.ker)
    {z : ℝ≥0∞} (hz : z ≠ ⊤) (r : E.length f.range = z)
    (l : E.Stone L) (m : E.Stone M) (n : E.Stone N)
    (lm : E.length M = z) (ln : E.length N = z) :
    Function.Surjective f ∧ ∃ a : M ≃ₗ[E.R] N, ∀ x, a (f x) = g x := by
  have s : E.length g.range = z := by
    rw [← r, E.length_range, E.length_range, h]
  have hf : Function.Surjective f := LinearMap.range_eq_top.mp <|
    m.eq_of_length_le (l.linear_range f) (r ▸ hz) le_top (by rw [E.length_top, lm, r])
  have hg : Function.Surjective g := LinearMap.range_eq_top.mp <|
    n.eq_of_length_le (l.linear_range g) (s ▸ hz) le_top (by rw [E.length_top, ln, s])
  let a := f.quotKerEquivOfSurjective hf
  let b := (Submodule.quotEquivOfEq _ _ h).trans (g.quotKerEquivOfSurjective hg)
  refine ⟨hf, a.symm.trans b, fun x ↦ ?_⟩
  exact congrArg b (a.symm_apply_apply (f.ker.mkQ x))

variable {X : Type} [AddCommGroup X] [Module E.R X] (g : Gaze E X)
    {I : Type} {u : Ultrafilter I} {κ}
    (T : Point.Transfer (fun _ ↦ E) u (fun _ ↦ 1) κ)
    {ι : Type} [Fintype ι] {Z : ι → Type}
    [∀ i, AddCommGroup (Z i)] [∀ i, Module E.R (Z i)]
    (p : ∀ i, Gaze E (Z i))

private lemma ker_proj (f : (∀ i, Z i) →ₗ[E.R] X)
    (block : ∀ d z, f z ∈ g.ker d ↔ ∀ i, z i ∈ (p i).ker d) :
    (g.pull f).blur T = (LinearMap.pi (fun i ↦
      (p i).see T ∘ₗ T.lin fun _ ↦ LinearMap.proj i)).ker := by
  ext z
  rw [LinearMap.mem_ker, funext_iff, blur, Submodule.mem_iInf]
  simp_rw [LinearMap.pi_apply, Pi.zero_apply, ← LinearMap.mem_ker, LinearMap.ker_comp, see,
    Submodule.ker_mkQ, blur, Submodule.comap_iInf, ← T.submodule_comap,
    Submodule.mem_iInf]
  rw [forall_comm]
  refine forall_congr' fun d ↦ ?_
  simp_rw [T.mem_submodule, pull_mem, block]
  exact eventually_all

/-- If insertion exhausts observed mass, it's bijective after observation.
Mode products commute with observation here; the equivalence matches
**jointly all mode classes**, via observing raw classes. -/
theorem spelling
    (f : (∀ i, Z i) →ₗ[E.R] X)
    (block : ∀ d z, f z ∈ g.ker d ↔ ∀ i, z i ∈ (p i).ker d)
    (fin : g.mass ≠ ⊤) (amount : g.mass = ∑ i, (p i).mass)
    (hx : ∀ᶠ j in u, Cardinal.mk X ≤ κ j)
    (hz : ∀ᶠ j in u, Cardinal.mk (∀ i, Z i) ≤ κ j) :
    Function.Surjective (g.see T ∘ₗ T.lin fun _ ↦ f) ∧
      ∃ e : g.Sight T ≃ₗ[T.target.R] (∀ i, (p i).Sight T), ∀ z,
        e (g.see T (T.lin (fun _ ↦ f) z)) =
          fun i ↦ (p i).see T (T.lin (fun _ ↦ LinearMap.proj i) z) := by
  have k : (g.see T ∘ₗ T.lin fun _ ↦ f).ker = (g.pull f).blur T := by
    rw [LinearMap.ker_comp, see, Submodule.ker_mkQ, g.pull_blur]
  have room i : ∀ᶠ j in u, Cardinal.mk (Z i) ≤ κ j :=
    hz.mono fun _ hj ↦ (Cardinal.mk_le_of_surjective (Function.surjective_eval i)).trans hj
  refine spell (k.trans (g.ker_proj T p f block)) fin ?_ (T.stone _ hz) (g.stone T hx)
    (.pi fun i ↦ (p i).stone T (room i)) (g.length T hx) ?_
  · rw [T.target.length_range, k, ← T.target.length_quotient]
    exact ((g.pull f).length T hz).trans ((g.mass_eq_sum p f block).trans amount.symm)
  · rw [T.target.length_pi, amount]
    exact Finset.sum_congr rfl fun i _ ↦ (p i).length T (room i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze
