module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz

/-!
# Equality through finite (or all) jet orders

`JEq x n f g`: two fields, both `CAt` through order `n`, with the
same jets at `x` through that order. In particular this lets us
work modulo flat functions; like `EventuallyEq`, it's amenable to
ordinary congruence reasoning. Constructors from a germ equality
(`of_eq`) or agreement on an open set accumulating at `x`
(`of_closure`); composition on either side (`pre`, `post`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped ContDiff
open Filter Topology

variable {E F G : Type} {ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [Axes E ι] {x : E} {f g h : E → F} {m n : ℕ∞}

/-- Equality through order n at x, including regularity. -/
structure JEq (x : E) (n : ℕ∞) (f g : E → F) : Prop where
  left : CAt n f x
  right : CAt n g x
  jets : ∀ w : List ι, (w.length : ℕ∞) ≤ n → pds w f x = pds w g x

namespace JEq

lemma refl (hf : CAt n f x) : JEq x n f f := ⟨hf, hf, fun _ _ => rfl⟩

lemma symm (h : JEq x n f g) : JEq x n g f :=
  ⟨h.right, h.left, fun w hw => (h.jets w hw).symm⟩

lemma trans (h₁ : JEq x n f g) (h₂ : JEq x n g h) : JEq x n f h :=
  ⟨h₁.left, h₂.right, fun w hw => (h₁.jets w hw).trans (h₂.jets w hw)⟩

lemma lower (h : JEq x n f g) (hn : m ≤ n) : JEq x m f g :=
  ⟨h.left.lower hn, h.right.lower hn, fun w hw => h.jets w (hw.trans hn)⟩

lemma value (h : JEq x n f g) : f x = g x := h.jets [] (by simp)

lemma of_eq (hf : CAt n f x) (e : f =ᶠ[𝓝 x] g) : JEq x n f g :=
  ⟨hf, hf.congr_of_eventuallyEq e.symm, fun w _ => pds_congr w e⟩

lemma tape {i : ℕ} (h : JEq x n f g) (hi : i ≤ n) :
    tape i f x = tape i g x :=
  tape_eq_iff.mpr fun w hw => h.jets w ((Nat.cast_le.mpr hw).trans hi)

lemma post [Fintype ι] (h : JEq x n f g) {p : F → G} (hp : CAt n p (f x)) :
    JEq x n (fun y => p (f y)) (fun y => p (g y)) := by
  have hp' : CAt n p (g x) := h.value ▸ hp
  refine ⟨hp.comp x h.left, hp'.comp x h.right, fun w hw => tape_eq_iff.mp ?_ w le_rfl⟩
  rw [tape_comp (hp.lower hw) (h.left.lower hw),
    tape_comp (hp'.lower hw) (h.right.lower hw), h.tape hw]

lemma pd (h : JEq x n f g) (i : ι) (hn : m + 1 ≤ n) :
    JEq x m (pd i f) (pd i g) := by
  refine ⟨h.left.pd i hn, h.right.pd i hn, fun w hw => ?_⟩
  have hw' : ((w ++ [i]).length : ℕ∞) ≤ n := by
    simpa using (add_le_add_left hw (1 : ℕ∞)).trans hn
  simpa only [pds_append, pds_cons, pds_nil] using h.jets _ hw'

lemma pre [Fintype ι] [Axes G κ] {p : G → E} {y : G} (h : JEq (p y) n f g)
    (hp : CAt n p y) : JEq y n (f ∘ p) (g ∘ p) := by
  refine ⟨h.left.comp y hp, h.right.comp y hp, ?_⟩
  intro w
  induction w using (measure List.length).wf.induction generalizing n f g with
  | h w ih =>
    intro hw
    cases w using List.reverseRecOn with
    | nil => exact h.value
    | append_singleton w i =>
      rw [pds_comp_snoc w i (h.left.lower hw) (hp.lower hw),
        pds_comp_snoc w i (h.right.lower hw) (hp.lower hw)]
      refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left ?_)
      intro v hv
      have ht : v.2.length < (w ++ [i]).length := by
        rw [List.length_append, List.length_singleton, ← (splits_perm hv).length_eq,
          List.length_append]
        exact Nat.lt_succ_iff.mpr (Nat.le_add_left ..)
      have hp' := hp.lower ((Nat.cast_le.mpr ht.le).trans hw)
      have hn : (v.2.length : ℕ∞) + 1 ≤ n := le_trans (by exact_mod_cast Nat.succ_le_of_lt ht) hw
      rw [ih v.2 ht (h.pd j hn) hp' le_rfl]

lemma of_closure (hf : CAt n f x) (hg : CAt n g x)
    (h : x ∈ closure (interior {y | f y = g y})) : JEq x n f g :=
  ⟨hf, hg, fun w hw => pds_eq_boundary h self_mem_nhdsWithin w (hf.lower hw) (hg.lower hw)⟩

lemma prodMk (h : JEq x n f g) {f' g' : E → G} (h' : JEq x n f' g') :
    JEq x n (fun y => (f y, f' y)) (fun y => (g y, g' y)) := by
  refine ⟨h.left.prodMk h'.left, h.right.prodMk h'.right, fun w hw => ?_⟩
  rw [pds_prod _ (h.left.lower hw) (h'.left.lower hw),
      pds_prod _ (h.right.lower hw) (h'.right.lower hw), h.jets w hw, h'.jets w hw]

lemma pi {f g : E → κ → F} [Fintype κ]
    (h : ∀ i, JEq x n (fun y => f y i) (fun y => g y i)) : JEq x n f g := by
  have hf : CAt n f x := contDiffAt_pi.mpr fun i => (h i).left
  have hg : CAt n g x := contDiffAt_pi.mpr fun i => (h i).right
  refine ⟨hf, hg, fun w hw => funext fun i => ?_⟩
  rw [← pds_apply w (hf.lower hw), ← pds_apply w (hg.lower hw)]
  exact (h i).jets w hw

lemma sub [Fintype ι] (h : JEq x n f g) {f' g' : E → F} (h' : JEq x n f' g') :
    JEq x n (f - f') (g - g') :=
  (h.prodMk h').post (p := fun y => y.1 - y.2) (contDiffAt_fst.sub contDiffAt_snd)

/-- Replace a function by its tape realization through the specified order. -/
lemma taylor [Fintype ι] {k : ℕ} (hf : CAt k f x) :
    JEq x k f ((StableAttractors.tape k f x).evalAt x) :=
  ⟨hf, Tape.cAt_evalAt _ _ _, fun w hw =>
    tape_eq_iff.mp (Tape.tape_evalAt (tape_symm hf) x).symm w (Nat.cast_le.mp hw)⟩

end JEq

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
