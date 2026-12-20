module
public import OAI.NumberTheory.EllipticRank.Dense.Catalyst

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense

omit [G.Small J] in
private lemma vanishing [Flat Y] (r : I → G.Integer) (hr : Function.Injective r)
    (τ : I → J) (a : J) (cover : ∀ j, j = a ∨ ∃ i, j = τ i)
    (f : I → J → Y.El ⊤)
    (P : ∀ i k, f i a + (r i - r k) • f i (τ k) = 0)
    (Q : ∀ k, (∑ₑ i, f i (τ k)) = 0) :
    ∀ i j, f i j = 0 := by
  have fa (i) : f i a = 0 := by simpa using P i i
  have off (k i) (h : i ≠ k) : f i (τ k) = 0 := by
    apply Flat.smul_inj (sub_ne_zero.mpr (hr.ne h))
    simpa [fa] using P i k
  intro i j
  rcases cover j with rfl | ⟨k,rfl⟩
  · exact fa i
  by_cases h : i = k
  · subst i; exact (El.sum_eq_single k (off k)).symm.trans (Q k)
  · exact off k i h

/-- Row-augmented sample diagonal gives recovery of many copies of `A` by kernel inclusion. -/
lemma row_recovery [Flat Y] (A : X ⟶ₕ Y.pow J) (u v : X ⟶ₕ Y.pow I)
    (r : I → G.Integer) (hr : Function.Injective r)
    (τ : I → J) (a : J) (cover : ∀ j, j = a ∨ ∃ i, j = τ i)
    (hu : ∀ x : X.El ⊤, ∀ i, (u x).eval i = (A x).eval a - r i • (A x).eval (τ i))
    (hv : ∀ x : X.El ⊤, ∀ i, (v x).eval i = (A x).eval (τ i))
    (lr : Legal r := by legal) :
    G.res (hcard I) * A.rank ≤ (rows (fun i => u + r i • v) v).rank := by
  rw [← rank_pow]
  apply rank_kernel
  rw [Sub.le_iff]
  intro x hx
  rw [Hom.mem_ker,rows,Hom.pair_apply] at hx
  have hf := congrArg El.fst hx
  have hg := congrArg El.snd hx
  have P (i k) :
      (A (x.eval i)).eval a + (r i - r k) • (A (x.eval i)).eval (τ k) = 0 := by
    rw [sub_smul, ← add_sub_assoc, add_sub_right_comm]
    simpa (disch := licit) [hu,hv] using congrArg (fun z => (z.eval i).eval k) hf
  have Q (k) : (∑ₑ i, (A (x.eval i)).eval (τ k)) = 0 := by
    simpa (disch := licit) [Hom.copi_apply,El.eval_sum,hv] using congrArg (·.eval k) hg
  rw [Hom.mem_ker]
  ext i j
  simpa using vanishing r hr τ a cover _ P Q i j

open Hom (single)
/-- Dual: recovery by range inclusion. -/
lemma col_recovery [Flat Y] (A : X.pow J ⟶ₕ Y) (u v : X.pow I ⟶ₕ Y)
    (r : I → G.Integer) (hr : Function.Injective r)
    (τ : I → J) (a : J) (cover : ∀ j, j = a ∨ ∃ i, j = τ i)
    (hu : ∀ x : X.El ⊤, ∀ i,
      u (single (fun _ => X) i x) =
      A (single (fun _ => X) a x) - r i • A (single (fun _ => X) (τ i) x))
    (hv : ∀ x : X.El ⊤, ∀ i,
      v (single (fun _ => X) i x) = A (single (fun _ => X) (τ i) x))
    (lr : Legal r := by legal) :
    G.res (hcard I) * A.rank ≤ (cols (fun i => u + r i • v) v).rank := by
  rw [← rank_pow]
  let C₀ := cols (fun i => u + r i • v) v
  let π := C₀.range.proj
  have : Flat C₀.range.quo := Flat.instQuo ..
  have kill z : π (C₀ z) = (0 : C₀.range.quo.El ⊤) := C₀.range.proj_eq_zero.mpr
    (Hom.mem_range.mpr ⟨_,rfl⟩)
  suffices h : π.comp (A.pow I) = 0 by
    unfold Hom.rank
    apply Sub.dim_mono
    rw [Sub.le_iff]
    intro y hy
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
    rw [← C₀.range.proj_eq_zero, ← Hom.comp_apply]
    simpa only [Hom.zero_apply] using Hom.congr h x
  refine Hom.pi_left_ext ?_
  intro i
  refine Hom.pi_left_ext ?_
  intro j

  ext x
  let f i j := π (single (fun _ => Y) i (A (single (fun _ => X) j x)))
  have P (i k) : f i a + (r i - r k) • f i (τ k) = 0 := by
    rw [sub_smul, ← add_sub_assoc, add_sub_right_comm]
    simpa (disch := licit) [f,C₀,cols,hu,hv] using! kill
      ((single (fun _ => X.pow I) i (single (fun _ => X) k x)).pair 0)
  have Q (k) : (∑ₑ i, f i (τ k)) = 0 := by
    unfold f
    rw [← Hom.apply_sum π, El.sum_single]
    have h := kill (El.pair 0 (single (fun _ => X) k x))
    simp (disch := licit) [C₀,cols] at h
    refine (congrArg (fun z : (Y.pow I).El ⊤ => π z) ?_).trans h
    ext
    simp (disch := licit) [hv]
  simpa using vanishing r hr τ a cover f P Q i j

variable {K : NSA.Obj.{0}} [G.Small K]

lemma row_cost [Flat Y]
    (A : X.pow K ⟶ₕ Y.pow J) (u v : X.pow K ⟶ₕ Y.pow I)
    (r : I → G.Integer) (hr : Function.Injective r)
    (τ : I → J) (a : J) (cover : ∀ j, j = a ∨ ∃ i, j = τ i)
    (hu : ∀ i k, u.entry i k = A.entry a k - r i • A.entry (τ i) k)
    (hv : ∀ i k, v.entry i k = A.entry (τ i) k)
    (lr : Legal r := by legal) :
    G.res (hcard I) * A.rank ≤ (rows (fun i => u + r i • v) v).rank := by
  refine row_recovery A u v r hr τ a cover ?_ ?_
  · intro x i
    have h : (Hom.eval _ i).comp u =
        (Hom.eval _ a).comp A - r i • (Hom.eval _ (τ i)).comp A := by
      refine Hom.pi_left_ext (fun k => ?_)
      ext y
      simpa [Hom.entry_apply] using Hom.congr (hu i k) y
    simpa using Hom.congr h x
  · intro x i
    rw [Hom.eval_eq,Hom.eval_eq A]
    simp [hv]

lemma col_cost [Flat Y]
    (A : X.pow J ⟶ₕ Y.pow K) (u v : X.pow I ⟶ₕ Y.pow K)
    (r : I → G.Integer) (hr : Function.Injective r)
    (τ : I → J) (a : J) (cover : ∀ j, j = a ∨ ∃ i, j = τ i)
    (hu : ∀ i k, u.entry k i = A.entry k a - r i • A.entry k (τ i))
    (hv : ∀ i k, v.entry k i = A.entry k (τ i))
    (lr : Legal r := by legal) :
    G.res (hcard I) * A.rank ≤ (cols (fun i => u + r i • v) v).rank := by
  refine col_recovery A u v r hr τ a cover ?_ ?_
  · intro x i
    ext k
    simpa [Hom.entry_apply] using Hom.congr (hu i k) x
  · intro x i
    ext k
    simpa [Hom.entry_apply] using Hom.congr (hv i k) x

end Dense
end OAI.NumberTheory.RankCircuits.HX
