module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Atom

/-!
# Erasing labels
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K R X : Type} [Field K] [Finite R] [Finite X]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g h : Gen K R}

open Ctx

namespace Gets

lemma k_clip {a} (ha : a ∈ live s) (f : R → X) :
    Gets C r s (C.c * Real.log (Nat.card X)) (atom a 0 (Matrix.of fun _ (_ : Unit) => 1))
      (atom a 0 (Matrix.of fun i x => if f i = x then 1 else 0)) := by
  let := Fintype.ofFinite X
  refine k_atom ha (M := Matrix.of fun _ _ => 1) ?_ ?_
  · rw [← C.feeOp_eq]
    refine (C.feeOp_bound _).trans ?_
    cases isEmpty_or_nonempty X <;>
      simp [Tariff.mass_eq, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]
  · simp [mv_apply]

lemma k_erase (hg : g.In s) (hh : h.In s)
    (e : h.X → g.X) (f : h.X → X)
    (rel : ∀ a i j, h.view.rel a i j ↔ g.view.rel a (e i) (e j) ∧
      (a ∈ live s → f i = f j))
    (w : ∀ i, g.s (e i) = h.s i)
    (get : ∀ j, g.T j = View.push e (h.T j)) :
    Gets C r s ((insert 0 s).card * C.c * Real.log (Nat.card X)) g h := by
  let := Fintype.ofFinite h.X
  let A := ↥(insert 0 s)
  let k : Gen K h.X := {g with T := Matrix.of fun i x => if e i = x then 1 else 0}
  let L (a : A) : Gen K h.X := atom a 0 (Matrix.of fun _ (_ : Unit) => 1)
  let H (a : A) : Gen K h.X := atom a 0 (Matrix.of fun i x => if f i = x then 1 else 0)
  let join (m : A → Gen K h.X) :=
    ((k.prod (kpi m)).rows (fun i => (i, fun _ => i))).left h.T
  have atomStep (a : A) :
      Gets C r s (C.c * Real.log (Nat.card X)) (L a) (H a) :=
    k_clip (Finset.mem_insert.mp a.prop) f
  have q : Gets C r s ((insert 0 s).card * C.c * Real.log (Nat.card X)) (join L) (join H) := by
    have p := k_pi atomStep
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      A, Fintype.card_coe, ← mul_assoc] at p
    exact ((k_prodR (g := k) hg p).k_rows _).k_left _
  let embed : h.X → (join H).X := fun i => (e i, fun _ => f i)
  have hrel (a i j) :
      (join H).view.rel a (embed i) (embed j) ↔ h.view.rel a i j := by
    rw [rel]
    apply and_congr Iff.rfl
    exact ⟨fun p ha => p ⟨a, by simpa [live] using ha⟩ rfl,
      by rintro p b rfl; exact p (Finset.mem_insert.mp b.prop)⟩
  have inj : Function.Injective embed :=
    fun _ _ h' => h.sep fun a => (hrel ..).mp (by rw [h'])
  have row (j) : (join H).T j = View.push embed (h.T j) := by
    funext ⟨x, y⟩
    simp only [join, left, Matrix.mul_apply, View.push_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ex : e i = x
    · simp [prod, rows, kpi, k, H, atom, embed, ex, Finset.prod_boole, funext_iff]
    · simp [prod, rows, kpi, k, H, atom, embed, ex]
  refine k_through (k_then ?_ q) ?_
  · refine k_fwd hg q.outIn (fun x => (x, fun _ => ())) ?_ ?_ ?_ ?_
    · exact fun _ _ _ => (and_iff_left (by exact fun _ _ => rfl)).symm
    · simp [join, left, prod, rows, kpi, k, L, atom]
    · simp [join, left, prod, rows, kpi, k, L, atom, get, View.push_apply, Matrix.mul_apply]
    · exact fun _ i _ => ⟨i.1, rfl⟩
  · refine k_rev q.inIn hh embed hrel ?_ ?_ ?_
    · simp [join, left, prod, rows, kpi, k, H, atom, embed, w]
    · intro; rw [row]; exact View.push_injective _ inj _
    · intro j i ne; rw [row] at ne
      obtain ⟨x, hx, _⟩ := View.push_apply_ne_zero ne
      exact ⟨x, hx⟩

lemma k_trim {I : Type} [Finite I] {g : I → Gen K R} (p : ∀ i, (g i).In s)
    (ht : t ⊆ s) :
    Gets C r s ((insert 0 s).card * C.c * Real.log (Nat.card I)) (concat t g) (concat s g) := by
  have h := in_concat p ht
  have k := in_concat p (t := s) le_rfl
  refine k_erase h k id Sigma.fst ?_ (fun _ => rfl) ?_
  · rintro a ⟨i, x⟩ ⟨j, y⟩
    by_cases ha : a ∈ live s
    · constructor
      · intro e
        have : i = j := sumView_has g (by rw [tags_eq p]; exact ha) e
        subst j
        exact ⟨(rel_sumView ..).mpr ((rel_sumView ..).mp e), fun _ => rfl⟩
      · rintro ⟨e, l⟩
        have : i = j := l ha; subst j
        exact (rel_sumView ..).mpr ((rel_sumView ..).mp e)
    · exact iff_of_true (by_contra fun n => ha (k ⟨_, _, n⟩))
        ⟨by_contra (fun n => ha (h ⟨_, _, n⟩)), fun b => (ha b).elim⟩
  · exact fun _ => (View.push_id _).symm

lemma k_merge (hg : g.In s) {I : Type} [Fintype I] (T : I → Matrix R g.X K)
    (he : g.T = ∑ i, T i) :
    Gets C r s ((insert 0 s).card * C.c * Real.log (Nat.card I))
      g (concat s fun i => g.set (T i)) := by
  let h i := g.set (T i)
  have p (i) : (h i).In s := hg
  have k := in_concat p (t := s) le_rfl
  change Gets _ _ _ _ _ (concat s h)
  refine k_erase hg k (fun x => x.2) Sigma.fst ?_ (fun _ => rfl) ?_
  · rintro a ⟨i, x⟩ ⟨j, y⟩
    by_cases ha : a ∈ live s
    · constructor
      · intro e
        have : i = j := sumView_has h (by rw [tags_eq p]; exact ha) e
        subst j
        exact ⟨(rel_sumView ..).mp e, fun _ => rfl⟩
      · rintro ⟨e, l⟩
        have : i = j := l ha; subst j
        exact (rel_sumView ..).mpr e
    · exact iff_of_true (by_contra fun n => ha (k ⟨_, _, n⟩))
        ⟨by_contra (fun n => ha (hg ⟨_, _, n⟩)), fun b => (ha b).elim⟩
  · intro j
    let := Fintype.ofFinite g.X
    ext x
    simp [concat, h, set, View.push_apply, he, Matrix.sum_apply, Fintype.sum_sigma]

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T
