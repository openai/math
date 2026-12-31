module

public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw
public import OAI.NumberTheory.Langlands.AG.Duality
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Chow computation, abstractly

Pull back the bivariant operation realizing [C] across the blowup.
Expand its value using projective bundle law.
Leading coefficient determined by pushing to C.
Push this same value to B: divisor formula implies the result.
-/

namespace OAI.NumberTheory.Langlands.AG.Bev
open CategoryTheory CategoryTheory.Limits

variable {S : Type 1} [Category.{1} S] [HasPullbacks S] [BM S] [Biv S]
  {C E : S} [Good C] [Good E] {q : E ⟶ C} {ξ : A E} {o : Op q}
  {r : ℕ} {c : ℤ} {x : CH E} {u : CH C} {w : CH E}

private lemma expand (d : Duality u c)
    (h : o.ProjLaw ξ (r+1)) (ho : o.HasDegree (-r : ℤ))
    (hm : o.eval u = w) (hξ : ξ.HasDegree 1)
    (hx : x ∈ grade E c) (hp : push q x = u) :
    ∃ b : Fin r → A C, (∀ j, (b j).HasDegree ((j.val : ℤ)+1)) ∧
      A.cap (𝟙 E) (ξ^r + ∑ j : Fin r, A.pull q (b j) * ξ^j.rev.val) w = x := by
  have basis := h.basis (.id_horiz q)
  obtain ⟨a, ha⟩ := basis.spanning x
  have top : a r = u := by
    rw [← basis.toTriangular.get_top (i := 0) (n := r) (by omega) a, ha]
    change push q (A.cap (𝟙 E) (ξ ^ 0) x) = u
    rwa [pow_zero, map_one]
  have hg : ∀ j < r+1, a j ∈ grade C (c-r+j) := by
    apply basis.toTriangular.coeff_mem (grade E c) _ _ _ le_rfl a (ha.symm ▸ hx)
    · intro j _ z hz
      have gp : c-r+j- -r-j*1 = c := by omega
      exact gp ▸ (hξ.pow j).cap (𝟙 E) (ho.eval hz)
    · intro i j e y hy
      have gp : c-i*1 = c-r+j := by omega
      exact gp ▸ BMLaws.push_grade h.proper ((hξ.pow i).cap (𝟙 E) hy)
  let b (j : Fin r) : A C := Op.fromClass u _ (a j.rev.val)
  refine ⟨b, fun j ↦ ?_, ?_⟩
  · have hdeg : c-(c-r+j.rev.val) = (j.val : ℤ)+1 := by rw [Fin.val_rev]; omega
    exact hdeg ▸ d.fromClass_degree _ (hg _ (Nat.lt_succ_of_lt j.rev.isLt))
  rw [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, ← ha,
    Finset.sum_range_succ, top, add_comm _ (Op.projPut _ _ _ _ _), ← Fin.sum_univ_eq_sum_range]
  refine congrArg₂ (·+·) (by rw [← hm]; rfl) ?_
  refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm _)
  apply Finset.sum_congr rfl
  intro j _
  change _ = A.cap (𝟙 E) (ξ^j.rev.val) (o.eval (a j.rev.val))
  rw [mul_comm, map_mul, Module.End.mul_apply, A.cap_pull, Category.id_comp, ← hm]
  congr 1
  have e := A.act_cap o (.id_horiz q) (𝟙 C) (b j) u
  have ea : (b j).eval u = a j.rev.val := d.fromClass_eval ..
  rw [A.cap_id, ea, Category.comp_id] at e
  exact e.symm

variable {B Z : S} [Good B] [Good Z]
  {π : B ⟶ Z} {i : C ⟶ Z} {j : E ⟶ B}
  {β : CH B} {z : CH Z} {H : A B} {g : A Z} {n : ℤ}

public lemma relation (dc : Duality u c) (dz : Duality z n) (db : Duality β n)
    (hp : BProper π) (hi : BProper i) (sq : IsPullback q j i π)
    (hmod : push π β = z)
    (hdiv : push j w = Op.eval (-H) β)
    (hg : g.eval z = push i u)
    (h : o.ProjLaw ξ (r+1)) (ho : o.HasDegree (-r : ℤ))
    (hm : o.eval u = w) (hξ : ξ.HasDegree 1) (hH : A.pull j H = ξ) :
    ∃ b : Fin r → A C, (∀ k, (b k).HasDegree ((k.val : ℤ)+1)) ∧
      ∀ a : Fin r → A Z, (∀ k, A.pull i (a k) = b k) →
      A.pull π g + H^(r+1) + ∑ k : Fin r, A.pull π (a k) * H^(r-k.val) = 0 := by
  -- Refined pullback of [C].
  obtain ⟨α, hz, hd⟩ := dz.graded_surj i dc.degree
  have ea : α.post i (Category.comp_id i) = g := by
    apply dz.ext
    rw [α.post_eval hi (.id _), hg, hz]
  let x := α.act sq β
  have hx : x ∈ grade E c := by
    have e := (hd.base sq).eval db.degree
    rw [α.base_eval, sub_sub_cancel] at e
    exact e
  have hq : push q x = u := by
    rw [← hz, ← hmod]
    exact (α.natural sq (.id_horiz i) hp (Category.comp_id _) (Category.comp_id _) sq.w β).symm
  have hj : A.cap (𝟙 B) (A.pull π g) β = push j x := by
    rw [← ea, A.cap_pull, Category.id_comp]
    exact α.post_act hi (.id _) (.id_vert π) sq (Category.comp_id _) sq β
  -- Substitute extensions.
  obtain ⟨b,hb,ex⟩ := expand dc h ho hm hξ hx hq
  refine ⟨b,hb,?_⟩
  intro a ha
  let F : A B := H^r + ∑ k : Fin r, A.pull π (a k) * H^k.rev.val
  have ef : A.cap j F w = x := by
    have e k : A.pull j (A.pull π (a k)) = A.pull q (b k) := by
      rw [← ha, ← A.pull_comp, ← sq.w, A.pull_comp]
    rw [← Category.id_comp j, ← A.cap_pull]
    simpa only [F, map_add, map_sum, map_mul, map_pow, e, hH] using ex
  -- The two push formulas give the identity.
  have sum : A.pull π g = F * -H := by
    apply db.ext
    rw [← A.cap_id, ← A.cap_id, hj, map_mul, Module.End.mul_apply, A.cap_id (-H),
      ← hdiv, A.cap_push (hi.base sq), Category.comp_id, ef]
  rw [sum, mul_neg, add_assoc, neg_add_eq_zero]
  unfold F
  rw [add_mul, ← pow_succ, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, ← pow_succ, Fin.val_rev, show r-(k.val+1)+1 = r-k.val by omega]

end OAI.NumberTheory.Langlands.AG.Bev
