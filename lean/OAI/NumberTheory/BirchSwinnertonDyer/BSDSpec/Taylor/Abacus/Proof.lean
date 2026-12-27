module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.TaylorEffective
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Gear
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Lower
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Scroll
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Climb

/-!
# The two computability results
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
open FP

namespace Scroll

variable (s : Scroll)

def level w := (s.page w).N
def g (x : Coeffs × ℕ) := (s.page x.1).g 1 x.2
def rank w := (s.page w).r
def v (x : Coeffs × ℕ) := (s.page x.1).v 1 x.2

variable (T : Result)
include T

lemma moments (w) : (s.page w).Moments 1 :=
  T.moments _ ⟨_,s.records w⟩ 1 Nat.zero_lt_one

lemma g_cr : CR s.g := by
  obtain ⟨G⟩ := gear T
  refine ⟨fun x =>
    let t := (1,x.1.2,x.2)
    G.A (t,s.level x.1.1, (List.range (G.D t + 1)).map (fun p => s.counts (x.1.1,p))),
    ?_, ?_⟩
  · have a := G.d
    have b := G.alg
    have c := s.rc
    have d : R s.level := s.rn
    with_reducible_and_instances fun_prop
  · rintro ⟨w,n⟩ k
    obtain ⟨W,h,m,c⟩ := s.model w
    apply G.close h m Nat.zero_lt_one
    intro p u
    simpa [u] using c p

lemma upper_re : RE (fun x : Coeffs × ℕ => Upper (s.page x.1) x.2) := by
  change RE (fun x : Coeffs × ℕ => ∃ n : ℕ, 0 < n ∧ -2*(n:ℝ) * s.g (x.1,n) < x.2+(1:ℝ))
  have := s.g_cr T
  with_reducible_and_instances fun_prop (maxTransitionDepth := 2)

lemma rank_r : R s.rank := by
  obtain ⟨p,r,h⟩ := lower T
  apply R.of_graph (p:=fun w n => Upper (s.page w) n ∧ p (s.safe w,n))
  · apply RE.and (s.upper_re T) (r.comp ?_)
    have := s.rs
    fun_prop
  · intro w n
    obtain ⟨a,b⟩ := h _ _ (s.records w)
    exact ⟨fun ⟨u,t⟩ => le_antisymm (upper_ok (s.moments T w) u) (a n t),
      by rintro rfl; exact ⟨upper_true (s.moments T w),b⟩⟩

lemma v_cr : CR s.v := by
  change CR (fun x : Coeffs × ℕ => -(x.2:ℝ)*s.g x - s.rank x.1/2)
  have a := s.g_cr T
  have b := s.rank_r T
  fun_prop

lemma enough_re :
    RE (fun x : (Coeffs × ℕ) × ℕ => Enough (s.page x.1.1) (ulp x.1.2) x.2) := by
  change RE (fun x : (Coeffs × ℕ) × ℕ =>
    0 < x.2 ∧ ∃ q : ℚ, 0 < (q:ℝ) ∧ (q:ℝ) < 1 ∧
      s.v (x.1.1,x.2) < (q:ℝ)^x.2 ∧ s.v (x.1.1,x.2) * q < ulp x.1.2 * (1-q))
  have := s.v_cr T
  with_reducible_and_instances fun_prop (maxTransitionDepth := 2)

lemma log_cr : CR (fun w => Real.log (s.page w).B) := by
  obtain ⟨f,r,h⟩ := RE.skolemCR
    (p:=fun x : Coeffs × ℕ => Enough (s.page x.1) (ulp x.2))
    (s.enough_re T) (fun x => enough_exists (s.moments T _) (ulp_pos _))
  refine CR.limit (v:=fun x => (s.page x.1).T 1 (f x)) ?_
    (fun w k => enough_ok (s.moments T _) (h (w,k)))
  simp only [Page.T,Nat.cast_one,Real.log_one,mul_zero,sub_zero]
  change CR (fun x => s.g (x.1,0) - ∑ j ∈ Finset.Icc 1 (f x), s.v (x.1,j)/j)
  have a := s.g_cr T
  have b := s.v_cr T
  with_reducible_and_instances fun_prop

lemma leading_cr : CR (fun w => (s.page w).B) :=
  (s.log_cr T).exp.congr (fun w => Real.exp_log (T.taylor _ ⟨_,s.records w⟩).leading_pos)

end Scroll

lemma rec_R {α β : Type} [Code α] [Code β] {f : α → β} (h : R f) : Recursive f := by
  obtain ⟨v,r,h⟩ := h
  exact ⟨v,r,fun x y => h (x,y)⟩

public theorem of_result (T : Result) : Effective := by
  constructor
  · obtain ⟨G⟩ := gear T
    exact ⟨G.D,G.A,rec_R G.d,rec_R G.alg,
      fun _ _ h m _ _ _ _ a c => G.close h m a c⟩
  · obtain ⟨s⟩ := scroll
    obtain ⟨f,r,h⟩ := s.leading_cr T
    let F := fun x : Coeffs × ℕ => (s.level x.1, s.rank x.1, f x)
    have a := s.rank_r T
    have b : R s.level := s.rn
    refine ⟨F,rec_R (by unfold F; fun_prop),?_⟩
    intro w P hp k
    have e := s.records w
    rw [s.keep hp.elliptic] at e
    rw [(T.records _ hp.elliptic).unique hp e]
    exact ⟨rfl,rfl,h w k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
