module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap

/-!
# Reroot a symmetric edge-only forest

Thus a mark can be added anywhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped List

namespace BSD.P2


variable {I A : Type*} {E : I → I → A → Prop} {M : I → A → Prop}
variable {r : I → ℕ} {i : I} {p : A} {ps : List A} {vs : List I}

lemma Oriented.pop (h : Oriented M E r ps vs) (hi : i ∈ vs) :
    ∃ p qs ws, ps ~ p :: qs ∧ vs ~ i :: ws ∧ i ∉ ws ∧
      ArrowOK M E r i p ∧ Oriented M E r qs ws := by
  induction vs generalizing ps with
  | nil => simp at hi
  | cons j vs ih =>
    have hn := List.nodup_cons.mp h.nodup
    cases h.rel with
    | @cons _ p _ qs a t =>
      have ot : Oriented M E r qs vs := ⟨hn.2,t⟩
      rcases List.mem_cons.mp hi with rfl|hi'
      · exact ⟨p,qs,vs,.refl _,.refl _,hn.1,a,ot⟩
      obtain ⟨q,rs,ws,qp,wp,k,b,t'⟩ := ih ot hi'
      have n : j ∉ i :: ws := mt wp.mem_iff.mpr hn.1
      have nij : i ≠ j := by rintro rfl; simp at n
      exact ⟨q,p::rs,j::ws,(qp.cons p).trans (.swap ..),(wp.cons j).trans (.swap ..),
        by simp [nij,k],b,.cons a (fun hj => n (List.mem_cons_of_mem _ hj)) t'⟩

lemma Oriented.rerank (h : Oriented M E r ps vs) (s : I → ℕ)
    (hr : ∀ j ∈ vs, ∀ k, r k < r j → s k < s j) :
    Oriented M E s ps vs := by
  refine ⟨h.nodup,?_⟩
  obtain ⟨-,rel⟩ := h
  induction rel with
  | nil => exact .nil
  | cons a _ ih =>
    refine .cons ?_ (ih (fun j hj => hr j (List.mem_cons_of_mem _ hj)))
    cases a with
    | mark ha => exact .mark ha
    | edge k lt ha => exact .edge k (hr _ (List.mem_cons_self ..) k lt) ha

lemma Rooted.cons_edge {j} (h : Rooted M E ps vs) (hne : i ≠ j)
    (he : E i j p) (hi : i ∉ vs) (hj : j ∉ vs) :
    Rooted M E (p::ps) (i::vs) := by
  classical
  obtain ⟨r,o⟩ := h
  let s (k : I) := if k = j then 0 else r k + 1
  have os : Oriented M E s ps vs := o.rerank s fun x hx y lt => by
    have : x ≠ j := by rintro rfl; exact hj hx
    by_cases q : y = j <;> simp [s,this,q,lt]
  exact ⟨s,.cons (.edge j (by simp [s,hne]) he) hi os⟩

/-- Edge eligibility in both directions. -/
def BothWays (E : I → I → A → Prop) (i j : I) (p : A) : Prop :=
  E i j p ∧ E j i p

namespace Oriented

private lemma reroot_aux
    (h : Oriented ⊥ (BothWays E) r ps vs) (i : I) :
    ∃ ws, Rooted ⊥ (BothWays E) ps ws ∧ i ∉ ws ∧
      (∀ k ∈ ws, k ∈ vs ∨ r k < r i) := by
  induction n : r i using Nat.strong_induction_on generalizing i ps vs with
  | h n' ih =>
    subst n'
    by_cases hi : i ∈ vs
    · obtain ⟨p,qs,us,pq,pu,ni,a,o⟩ := h.pop hi
      cases a with
      | mark ha => exact ha.elim
      | edge j lt ha =>
        have ne : j ≠ i := ne_of_apply_ne _ lt.ne
        obtain ⟨zs,rq,nj,f⟩ := ih _ lt o j rfl
        have iz : i ∉ zs := fun g => (f i g).elim ni lt.not_gt
        obtain ⟨ws,w,rw⟩ := (rq.cons_edge ne (p := p) ⟨ha.2,ha.1⟩ nj iz).perm pq.symm
        refine ⟨ws,rw,mt w.mem_iff.mpr (by simp [Ne.symm ne,iz]),fun k hk => ?_⟩
        rcases List.mem_cons.mp (w.mem_iff.mpr hk) with rfl|hz
        · exact .inr lt
        rcases f k hz with m|l
        · exact .inl (pu.mem_iff.mpr (List.mem_cons_of_mem _ m))
        · exact .inr (l.trans lt)
    exact ⟨vs,h.rooted,hi,fun _ hk => .inl hk⟩

end Oriented

/-- Edge-only forest, with eligibility both ways. -/
abbrev FreeForest (E : I → I → A → Prop) := Forest ⊥ (BothWays E)

namespace FreeForest

lemma base (h : FreeForest E ps) : Forest M E ps :=
  h.mono bot_le (fun _ _ _ a => a.1)

lemma reroot (h : FreeForest E ps) (i : I) :
    ∃ ws, Rooted ⊥ (BothWays E) ps ws ∧ i ∉ ws :=
  let ⟨_,_,o⟩ := h
  let ⟨ws,rw,ni,_⟩ := o.reroot_aux i
  ⟨ws,rw,ni⟩

lemma cons_mark (h : FreeForest E ps) (m : M i p) : Forest M E (p::ps) :=
  let ⟨_,rw,ni⟩ := h.reroot i
  ((rw.mono bot_le (show BothWays E ≤ E from fun _ _ _ a => a.1)).cons_mark m ni).forest

end FreeForest
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
